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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# Problem Formulation for Nonadaptive Semiquantitative Burst Group Testing

This module formalizes Section II ("Problem Formulation") of Yun-Han Li, Ryan Gabrys, Jin Sima,
Ilan Shomorony, and Olgica Milenkovic, *"Finding a Burst of Positives via Nonadaptive
Semiquantitative Group Testing"* (`arXiv:2304.01365v1`), under standard Lean axioms.

## Main declarations

* Matrix operations (`Fin h → Fin w → ℕ`):
  - `IsBinaryMatrix`: predicate that all matrix entries lie in `{0, 1}`.
  - `reverseCols`: horizontal reflection $\mathcal{R}(\mathbf{M})$ of the columns of $\mathbf{M}$.
  - `hcat`, `vcat`: horizontal and vertical matrix concatenation.
  - `repCols`: $c$-fold horizontal repetition $\mathbf{M}^c$.
  - `periodicCols`: periodic horizontal extension $\mathbf{M}^\infty$ truncated to $n$ columns.
  - `kronOnes`: horizontal Kronecker product $\mathbf{M} \otimes \mathbf{1}^k$.
  - `shiftLeftCols`: cyclic one-column left shift of $\mathbf{M}$.
* Single bursts of positives:
  - `Burst`: a contiguous burst of positives in `{0, ..., n - 1}` specified by `head ≤ tail < n`.
  - `Burst.length`, `Burst.toVec`, `Burst.toVec_injective`: burst length $\ell_{\mathbf{b}}$,
    indicator vector $\mathbf{b} \in \{0, 1\}^n$, and injectivity of the vector encoding.
  - `fixedBurstVec`, `fixedBurst`: fixed-length burst $\mathbf{b}^i$ of head $i$ and length $\ell$.
  - `burstDist`, `Burst.headDist`: head distance $|i - j|$ between bursts.
* Semiquantitative group testing (SQGT) measurements and problem definitions:
  - `Thresholds`: strictly increasing integer thresholds $0 < \eta_1 < \dots < \eta_s \le n$.
  - `saturationThresholds`: the saturation SQGT model $\underline{\eta} = (1, 2, \dots, s)$.
  - `Thresholds.quantize`: quantized outcome $\underline{\eta}(x) \in \{0, \dots, s\}$.
  - `measDot`, `measApply`, `measOutcome`: raw and quantized measurement outcomes
    $\underline{\eta}(\mathbf{M}\mathbf{b})$.
  - `SolvesFixedBurst`, `SolvesBoundedBurst`, `minMeasFixed`, `minMeasBounded`: fixed-length
    $B(n, \ell, \underline{\eta})$ and bounded-length $B(n, \le \ell, \underline{\eta})$ burst
    identification problems and their optimal measurement counts $m^*$.
* $s$-ary Gray codes and paired Gray codes:
  - `IsGrayCode`: $s$-ary Gray code matrix of size $h \times s^h$.
  - `pairedGrayDigit`, `pairedGrayCode`, `grayCode`: recursive paired Gray code $\mathbf{P}_{s, h}$
    and $s$-ary Gray code $\mathbf{G}_{s, h}$.
  - `pairedGrayCode_one`, `pairedGrayCode_succ`, `pairedGrayCode_eq_hcat`, `isGrayCode_grayCode`:
    recursive characterization, palindrome decomposition
    $\mathbf{P}_{s, h} = [\mathbf{G}_{s, h}, \mathcal{R}(\mathbf{G}_{s, h})]$, and Gray code proof.
  - `numOneRuns`, `numOneRuns_grayCode_two_zero`, `numOneRuns_grayCode_two_pos`,
    `sum_numOneRuns_grayCode_two`: run counts of $1$s in the rows of the binary Gray code
    $\mathbf{G}_{2, h}$.

## Source correspondence

* Matrix notation $\mathcal{R}(\mathbf{M})$, $\mathbf{M}^c$, $\mathbf{M}^\infty$, and bursts
  (`sec_formulation.tex`, lines 5–19): `reverseCols`, `repCols`, `periodicCols`, `Burst`,
  `Burst.length`, `Burst.toVec`, `fixedBurstVec`, `burstDist`.
* SQGT thresholds and Definition 1 (`sec_formulation.tex`, lines 21–46): `Thresholds`,
  `Thresholds.quantize`, `saturationThresholds`, `quantize_saturation`.
* Definition 2 and optimal measurement counts (`sec_formulation.tex`, lines 52–63):
  `SolvesFixedBurst`, `SolvesBoundedBurst`, `minMeasFixed`, `minMeasBounded`.
* $s$-ary Gray codes, Example 1, Fact 1, Example 2, and Fact 2 (`sec_formulation.tex`,
  lines 65–114): `IsGrayCode`, `grayCode_three_two`, `pairedGrayCode`, `grayCode`,
  `pairedGrayCode_one`, `pairedGrayCode_succ`, `pairedGrayCode_eq_hcat`, `isGrayCode_grayCode`,
  `pairedGrayCode_three_two`, `numOneRuns_grayCode_two_zero`, `numOneRuns_grayCode_two_pos`,
  `sum_numOneRuns_grayCode_two`, `grayCode_two_three`.
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### Matrix Operations -/

/-- A matrix `M : Fin h → Fin w → ℕ` is binary if every entry is `0` or `1`. -/
@[expose] def IsBinaryMatrix {h w : ℕ} (M : Fin h → Fin w → ℕ) : Prop :=
  ∀ r j, M r j = 0 ∨ M r j = 1

theorem IsBinaryMatrix_def {h w : ℕ} (M : Fin h → Fin w → ℕ) :
    IsBinaryMatrix M ↔ ∀ r j, M r j = 0 ∨ M r j = 1 := Iff.rfl

theorem IsBinaryMatrix.le_one {h w : ℕ} {M : Fin h → Fin w → ℕ}
    (hM : IsBinaryMatrix M) (r : Fin h) (j : Fin w) : M r j ≤ 1 := by
  rcases hM r j with h0 | h1 <;> omega

/-- Column reversal $\mathcal{R}(\mathbf{M})$ of an $h \times w$ matrix, sending column $j$ to
column $w - 1 - j$. -/
@[expose] def reverseCols {h w : ℕ} (M : Fin h → Fin w → ℕ) : Fin h → Fin w → ℕ :=
  fun r j ↦ M r ⟨w - 1 - j.1, by omega⟩

@[simp]
theorem reverseCols_apply {h w : ℕ} (M : Fin h → Fin w → ℕ) (r : Fin h) (j : Fin w) :
    reverseCols M r j = M r ⟨w - 1 - j.1, by omega⟩ := rfl

@[simp]
theorem reverseCols_reverseCols {h w : ℕ} (M : Fin h → Fin w → ℕ) :
    reverseCols (reverseCols M) = M := by
  ext r j
  simp only [reverseCols_apply]
  congr 1
  have hj := j.2
  ext
  change w - 1 - (w - 1 - j.1) = j.1
  omega

theorem IsBinaryMatrix.reverseCols {h w : ℕ} {M : Fin h → Fin w → ℕ} (hM : IsBinaryMatrix M) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.reverseCols M) :=
  fun r j ↦ hM r ⟨w - 1 - j.1, by omega⟩

/-- Horizontal concatenation $[\mathbf{M}_1, \mathbf{M}_2]$ of two matrices with the same height. -/
@[expose] def hcat {h w₁ w₂ : ℕ} (M₁ : Fin h → Fin w₁ → ℕ) (M₂ : Fin h → Fin w₂ → ℕ) :
    Fin h → Fin (w₁ + w₂) → ℕ :=
  fun r j ↦ if hj : j.1 < w₁ then M₁ r ⟨j.1, hj⟩ else M₂ r ⟨j.1 - w₁, by omega⟩

@[simp]
theorem hcat_apply {h w₁ w₂ : ℕ} (M₁ : Fin h → Fin w₁ → ℕ) (M₂ : Fin h → Fin w₂ → ℕ)
    (r : Fin h) (j : Fin (w₁ + w₂)) :
    hcat M₁ M₂ r j = if hj : j.1 < w₁ then M₁ r ⟨j.1, hj⟩ else M₂ r ⟨j.1 - w₁, by omega⟩ := rfl

theorem hcat_apply_left {h w₁ w₂ : ℕ} (M₁ : Fin h → Fin w₁ → ℕ) (M₂ : Fin h → Fin w₂ → ℕ)
    (r : Fin h) (j : Fin (w₁ + w₂)) (hj : j.1 < w₁) :
    hcat M₁ M₂ r j = M₁ r ⟨j.1, hj⟩ := by simp [hj]

theorem hcat_apply_right {h w₁ w₂ : ℕ} (M₁ : Fin h → Fin w₁ → ℕ) (M₂ : Fin h → Fin w₂ → ℕ)
    (r : Fin h) (j : Fin (w₁ + w₂)) (hj : w₁ ≤ j.1) :
    hcat M₁ M₂ r j = M₂ r ⟨j.1 - w₁, by omega⟩ := by
  have hnot : ¬ j.1 < w₁ := by omega
  simp [hnot]

theorem IsBinaryMatrix.hcat {h w₁ w₂ : ℕ} {M₁ : Fin h → Fin w₁ → ℕ} {M₂ : Fin h → Fin w₂ → ℕ}
    (h₁ : IsBinaryMatrix M₁) (h₂ : IsBinaryMatrix M₂) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.hcat M₁ M₂) := by
  intro r j
  simp only [hcat_apply]
  split_ifs with hj
  · exact h₁ r ⟨j.1, hj⟩
  · exact h₂ r ⟨j.1 - w₁, by omega⟩

/-- Vertical concatenation of two matrices with the same width. -/
@[expose] def vcat {h₁ h₂ w : ℕ} (M₁ : Fin h₁ → Fin w → ℕ) (M₂ : Fin h₂ → Fin w → ℕ) :
    Fin (h₁ + h₂) → Fin w → ℕ :=
  fun r j ↦ if hr : r.1 < h₁ then M₁ ⟨r.1, hr⟩ j else M₂ ⟨r.1 - h₁, by omega⟩ j

@[simp]
theorem vcat_apply {h₁ h₂ w : ℕ} (M₁ : Fin h₁ → Fin w → ℕ) (M₂ : Fin h₂ → Fin w → ℕ)
    (r : Fin (h₁ + h₂)) (j : Fin w) :
    vcat M₁ M₂ r j = if hr : r.1 < h₁ then M₁ ⟨r.1, hr⟩ j else M₂ ⟨r.1 - h₁, by omega⟩ j := rfl

theorem vcat_apply_top {h₁ h₂ w : ℕ} (M₁ : Fin h₁ → Fin w → ℕ) (M₂ : Fin h₂ → Fin w → ℕ)
    (r : Fin (h₁ + h₂)) (j : Fin w) (hr : r.1 < h₁) :
    vcat M₁ M₂ r j = M₁ ⟨r.1, hr⟩ j := by simp [hr]

theorem vcat_apply_bot {h₁ h₂ w : ℕ} (M₁ : Fin h₁ → Fin w → ℕ) (M₂ : Fin h₂ → Fin w → ℕ)
    (r : Fin (h₁ + h₂)) (j : Fin w) (hr : h₁ ≤ r.1) :
    vcat M₁ M₂ r j = M₂ ⟨r.1 - h₁, by omega⟩ j := by
  have hnot : ¬ r.1 < h₁ := by omega
  simp [hnot]

theorem IsBinaryMatrix.vcat {h₁ h₂ w : ℕ} {M₁ : Fin h₁ → Fin w → ℕ} {M₂ : Fin h₂ → Fin w → ℕ}
    (hM₁ : IsBinaryMatrix M₁) (hM₂ : IsBinaryMatrix M₂) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.vcat M₁ M₂) := by
  intro r j
  simp only [vcat_apply]
  split_ifs with hr
  · exact hM₁ ⟨r.1, hr⟩ j
  · exact hM₂ ⟨r.1 - h₁, by omega⟩ j

/-- $c$-fold horizontal repetition $\mathbf{M}^c$ of an $h \times w$ matrix $\mathbf{M}$. -/
@[expose] def repCols (c : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) : Fin h → Fin (c * w) → ℕ :=
  fun r j ↦ if hw : 0 < w then M r ⟨j.1 % w, Nat.mod_lt _ hw⟩ else 0

@[simp]
theorem repCols_apply (c : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) (r : Fin h) (j : Fin (c * w)) :
    repCols c M r j = if hw : 0 < w then M r ⟨j.1 % w, Nat.mod_lt _ hw⟩ else 0 := rfl

theorem repCols_apply_of_pos (c : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) (hw : 0 < w)
    (r : Fin h) (j : Fin (c * w)) :
    repCols c M r j = M r ⟨j.1 % w, Nat.mod_lt _ hw⟩ := by simp [hw]

theorem IsBinaryMatrix.repCols (c : ℕ) {h w : ℕ} {M : Fin h → Fin w → ℕ}
    (hM : IsBinaryMatrix M) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.repCols c M) := by
  intro r j
  simp only [repCols_apply]
  split_ifs with hw
  · exact hM r ⟨j.1 % w, Nat.mod_lt _ hw⟩
  · exact Or.inl rfl

/-- Periodic horizontal extension $\mathbf{M}^\infty$ truncated to $n$ columns. -/
@[expose] def periodicCols (n : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) : Fin h → Fin n → ℕ :=
  fun r j ↦ if hw : 0 < w then M r ⟨j.1 % w, Nat.mod_lt _ hw⟩ else 0

@[simp]
theorem periodicCols_apply (n : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) (r : Fin h) (j : Fin n) :
    periodicCols n M r j = if hw : 0 < w then M r ⟨j.1 % w, Nat.mod_lt _ hw⟩ else 0 := rfl

theorem periodicCols_apply_of_pos (n : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) (hw : 0 < w)
    (r : Fin h) (j : Fin n) :
    periodicCols n M r j = M r ⟨j.1 % w, Nat.mod_lt _ hw⟩ := by simp [hw]

theorem IsBinaryMatrix.periodicCols (n : ℕ) {h w : ℕ} {M : Fin h → Fin w → ℕ}
    (hM : IsBinaryMatrix M) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.periodicCols n M) := by
  intro r j
  simp only [periodicCols_apply]
  split_ifs with hw
  · exact hM r ⟨j.1 % w, Nat.mod_lt _ hw⟩
  · exact Or.inl rfl

/-- Horizontal Kronecker product $\mathbf{M} \otimes \mathbf{1}^k$, repeating each column of
$\mathbf{M}$ consecutively $k$ times. -/
@[expose] def kronOnes (k : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) : Fin h → Fin (w * k) → ℕ :=
  fun r j ↦
    if 0 < k then
      M r ⟨j.1 / k, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using j.2)⟩
    else 0

@[simp]
theorem kronOnes_apply (k : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) (r : Fin h) (j : Fin (w * k)) :
    kronOnes k M r j =
      if 0 < k then
        M r ⟨j.1 / k, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using j.2)⟩
      else 0 := rfl

theorem kronOnes_apply_of_pos (k : ℕ) {h w : ℕ} (M : Fin h → Fin w → ℕ) (hk : 0 < k)
    (r : Fin h) (j : Fin (w * k)) :
    kronOnes k M r j =
      M r ⟨j.1 / k, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using j.2)⟩ := by simp [hk]

theorem IsBinaryMatrix.kronOnes (k : ℕ) {h w : ℕ} {M : Fin h → Fin w → ℕ}
    (hM : IsBinaryMatrix M) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.kronOnes k M) := by
  intro r j
  simp only [kronOnes_apply]
  split_ifs with hk
  · exact hM r ⟨j.1 / k, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using j.2)⟩
  · exact Or.inl rfl

/-- Cyclic one-column left shift of an $h \times w$ matrix, sending column $j$ to column
$(j + 1) \bmod w$. -/
@[expose] def shiftLeftCols {h w : ℕ} (M : Fin h → Fin w → ℕ) : Fin h → Fin w → ℕ :=
  fun r j ↦ M r ⟨(j.1 + 1) % w, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩

@[simp]
theorem shiftLeftCols_apply {h w : ℕ} (M : Fin h → Fin w → ℕ) (r : Fin h) (j : Fin w) :
    shiftLeftCols M r j = M r ⟨(j.1 + 1) % w, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ := rfl

theorem IsBinaryMatrix.shiftLeftCols {h w : ℕ} {M : Fin h → Fin w → ℕ}
    (hM : IsBinaryMatrix M) :
    IsBinaryMatrix (Papers.arxiv_2304_01365.shiftLeftCols M) :=
  fun r j ↦ hM r ⟨(j.1 + 1) % w, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩

/-! ### Single Bursts of Positives -/

/-- A single burst of positives among $n$ test elements, specified by its head index
$h_{\mathbf{b}}$ and tail index $t_{\mathbf{b}}$ satisfying
$0 \le h_{\mathbf{b}} \le t_{\mathbf{b}} < n$. -/
@[ext]
structure Burst (n : ℕ) where
  /-- Starting index $h_{\mathbf{b}}$ of the burst. -/
  head : ℕ
  /-- Ending index $t_{\mathbf{b}}$ of the burst. -/
  tail : ℕ
  /-- A burst contains at least one positive element: $h_{\mathbf{b}} \le t_{\mathbf{b}}$. -/
  head_le_tail : head ≤ tail
  /-- The tail index lies strictly below $n$. -/
  tail_lt : tail < n
  deriving DecidableEq

theorem Burst.head_lt {n : ℕ} (b : Burst n) : b.head < n :=
  Nat.lt_of_le_of_lt b.head_le_tail b.tail_lt

theorem Burst.n_pos {n : ℕ} (b : Burst n) : 0 < n :=
  Nat.zero_lt_of_lt b.tail_lt

/-- The length $\ell_{\mathbf{b}} = t_{\mathbf{b}} - h_{\mathbf{b}} + 1$ of a burst $\mathbf{b}$. -/
@[expose] def Burst.length {n : ℕ} (b : Burst n) : ℕ := b.tail - b.head + 1

theorem Burst.length_def {n : ℕ} (b : Burst n) : b.length = b.tail - b.head + 1 := rfl

@[simp]
theorem Burst.length_pos {n : ℕ} (b : Burst n) : 0 < b.length := by
  rw [b.length_def]; omega

@[simp]
theorem Burst.one_le_length {n : ℕ} (b : Burst n) : 1 ≤ b.length := b.length_pos

@[simp]
theorem Burst.length_le_n {n : ℕ} (b : Burst n) : b.length ≤ n := by
  have h1 := b.head_le_tail; have h2 := b.tail_lt; rw [Burst.length_def]; omega

theorem Burst.head_add_length {n : ℕ} (b : Burst n) : b.head + b.length = b.tail + 1 := by
  have h1 := b.head_le_tail; rw [Burst.length_def]; omega

theorem Burst.head_add_length_le {n : ℕ} (b : Burst n) : b.head + b.length ≤ n := by
  have h1 := b.head_add_length; have h2 := b.tail_lt; omega

/-- The binary indicator vector $\mathbf{b} \in \{0, 1\}^n$ of a burst, equal to $1$ on
$\{h_{\mathbf{b}}, \dots, t_{\mathbf{b}}\}$ and $0$ elsewhere. -/
@[expose] def Burst.toVec {n : ℕ} (b : Burst n) : Fin n → ℕ :=
  fun i ↦ if b.head ≤ i.1 ∧ i.1 ≤ b.tail then 1 else 0

@[simp]
theorem Burst.toVec_apply {n : ℕ} (b : Burst n) (i : Fin n) :
    b.toVec i = if b.head ≤ i.1 ∧ i.1 ≤ b.tail then 1 else 0 := rfl

theorem Burst.toVec_le_one {n : ℕ} (b : Burst n) (i : Fin n) : b.toVec i ≤ 1 := by
  simp only [b.toVec_apply]; split_ifs <;> omega

theorem Burst.toVec_eq_one_iff {n : ℕ} (b : Burst n) (i : Fin n) :
    b.toVec i = 1 ↔ b.head ≤ i.1 ∧ i.1 ≤ b.tail := by
  simp only [b.toVec_apply]; split_ifs with h <;> simp [h]

theorem Burst.toVec_eq_zero_iff {n : ℕ} (b : Burst n) (i : Fin n) :
    b.toVec i = 0 ↔ i.1 < b.head ∨ b.tail < i.1 := by
  simp only [b.toVec_apply, ite_eq_right_iff, one_ne_zero, imp_false]; omega

/-- A burst is uniquely determined by its binary indicator vector $\mathbf{b} \in \{0, 1\}^n$. -/
theorem Burst.toVec_injective {n : ℕ} : Function.Injective (@Burst.toVec n) := by
  intro b₁ b₂ h
  have h_mem : ∀ i : Fin n, (b₁.head ≤ i.1 ∧ i.1 ≤ b₁.tail) ↔ (b₂.head ≤ i.1 ∧ i.1 ≤ b₂.tail) := by
    intro i
    rw [← b₁.toVec_eq_one_iff, ← b₂.toVec_eq_one_iff, h]
  have h₁ : b₂.head ≤ b₁.head ∧ b₁.head ≤ b₂.tail :=
    (h_mem ⟨b₁.head, b₁.head_lt⟩).mp ⟨le_rfl, b₁.head_le_tail⟩
  have h₂ : b₁.head ≤ b₂.head ∧ b₂.head ≤ b₁.tail :=
    (h_mem ⟨b₂.head, b₂.head_lt⟩).mpr ⟨le_rfl, b₂.head_le_tail⟩
  have h₃ : b₂.head ≤ b₁.tail ∧ b₁.tail ≤ b₂.tail :=
    (h_mem ⟨b₁.tail, b₁.tail_lt⟩).mp ⟨b₁.head_le_tail, le_rfl⟩
  have h₄ : b₁.head ≤ b₂.tail ∧ b₂.tail ≤ b₁.tail :=
    (h_mem ⟨b₂.tail, b₂.tail_lt⟩).mpr ⟨b₂.head_le_tail, le_rfl⟩
  ext <;> omega

/-- Indicator vector $\mathbf{b}^i \in \{0, 1\}^n$ of a fixed-length burst of length $\ell$ starting
at head position $i$. -/
@[expose] def fixedBurstVec (n ℓ i : ℕ) : Fin n → ℕ :=
  fun j ↦ if i ≤ j.1 ∧ j.1 < i + ℓ then 1 else 0

@[simp]
theorem fixedBurstVec_apply (n ℓ i : ℕ) (j : Fin n) :
    fixedBurstVec n ℓ i j = if i ≤ j.1 ∧ j.1 < i + ℓ then 1 else 0 := rfl

theorem fixedBurstVec_le_one (n ℓ i : ℕ) (j : Fin n) : fixedBurstVec n ℓ i j ≤ 1 := by
  simp only [fixedBurstVec_apply]; split_ifs <;> omega

/-- The `Burst n` structure corresponding to a fixed-length burst $\mathbf{b}^i$ of length
$\ell > 0$ with head $i$ satisfying $i + \ell \le n$. -/
@[expose] def fixedBurst (n ℓ i : ℕ) (hℓ : 0 < ℓ) (hi : i + ℓ ≤ n) : Burst n where
  head := i
  tail := i + ℓ - 1
  head_le_tail := by omega
  tail_lt := by omega

@[simp]
theorem fixedBurst_head (n ℓ i : ℕ) (hℓ : 0 < ℓ) (hi : i + ℓ ≤ n) :
    (fixedBurst n ℓ i hℓ hi).head = i := rfl

@[simp]
theorem fixedBurst_tail (n ℓ i : ℕ) (hℓ : 0 < ℓ) (hi : i + ℓ ≤ n) :
    (fixedBurst n ℓ i hℓ hi).tail = i + ℓ - 1 := rfl

@[simp]
theorem fixedBurst_length (n ℓ i : ℕ) (hℓ : 0 < ℓ) (hi : i + ℓ ≤ n) :
    (fixedBurst n ℓ i hℓ hi).length = ℓ := by
  simp only [Burst.length, fixedBurst_head, fixedBurst_tail]; omega

@[simp]
theorem fixedBurst_toVec (n ℓ i : ℕ) (hℓ : 0 < ℓ) (hi : i + ℓ ≤ n) :
    (fixedBurst n ℓ i hℓ hi).toVec = fixedBurstVec n ℓ i := by
  ext j
  have hiff : (i ≤ j.1 ∧ j.1 ≤ i + ℓ - 1) ↔ (i ≤ j.1 ∧ j.1 < i + ℓ) := by omega
  simp [Burst.toVec_apply, fixedBurstVec_apply, hiff]

theorem fixedBurstVec_injective {n ℓ : ℕ} (hℓ : 0 < ℓ) {i j : ℕ}
    (hi : i + ℓ ≤ n) (hj : j + ℓ ≤ n)
    (h : fixedBurstVec n ℓ i = fixedBurstVec n ℓ j) : i = j := by
  rw [← fixedBurst_toVec n ℓ i hℓ hi, ← fixedBurst_toVec n ℓ j hℓ hj] at h
  exact congrArg Burst.head (Burst.toVec_injective h)

/-- Distance $|i - j|$ between two burst head positions $i$ and $j$. -/
@[expose] def burstDist (i j : ℕ) : ℕ := ((i : ℤ) - (j : ℤ)).natAbs

theorem burstDist_def (i j : ℕ) : burstDist i j = ((i : ℤ) - (j : ℤ)).natAbs := rfl

@[simp]
theorem burstDist_self (i : ℕ) : burstDist i i = 0 := by simp [burstDist]

theorem burstDist_comm (i j : ℕ) : burstDist i j = burstDist j i := by
  simp only [burstDist]; rw [← Int.natAbs_neg, neg_sub]

theorem burstDist_eq_sub_of_le {i j : ℕ} (h : j ≤ i) : burstDist i j = i - j := by
  simp only [burstDist]; omega

theorem burstDist_pos_iff {i j : ℕ} : 0 < burstDist i j ↔ i ≠ j := by
  simp only [burstDist]; omega

/-- Head distance $|h_{\mathbf{b}_1} - h_{\mathbf{b}_2}|$ between two bursts. -/
@[expose] def Burst.headDist {n : ℕ} (b₁ b₂ : Burst n) : ℕ := burstDist b₁.head b₂.head

@[simp]
theorem Burst.headDist_apply {n : ℕ} (b₁ b₂ : Burst n) :
    b₁.headDist b₂ = burstDist b₁.head b₂.head := rfl

/-! ### SQGT Measurements and Quantized Thresholds -/

/-- A sequence of $s$ quantized SQGT thresholds $\underline{\eta} = (\eta_1, \dots, \eta_s)$
satisfying $0 < \eta_1 < \dots < \eta_s \le n$ (indexed $0, \dots, s - 1$ in `Fin s`). -/
@[ext]
structure Thresholds (s n : ℕ) where
  /-- The $i$-th threshold value $\eta_{i+1}$. -/
  η : Fin s → ℕ
  /-- Every threshold is strictly positive: $0 < \eta_i$. -/
  pos : ∀ i : Fin s, 0 < η i
  /-- Thresholds are strictly increasing: $\eta_1 < \dots < \eta_s$. -/
  strictMono : StrictMono η
  /-- Every threshold is at most $n$: $\eta_i \le n$. -/
  le_n : ∀ i : Fin s, η i ≤ n

theorem Thresholds.monotone {s n : ℕ} (T : Thresholds s n) : Monotone T.η :=
  T.strictMono.monotone

theorem Thresholds.injective {s n : ℕ} (T : Thresholds s n) : Function.Injective T.η :=
  T.strictMono.injective

theorem Thresholds.idx_add_one_le {s n : ℕ} (T : Thresholds s n) (i : Fin s) :
    i.1 + 1 ≤ T.η i := by
  rcases i with ⟨k, hk⟩
  dsimp
  induction k with
  | zero =>
    have h0 := T.pos ⟨0, hk⟩
    omega
  | succ k ih =>
    have hk' : k < s := Nat.lt_of_succ_lt hk
    have hprev := ih hk'
    have hlt : T.η ⟨k, hk'⟩ < T.η ⟨k + 1, hk⟩ := T.strictMono (Nat.lt_succ_self k)
    omega

theorem Thresholds.s_le_n {s n : ℕ} (T : Thresholds s n) : s ≤ n := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le n
  · have h1 := T.idx_add_one_le ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    have h2 := T.le_n ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    dsimp at h1
    omega

/-- The saturation SQGT threshold vector $\underline{\eta} = (1, 2, \dots, s)$ for $s \le n$. -/
@[expose] def saturationThresholds (s n : ℕ) (hsn : s ≤ n) : Thresholds s n where
  η i := i.1 + 1
  pos _ := by omega
  strictMono _ _ hij := Nat.add_lt_add_right hij 1
  le_n i := by omega

@[simp]
theorem saturationThresholds_η (s n : ℕ) (hsn : s ≤ n) (i : Fin s) :
    (saturationThresholds s n hsn).η i = i.1 + 1 :=
  rfl

/-- Quantized SQGT measurement outcome $\underline{\eta}(x) \in \{0, \dots, s\}$, equal to the
number of thresholds $\eta_i \le x$. -/
@[expose] def Thresholds.quantize {s n : ℕ} (T : Thresholds s n) (x : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin s ↦ T.η i ≤ x)).card

theorem Thresholds.quantize_def {s n : ℕ} (T : Thresholds s n) (x : ℕ) :
    T.quantize x = (Finset.univ.filter (fun i : Fin s ↦ T.η i ≤ x)).card :=
  rfl

theorem Thresholds.quantize_le {s n : ℕ} (T : Thresholds s n) (x : ℕ) :
    T.quantize x ≤ s := by
  rw [T.quantize_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem Thresholds.quantize_lt_succ {s n : ℕ} (T : Thresholds s n) (x : ℕ) :
    T.quantize x < s + 1 :=
  Nat.lt_succ_of_le (T.quantize_le x)

theorem Thresholds.quantize_mono {s n : ℕ} (T : Thresholds s n) : Monotone T.quantize := by
  intro x y hxy
  rw [T.quantize_def, T.quantize_def]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hxy

private theorem card_filter_val_lt (s k : ℕ) (hk : k ≤ s) :
    (Finset.univ.filter (fun i : Fin s ↦ i.1 < k)).card = k := by
  have hbij : (Finset.univ.filter (fun i : Fin s ↦ i.1 < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨⟨j, Nat.lt_of_lt_of_le hj hk⟩, by simp [hj], rfl⟩
  simpa using hbij

theorem Thresholds.quantize_eq_zero_iff {s n : ℕ} (T : Thresholds s n) (hs : 0 < s) (x : ℕ) :
    T.quantize x = 0 ↔ x < T.η ⟨0, hs⟩ := by
  unfold Thresholds.quantize
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    have h0 := h (Finset.mem_univ ⟨0, hs⟩)
    omega
  · intro hx i _
    have hle : T.η ⟨0, hs⟩ ≤ T.η i := T.monotone (Nat.zero_le i.1)
    omega

theorem Thresholds.quantize_eq_mid {s n : ℕ} (T : Thresholds s n) (i : Fin s)
    (hi : i.1 + 1 < s) {x : ℕ} (h₁ : T.η i ≤ x) (h₂ : x < T.η ⟨i.1 + 1, hi⟩) :
    T.quantize x = i.1 + 1 := by
  unfold Thresholds.quantize
  have hfilter :
      Finset.univ.filter (fun j : Fin s ↦ T.η j ≤ x) =
        Finset.univ.filter (fun j : Fin s ↦ j.1 < i.1 + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hjx
      by_contra hge
      have hij : (⟨i.1 + 1, hi⟩ : Fin s) ≤ j := by change i.1 + 1 ≤ j.1; omega
      have hle := T.monotone hij
      omega
    · intro hjlt
      have hij : j ≤ i := by change j.1 ≤ i.1; omega
      exact (T.monotone hij).trans h₁
  rw [hfilter, card_filter_val_lt s (i.1 + 1) (Nat.le_of_lt hi)]

theorem Thresholds.quantize_eq_s_iff {s n : ℕ} (T : Thresholds s n) (hs : 0 < s) (x : ℕ) :
    T.quantize x = s ↔ T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ x := by
  unfold Thresholds.quantize
  have hiff :
      (Finset.univ.filter (fun i : Fin s ↦ T.η i ≤ x)).card =
        (Finset.univ : Finset (Fin s)).card ↔
      ∀ i ∈ (Finset.univ : Finset (Fin s)), T.η i ≤ x :=
    Finset.card_filter_eq_iff
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, forall_true_left] at hiff
  rw [hiff]
  constructor
  · intro h
    exact h ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  · intro hx i
    have hi : i ≤ ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := by change i.1 ≤ s - 1; omega
    exact (T.monotone hi).trans hx

theorem Thresholds.quantize_min_last {s n : ℕ} (T : Thresholds s n) (hs : 0 < s) (x : ℕ) :
    T.quantize (min x (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)) = T.quantize x := by
  unfold Thresholds.quantize
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff, and_iff_left_iff_imp]
  intro _
  have hi : i ≤ ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := by change i.1 ≤ s - 1; omega
  exact T.monotone hi

@[simp]
theorem quantize_saturation {s n : ℕ} (hsn : s ≤ n) (x : ℕ) :
    (saturationThresholds s n hsn).quantize x = min x s := by
  unfold Thresholds.quantize
  have hfilter :
      Finset.univ.filter (fun i : Fin s ↦ (saturationThresholds s n hsn).η i ≤ x) =
        Finset.univ.filter (fun i : Fin s ↦ i.1 < min x s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change i.1 + 1 ≤ x ↔ i.1 < min x s
    have hi := i.2
    omega
  rw [hfilter, card_filter_val_lt s (min x s) (Nat.min_le_right x s)]

/-- Dot product $\mathbf{m}\mathbf{b} = \sum_{j=0}^{n-1} \mathbf{m}(j)\mathbf{b}(j)$ of a test row
$\mathbf{m}$ and a burst vector $\mathbf{b}$. -/
@[expose] def measDot {n : ℕ} (m b : Fin n → ℕ) : ℕ :=
  ∑ j : Fin n, m j * b j

theorem measDot_def {n : ℕ} (m b : Fin n → ℕ) :
    measDot m b = ∑ j : Fin n, m j * b j :=
  rfl

theorem measDot_le_sum_right {n : ℕ} (m b : Fin n → ℕ) (hm : ∀ j, m j ≤ 1) :
    measDot m b ≤ ∑ j : Fin n, b j := by
  unfold measDot
  apply Finset.sum_le_sum
  intro j _
  calc
    m j * b j ≤ 1 * b j := Nat.mul_le_mul_right (b j) (hm j)
    _ = b j := one_mul (b j)

/-- Unquantized matrix-vector product $\mathbf{M}\mathbf{b}$ of an $m \times n$ measurement matrix
and a vector $\mathbf{b}$. -/
@[expose] def measApply {m n : ℕ} (M : Fin m → Fin n → ℕ) (b : Fin n → ℕ) : Fin m → ℕ :=
  fun r ↦ measDot (M r) b

@[simp]
theorem measApply_apply {m n : ℕ} (M : Fin m → Fin n → ℕ) (b : Fin n → ℕ) (r : Fin m) :
    measApply M b r = measDot (M r) b :=
  rfl

/-- Quantized SQGT measurement outcome vector $\underline{\eta}(\mathbf{M}\mathbf{b})$. -/
@[expose] def measOutcome {s m n : ℕ} (T : Thresholds s n) (M : Fin m → Fin n → ℕ)
    (b : Fin n → ℕ) : Fin m → ℕ :=
  fun r ↦ T.quantize (measApply M b r)

@[simp]
theorem measOutcome_apply {s m n : ℕ} (T : Thresholds s n) (M : Fin m → Fin n → ℕ)
    (b : Fin n → ℕ) (r : Fin m) :
    measOutcome T M b r = T.quantize (measApply M b r) :=
  rfl

theorem measOutcome_vcat_top {s h₁ h₂ n : ℕ} (T : Thresholds s n)
    (M₁ : Fin h₁ → Fin n → ℕ) (M₂ : Fin h₂ → Fin n → ℕ) (b : Fin n → ℕ) (r : Fin h₁) :
    measOutcome T (vcat M₁ M₂) b ⟨r.1, by omega⟩ = measOutcome T M₁ b r := by
  have hrow : vcat M₁ M₂ ⟨r.1, by omega⟩ = M₁ r := by
    ext j
    simp [vcat, r.2]
  simp [measOutcome, measApply, hrow]

theorem measOutcome_vcat_bot {s h₁ h₂ n : ℕ} (T : Thresholds s n)
    (M₁ : Fin h₁ → Fin n → ℕ) (M₂ : Fin h₂ → Fin n → ℕ) (b : Fin n → ℕ) (r : Fin h₂) :
    measOutcome T (vcat M₁ M₂) b ⟨h₁ + r.1, by omega⟩ = measOutcome T M₂ b r := by
  have hnot : ¬ h₁ + r.1 < h₁ := by omega
  have hrow : vcat M₁ M₂ ⟨h₁ + r.1, by omega⟩ = M₂ r := by
    ext j
    simp [vcat, hnot]
  simp [measOutcome, measApply, hrow]

/-! ### Fixed-Length and Bounded-Length Burst Identification Problems -/

/-- A binary measurement matrix $\mathbf{M}$ of size $m \times n$ solves the fixed-length single
burst identification problem $B(n, \ell, \underline{\eta})$ if all distinct valid length-$\ell$
bursts $\mathbf{b}^i \ne \mathbf{b}^j$ produce distinct quantized outcome vectors
$\underline{\eta}(\mathbf{M}\mathbf{b}^i) \ne \underline{\eta}(\mathbf{M}\mathbf{b}^j)$. -/
@[expose] def SolvesFixedBurst (n ℓ : ℕ) {s m : ℕ} (T : Thresholds s n)
    (M : Fin m → Fin n → ℕ) : Prop :=
  IsBinaryMatrix M ∧
    ∀ i j : ℕ, i + ℓ ≤ n → j + ℓ ≤ n → i ≠ j →
      measOutcome T M (fixedBurstVec n ℓ i) ≠ measOutcome T M (fixedBurstVec n ℓ j)

theorem SolvesFixedBurst_def (n ℓ : ℕ) {s m : ℕ} (T : Thresholds s n) (M : Fin m → Fin n → ℕ) :
    SolvesFixedBurst n ℓ T M ↔
      IsBinaryMatrix M ∧
        ∀ i j : ℕ, i + ℓ ≤ n → j + ℓ ≤ n → i ≠ j →
          measOutcome T M (fixedBurstVec n ℓ i) ≠ measOutcome T M (fixedBurstVec n ℓ j)
  := by rfl

/-- A binary measurement matrix $\mathbf{M}$ of size $m \times n$ solves the bounded-length single
burst identification problem $B(n, \le \ell, \underline{\eta})$ if all distinct valid bursts
$\mathbf{b}_1 \ne \mathbf{b}_2$ of length at most $\ell$ produce distinct quantized outcome vectors
$\underline{\eta}(\mathbf{M}\mathbf{b}_1) \ne \underline{\eta}(\mathbf{M}\mathbf{b}_2)$. -/
@[expose] def SolvesBoundedBurst (n ℓ : ℕ) {s m : ℕ} (T : Thresholds s n)
    (M : Fin m → Fin n → ℕ) : Prop :=
  IsBinaryMatrix M ∧
    ∀ b₁ b₂ : Burst n, b₁.length ≤ ℓ → b₂.length ≤ ℓ → b₁ ≠ b₂ →
      measOutcome T M b₁.toVec ≠ measOutcome T M b₂.toVec

theorem SolvesBoundedBurst.solvesFixedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesBoundedBurst n ℓ T M) (hℓ : 0 < ℓ) :
    SolvesFixedBurst n ℓ T M := by
  refine ⟨hM.1, fun i j hi hj hij ↦ ?_⟩
  rw [← fixedBurst_toVec n ℓ i hℓ hi, ← fixedBurst_toVec n ℓ j hℓ hj]
  apply hM.2 (fixedBurst n ℓ i hℓ hi) (fixedBurst n ℓ j hℓ hj)
  · simp [fixedBurst_length]
  · simp [fixedBurst_length]
  · intro hEq
    exact hij (congrArg Burst.head hEq)

/-- The smallest number of measurements $m^*_{B(n, \ell, \underline{\eta})}$ among all nonadaptive
binary measurement matrices solving $B(n, \ell, \underline{\eta})$. -/
noncomputable def minMeasFixed (n ℓ : ℕ) {s : ℕ} (T : Thresholds s n) : ℕ :=
  sInf {m : ℕ | ∃ M : Fin m → Fin n → ℕ, SolvesFixedBurst n ℓ T M}

/-- The smallest number of measurements $m^*_{B(n, \le \ell, \underline{\eta})}$ among all
nonadaptive binary measurement matrices solving $B(n, \le \ell, \underline{\eta})$. -/
noncomputable def minMeasBounded (n ℓ : ℕ) {s : ℕ} (T : Thresholds s n) : ℕ :=
  sInf {m : ℕ | ∃ M : Fin m → Fin n → ℕ, SolvesBoundedBurst n ℓ T M}

theorem minMeasFixed_le_of_solves {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesFixedBurst n ℓ T M) :
    minMeasFixed n ℓ T ≤ m :=
  Nat.sInf_le ⟨M, hM⟩

theorem minMeasBounded_le_of_solves {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesBoundedBurst n ℓ T M) :
    minMeasBounded n ℓ T ≤ m :=
  Nat.sInf_le ⟨M, hM⟩

theorem le_minMeasFixed_of_forall {n ℓ s B : ℕ} {T : Thresholds s n}
    (hex : ∃ m : ℕ, ∃ M : Fin m → Fin n → ℕ, SolvesFixedBurst n ℓ T M)
    (hB : ∀ (m : ℕ) (M : Fin m → Fin n → ℕ), SolvesFixedBurst n ℓ T M → B ≤ m) :
    B ≤ minMeasFixed n ℓ T :=
  le_csInf hex (fun m ⟨M, hM⟩ ↦ hB m M hM)

theorem le_minMeasBounded_of_forall {n ℓ s B : ℕ} {T : Thresholds s n}
    (hex : ∃ m : ℕ, ∃ M : Fin m → Fin n → ℕ, SolvesBoundedBurst n ℓ T M)
    (hB : ∀ (m : ℕ) (M : Fin m → Fin n → ℕ), SolvesBoundedBurst n ℓ T M → B ≤ m) :
    B ≤ minMeasBounded n ℓ T :=
  le_csInf hex (fun m ⟨M, hM⟩ ↦ hB m M hM)

/-! ### $s$-ary Gray Codes and Paired Gray Codes -/

/-- A matrix $\mathbf{G} \in \{0, \dots, s - 1\}^{h \times s^h}$ is an $s$-ary Gray code of
length $h$ if:
1. all entries lie in $\{0, \dots, s - 1\}$,
2. any two consecutive columns differ in a single row position $r$, where the difference has
   magnitude $1$, and
3. the $s^h$ columns are pairwise distinct (and thus include every codeword in
   $\{0, \dots, s - 1\}^h$ exactly once). -/
@[expose] def IsGrayCode (s h : ℕ) (G : Fin h → Fin (s ^ h) → ℕ) : Prop :=
  (∀ r j, G r j < s) ∧
  (∀ (j : ℕ) (hj : j + 1 < s ^ h),
    ∃ r : Fin h,
      burstDist (G r ⟨j + 1, hj⟩) (G r ⟨j, Nat.lt_of_succ_lt hj⟩) = 1 ∧
      ∀ r' : Fin h, r' ≠ r → G r' ⟨j + 1, hj⟩ = G r' ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
  Function.Injective (fun j r ↦ G r j)

theorem IsGrayCode.existsUnique_row_diff {s h : ℕ} {G : Fin h → Fin (s ^ h) → ℕ}
    (hG : IsGrayCode s h G) (j : ℕ) (hj : j + 1 < s ^ h) :
    ∃! r : Fin h, G r ⟨j + 1, hj⟩ ≠ G r ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  rcases hG.2.1 j hj with ⟨r, hr1, hrest⟩
  refine ⟨r, ?_, fun r' hr' ↦ ?_⟩
  · change G r ⟨j + 1, hj⟩ ≠ G r ⟨j, Nat.lt_of_succ_lt hj⟩
    rw [← burstDist_pos_iff, hr1]
    exact Nat.one_pos
  · by_contra hne
    exact hr' (hrest r' hne)

/-- Every codeword $v \in \{0, \dots, s - 1\}^h$ appears as a column of an $s$-ary Gray code
$\mathbf{G}$ of length $h$ for a unique column index $j \in \{0, \dots, s^h - 1\}$. -/
theorem IsGrayCode.existsUnique_col {s h : ℕ} {G : Fin h → Fin (s ^ h) → ℕ}
    (hG : IsGrayCode s h G) (v : Fin h → ℕ) (hv : ∀ r, v r < s) :
    ∃! j : Fin (s ^ h), (fun r ↦ G r j) = v := by
  let f : Fin (s ^ h) → (Fin h → Fin s) := fun j r ↦ ⟨G r j, hG.1 r j⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ hfj
    apply hG.2.2
    funext r
    exact congrArg Fin.val (congrFun hfj r)
  have hcard : Fintype.card (Fin (s ^ h)) = Fintype.card (Fin h → Fin s) := by
    simp
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  let vFin : Fin h → Fin s := fun r ↦ ⟨v r, hv r⟩
  rcases hbij.surjective vFin with ⟨j, hj⟩
  refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
  · funext r
    exact congrArg Fin.val (congrFun hj r)
  · apply hinj
    rw [hj]
    funext r
    ext
    exact congrFun hj' r

/-- Reflected base-$s$ digit function mapping $q \in \mathbb{N}$ periodically with period $2s$ to
$(0, 1, \dots, s - 1, s - 1, \dots, 1, 0)$. -/
@[expose] def pairedGrayDigit (s q : ℕ) : ℕ :=
  if q % (2 * s) < s then q % (2 * s) else 2 * s - 1 - q % (2 * s)

theorem pairedGrayDigit_def (s q : ℕ) :
    pairedGrayDigit s q = if q % (2 * s) < s then q % (2 * s) else 2 * s - 1 - q % (2 * s) :=
  rfl

theorem pairedGrayDigit_lt {s : ℕ} (hs : 0 < s) (q : ℕ) : pairedGrayDigit s q < s := by
  unfold pairedGrayDigit
  have hmod : q % (2 * s) < 2 * s := Nat.mod_lt q (by omega)
  split_ifs with h <;> omega

@[simp]
theorem pairedGrayDigit_mod (s q : ℕ) :
    pairedGrayDigit s (q % (2 * s)) = pairedGrayDigit s q := by
  unfold pairedGrayDigit
  rw [Nat.mod_mod]

theorem pairedGrayDigit_reflect {s : ℕ} (hs : 0 < s) (q : ℕ) :
    pairedGrayDigit s (2 * s - 1 - q % (2 * s)) = pairedGrayDigit s q := by
  have hmod : q % (2 * s) < 2 * s := Nat.mod_lt q (by omega)
  have hlt : 2 * s - 1 - q % (2 * s) < 2 * s := by omega
  unfold pairedGrayDigit
  rw [Nat.mod_eq_of_lt hlt]
  split_ifs with h1 h2 <;> omega

/-- The paired Gray code matrix $\mathbf{P}_{s, h}$ of size $h \times (2 s^h)$. -/
@[expose] def pairedGrayCode (s h : ℕ) : Fin h → Fin (2 * s ^ h) → ℕ :=
  fun r j ↦ pairedGrayDigit s (j.1 / s ^ (h - 1 - r.1))

@[simp]
theorem pairedGrayCode_apply (s h : ℕ) (r : Fin h) (j : Fin (2 * s ^ h)) :
    pairedGrayCode s h r j = pairedGrayDigit s (j.1 / s ^ (h - 1 - r.1)) :=
  rfl

/-- The $s$-ary Gray code matrix $\mathbf{G}_{s, h}$ of size $h \times s^h$, obtained as the left
half of the paired Gray code matrix $\mathbf{P}_{s, h}$. -/
@[expose] def grayCode (s h : ℕ) : Fin h → Fin (s ^ h) → ℕ :=
  fun r j ↦ pairedGrayCode s h r ⟨j.1, by omega⟩

@[simp]
theorem grayCode_apply (s h : ℕ) (r : Fin h) (j : Fin (s ^ h)) :
    grayCode s h r j = pairedGrayDigit s (j.1 / s ^ (h - 1 - r.1)) :=
  rfl

theorem pairedGrayCode_lt {s h : ℕ} (hs : 0 < s) (r : Fin h) (j : Fin (2 * s ^ h)) :
    pairedGrayCode s h r j < s :=
  pairedGrayDigit_lt hs _

theorem grayCode_lt {s h : ℕ} (hs : 0 < s) (r : Fin h) (j : Fin (s ^ h)) :
    grayCode s h r j < s :=
  pairedGrayDigit_lt hs _

/-- Base case of the paired Gray code recursion:
$\mathbf{P}_{s, 1} = [0, \dots, s - 1, s - 1, \dots, 0]$. -/
theorem pairedGrayCode_one (s : ℕ) (r : Fin 1) (j : Fin (2 * s ^ 1)) :
    pairedGrayCode s 1 r j = if j.1 < s then j.1 else 2 * s - 1 - j.1 := by
  have hj : j.1 < 2 * s := by simpa using j.2
  have h1 : j.1 / s ^ (1 - 1 - r.1) = j.1 := by simp
  rw [pairedGrayCode_apply, h1]
  unfold pairedGrayDigit
  rw [Nat.mod_eq_of_lt hj]

private theorem div_mod_period_eq (j b s c : ℕ) (hb : 0 < b) :
    ((j % (2 * s * (c * b))) / b) % (2 * s) = (j / b) % (2 * s) := by
  set M := 2 * s * (c * b)
  have hdiv_add : j = b * (2 * s * c * (j / M)) + j % M := by
    calc
      j = M * (j / M) + j % M := (Nat.div_add_mod j M).symm
      _ = b * (2 * s * c * (j / M)) + j % M := by dsimp [M]; ring
  have hdiv : j / b = 2 * s * (c * (j / M)) + (j % M) / b := by
    conv_lhs => rw [hdiv_add]
    rw [Nat.mul_add_div hb]
    ring
  rw [hdiv, Nat.mul_add_mod]

/-- Recursive step of the paired Gray code construction:
$\mathbf{P}_{s, h+1} = \begin{bmatrix} \mathbf{P}_{s, 1} \otimes \mathbf{1}^{s^h} \\
\mathbf{P}_{s, h}^s \end{bmatrix}$. -/
theorem pairedGrayCode_succ {s h : ℕ} (hs : 0 < s)
    (r : Fin (1 + h)) (j : Fin (2 * s ^ (h + 1))) :
    pairedGrayCode s (h + 1) ⟨r.1, by omega⟩ j =
      vcat
        (fun r₀ (j' : Fin (2 * s ^ (h + 1))) ↦
          kronOnes (s ^ h) (pairedGrayCode s 1) r₀
            ⟨j'.1, Nat.lt_of_lt_of_eq j'.2 (by ring)⟩)
        (fun r₁ (j' : Fin (2 * s ^ (h + 1))) ↦
          repCols s (pairedGrayCode s h) r₁
            ⟨j'.1, Nat.lt_of_lt_of_eq j'.2 (by ring)⟩)
        r j := by
  have hpow_pos : 0 < s ^ h := Nat.pow_pos hs
  have h2pow_pos : 0 < 2 * s ^ h := by omega
  simp only [vcat_apply]
  split_ifs with hr
  · have hr0 : r.1 = 0 := by omega
    simp only [pairedGrayCode_apply, hr0, Nat.add_sub_cancel, Nat.sub_zero,
      kronOnes_apply_of_pos _ _ hpow_pos, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  · set r' : Fin h := ⟨r.1 - 1, by omega⟩
    have hsub : h + 1 - 1 - r.1 = h - 1 - r'.1 := by dsimp [r']; omega
    simp only [pairedGrayCode_apply, hsub, repCols_apply_of_pos _ _ h2pow_pos]
    unfold pairedGrayDigit
    have hpow_split : 2 * s ^ h = 2 * s * (s ^ r'.1 * s ^ (h - 1 - r'.1)) := by
      have hexp : r'.1 + (h - 1 - r'.1) + 1 = h := by omega
      calc
        2 * s ^ h = 2 * s ^ (r'.1 + (h - 1 - r'.1) + 1) := by rw [hexp]
        _ = 2 * s * (s ^ r'.1 * s ^ (h - 1 - r'.1)) := by ring
    have hmod_eq :
        ((j.1 % (2 * s ^ h)) / s ^ (h - 1 - r'.1)) % (2 * s) =
          (j.1 / s ^ (h - 1 - r'.1)) % (2 * s) := by
      rw [hpow_split]
      exact div_mod_period_eq j.1 (s ^ (h - 1 - r'.1)) s (s ^ r'.1) (Nat.pow_pos hs)
    rw [hmod_eq]

private theorem sub_one_sub_div_and_mod {a b j : ℕ} (hb : 0 < b) (hj : j < a * b) :
    (a * b - 1 - j) / b = a - 1 - j / b ∧ (a * b - 1 - j) % b = b - 1 - j % b := by
  set q := j / b
  set rem := j % b
  have hrem_lt : rem < b := Nat.mod_lt j hb
  have hq_lt : q < a := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj)
  have hj_eq : b * q + rem = j := Nat.div_add_mod j b
  have hmul : b * (a - 1 - q) + b * q + b = a * b := by
    calc
      b * (a - 1 - q) + b * q + b = b * ((a - 1 - q) + q + 1) := by ring
      _ = b * a := by congr 1; omega
      _ = a * b := Nat.mul_comm b a
  have hdecomp : a * b - 1 - j = b * (a - 1 - q) + (b - 1 - rem) := by omega
  have hsub_lt : b - 1 - rem < b := by omega
  constructor
  · rw [hdecomp, Nat.mul_add_div hb, Nat.div_eq_of_lt hsub_lt, add_zero]
  · rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]

/-- Every row of $\mathbf{P}_{s, h}$ is a palindrome:
$\mathcal{R}(\mathbf{P}_{s, h}) = \mathbf{P}_{s, h}$. -/
@[simp]
theorem reverseCols_pairedGrayCode (s h : ℕ) :
    reverseCols (pairedGrayCode s h) = pairedGrayCode s h := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext r j
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · exact Fin.elim0 r
    · have h0 : 2 * 0 ^ h = 0 := by simp [Nat.zero_pow hh]
      exact Fin.elim0 (Fin.cast h0 j)
  · ext r j
    simp only [reverseCols_apply, pairedGrayCode_apply]
    set b := s ^ (h - 1 - r.1)
    set a := s ^ r.1
    have hb : 0 < b := Nat.pow_pos hs
    have hsplit : 2 * s ^ h = (a * (2 * s)) * b := by
      have hexp : r.1 + (h - 1 - r.1) + 1 = h := by omega
      calc
        2 * s ^ h = 2 * s ^ (r.1 + (h - 1 - r.1) + 1) := by rw [hexp]
        _ = (s ^ r.1 * (2 * s)) * s ^ (h - 1 - r.1) := by ring
    have hj : j.1 < (a * (2 * s)) * b := hsplit ▸ j.2
    have hdiv := (sub_one_sub_div_and_mod hb hj).1
    have hdiv' : (2 * s ^ h - 1 - j.1) / b = a * (2 * s) - 1 - j.1 / b :=
      (congrArg (fun X ↦ (X - 1 - j.1) / b) hsplit).trans hdiv
    have hq_lt : j.1 / b < a * (2 * s) :=
      Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj)
    have hmod := (sub_one_sub_div_and_mod (by omega : 0 < 2 * s) hq_lt).2
    rw [hdiv', ← pairedGrayDigit_mod, hmod, pairedGrayDigit_reflect hs]

theorem pairedGrayCode_left (s h : ℕ) (r : Fin h) (j : Fin (s ^ h)) :
    pairedGrayCode s h r ⟨j.1, by omega⟩ = grayCode s h r j :=
  rfl

theorem pairedGrayCode_right (s h : ℕ) (r : Fin h) (j : Fin (s ^ h)) :
    pairedGrayCode s h r ⟨s ^ h + j.1, by omega⟩ = reverseCols (grayCode s h) r j := by
  have hrev := congrFun (congrFun (reverseCols_pairedGrayCode s h) r) ⟨s ^ h + j.1, by omega⟩
  simp only [reverseCols_apply, grayCode_apply, pairedGrayCode_apply] at hrev ⊢
  rw [← hrev]
  congr 2
  omega

/-- Palindrome reflection decomposition of the paired Gray code:
$\mathbf{P}_{s, h} = [\mathbf{G}_{s, h}, \mathcal{R}(\mathbf{G}_{s, h})]$. -/
theorem pairedGrayCode_eq_hcat (s h : ℕ) (r : Fin h) (j : Fin (s ^ h + s ^ h)) :
    pairedGrayCode s h r ⟨j.1, by omega⟩ =
      hcat (grayCode s h) (reverseCols (grayCode s h)) r j := by
  simp only [hcat_apply]
  split_ifs with hj
  · rfl
  · have hEq : j.1 = s ^ h + (j.1 - s ^ h) := by omega
    have hright := pairedGrayCode_right s h r ⟨j.1 - s ^ h, by omega⟩
    simpa [← hEq] using hright

theorem grayCode_succ_zero {s h : ℕ} (hs : 0 < s) (j : Fin (s ^ (h + 1))) :
    grayCode s (h + 1) ⟨0, Nat.succ_pos h⟩ j = j.1 / s ^ h := by
  have hj : j.1 / s ^ h < s :=
    Nat.div_lt_of_lt_mul (by simpa [pow_succ, Nat.mul_comm] using j.2)
  have hlt2 : j.1 / s ^ h < 2 * s := by omega
  simp only [grayCode_apply, Nat.add_sub_cancel, Nat.sub_zero, pairedGrayDigit,
    Nat.mod_eq_of_lt hlt2, hj, ↓reduceIte]

theorem grayCode_succ_succ {s h : ℕ} (hs : 0 < s) (r : Fin h) (j : Fin (s ^ (h + 1))) :
    grayCode s (h + 1) ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ j =
      if (j.1 / s ^ h) % 2 = 0 then
        grayCode s h r ⟨j.1 % s ^ h, Nat.mod_lt _ (Nat.pow_pos hs)⟩
      else
        grayCode s h r ⟨s ^ h - 1 - j.1 % s ^ h,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.pow_pos hs) Nat.one_pos)⟩ := by
  have hpow : 0 < s ^ h := Nat.pow_pos hs
  set q := j.1 / s ^ h
  set rem := j.1 % s ^ h
  have hrem : rem < s ^ h := Nat.mod_lt j.1 hpow
  set d := s ^ (h - 1 - r.1)
  have hd : 0 < d := Nat.pow_pos hs
  have hsh : s ^ h = s ^ (r.1 + 1) * d := by
    have hexp : r.1 + 1 + (h - 1 - r.1) = h := by omega
    calc
      s ^ h = s ^ (r.1 + 1 + (h - 1 - r.1)) := by rw [hexp]
      _ = s ^ (r.1 + 1) * d := by rw [pow_add]
  have hj_eq : j.1 = d * (q * s ^ (r.1 + 1)) + rem := by
    calc
      j.1 = s ^ h * q + rem := (Nat.div_add_mod j.1 (s ^ h)).symm
      _ = d * (q * s ^ (r.1 + 1)) + rem := by rw [hsh]; ring
  have hdiv_d : j.1 / d = q * s ^ (r.1 + 1) + rem / d := by
    conv_lhs => rw [hj_eq]
    rw [Nat.mul_add_div hd, add_comm]
  have hsub : h + 1 - 1 - (r.1 + 1) = h - 1 - r.1 := by omega
  simp only [grayCode_apply, hsub]
  change pairedGrayDigit s (j.1 / d) = _
  have hq_decomp : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  split_ifs with hq2
  · have hmul : q * s ^ (r.1 + 1) = 2 * s * ((q / 2) * s ^ r.1) := by
      calc
        q * s ^ (r.1 + 1) = (2 * (q / 2) + q % 2) * (s ^ r.1 * s) := by
          rw [← hq_decomp, pow_succ]
        _ = 2 * s * ((q / 2) * s ^ r.1) := by rw [hq2]; ring
    rw [← pairedGrayDigit_mod, hdiv_d, hmul, Nat.mul_add_mod, pairedGrayDigit_mod]
  · have hq2_one : q % 2 = 1 := by omega
    have hmul : q * s ^ (r.1 + 1) + rem / d =
        2 * s * ((q / 2) * s ^ r.1) + (s ^ (r.1 + 1) + rem / d) := by
      calc
        q * s ^ (r.1 + 1) + rem / d =
            (2 * (q / 2) + q % 2) * (s ^ r.1 * s) + rem / d := by
          rw [← hq_decomp, pow_succ]
        _ = 2 * s * ((q / 2) * s ^ r.1) + (s ^ (r.1 + 1) + rem / d) := by
          rw [hq2_one, pow_succ]; ring
    have hright := pairedGrayCode_right s h r ⟨rem, hrem⟩
    simp only [pairedGrayCode_apply, reverseCols_apply, grayCode_apply] at hright
    have hdiv_right : (s ^ h + rem) / d = s ^ (r.1 + 1) + rem / d := by
      have h1 : s ^ h + rem = d * s ^ (r.1 + 1) + rem := by rw [hsh]; ring
      rw [h1, Nat.mul_add_div hd, add_comm]
    rw [← hright, hdiv_right, ← pairedGrayDigit_mod, hdiv_d, hmul,
      Nat.mul_add_mod, pairedGrayDigit_mod]

/-- The matrix $\mathbf{G}_{s, h}$ constructed from the paired Gray code recursion is an $s$-ary
Gray code of length $h$. -/
theorem isGrayCode_grayCode (s h : ℕ) : IsGrayCode s h (grayCode s h) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · induction h with
    | zero =>
      refine ⟨fun r ↦ Fin.elim0 r, fun j hj ↦ by simp only [pow_zero] at hj; omega,
        fun j₁ j₂ _ ↦ by
          ext; have h1 := j₁.2; have h2 := j₂.2; simp only [pow_zero] at h1 h2; omega⟩
    | succ h _ =>
      have h0 : 0 ^ (h + 1) = 0 := Nat.zero_pow (Nat.succ_pos h)
      refine ⟨fun _ j ↦ Fin.elim0 (Fin.cast h0 j), fun j hj ↦ by omega,
        fun j ↦ Fin.elim0 (Fin.cast h0 j)⟩
  · induction h with
    | zero =>
      refine ⟨fun r ↦ Fin.elim0 r, fun j hj ↦ by simp only [pow_zero] at hj; omega,
        fun j₁ j₂ _ ↦ by
          ext; have h1 := j₁.2; have h2 := j₂.2; simp only [pow_zero] at h1 h2; omega⟩
    | succ h ih =>
      have hpow : 0 < s ^ h := Nat.pow_pos hs
      refine ⟨fun r j ↦ grayCode_lt hs r j, ?_, ?_⟩
      · intro j hj
        let j₁ : Fin (s ^ (h + 1)) := ⟨j + 1, hj⟩
        let j₀ : Fin (s ^ (h + 1)) := ⟨j, Nat.lt_of_succ_lt hj⟩
        have hj₁_val : j₁.1 = j + 1 := rfl
        have hj₀_val : j₀.1 = j := rfl
        obtain ⟨q, hj0_div⟩ : ∃ q, j / s ^ h = q := ⟨_, rfl⟩
        obtain ⟨rem, hj0_mod⟩ : ∃ r, j % s ^ h = r := ⟨_, rfl⟩
        have hrem_lt : rem < s ^ h := hj0_mod ▸ Nat.mod_lt j hpow
        have hj_eq : j = s ^ h * q + rem := by
          rw [← hj0_div, ← hj0_mod]
          exact (Nat.div_add_mod j (s ^ h)).symm
        by_cases hbound : rem + 1 < s ^ h
        · have hj1_div : (j + 1) / s ^ h = q := by
            have h1 : j + 1 = s ^ h * q + (rem + 1) := by omega
            rw [h1, Nat.mul_add_div hpow, Nat.div_eq_of_lt hbound, add_zero]
          have hj1_mod : (j + 1) % s ^ h = rem + 1 := by
            have h1 : j + 1 = s ^ h * q + (rem + 1) := by omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
          have hrow0 : grayCode s (h + 1) ⟨0, Nat.succ_pos h⟩ j₁ =
              grayCode s (h + 1) ⟨0, Nat.succ_pos h⟩ j₀ := by
            rw [grayCode_succ_zero hs j₁, grayCode_succ_zero hs j₀,
              hj₁_val, hj₀_val, hj1_div, hj0_div]
          by_cases hq2 : q % 2 = 0
          · rcases ih.2.1 rem hbound with ⟨r, hr_dist, hr_rest⟩
            refine ⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, ?_, ?_⟩
            · rw [grayCode_succ_succ hs r j₁, grayCode_succ_succ hs r j₀]
              simp only [hj₁_val, hj₀_val, hj1_div, hj1_mod, hj0_div, hj0_mod, hq2, ↓reduceIte]
              exact hr_dist
            · intro r' hr'
              rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨r₀, rfl⟩
              · exact hrow0
              · have hr₀_ne : r₀ ≠ r := fun hEq ↦ hr' (by ext; simp [hEq])
                change grayCode s (h + 1) ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩ j₁ =
                  grayCode s (h + 1) ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩ j₀
                rw [grayCode_succ_succ hs r₀ j₁, grayCode_succ_succ hs r₀ j₀]
                simp only [hj₁_val, hj₀_val, hj1_div, hj1_mod, hj0_div, hj0_mod, hq2, ↓reduceIte]
                exact hr_rest r₀ hr₀_ne
          · have hsub_lt : (s ^ h - 1 - (rem + 1)) + 1 < s ^ h := by omega
            have hidx : (⟨s ^ h - 1 - rem,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpow Nat.one_pos)⟩ :
                  Fin (s ^ h)) =
                ⟨s ^ h - 1 - (rem + 1) + 1, hsub_lt⟩ := by
              ext; dsimp; omega
            rcases ih.2.1 (s ^ h - 1 - (rem + 1)) hsub_lt with ⟨r, hr_dist, hr_rest⟩
            refine ⟨⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, ?_, ?_⟩
            · rw [grayCode_succ_succ hs r j₁, grayCode_succ_succ hs r j₀]
              simp only [hj₁_val, hj₀_val, hj1_div, hj1_mod, hj0_div, hj0_mod, hq2, ↓reduceIte]
              rw [burstDist_comm, hidx]
              exact hr_dist
            · intro r' hr'
              rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨r₀, rfl⟩
              · exact hrow0
              · have hr₀_ne : r₀ ≠ r := fun hEq ↦ hr' (by ext; simp [hEq])
                change grayCode s (h + 1) ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩ j₁ =
                  grayCode s (h + 1) ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩ j₀
                rw [grayCode_succ_succ hs r₀ j₁, grayCode_succ_succ hs r₀ j₀]
                simp only [hj₁_val, hj₀_val, hj1_div, hj1_mod, hj0_div, hj0_mod, hq2, ↓reduceIte]
                rw [hidx]
                exact (hr_rest r₀ hr₀_ne).symm
        · have hrem_eq : rem = s ^ h - 1 := by omega
          have hj1_eq : j + 1 = s ^ h * (q + 1) := by
            calc
              j + 1 = s ^ h * q + (rem + 1) := by omega
              _ = s ^ h * q + s ^ h := by congr 1; omega
              _ = s ^ h * (q + 1) := by ring
          have hj1_div : (j + 1) / s ^ h = q + 1 := by rw [hj1_eq, Nat.mul_div_right _ hpow]
          have hj1_mod : (j + 1) % s ^ h = 0 := by rw [hj1_eq, Nat.mul_mod_right]
          refine ⟨⟨0, Nat.succ_pos h⟩, ?_, ?_⟩
          · rw [grayCode_succ_zero hs j₁, grayCode_succ_zero hs j₀,
              hj₁_val, hj₀_val, hj1_div, hj0_div, burstDist_eq_sub_of_le (Nat.le_succ q)]
            omega
          · intro r' hr'
            rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨r₀, rfl⟩
            · exact (hr' rfl).elim
            · change grayCode s (h + 1) ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩ j₁ =
                grayCode s (h + 1) ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩ j₀
              rw [grayCode_succ_succ hs r₀ j₁, grayCode_succ_succ hs r₀ j₀]
              simp only [hj₁_val, hj₀_val, hj1_div, hj1_mod, hj0_div, hj0_mod]
              by_cases hq2 : q % 2 = 0
              · have hq1 : (q + 1) % 2 ≠ 0 := by omega
                simp only [hq2, hq1, ↓reduceIte, Nat.sub_zero]
                congr 1; ext; exact hrem_eq.symm
              · have hq1 : (q + 1) % 2 = 0 := by omega
                simp only [hq2, hq1, ↓reduceIte]
                congr 1; ext; dsimp; omega
      · intro j₁ j₂ hEq
        have hrow0 : grayCode s (h + 1) ⟨0, Nat.succ_pos h⟩ j₁ =
            grayCode s (h + 1) ⟨0, Nat.succ_pos h⟩ j₂ :=
          congrFun hEq ⟨0, Nat.succ_pos h⟩
        rw [grayCode_succ_zero hs j₁, grayCode_succ_zero hs j₂] at hrow0
        have hmod_eq : j₁.1 % s ^ h = j₂.1 % s ^ h := by
          by_cases hq2 : (j₁.1 / s ^ h) % 2 = 0
          · have hcols :
                (fun r ↦ grayCode s h r ⟨j₁.1 % s ^ h, Nat.mod_lt _ hpow⟩) =
                  (fun r ↦ grayCode s h r ⟨j₂.1 % s ^ h, Nat.mod_lt _ hpow⟩) := by
              funext r
              have hr : grayCode s (h + 1) ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ j₁ =
                  grayCode s (h + 1) ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ j₂ :=
                congrFun hEq ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
              rw [grayCode_succ_succ hs r j₁, grayCode_succ_succ hs r j₂, ← hrow0] at hr
              simpa [hq2] using hr
            exact congrArg Fin.val (ih.2.2 hcols)
          · have hcols :
                (fun r ↦ grayCode s h r ⟨s ^ h - 1 - j₁.1 % s ^ h,
                  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpow Nat.one_pos)⟩) =
                  (fun r ↦ grayCode s h r ⟨s ^ h - 1 - j₂.1 % s ^ h,
                    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpow Nat.one_pos)⟩) := by
              funext r
              have hr : grayCode s (h + 1) ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ j₁ =
                  grayCode s (h + 1) ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ j₂ :=
                congrFun hEq ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩
              rw [grayCode_succ_succ hs r j₁, grayCode_succ_succ hs r j₂, ← hrow0] at hr
              simpa [hq2] using hr
            have hsub := congrArg Fin.val (ih.2.2 hcols)
            dsimp at hsub
            have hlt1 := Nat.mod_lt j₁.1 hpow
            have hlt2 := Nat.mod_lt j₂.1 hpow
            omega
        ext
        have h1 := (Nat.div_add_mod j₁.1 (s ^ h)).symm
        have h2 := (Nat.div_add_mod j₂.1 (s ^ h)).symm
        rw [h1, h2, hrow0, hmod_eq]

/-- Explicit $2 \times 9$ matrix of the $3$-ary Gray code $\mathbf{G}_{3, 2}$ of length $2$:
row $0$ is $[0, 0, 0, 1, 1, 1, 2, 2, 2]$ and row $1$ is $[0, 1, 2, 2, 1, 0, 0, 1, 2]$. -/
theorem grayCode_three_two :
    (∀ j : Fin 9, grayCode 3 2 0 j = [0, 0, 0, 1, 1, 1, 2, 2, 2].getD j.1 0) ∧
    (∀ j : Fin 9, grayCode 3 2 1 j = [0, 1, 2, 2, 1, 0, 0, 1, 2].getD j.1 0) := by
  decide

/-- Explicit $2 \times 18$ matrix of the paired Gray code $\mathbf{P}_{3, 2}$:
row $0$ is $[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0]$ and
row $1$ is $[0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0]$. -/
theorem pairedGrayCode_three_two :
    (∀ j : Fin 18,
      pairedGrayCode 3 2 0 j =
        [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0].getD j.1 0) ∧
    (∀ j : Fin 18,
      pairedGrayCode 3 2 1 j =
        [0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0].getD j.1 0) := by
  decide

/-! ### Runs of $1$s in Binary Gray Codes -/

/-- Number of contiguous runs of $1$s in a row vector $v : \text{Fin } w \to \mathbb{N}$, counted by
their right endpoints $j$ satisfying $v(j) = 1$ and $v(j + 1) = 0$ (when $j + 1 < w$). -/
@[expose] def numOneRuns {w : ℕ} (v : Fin w → ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin w ↦ v j = 1 ∧ ∀ h : j.1 + 1 < w, v ⟨j.1 + 1, h⟩ = 0)).card

theorem numOneRuns_def {w : ℕ} (v : Fin w → ℕ) :
    numOneRuns v =
      (Finset.univ.filter
        (fun j : Fin w ↦ v j = 1 ∧ ∀ h : j.1 + 1 < w, v ⟨j.1 + 1, h⟩ = 0)).card :=
  rfl

@[simp]
theorem pairedGrayDigit_zero (s : ℕ) : pairedGrayDigit s 0 = 0 := by
  unfold pairedGrayDigit; rw [Nat.zero_mod]; split_ifs <;> omega

/-- Every row of the binary Gray code $\mathbf{G}_{2, h}$ starts with $0$ in column $0$. -/
theorem grayCode_two_first_col (h : ℕ) (r : Fin h) :
    grayCode 2 h r ⟨0, Nat.pow_pos Nat.two_pos⟩ = 0 := by
  simp

private theorem grayCode_two_zero_eq (h : ℕ) (hh : 0 < h) (j : Fin (2 ^ h)) :
    grayCode 2 h ⟨0, hh⟩ j = if j.1 < 2 ^ (h - 1) then 0 else 1 := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have hj : j.1 < 2 * 2 ^ (h - 1) := hpow ▸ j.2
  simp only [grayCode_apply, Nat.sub_zero]
  split_ifs with hlt
  · have hdiv : j.1 / 2 ^ (h - 1) = 0 := Nat.div_eq_of_lt hlt
    simp [pairedGrayDigit, hdiv]
  · have hdiv : j.1 / 2 ^ (h - 1) = 1 := by
      have hle : 1 ≤ j.1 / 2 ^ (h - 1) :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos Nat.two_pos)).mpr (by omega)
      have hlt2 : j.1 / 2 ^ (h - 1) < 2 :=
        Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj)
      omega
    simp [pairedGrayDigit, hdiv]

/-- Row $0$ of the binary Gray code $\mathbf{G}_{2, h}$ ($h \ge 1$) ends with $1$ in column
$2^h - 1$. -/
theorem grayCode_two_last_col_zero {h : ℕ} (hh : 0 < h) :
    grayCode 2 h ⟨0, hh⟩ ⟨2 ^ h - 1, Nat.sub_lt (Nat.pow_pos Nat.two_pos) Nat.one_pos⟩ = 1 := by
  rw [grayCode_two_zero_eq h hh]
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have hpos : 0 < 2 ^ (h - 1) := Nat.pow_pos Nat.two_pos
  have hnot : ¬ (2 ^ h - 1 < 2 ^ (h - 1)) := by omega
  simp [hnot]

/-- For every row $1 \le r < h$, row $r$ of the binary Gray code $\mathbf{G}_{2, h}$ ends with $0$
in column $2^h - 1$. -/
theorem grayCode_two_last_col_pos {h r : ℕ} (hr1 : 1 ≤ r) (hr : r < h) :
    grayCode 2 h ⟨r, hr⟩ ⟨2 ^ h - 1, Nat.sub_lt (Nat.pow_pos Nat.two_pos) Nat.one_pos⟩ = 0 := by
  have hpow : 2 ^ h = (2 ^ (r - 1) * 4) * 2 ^ (h - 1 - r) := by
    have hexp : (r - 1) + 2 + (h - 1 - r) = h := by omega
    calc
      2 ^ h = 2 ^ ((r - 1) + 2 + (h - 1 - r)) := by rw [hexp]
      _ = (2 ^ (r - 1) * 4) * 2 ^ (h - 1 - r) := by rw [pow_add, pow_add]; ring
  have hdiv : (2 ^ h - 1) / 2 ^ (h - 1 - r) = 2 ^ (r - 1) * 4 - 1 := by
    have h1 := (sub_one_sub_div_and_mod (a := 2 ^ (r - 1) * 4) (b := 2 ^ (h - 1 - r)) (j := 0)
      (Nat.pow_pos Nat.two_pos) (by positivity)).1
    simpa [← hpow] using h1
  have hmod : (2 ^ (r - 1) * 4 - 1) % (2 * 2) = 3 := by
    have hpos : 0 < 2 ^ (r - 1) := Nat.pow_pos Nat.two_pos
    omega
  simp only [grayCode_apply, hdiv, pairedGrayDigit, hmod]
  decide

/-- Row $0$ of the binary Gray code $\mathbf{G}_{2, h}$ ($h \ge 1$) contains exactly $1$ run of
$1$s. -/
theorem numOneRuns_grayCode_two_zero {h : ℕ} (hh : 0 < h) :
    numOneRuns (grayCode 2 h ⟨0, hh⟩) = 1 := by
  unfold numOneRuns
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have hpos : 0 < 2 ^ (h - 1) := Nat.pow_pos Nat.two_pos
  let jlast : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
  have hfilter :
      Finset.univ.filter
        (fun j : Fin (2 ^ h) ↦
          grayCode 2 h ⟨0, hh⟩ j = 1 ∧
            ∀ hlt : j.1 + 1 < 2 ^ h, grayCode 2 h ⟨0, hh⟩ ⟨j.1 + 1, hlt⟩ = 0) =
      {jlast} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      grayCode_two_zero_eq h hh]
    constructor
    · rintro ⟨h1, h2⟩
      split_ifs at h1 with hjlt
      by_contra hne
      have hj1 : j.1 + 1 < 2 ^ h := by
        have : j.1 ≠ 2 ^ h - 1 := fun hEq ↦ hne (Fin.ext hEq)
        have := j.2
        omega
      have hnext := h2 hj1
      have hnot : ¬ j.1 + 1 < 2 ^ (h - 1) := by omega
      simp only [hnot, ↓reduceIte] at hnext
      exact one_ne_zero hnext
    · rintro rfl
      dsimp [jlast]
      have hnot : ¬ (2 ^ h - 1 < 2 ^ (h - 1)) := by omega
      refine ⟨by simp [hnot], fun _hlt ↦ by omega⟩
  rw [hfilter, Finset.card_singleton]

private theorem pairedGrayDigit_two_eq_one_iff (q : ℕ) :
    pairedGrayDigit 2 q = 1 ↔ q % 4 = 1 ∨ q % 4 = 2 := by
  unfold pairedGrayDigit
  have hmod : q % (2 * 2) < 4 := Nat.mod_lt q (by decide)
  split_ifs <;> omega

private theorem pairedGrayDigit_two_eq_zero_iff (q : ℕ) :
    pairedGrayDigit 2 q = 0 ↔ q % 4 = 0 ∨ q % 4 = 3 := by
  unfold pairedGrayDigit
  have hmod : q % (2 * 2) < 4 := Nat.mod_lt q (by decide)
  split_ifs <;> omega

private theorem pairedGrayDigit_two_step (q : ℕ) :
    (pairedGrayDigit 2 q = 1 ∧ pairedGrayDigit 2 (q + 1) = 0) ↔ q % 4 = 2 := by
  rw [pairedGrayDigit_two_eq_one_iff, pairedGrayDigit_two_eq_zero_iff]
  omega

private theorem card_runs_of_period (M b : ℕ) (hb : 0 < b) :
    (Finset.univ.filter (fun j : Fin (M * (4 * b)) ↦
      pairedGrayDigit 2 (j.1 / b) = 1 ∧
        ∀ _hlt : j.1 + 1 < M * (4 * b), pairedGrayDigit 2 ((j.1 + 1) / b) = 0)).card = M := by
  have hchar :
      ∀ j : Fin (M * (4 * b)),
        (pairedGrayDigit 2 (j.1 / b) = 1 ∧
          ∀ _hlt : j.1 + 1 < M * (4 * b), pairedGrayDigit 2 ((j.1 + 1) / b) = 0) ↔
        (j.1 / b) % 4 = 2 ∧ j.1 % b = b - 1 := by
    intro j
    set q := j.1 / b
    set rem := j.1 % b
    have hrem_lt : rem < b := Nat.mod_lt j.1 hb
    have hj_eq : j.1 = b * q + rem := (Nat.div_add_mod j.1 b).symm
    have hq_lt : q < 4 * M := by
      have hj_lt : j.1 < (4 * M) * b := by
        have h1 : M * (4 * b) = (4 * M) * b := by ring
        exact h1 ▸ j.2
      exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj_lt)
    constructor
    · rintro ⟨h1, h2⟩
      have h1_mod := (pairedGrayDigit_two_eq_one_iff q).mp h1
      have hq4 := Nat.div_add_mod q 4
      have hq4_lt : q / 4 < M := Nat.div_lt_of_lt_mul hq_lt
      have hq1_lt : q + 1 < 4 * M := by omega
      have hj1_lt : j.1 + 1 < M * (4 * b) := by
        calc
          j.1 + 1 = b * q + (rem + 1) := by omega
          _ ≤ b * q + b := by omega
          _ = b * (q + 1) := by ring
          _ < b * (4 * M) := Nat.mul_lt_mul_of_pos_left hq1_lt hb
          _ = M * (4 * b) := by ring
      have hnext := h2 hj1_lt
      by_cases hrem_eq : rem = b - 1
      · have hj1_div : (j.1 + 1) / b = q + 1 := by
          have h1' : j.1 + 1 = b * (q + 1) := by
            calc
              j.1 + 1 = b * q + (rem + 1) := by omega
              _ = b * q + b := by congr 1; omega
              _ = b * (q + 1) := by ring
          rw [h1', Nat.mul_div_right _ hb]
        rw [hj1_div] at hnext
        exact ⟨(pairedGrayDigit_two_step q).mp ⟨h1, hnext⟩, hrem_eq⟩
      · have hrem1_lt : rem + 1 < b := by omega
        have hj1_div : (j.1 + 1) / b = q := by
          have h1' : j.1 + 1 = b * q + (rem + 1) := by omega
          rw [h1', Nat.mul_add_div hb, Nat.div_eq_of_lt hrem1_lt, add_zero]
        rw [hj1_div, h1] at hnext
        exact absurd hnext one_ne_zero
    · rintro ⟨hq_mod, hrem_eq⟩
      have hj1_div : (j.1 + 1) / b = q + 1 := by
        have h1' : j.1 + 1 = b * (q + 1) := by
          calc
            j.1 + 1 = b * q + (rem + 1) := by omega
            _ = b * q + b := by congr 1; omega
            _ = b * (q + 1) := by ring
        rw [h1', Nat.mul_div_right _ hb]
      have hstep := (pairedGrayDigit_two_step q).mpr hq_mod
      refine ⟨hstep.1, fun _ ↦ ?_⟩
      rw [hj1_div]
      exact hstep.2
  have hbij :
      (Finset.univ.filter (fun j : Fin (M * (4 * b)) ↦
        pairedGrayDigit 2 (j.1 / b) = 1 ∧
          ∀ _hlt : j.1 + 1 < M * (4 * b), pairedGrayDigit 2 ((j.1 + 1) / b) = 0)).card =
      (Finset.range M).card := by
    refine Finset.card_bij (fun j _ ↦ (j.1 / b) / 4) ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_range]
      have hj_lt : j.1 < (4 * M) * b := by
        have h1 : M * (4 * b) = (4 * M) * b := by ring
        exact h1 ▸ j.2
      have hq_lt : j.1 / b < 4 * M :=
        Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hj_lt)
      exact Nat.div_lt_of_lt_mul hq_lt
    · intro j₁ hj₁ j₂ hj₂ hdiv
      rw [Finset.mem_filter] at hj₁ hj₂
      have hc₁ := (hchar j₁).mp hj₁.2
      have hc₂ := (hchar j₂).mp hj₂.2
      have hq_eq : j₁.1 / b = j₂.1 / b := by
        have h1 := (Nat.div_add_mod (j₁.1 / b) 4).symm
        have h2 := (Nat.div_add_mod (j₂.1 / b) 4).symm
        rw [h1, h2, hdiv, hc₁.1, hc₂.1]
      ext
      have h1 := (Nat.div_add_mod j₁.1 b).symm
      have h2 := (Nat.div_add_mod j₂.1 b).symm
      rw [h1, h2, hq_eq, hc₁.2, hc₂.2]
    · intro m hm
      rw [Finset.mem_range] at hm
      have hlt : b * (4 * m + 2) + (b - 1) < M * (4 * b) := by
        have hle : b * (4 * m + 3) ≤ b * (4 * M) :=
          Nat.mul_le_mul_left b (by omega)
        have hmul_eq : b * (4 * M) = M * (4 * b) := by ring
        have hadd_eq : b * (4 * m + 2) + b = b * (4 * m + 3) := by ring
        omega
      let j : Fin (M * (4 * b)) := ⟨b * (4 * m + 2) + (b - 1), hlt⟩
      have hj_div_b : j.1 / b = 4 * m + 2 := by
        dsimp [j]
        rw [Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega), add_zero]
      have hj_mod_b : j.1 % b = b - 1 := by
        dsimp [j]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, (hchar j).mpr ⟨?_, hj_mod_b⟩⟩
        rw [hj_div_b]
        omega
      · rw [hj_div_b]
        omega
  simpa using hbij

private theorem card_runs_of_eq {w M b : ℕ} (hb : 0 < b) (hw : w = M * (4 * b)) :
    (Finset.univ.filter (fun j : Fin w ↦
      pairedGrayDigit 2 (j.1 / b) = 1 ∧
        ∀ _hlt : j.1 + 1 < w, pairedGrayDigit 2 ((j.1 + 1) / b) = 0)).card = M := by
  subst hw
  exact card_runs_of_period M b hb

/-- For $1 \le i < h$, row $i$ of the binary Gray code $\mathbf{G}_{2, h}$ contains $2^{i - 1}$
runs of $1$s. -/
theorem numOneRuns_grayCode_two_pos {h i : ℕ} (hi1 : 1 ≤ i) (hi : i < h) :
    numOneRuns (grayCode 2 h ⟨i, hi⟩) = 2 ^ (i - 1) := by
  apply card_runs_of_eq (Nat.pow_pos Nat.two_pos)
  have hexp : (i - 1) + 2 + (h - 1 - i) = h := by omega
  calc
    2 ^ h = 2 ^ ((i - 1) + 2 + (h - 1 - i)) := by rw [hexp]
    _ = 2 ^ (i - 1) * (4 * 2 ^ (h - 1 - i)) := by rw [pow_add, pow_add]; ring

private theorem sum_pow_two_pred (m : ℕ) :
    (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    ring

/-- The total number of runs of $1$s across all $h$ rows of the binary Gray code $\mathbf{G}_{2, h}$
($h \ge 1$) equals $\sum_{i=1}^{h-1} 2^{i-1} + 1 = 2^{h-1}$. -/
theorem sum_numOneRuns_grayCode_two {h : ℕ} (hh : 0 < h) :
    ∑ r : Fin h, numOneRuns (grayCode 2 h r) = 2 ^ (h - 1) := by
  rcases h with _ | m
  · omega
  rw [Fin.sum_univ_succ]
  have h0 : numOneRuns (grayCode 2 (m + 1) 0) = 1 :=
    numOneRuns_grayCode_two_zero (Nat.succ_pos m)
  rw [h0]
  have hsum :
      (∑ i : Fin m, numOneRuns (grayCode 2 (m + 1) i.succ)) =
        ∑ i ∈ Finset.range m, 2 ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact numOneRuns_grayCode_two_pos (h := m + 1) (i := i.1 + 1) (by omega)
      (Nat.succ_lt_succ i.2)
  rw [hsum, add_comm, sum_pow_two_pred m]
  simp

/-- Explicit $3 \times 8$ matrix of the binary Gray code $\mathbf{G}_{2, 3}$ and verification that
its three rows have $1$, $1$, and $2$ runs of $1$s (totaling $2^{3-1} = 4$ runs). -/
theorem grayCode_two_three :
    (∀ j : Fin 8, grayCode 2 3 0 j = [0, 0, 0, 0, 1, 1, 1, 1].getD j.1 0) ∧
    (∀ j : Fin 8, grayCode 2 3 1 j = [0, 0, 1, 1, 1, 1, 0, 0].getD j.1 0) ∧
    (∀ j : Fin 8, grayCode 2 3 2 j = [0, 1, 1, 0, 0, 1, 1, 0].getD j.1 0) ∧
    (∑ r : Fin 3, numOneRuns (grayCode 2 3 r) = 4) := by
  decide

attribute [nolint defsWithUnderscore] IsBinaryMatrix reverseCols hcat vcat repCols periodicCols
  kronOnes shiftLeftCols Burst.head Burst.tail instDecidableEqBurst instDecidableEqBurst.decEq
  Burst.length Burst.toVec fixedBurstVec fixedBurst burstDist Burst.headDist Thresholds.η
  saturationThresholds Thresholds.quantize measDot measApply measOutcome SolvesFixedBurst
  SolvesBoundedBurst minMeasFixed minMeasBounded IsGrayCode pairedGrayDigit pairedGrayCode
  grayCode numOneRuns

end Papers.arxiv_2304_01365
