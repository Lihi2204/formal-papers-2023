module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Problem Formulations and Channel Parameters for Noisy OR and MAX

This module formalizes the foundational notation, binary symmetric channel Kullback–Leibler
divergence, and noisy $\mathsf{OR}$ and noisy $\mathsf{MAX}$ problem formulations (Sections 1.3
and 2.1–2.2, including Remark 2.1) from Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and
Lele Wang, *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"*
(`arXiv:2309.03986v1`), under standard Lean axioms.

## Main declarations

- **Section 1.3 Notation & Binary Symmetric Channel KL Divergence**:
  - `bscKL`, `bscKL_def`, `bscKL_symm`, `bscKL_inv_two`, `bscKL_half`, `bscKL_eq_binaryKLDiv`,
    `bscKL_pos`, `bscKL_nonneg`, `binEntropy_lt_one`, `one_sub_binEntropy_pos`,
    `exp_one_lt_three`, `one_div_one_sub_two_mul_le`.
- **Sections 2.1 & 2.2 Noisy $\mathsf{OR}$ and Noisy $\mathsf{MAX}$ Problem Formulations**:
  - `noisyOrFun`, `noisyOrFun_eq_true_iff`, `noisyOrFun_eq_false_iff`, `bscBitParam`, `orQueryEnv`.
  - `IsMaxIndex`, `StrictMaxIndex`, `maxIndex`, `isMaxIndex_maxIndex`,
    `maxIndex_eq_of_strictMaxIndex`, `maxQueryEnv`.
  - `boolToReal`, `noisyOrFun_eq_true_iff_boolToReal_maxIndex_eq_one`,
    `maxQueryEnv_const_zero_eq_const_one`, `orQueryEnv_const_false_ne_const_true`.

## Source correspondence

- `journal_paper.tex`:
  - Section 1.3 (line 183): `bscKL`, `Real.binEntropy`.
  - Section 2.1 (`\label{sec:problem}`, `\label{eqn:def_or}`): `noisyOrFun`, `orQueryEnv`.
  - Section 2.2 (`\label{remark:or_max_relation}`): `maxIndex`, `maxQueryEnv`,
    `maxQueryEnv_const_zero_eq_const_one`, `orQueryEnv_const_false_ne_const_true`.

## Formalization Notes

None.
-/

public section

open Real Set

namespace Papers.arxiv_2309_03986

/-! ### Section 1.3: Notation, BSC Kullback–Leibler Divergence, and Binary Entropy -/

/-- The Kullback–Leibler divergence $D_{\mathsf{KL}}(p \| 1-p) = (1 - 2p)\log\frac{1-p}{p}$
between $\mathsf{Bern}(p)$ and $\mathsf{Bern}(1-p)$ distributions. -/
noncomputable def bscKL (p : ℝ) : ℝ := (1 - 2 * p) * Real.log ((1 - p) / p)

/-- Definitional unfolding of `bscKL`. -/
theorem bscKL_def (p : ℝ) : bscKL p = (1 - 2 * p) * Real.log ((1 - p) / p) := (rfl)

/-- Reflection symmetry $D_{\mathsf{KL}}(1-p \| p) = D_{\mathsf{KL}}(p \| 1-p)$. -/
@[simp, grind =]
theorem bscKL_symm (p : ℝ) : bscKL (1 - p) = bscKL p := by
  have hlog : Real.log ((1 - (1 - p)) / (1 - p)) = -Real.log ((1 - p) / p) := by
    rw [sub_sub_cancel, ← Real.log_inv, inv_div]
  rw [bscKL_def, bscKL_def, hlog]; ring

/-- At the fair crossover probability $p = 2^{-1}$, `bscKL 2⁻¹ = 0`. -/
@[simp, grind =]
theorem bscKL_inv_two : bscKL (2⁻¹ : ℝ) = 0 := by simp [bscKL_def]

/-- At the fair crossover probability $p = 1/2$, `bscKL (1 / 2) = 0`. -/
theorem bscKL_half : bscKL (1 / 2) = 0 := by simp

/-- Agreement of `bscKL p` with `InformationTheory.binaryKLDiv p (1 - p)` across all `p : ℝ`. -/
theorem bscKL_eq_binaryKLDiv_all (p : ℝ) :
    bscKL p = InformationTheory.binaryKLDiv p (1 - p) := by
  have hlog : Real.log (p / (1 - p)) = -Real.log ((1 - p) / p) := by rw [← Real.log_inv, inv_div]
  rw [InformationTheory.binaryKLDiv_def, sub_sub_cancel, hlog, bscKL_def]; ring

/-- Agreement of `bscKL p` with `InformationTheory.binaryKLDiv p (1 - p)` on $p \in (0, 1)$. -/
theorem bscKL_eq_binaryKLDiv {p : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) :
    bscKL p = InformationTheory.binaryKLDiv p (1 - p) :=
  bscKL_eq_binaryKLDiv_all p

/-- For $p \in (0, 1/2)$, the binary symmetric channel KL divergence `bscKL p` is strictly
positive. -/
theorem bscKL_pos {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) : 0 < bscKL p := by
  rw [bscKL_def]
  exact mul_pos (by linarith) (Real.log_pos ((one_lt_div hp0).mpr (by linarith)))

/-- For $p \in (0, 1)$, `0 ≤ bscKL p`. -/
theorem bscKL_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ bscKL p := by
  rw [bscKL_eq_binaryKLDiv hp0 hp1]
  exact InformationTheory.binaryKLDiv_nonneg ⟨hp0.le, hp1.le⟩ ⟨sub_pos.mpr hp1, sub_lt_self 1 hp0⟩

/-- In nats, the binary entropy `Real.binEntropy p` is strictly less than $1$ for all
$p \in \mathbb{R}$ (since $H(p) \le \log 2 < 1$). -/
theorem binEntropy_lt_one (p : ℝ) : Real.binEntropy p < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  exact Real.binEntropy_le_log_two.trans_lt (by linarith)

/-- For every $p \in \mathbb{R}$, $0 < 1 - \mathrm{binEntropy}(p)$. -/
theorem one_sub_binEntropy_pos (p : ℝ) : 0 < 1 - Real.binEntropy p :=
  sub_pos.mpr (binEntropy_lt_one p)

/-- Numerical bound $e < 3$ derived from $\log(5/6) < -1/6$ and $(6/5)^6 = 46656/15625 < 3$. -/
theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have hlog56 : Real.log (5 / 6 : ℝ) < -(1 / 6) := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6) (by norm_num)
    linarith
  have hlog65 : (1 / 6 : ℝ) < Real.log (6 / 5 : ℝ) := by
    have hinv : Real.log (5 / 6 : ℝ) = -Real.log (6 / 5 : ℝ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    calc (1 : ℝ)
      _ < 6 * Real.log (6 / 5 : ℝ) := by linarith
      _ = Real.log ((6 / 5 : ℝ) ^ (6 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  calc Real.exp 1
    _ < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr h1_lt_log3
    _ = 3 := Real.exp_log (by norm_num)

/-- Two-regime comparison bounding $(1 - 2p)^{-1}$ by $(1 - H(p))^{-1}$ and
$\log(1/\delta) / D_{\mathsf{KL}}(p \| 1-p)$ for $p \in (0, 1/2)$ and $\delta \in (0, 1/2)$. -/
theorem one_div_one_sub_two_mul_le {p δ : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) :
    1 / (1 - 2 * p) ≤ 2 / (1 - Real.binEntropy p) + 2 * Real.log (1 / δ) / bscKL p := by
  have h12 : 0 < 1 - 2 * p := by linarith
  have hkl : 0 < bscKL p := bscKL_pos hp0 hp12
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have hent_nn : 0 ≤ Real.binEntropy p := Real.binEntropy_nonneg hp0.le (by linarith)
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  by_cases hp14 : p ≤ 1 / 4
  · have h1 : 1 / (1 - 2 * p) ≤ 2 := by rw [div_le_iff₀ h12]; linarith
    have h2 : (2 : ℝ) ≤ 2 / (1 - Real.binEntropy p) := by rw [le_div_iff₀ hent_pos]; linarith
    have h3 : 0 ≤ 2 * Real.log (1 / δ) / bscKL p := by positivity
    linarith
  · push Not at hp14
    have hrat_pos : 0 < (1 - p) / p := div_pos (by linarith) hp0
    have hrat_lt : (1 - p) / p < 4 := by rw [div_lt_iff₀ hp0]; linarith
    have h4_le : (4 : ℝ) ≤ (1 / δ) ^ (2 : ℕ) := by
      have h2_lt : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      nlinarith
    have hlog_le : Real.log ((1 - p) / p) ≤ 2 * Real.log (1 / δ) := by
      calc Real.log ((1 - p) / p)
        _ ≤ Real.log ((1 / δ) ^ (2 : ℕ)) := Real.log_le_log hrat_pos (hrat_lt.le.trans h4_le)
        _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; ring
    have hdiv_eq : 1 / (1 - 2 * p) = Real.log ((1 - p) / p) / bscKL p := by
      have hlog_ne : Real.log ((1 - p) / p) ≠ 0 :=
        (Real.log_pos ((one_lt_div hp0).mpr (by linarith))).ne'
      rw [bscKL_def]; field_simp [h12.ne', hlog_ne]
    have hsecond : 1 / (1 - 2 * p) ≤ 2 * Real.log (1 / δ) / bscKL p := by
      rw [hdiv_eq]; exact div_le_div_of_nonneg_right hlog_le hkl.le
    have hfirst_pos : 0 < 2 / (1 - Real.binEntropy p) := div_pos two_pos hent_pos
    linarith

/-! ### Sections 2.1 & 2.2: Noisy $\mathsf{OR}$ and Noisy $\mathsf{MAX}$ Problem Formulations -/

/-- The boolean $\mathsf{OR}$ function of $n$ bits, returning `true` iff at least one coordinate is
`true`. -/
def noisyOrFun {n : ℕ} (x : Fin n → Bool) : Bool := decide (∃ i : Fin n, x i = true)

/-- Definitional unfolding of `noisyOrFun`. -/
theorem noisyOrFun_def {n : ℕ} (x : Fin n → Bool) :
    noisyOrFun x = decide (∃ i : Fin n, x i = true) := (rfl)

/-- Equation (1): `noisyOrFun x = true` if and only if there exists $i \in [n]$ with $x_i = 1$. -/
@[simp, grind =]
theorem noisyOrFun_eq_true_iff {n : ℕ} {x : Fin n → Bool} :
    noisyOrFun x = true ↔ ∃ i : Fin n, x i = true := by simp [noisyOrFun_def]

/-- Equation (1): `noisyOrFun x = false` if and only if $x_i = 0$ for all $i \in [n]$. -/
@[simp, grind =]
theorem noisyOrFun_eq_false_iff {n : ℕ} {x : Fin n → Bool} :
    noisyOrFun x = false ↔ ∀ i : Fin n, x i = false := by simp [noisyOrFun_def]

/-- On the all-`false` sequence, `noisyOrFun` evaluates to `false`. -/
@[simp, grind =]
theorem noisyOrFun_const_false (n : ℕ) :
    noisyOrFun (fun _ : Fin n ↦ false) = false := by simp

/-- Probability of observing `true` ($1$) when a noiseless bit `b : Bool` is passed through a
binary symmetric channel $\mathrm{BSC}(p)$ with crossover probability $p$, matching
$Y = b \oplus Z$ with $Z \sim \mathrm{Bern}(p)$. -/
def bscBitParam (p : ℝ) (b : Bool) : ℝ := if b then 1 - p else p

/-- Definitional unfolding of `bscBitParam`. -/
theorem bscBitParam_def (p : ℝ) (b : Bool) : bscBitParam p b = if b then 1 - p else p := (rfl)

/-- Evaluation of `bscBitParam` at `true`. -/
@[simp, grind =]
theorem bscBitParam_true (p : ℝ) : bscBitParam p true = 1 - p := (rfl)

/-- Evaluation of `bscBitParam` at `false`. -/
@[simp, grind =]
theorem bscBitParam_false (p : ℝ) : bscBitParam p false = p := (rfl)

/-- Whenever $p \in (0, 1)$, `bscBitParam p b ∈ (0, 1)` for both boolean values `b`. -/
theorem bscBitParam_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    bscBitParam p b ∈ Set.Ioo 0 1 := by
  cases b <;> simp [hp0, hp1]

/-- Whenever $p \in [0, 1]$, `bscBitParam p b ∈ [0, 1]` for both boolean values `b`. -/
theorem bscBitParam_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bscBitParam p b ∈ Set.Icc 0 1 := by
  cases b <;> simp [hp0, hp1]

/-- Binary KL divergence between `bscBitParam p b₁` and `bscBitParam p b₂`: equal to `0` when
`b₁ = b₂` and `bscKL p` when `b₁ ≠ b₂`. -/
theorem binaryKLDiv_bscBitParam (p : ℝ) (b₁ b₂ : Bool) :
    InformationTheory.binaryKLDiv (bscBitParam p b₁) (bscBitParam p b₂) =
      if b₁ = b₂ then 0 else bscKL p := by
  cases b₁ <;> cases b₂
  · simp [bscBitParam_false]
  · simp [bscBitParam_false, bscBitParam_true, bscKL_eq_binaryKLDiv_all]
  · simp only [bscBitParam_true, bscBitParam_false, Bool.true_eq_false, ↓reduceIte]
    have h := InformationTheory.binaryKLDiv_one_sub p (1 - p)
    rw [sub_sub_cancel] at h
    rw [h, ← bscKL_eq_binaryKLDiv_all]
  · simp [bscBitParam_true]

/-- Query environment for the noisy $\mathsf{OR}$ problem: querying bit $i \in \mathrm{Fin}\ n$
returns $1$ with probability `bscBitParam p (x i)`. -/
def orQueryEnv {n : ℕ} (p : ℝ) (x : Fin n → Bool) (i : Fin n) : ℝ := bscBitParam p (x i)

/-- Definitional unfolding of `orQueryEnv`. -/
theorem orQueryEnv_def {n : ℕ} (p : ℝ) (x : Fin n → Bool) (i : Fin n) :
    orQueryEnv p x i = bscBitParam p (x i) := (rfl)

/-- Pointwise evaluation of `orQueryEnv`. -/
@[simp, grind =]
theorem orQueryEnv_apply {n : ℕ} (p : ℝ) (x : Fin n → Bool) (i : Fin n) :
    orQueryEnv p x i = if x i then 1 - p else p := (rfl)

/-- Predicate stating that index $i \in \mathrm{Fin}\ n$ attains the maximum of
$x : \mathrm{Fin}\ n \to \mathbb{R}$. -/
def IsMaxIndex {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Prop := ∀ j : Fin n, x j ≤ x i

/-- Definitional unfolding of `IsMaxIndex`. -/
theorem isMaxIndex_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    IsMaxIndex x i ↔ ∀ j : Fin n, x j ≤ x i := Iff.rfl

/-- Predicate stating that index $i \in \mathrm{Fin}\ n$ is the unique strict maximum of
$x : \mathrm{Fin}\ n \to \mathbb{R}$. -/
def StrictMaxIndex {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ i → x j < x i

/-- Definitional unfolding of `StrictMaxIndex`. -/
theorem strictMaxIndex_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    StrictMaxIndex x i ↔ ∀ j : Fin n, j ≠ i → x j < x i := Iff.rfl

/-- A strict maximum index is a maximum index. -/
theorem StrictMaxIndex.isMaxIndex {n : ℕ} {x : Fin n → ℝ} {i : Fin n}
    (hi : StrictMaxIndex x i) : IsMaxIndex x i := fun j ↦
  if hji : j = i then hji ▸ le_rfl else ((strictMaxIndex_def x i).mp hi j hji).le

/-- Canonical argmax $\mathsf{MAX}(x) = \arg\max_{i \in [n]} x_i$ for $n \ge 1$. -/
noncomputable def maxIndex {n : ℕ} [NeZero n] (x : Fin n → ℝ) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ x Finset.univ_nonempty)

/-- `maxIndex x` always attains the maximum of `x`. -/
theorem isMaxIndex_maxIndex {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    IsMaxIndex x (maxIndex x) := fun j ↦
  (Classical.choose_spec (Finset.exists_max_image Finset.univ x Finset.univ_nonempty)).2
    j (Finset.mem_univ j)

/-- Whenever `i` is a strict maximum index of `x`, `maxIndex x = i`. -/
theorem maxIndex_eq_of_strictMaxIndex {n : ℕ} [NeZero n] {x : Fin n → ℝ} {i : Fin n}
    (hi : StrictMaxIndex x i) : maxIndex x = i := by
  by_contra hne
  linarith [(strictMaxIndex_def x i).mp hi (maxIndex x) hne, isMaxIndex_maxIndex x i]

/-- If `x` has distinct entries (`Function.Injective x`), then `maxIndex x` is the unique strict
maximum index. -/
theorem strictMaxIndex_maxIndex_of_injective {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hinj : Function.Injective x) : StrictMaxIndex x (maxIndex x) := fun j hj ↦
  lt_of_le_of_ne (isMaxIndex_maxIndex x j) fun heq ↦ hj (hinj heq)

/-- Query environment for the noisy $\mathsf{MAX}$ problem: submitting a pairwise comparison query
$q = (i, j) \in \mathrm{Fin}\ n \times \mathrm{Fin}\ n$ returns
$Y = \mathbbm{1}_{\{x_i < x_j\}} \oplus Z$ with probability
`bscBitParam p (decide (x q.1 < x q.2))` of observing `true`. -/
noncomputable def maxQueryEnv {n : ℕ} (p : ℝ) (x : Fin n → ℝ) (q : Fin n × Fin n) : ℝ :=
  bscBitParam p (decide (x q.1 < x q.2))

/-- Definitional unfolding of `maxQueryEnv`. -/
theorem maxQueryEnv_def {n : ℕ} (p : ℝ) (x : Fin n → ℝ) (q : Fin n × Fin n) :
    maxQueryEnv p x q = bscBitParam p (decide (x q.1 < x q.2)) := (rfl)

/-- Pointwise evaluation of `maxQueryEnv`. -/
@[simp, grind =]
theorem maxQueryEnv_apply {n : ℕ} (p : ℝ) (x : Fin n → ℝ) (q : Fin n × Fin n) :
    maxQueryEnv p x q = if x q.1 < x q.2 then 1 - p else p := by
  simp [maxQueryEnv_def, bscBitParam_def]

/-- Embedding of `Bool` into `ℝ` mapping `true ↦ 1` and `false ↦ 0` for Remark 2.1. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `boolToReal`. -/
theorem boolToReal_def (b : Bool) : boolToReal b = if b then 1 else 0 := (rfl)

/-- Evaluation of `boolToReal` at `true`. -/
@[simp, grind =]
theorem boolToReal_true : boolToReal true = 1 := (rfl)

/-- Evaluation of `boolToReal` at `false`. -/
@[simp, grind =]
theorem boolToReal_false : boolToReal false = 0 := (rfl)

/-- Remark 2.1 (`\label{remark:or_max_relation}`): for a bit vector
$x : \mathrm{Fin}\ n \to \mathrm{Bool}$ with $n \ge 1$, the boolean $\mathsf{OR}$ value
`noisyOrFun x = true` is equivalent to the maximum value
`(boolToReal ∘ x) (maxIndex (boolToReal ∘ x)) = 1`. -/
theorem noisyOrFun_eq_true_iff_boolToReal_maxIndex_eq_one {n : ℕ} [NeZero n]
    (x : Fin n → Bool) :
    noisyOrFun x = true ↔ boolToReal (x (maxIndex (boolToReal ∘ x))) = 1 := by
  rw [noisyOrFun_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hle := (isMaxIndex_def _ _).mp (isMaxIndex_maxIndex (boolToReal ∘ x)) i
    simp only [Function.comp_apply, hi, boolToReal_true] at hle
    cases hmax : x (maxIndex (boolToReal ∘ x))
    · simp only [hmax, boolToReal_false] at hle; linarith
    · simp
  · intro h
    refine ⟨maxIndex (boolToReal ∘ x), ?_⟩
    cases hmax : x (maxIndex (boolToReal ∘ x))
    · simp [hmax] at h
    · rfl

/-- Remark 2.1 (`\label{remark:or_max_relation}`): under the pairwise comparison query model
`maxQueryEnv`, the all-zero vector $\mathbf{0}$ and the all-one vector $\mathbf{1}$ induce the
exact same query response distribution (every comparison $x_i < x_j$ is `false`), so noisy
comparison queries cannot distinguish $\mathbf{0}$ from $\mathbf{1}$. -/
theorem maxQueryEnv_const_zero_eq_const_one (n : ℕ) (p : ℝ) :
    maxQueryEnv p (fun _ : Fin n ↦ (0 : ℝ)) = maxQueryEnv p (fun _ : Fin n ↦ (1 : ℝ)) := by
  ext q; simp

/-- Remark 2.1 (`\label{remark:or_max_relation}`): in contrast to `maxQueryEnv`, under the
bit-reading query model `orQueryEnv` with $p \neq 1/2$ and $n \ge 1$, the all-`false` vector and
the all-`true` vector induce distinct query distributions. -/
theorem orQueryEnv_const_false_ne_const_true {n : ℕ} [NeZero n] {p : ℝ} (hp : p ≠ 1 / 2) :
    orQueryEnv p (fun _ : Fin n ↦ false) ≠ orQueryEnv p (fun _ : Fin n ↦ true) := by
  intro h
  have h0 := congrFun h ⟨0, NeZero.pos n⟩
  simp only [orQueryEnv_apply, Bool.false_eq_true, ↓reduceIte] at h0
  exact hp (by linarith)

end Papers.arxiv_2309_03986
