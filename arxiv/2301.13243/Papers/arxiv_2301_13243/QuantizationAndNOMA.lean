module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13243.ChannelModel
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform Quantization, RVQ Beamforming, and NOMA Rate Loss

This module formalizes Sections II.B, II.C, III, and IV of Almasi and Jafarkhani
(`arXiv:2301.13243v1`), covering:

1. Left-boundary uniform scalar quantization $q : \mathbb{R} \to \mathbb{R}$ with $B$ bits and
   step size $\delta > 0$.
2. Random vector quantization (RVQ) codebooks $\mathcal{W} \subset \mathbb{C}^N$ of size $2^{B'}$,
   phase-only RIS beamforming $\boldsymbol{\theta}_Q = e^{j \angle Q(\mathbf{G}\mathbf{h}_2)}$,
   and the beamforming efficiency ratio $\eta = H_{2,Q} / H_2 \in [0, 1]$, instantiated on a
   concrete $2 \times 1$ Hadamard codebook achieving $\eta \ge 1/2$.
3. Optimal two-user NOMA power allocation $\beta^*(H_{\mathrm{weak}})$, quantized user-ordering
   effects, normalized SNR loss $\Delta X$, positive-part SNR loss $\Delta X^+ = \max(\Delta X, 0)$,
   and the strong-user rate loss bound $\Delta R \le \log_2(1 + P \Delta X^+)$.

The exhaustive eight-region partition and pointwise regional SNR loss bounds live in
`Papers.arxiv_2301_13243.RegionalPointwise`.

## Main declarations

* `Papers.arxiv_2301_13243.uniformQuantizer`: left-boundary uniform scalar quantizer $q(x)$,
  with monotonicity, bracket inequalities, and exact threshold characterizations.
* `Papers.arxiv_2301_13243.RVQCodebook`, `Papers.arxiv_2301_13243.hadamardCodebook`,
  `Papers.arxiv_2301_13243.rvqSelect`, `Papers.arxiv_2301_13243.rvqPhaseVector`,
  `Papers.arxiv_2301_13243.rvqQuantizedGain`, `Papers.arxiv_2301_13243.rvqRatio`: RVQ
  codebook selection, quantized RIS beamforming gain $H_{2,Q} \le H_2$, and $\eta \ge 1/2$
  for `hadamardCodebook`.
* `Papers.arxiv_2301_13243.nomaRate`, `Papers.arxiv_2301_13243.nomaPowerFactor`,
  `Papers.arxiv_2301_13243.nomaPowerFactor_optimality`: NOMA achievable rates and optimal
  power-splitting factor $\beta^*$.
* `Papers.arxiv_2301_13243.strongUserSNR`, `Papers.arxiv_2301_13243.rawQuantizedStrongUserSNR`,
  `Papers.arxiv_2301_13243.nomaFeasible`, `Papers.arxiv_2301_13243.snrLoss`,
  `Papers.arxiv_2301_13243.snrLossPos`, `Papers.arxiv_2301_13243.rateLoss`,
  `Papers.arxiv_2301_13243.rateLoss_le_logb_one_add_mul_snrLossPos`: quantized strong-user
  SNR loss and logarithmic rate loss upper bound.

## Source correspondence

* `main.tex` (Section II.C, lines
  168–176): `nomaRate`, `nomaPowerFactor`, `nomaPowerFactor_optimality`.
* `main.tex` (Section III, lines
  184–191): `uniformQuantizer` and its threshold and bracket lemmas.
* `main.tex` (Section III, lines 207–215):
  `RVQCodebook`, `cascadedChannel`, `rvqInnerSq`, `rvqSelect`, `rvqPhaseVector`,
  `rvqQuantizedGain`, `rvqRatio`.
* `main.tex` (Section IV, `\label{eq_rateloss}`–`\label{eq_delta_x}`,
  lines 228–247): `strongUserSNR`, `rawQuantizedStrongUserSNR`, `snrLoss`, `snrLossPos`,
  `rateLoss`, `rateLoss_le_logb_one_add_mul_snrLossPos`.

## Formalization Notes

* `main.tex` (`arXiv:2301.13243v1`, Section IV, Eqs.
  `\eqref{eq_rateloss}`–`\eqref{eq_delta_x}`, lines 231–240): When quantized user ordering is
  inaccurate (e.g., in Regions II.B, II.C, or III.B when $\beta^*(H_i) H_j < \epsilon$ while
  $X_{i,q} = \epsilon$), the raw normalized SNR difference $\Delta X = X_i - X_{i,q}$ can be
  negative. Consequently, the upper bound $\Delta R \le \log_2(1 + P \Delta X^+)$ holds using
  the positive part $\Delta X^+ = \max(\Delta X, 0)$ (`snrLossPos`), and every pointwise
  regional bound in Appendices A–C (formalized in `RegionalPointwise.lean`) remains valid for
  $\Delta X^+$ since each regional bound is non-negative.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Complex Real Set
open scoped InnerProductSpace

/-! ### Uniform Scalar Quantizer -/

/-- Left-boundary uniform scalar quantizer with $B$ bits and step size $\delta > 0$:
maps $x < 0$ to $0$, $0 \le x \le (2^B - 1)\delta$ to $\lfloor x / \delta \rfloor \delta$, and
$x > (2^B - 1)\delta$ to $(2^B - 1)\delta$. -/
def uniformQuantizer (B : ℕ) (δ x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ (((2 : ℝ) ^ B) - 1) * δ then (⌊x / δ⌋ : ℝ) * δ
  else (((2 : ℝ) ^ B) - 1) * δ

/-- Unfolding lemma for `uniformQuantizer`. -/
theorem uniformQuantizer_def (B : ℕ) (δ x : ℝ) :
    uniformQuantizer B δ x =
      if x < 0 then 0
      else if x ≤ (((2 : ℝ) ^ B) - 1) * δ then (⌊x / δ⌋ : ℝ) * δ
      else (((2 : ℝ) ^ B) - 1) * δ := rfl

private lemma one_le_two_pow_sub_one (B : ℕ) : (0 : ℝ) ≤ ((2 : ℝ) ^ B) - 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  linarith

private lemma two_pow_sub_one_eq_natCast (B : ℕ) :
    ((2 : ℝ) ^ B) - 1 = ((2 ^ B - 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Evaluation of `uniformQuantizer` on $0 \le x \le (2^B - 1)\delta$. -/
theorem uniformQuantizer_of_nonneg_le {B : ℕ} {δ x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ (((2 : ℝ) ^ B) - 1) * δ) :
    uniformQuantizer B δ x = (⌊x / δ⌋ : ℝ) * δ := by
  rw [uniformQuantizer_def, ite_eq_right (not_lt.2 hx0), ite_eq_left hx]

/-- Evaluation of `uniformQuantizer` above the upper saturation threshold $x > (2^B - 1)\delta$. -/
theorem uniformQuantizer_of_gt {B : ℕ} {δ x : ℝ}
    (hδ : 0 < δ) (hx : (((2 : ℝ) ^ B) - 1) * δ < x) :
    uniformQuantizer B δ x = (((2 : ℝ) ^ B) - 1) * δ := by
  have hcap : 0 ≤ (((2 : ℝ) ^ B) - 1) * δ := mul_nonneg (one_le_two_pow_sub_one B) hδ.le
  rw [uniformQuantizer_def, ite_eq_right (not_lt.2 (hcap.trans hx.le)),
    ite_eq_right (not_le.2 hx)]

/-- Nonnegativity of `uniformQuantizer` when $\delta > 0$. -/
theorem uniformQuantizer_nonneg (B : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ uniformQuantizer B δ x := by
  rw [uniformQuantizer_def]
  split_ifs with hx0 hxcap
  · exact le_rfl
  · have hfl : (0 : ℝ) ≤ (⌊x / δ⌋ : ℝ) :=
      Int.cast_nonneg (Int.floor_nonneg.2 (div_nonneg (not_lt.1 hx0) hδ.le))
    exact mul_nonneg hfl hδ.le
  · exact mul_nonneg (one_le_two_pow_sub_one B) hδ.le

/-- Left-boundary property: $q(x) \le x$ for all $x \ge 0$, $\delta > 0$, and $B \ge 1$. -/
theorem uniformQuantizer_le_self {B : ℕ} {δ x : ℝ}
    (hx0 : 0 ≤ x) (hδ : 0 < δ) (_hB : 1 ≤ B) :
    uniformQuantizer B δ x ≤ x := by
  by_cases hx : x ≤ (((2 : ℝ) ^ B) - 1) * δ
  · rw [uniformQuantizer_of_nonneg_le hx0 hx]
    calc
      (⌊x / δ⌋ : ℝ) * δ ≤ (x / δ) * δ :=
        mul_le_mul_of_nonneg_right (Int.floor_le (x / δ)) hδ.le
      _ = x := div_mul_cancel₀ x hδ.ne'
  · push Not at hx
    rw [uniformQuantizer_of_gt hδ hx]
    exact hx.le

/-- Quantization bracket lower bound: $x - \delta < q(x)$ on $0 \le x \le (2^B - 1)\delta$. -/
theorem self_sub_delta_lt_uniformQuantizer {B : ℕ} {δ x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ (((2 : ℝ) ^ B) - 1) * δ) (hδ : 0 < δ) :
    x - δ < uniformQuantizer B δ x := by
  rw [uniformQuantizer_of_nonneg_le hx0 hx]
  have hlt : (x / δ - 1) * δ < (⌊x / δ⌋ : ℝ) * δ :=
    mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (x / δ)) hδ
  have heq : (x / δ - 1) * δ = x - δ := by
    rw [sub_mul, div_mul_cancel₀ x hδ.ne', one_mul]
  rwa [heq] at hlt

/-- Upper saturation bound: $q(x) \le (2^B - 1)\delta$ for all $x \in \mathbb{R}$. -/
theorem uniformQuantizer_le_cap {B : ℕ} {δ : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (x : ℝ) :
    uniformQuantizer B δ x ≤ (((2 : ℝ) ^ B) - 1) * δ := by
  by_cases hx0 : x < 0
  · rw [uniformQuantizer_def, ite_eq_left hx0]
    exact mul_nonneg (one_le_two_pow_sub_one B) hδ.le
  · push Not at hx0
    by_cases hx : x ≤ (((2 : ℝ) ^ B) - 1) * δ
    · exact (uniformQuantizer_le_self hx0 hδ hB).trans hx
    · push Not at hx
      rw [uniformQuantizer_of_gt hδ hx]

/-- Monotonicity of `uniformQuantizer` on $[0, \infty)$. -/
theorem uniformQuantizer_mono {B : ℕ} {δ x y : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hx : 0 ≤ x) (hxy : x ≤ y) :
    uniformQuantizer B δ x ≤ uniformQuantizer B δ y := by
  by_cases hy : y ≤ (((2 : ℝ) ^ B) - 1) * δ
  · rw [uniformQuantizer_of_nonneg_le hx (hxy.trans hy),
      uniformQuantizer_of_nonneg_le (hx.trans hxy) hy]
    have hfl : (⌊x / δ⌋ : ℝ) ≤ (⌊y / δ⌋ : ℝ) :=
      Int.cast_le.2 (Int.floor_mono (div_le_div_of_nonneg_right hxy hδ.le))
    exact mul_le_mul_of_nonneg_right hfl hδ.le
  · push Not at hy
    rw [uniformQuantizer_of_gt hδ hy]
    exact uniformQuantizer_le_cap hδ hB x

/-- `MonotoneOn` form of `uniformQuantizer_mono` on `Set.Ici 0`. -/
theorem uniformQuantizer_monotoneOn {B : ℕ} {δ : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) :
    MonotoneOn (uniformQuantizer B δ) (Set.Ici 0) :=
  fun _ hx _ _ hxy ↦ uniformQuantizer_mono hδ hB hx hxy

private lemma delta_le_cap {B : ℕ} {δ : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) :
    δ ≤ (((2 : ℝ) ^ B) - 1) * δ := by
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  nlinarith

/-- For $x \ge 0$, $q(x) = 0$ if and only if $x < \delta$. -/
theorem uniformQuantizer_eq_zero_iff {B : ℕ} {δ x : ℝ}
    (hx0 : 0 ≤ x) (hδ : 0 < δ) (hB : 1 ≤ B) :
    uniformQuantizer B δ x = 0 ↔ x < δ := by
  constructor
  · intro hq
    by_contra hlt
    push Not at hlt
    by_cases hx : x ≤ (((2 : ℝ) ^ B) - 1) * δ
    · rw [uniformQuantizer_of_nonneg_le hx0 hx] at hq
      have hfl0 : (⌊x / δ⌋ : ℝ) = 0 := (mul_eq_zero.1 hq).resolve_right hδ.ne'
      have hdiv : x / δ < 1 := (Int.floor_eq_zero_iff.1 (Int.cast_eq_zero.1 hfl0)).2
      linarith [(div_lt_one hδ).1 hdiv]
    · push Not at hx
      rw [uniformQuantizer_of_gt hδ hx] at hq
      linarith [delta_le_cap hδ hB]
  · intro hlt
    rw [uniformQuantizer_of_nonneg_le hx0 (hlt.le.trans (delta_le_cap hδ hB))]
    have hflz : ⌊x / δ⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨div_nonneg hx0 hδ.le, (div_lt_one hδ).2 hlt⟩
    simp [hflz]

/-- For $x \ge 0$, $\delta \le q(x)$ if and only if $\delta \le x$. -/
theorem delta_le_uniformQuantizer_iff {B : ℕ} {δ x : ℝ}
    (hx0 : 0 ≤ x) (hδ : 0 < δ) (hB : 1 ≤ B) :
    δ ≤ uniformQuantizer B δ x ↔ δ ≤ x := by
  constructor
  · intro hq
    exact hq.trans (uniformQuantizer_le_self hx0 hδ hB)
  · intro hx
    by_cases hcap : x ≤ (((2 : ℝ) ^ B) - 1) * δ
    · rw [uniformQuantizer_of_nonneg_le hx0 hcap]
      have h1 : (1 : ℝ) ≤ x / δ := (one_le_div hδ).2 hx
      have hfl : (1 : ℝ) ≤ (⌊x / δ⌋ : ℝ) := by
        exact_mod_cast Int.le_floor.2 (by exact_mod_cast h1)
      nlinarith
    · push Not at hcap
      rw [uniformQuantizer_of_gt hδ hcap]
      exact delta_le_cap hδ hB

/-- For $x \ge 0$, $q(x) < (2^B - 1)\delta$ if and only if $x < (2^B - 1)\delta$. -/
theorem uniformQuantizer_lt_cap_iff {B : ℕ} {δ x : ℝ}
    (hx0 : 0 ≤ x) (hδ : 0 < δ) (hB : 1 ≤ B) :
    uniformQuantizer B δ x < (((2 : ℝ) ^ B) - 1) * δ ↔ x < (((2 : ℝ) ^ B) - 1) * δ := by
  constructor
  · intro hq
    by_contra hle
    push Not at hle
    by_cases heq : x = (((2 : ℝ) ^ B) - 1) * δ
    · rw [heq, uniformQuantizer_of_nonneg_le (hx0.trans_eq heq) le_rfl,
        mul_div_cancel_right₀ _ hδ.ne', two_pow_sub_one_eq_natCast,
        Int.floor_natCast, Int.cast_natCast] at hq
      exact lt_irrefl _ hq
    · rw [uniformQuantizer_of_gt hδ (lt_of_le_of_ne hle (Ne.symm heq))] at hq
      exact lt_irrefl _ hq
  · intro hlt
    exact (uniformQuantizer_le_self hx0 hδ hB).trans_lt hlt

/-- For $x \ge 0$, $q(x) = (2^B - 1)\delta$ if and only if $(2^B - 1)\delta \le x$. -/
theorem uniformQuantizer_eq_cap_iff {B : ℕ} {δ x : ℝ}
    (hx0 : 0 ≤ x) (hδ : 0 < δ) (hB : 1 ≤ B) :
    uniformQuantizer B δ x = (((2 : ℝ) ^ B) - 1) * δ ↔ (((2 : ℝ) ^ B) - 1) * δ ≤ x := by
  have hle := uniformQuantizer_le_cap hδ hB x
  have hlt := uniformQuantizer_lt_cap_iff hx0 hδ hB
  constructor
  · intro heq
    by_contra hcontra
    push Not at hcontra
    exact (hlt.2 hcontra).ne heq
  · intro hx
    by_contra hne
    exact not_lt.2 hx (hlt.1 (lt_of_le_of_ne hle hne))

/-- Step separation when $q(x) < q(y)$: $x < q(x) + \delta \le q(y) \le y$ and
$x < (2^B - 1)\delta$. -/
theorem lt_of_uniformQuantizer_lt {B : ℕ} {δ x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hq : uniformQuantizer B δ x < uniformQuantizer B δ y) :
    x < uniformQuantizer B δ x + δ ∧
      uniformQuantizer B δ x + δ ≤ uniformQuantizer B δ y ∧
      uniformQuantizer B δ y ≤ y ∧
      x < (((2 : ℝ) ^ B) - 1) * δ := by
  have hx_lt_cap : x < (((2 : ℝ) ^ B) - 1) * δ :=
    (uniformQuantizer_lt_cap_iff hx0 hδ hB).1 (hq.trans_le (uniformQuantizer_le_cap hδ hB y))
  have hx_sub : x < uniformQuantizer B δ x + δ := by
    linarith [self_sub_delta_lt_uniformQuantizer hx0 hx_lt_cap.le hδ]
  have hstep : uniformQuantizer B δ x + δ ≤ uniformQuantizer B δ y := by
    rw [uniformQuantizer_of_nonneg_le hx0 hx_lt_cap.le] at hq ⊢
    by_cases hy_cap : y ≤ (((2 : ℝ) ^ B) - 1) * δ
    · rw [uniformQuantizer_of_nonneg_le hy0 hy_cap] at hq ⊢
      have hfl_z : ⌊x / δ⌋ + 1 ≤ ⌊y / δ⌋ :=
        Int.add_one_le_iff.2 (Int.cast_lt.1 (lt_of_mul_lt_mul_right hq hδ.le))
      have hfl_r : (⌊x / δ⌋ : ℝ) + 1 ≤ (⌊y / δ⌋ : ℝ) := by exact_mod_cast hfl_z
      calc
        (⌊x / δ⌋ : ℝ) * δ + δ = ((⌊x / δ⌋ : ℝ) + 1) * δ := by ring
        _ ≤ (⌊y / δ⌋ : ℝ) * δ := mul_le_mul_of_nonneg_right hfl_r hδ.le
    · push Not at hy_cap
      rw [uniformQuantizer_of_gt hδ hy_cap] at hq ⊢
      have hcap_eq : (((2 : ℝ) ^ B) - 1) * δ = (((2 ^ B - 1 : ℕ) : ℤ) : ℝ) * δ := by
        rw [two_pow_sub_one_eq_natCast, Int.cast_natCast]
      rw [hcap_eq] at hq ⊢
      have hfl_z : ⌊x / δ⌋ + 1 ≤ ((2 ^ B - 1 : ℕ) : ℤ) :=
        Int.add_one_le_iff.2 (Int.cast_lt.1 (lt_of_mul_lt_mul_right hq hδ.le))
      have hfl_r : (⌊x / δ⌋ : ℝ) + 1 ≤ (((2 ^ B - 1 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hfl_z
      calc
        (⌊x / δ⌋ : ℝ) * δ + δ = ((⌊x / δ⌋ : ℝ) + 1) * δ := by ring
        _ ≤ (((2 ^ B - 1 : ℕ) : ℤ) : ℝ) * δ := mul_le_mul_of_nonneg_right hfl_r hδ.le
  exact ⟨hx_sub, hstep, uniformQuantizer_le_self hy0 hδ hB, hx_lt_cap⟩

/-- If $q(x) = q(y) < (2^B - 1)\delta$ for $x, y \ge 0$, then $|y - x| < \delta$. -/
theorem abs_sub_lt_of_uniformQuantizer_eq {B : ℕ} {δ x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hδ : 0 < δ) (hB : 1 ≤ B)
    (heq : uniformQuantizer B δ x = uniformQuantizer B δ y)
    (hlt : uniformQuantizer B δ x < (((2 : ℝ) ^ B) - 1) * δ) :
    |y - x| < δ := by
  have hx_cap : x < (((2 : ℝ) ^ B) - 1) * δ := (uniformQuantizer_lt_cap_iff hx0 hδ hB).1 hlt
  have hy_cap : y < (((2 : ℝ) ^ B) - 1) * δ :=
    (uniformQuantizer_lt_cap_iff hy0 hδ hB).1 (heq ▸ hlt)
  have hx_low := self_sub_delta_lt_uniformQuantizer hx0 hx_cap.le hδ
  have hy_low := self_sub_delta_lt_uniformQuantizer hy0 hy_cap.le hδ
  have hx_high := uniformQuantizer_le_self hx0 hδ hB
  have hy_high := uniformQuantizer_le_self hy0 hδ hB
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-! ### RVQ Codebook and RIS Beamforming Gain -/

/-- Random vector quantization (RVQ) codebook of $2^{B'}$ unit-norm vectors in $\mathbb{C}^N$. -/
@[ext]
structure RVQCodebook (N B' : ℕ) where
  /-- Codeword family indexed by $B'$-bit feedback indices. -/
  codeword : Fin (2 ^ B') → EuclideanSpace ℂ (Fin N)
  /-- Each codeword lies on the complex unit sphere. -/
  norm_eq_one : ∀ m, ‖codeword m‖ = 1

/-- Concrete $N = 2$, $B' = 1$ Hadamard RVQ codebook with unit-norm codewords
$\frac{1}{\sqrt{2}}(1, 1)^T$ and $\frac{1}{\sqrt{2}}(1, -1)^T$. -/
noncomputable def hadamardCodebook : RVQCodebook 2 1 where
  codeword m :=
    (WithLp.equiv 2 (Fin 2 → ℂ)).symm
      (if m = 0 then ![(1 / Real.sqrt 2 : ℝ), (1 / Real.sqrt 2 : ℝ)]
       else ![(1 / Real.sqrt 2 : ℝ), -(1 / Real.sqrt 2 : ℝ)])
  norm_eq_one m := by
    have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    fin_cases m <;>
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Complex.norm_real, Real.norm_of_nonneg hsq.le,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- Cascaded BS-RIS-User 2 channel vector $\mathbf{G}\mathbf{h}_2 = (g_i h_{2,i})_{i=1}^N$ in
`EuclideanSpace ℂ (Fin N)`. -/
noncomputable def cascadedChannel {N : ℕ} (g h2 : Fin N → ℂ) : EuclideanSpace ℂ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℂ)).symm (fun i ↦ g i * h2 i)

/-- Unfolding lemma for `cascadedChannel`. -/
theorem cascadedChannel_def {N : ℕ} (g h2 : Fin N → ℂ) :
    cascadedChannel g h2 = (WithLp.equiv 2 (Fin N → ℂ)).symm (fun i ↦ g i * h2 i) := rfl

/-- Squared inner-product correlation $|\mathbf{w}^\dagger \mathbf{G}\mathbf{h}_2|^2$ used in
RVQ codeword selection. -/
def rvqInnerSq {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (g h2 : Fin N → ℂ) : ℝ :=
  ‖inner ℂ w (cascadedChannel g h2)‖ ^ 2

/-- Unfolding lemma for `rvqInnerSq`. -/
theorem rvqInnerSq_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (g h2 : Fin N → ℂ) :
    rvqInnerSq w g h2 = ‖inner ℂ w (cascadedChannel g h2)‖ ^ 2 := rfl

/-- Quantized cascaded channel vector $Q(\mathbf{G}\mathbf{h}_2)$ maximizing
$|\mathbf{w}^\dagger \mathbf{G}\mathbf{h}_2|^2$ over the RVQ codebook. -/
noncomputable def rvqSelect {N B' : ℕ} (cb : RVQCodebook N B') (g h2 : Fin N → ℂ) :
    EuclideanSpace ℂ (Fin N) :=
  cb.codeword (Classical.choose
    (Finset.exists_max_image Finset.univ (fun m ↦ rvqInnerSq (cb.codeword m) g h2)
      ⟨⟨0, Nat.two_pow_pos B'⟩, Finset.mem_univ _⟩))

/-- Unfolding lemma for `rvqSelect`. -/
theorem rvqSelect_def {N B' : ℕ} (cb : RVQCodebook N B') (g h2 : Fin N → ℂ) :
    rvqSelect cb g h2 = cb.codeword (Classical.choose
      (Finset.exists_max_image Finset.univ (fun m ↦ rvqInnerSq (cb.codeword m) g h2)
        ⟨⟨0, Nat.two_pow_pos B'⟩, Finset.mem_univ _⟩)) := rfl

/-- `rvqSelect` achieves at least the inner-product correlation of every codebook codeword. -/
theorem rvqInnerSq_le_rvqSelect {N B' : ℕ} (cb : RVQCodebook N B') (g h2 : Fin N → ℂ)
    (m : Fin (2 ^ B')) :
    rvqInnerSq (cb.codeword m) g h2 ≤ rvqInnerSq (rvqSelect cb g h2) g h2 :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (fun k ↦ rvqInnerSq (cb.codeword k) g h2)
      ⟨⟨0, Nat.two_pow_pos B'⟩, Finset.mem_univ _⟩)).2 m (Finset.mem_univ m)

/-- RIS phase-shift vector $\boldsymbol{\theta}_Q = e^{j \angle \mathbf{w}}$ extracted from a
quantized channel vector $\mathbf{w}$. -/
noncomputable def rvqPhaseVector {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : Fin N → ℂ :=
  fun i ↦ Complex.exp (Complex.I * ↑(Complex.arg (w.ofLp i)))

/-- Unfolding lemma for `rvqPhaseVector`. -/
theorem rvqPhaseVector_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    rvqPhaseVector w = fun i ↦ Complex.exp (Complex.I * ↑(Complex.arg (w.ofLp i))) := rfl

/-- Every entry of `rvqPhaseVector` has unit modulus. -/
theorem rvqPhaseVector_norm_eq_one {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    ‖rvqPhaseVector w i‖ = 1 := by
  rw [rvqPhaseVector_def]
  dsimp only
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Quantized RIS-aided channel gain $H_{2,Q} = |\boldsymbol{\theta}_Q^T \mathbf{G}\mathbf{h}_2|^2$
obtained from RVQ beamforming. -/
noncomputable def rvqQuantizedGain {N B' : ℕ} (cb : RVQCodebook N B') (g h2 : Fin N → ℂ) : ℝ :=
  risEffectiveGain g h2 (rvqPhaseVector (rvqSelect cb g h2))

/-- Unfolding lemma for `rvqQuantizedGain`. -/
theorem rvqQuantizedGain_def {N B' : ℕ} (cb : RVQCodebook N B') (g h2 : Fin N → ℂ) :
    rvqQuantizedGain cb g h2 = risEffectiveGain g h2 (rvqPhaseVector (rvqSelect cb g h2)) := rfl

/-- Nonnegativity of `rvqQuantizedGain`. -/
theorem rvqQuantizedGain_nonneg {N B' : ℕ} (cb : RVQCodebook N B') (g h2 : Fin N → ℂ) :
    0 ≤ rvqQuantizedGain cb g h2 :=
  risEffectiveGain_nonneg _ _ _

/-- RVQ beamforming gain cannot exceed the coherent maximum RIS gain: $H_{2,Q} \le H_2$. -/
theorem rvqQuantizedGain_le_risMaxGain {N B' : ℕ} (cb : RVQCodebook N B') (g h2 : Fin N → ℂ) :
    rvqQuantizedGain cb g h2 ≤ risMaxGain h2 g :=
  risEffectiveGain_le_risMaxGain g h2 _ (rvqPhaseVector_norm_eq_one _)

private lemma hadamard_phase_zero (g h2 : Fin 2 → ℂ) :
    risEffectiveGain g h2 (rvqPhaseVector (hadamardCodebook.codeword 0)) =
      ‖g 0 * h2 0 + g 1 * h2 1‖ ^ 2 := by
  have harg : Complex.arg ((↑(Real.sqrt 2) : ℂ)⁻¹) = 0 := by
    rw [← Complex.ofReal_inv]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  rw [risEffectiveGain_def, risEffectiveChannel_def, Fin.sum_univ_two]
  have hp : ∀ i : Fin 2, rvqPhaseVector (hadamardCodebook.codeword 0) i = 1 := fun i ↦ by
    fin_cases i <;> simp [rvqPhaseVector_def, hadamardCodebook, harg]
  rw [hp 0, hp 1]
  ring_nf

private lemma hadamard_phase_one (g h2 : Fin 2 → ℂ) :
    risEffectiveGain g h2 (rvqPhaseVector (hadamardCodebook.codeword 1)) =
      ‖g 0 * h2 0 - g 1 * h2 1‖ ^ 2 := by
  have hneg : -(1 / Real.sqrt 2 : ℝ) < 0 := by
    have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith
  have harg0 : Complex.arg ((↑(Real.sqrt 2) : ℂ)⁻¹) = 0 := by
    rw [← Complex.ofReal_inv]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  have harg1 : Complex.arg ((-(1 / Real.sqrt 2 : ℝ) : ℝ) : ℂ) = Real.pi :=
    Complex.arg_ofReal_of_neg hneg
  rw [risEffectiveGain_def, risEffectiveChannel_def, Fin.sum_univ_two]
  have hp0 : rvqPhaseVector (hadamardCodebook.codeword 1) 0 = 1 := by
    simp [rvqPhaseVector_def, hadamardCodebook, harg0]
  have hp1 : rvqPhaseVector (hadamardCodebook.codeword 1) 1 = -1 := by
    rw [rvqPhaseVector_def]
    dsimp only
    have hval : ((hadamardCodebook.codeword 1).ofLp 1) = ((-(1 / Real.sqrt 2 : ℝ) : ℝ) : ℂ) := by
      simp [hadamardCodebook]
    rw [hval, harg1, mul_comm, Complex.exp_pi_mul_I]
  rw [hp0, hp1]
  ring_nf

private lemma hadamard_innerSq_zero (g h2 : Fin 2 → ℂ) :
    rvqInnerSq (hadamardCodebook.codeword 0) g h2 =
      (1 / 2) * risEffectiveGain g h2 (rvqPhaseVector (hadamardCodebook.codeword 0)) := by
  rw [hadamard_phase_zero, rvqInnerSq_def, PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : inner ℂ ((hadamardCodebook.codeword 0).ofLp 0) ((cascadedChannel g h2).ofLp 0) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (g 0 * h2 0) := by
    simp [hadamardCodebook, cascadedChannel_def, Complex.conj_ofReal, mul_comm]
  have h1 : inner ℂ ((hadamardCodebook.codeword 0).ofLp 1) ((cascadedChannel g h2).ofLp 1) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (g 1 * h2 1) := by
    simp [hadamardCodebook, cascadedChannel_def, Complex.conj_ofReal, mul_comm]
  rw [h0, h1, ← mul_add, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma hadamard_innerSq_one (g h2 : Fin 2 → ℂ) :
    rvqInnerSq (hadamardCodebook.codeword 1) g h2 =
      (1 / 2) * risEffectiveGain g h2 (rvqPhaseVector (hadamardCodebook.codeword 1)) := by
  rw [hadamard_phase_one, rvqInnerSq_def, PiLp.inner_apply, Fin.sum_univ_two]
  have h0 : inner ℂ ((hadamardCodebook.codeword 1).ofLp 0) ((cascadedChannel g h2).ofLp 0) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (g 0 * h2 0) := by
    simp [hadamardCodebook, cascadedChannel_def, Complex.conj_ofReal, mul_comm]
  have h1 : inner ℂ ((hadamardCodebook.codeword 1).ofLp 1) ((cascadedChannel g h2).ofLp 1) =
      -((1 / Real.sqrt 2 : ℝ) : ℂ) * (g 1 * h2 1) := by
    simp [hadamardCodebook, cascadedChannel_def, Complex.conj_ofReal]
    ring
  have hsum :
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (g 0 * h2 0) +
        -((1 / Real.sqrt 2 : ℝ) : ℂ) * (g 1 * h2 1) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (g 0 * h2 0 - g 1 * h2 1) := by ring
  rw [h0, h1, hsum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `hadamardCodebook` guarantees at least half of the coherent maximum RIS gain:
$H_2 / 2 \le H_{2,Q}$ for every channel pair $(\mathbf{g}, \mathbf{h}_2)$. -/
theorem hadamardCodebook_gain_ge_half (g h2 : Fin 2 → ℂ) :
    risMaxGain h2 g / 2 ≤ rvqQuantizedGain hadamardCodebook g h2 := by
  have h0 := hadamard_innerSq_zero g h2
  have h1 := hadamard_innerSq_one g h2
  have hsum_le :
      ‖g 0 * h2 0 + g 1 * h2 1‖ ^ 2 + ‖g 0 * h2 0 - g 1 * h2 1‖ ^ 2 ≤
        2 * rvqQuantizedGain hadamardCodebook g h2 := by
    obtain ⟨idx, hidx⟩ : ∃ m : Fin (2 ^ 1),
        Classical.choose (Finset.exists_max_image Finset.univ
          (fun m ↦ rvqInnerSq (hadamardCodebook.codeword m) g h2)
          ⟨⟨0, Nat.two_pow_pos 1⟩, Finset.mem_univ _⟩) = m := ⟨_, rfl⟩
    have hsel : rvqSelect hadamardCodebook g h2 = hadamardCodebook.codeword idx := by
      rw [rvqSelect_def, hidx]
    have hq_eq : rvqQuantizedGain hadamardCodebook g h2 =
        risEffectiveGain g h2 (rvqPhaseVector (hadamardCodebook.codeword idx)) := by
      rw [rvqQuantizedGain_def, hsel]
    rcases idx with ⟨_ | _ | n, hn⟩
    · have hle := (rvqInnerSq_le_rvqSelect hadamardCodebook g h2 1).trans_eq (by rw [hsel])
      change rvqInnerSq (hadamardCodebook.codeword 1) g h2 ≤
        rvqInnerSq (hadamardCodebook.codeword 0) g h2 at hle
      change rvqQuantizedGain hadamardCodebook g h2 =
        risEffectiveGain g h2 (rvqPhaseVector (hadamardCodebook.codeword 0)) at hq_eq
      rw [h0, h1, hadamard_phase_zero, hadamard_phase_one] at hle
      rw [hq_eq, hadamard_phase_zero]; linarith
    · have hle := (rvqInnerSq_le_rvqSelect hadamardCodebook g h2 0).trans_eq (by rw [hsel])
      change rvqInnerSq (hadamardCodebook.codeword 0) g h2 ≤
        rvqInnerSq (hadamardCodebook.codeword 1) g h2 at hle
      change rvqQuantizedGain hadamardCodebook g h2 =
        risEffectiveGain g h2 (rvqPhaseVector (hadamardCodebook.codeword 1)) at hq_eq
      rw [h0, h1, hadamard_phase_zero, hadamard_phase_one] at hle
      rw [hq_eq, hadamard_phase_one]; linarith
    · omega
  have hpar := parallelogram_law_with_norm ℝ (g 0 * h2 0) (g 1 * h2 1)
  have hmax : risMaxGain h2 g ≤ 2 * (‖g 0 * h2 0‖ ^ 2 + ‖g 1 * h2 1‖ ^ 2) := by
    rw [risMaxGain_def, doubleRayleighSum_def, Fin.sum_univ_two]
    have hn0 : ‖h2 0‖ * ‖g 0‖ = ‖g 0 * h2 0‖ := by rw [norm_mul, mul_comm]
    have hn1 : ‖h2 1‖ * ‖g 1‖ = ‖g 1 * h2 1‖ := by rw [norm_mul, mul_comm]
    rw [hn0, hn1]
    nlinarith [sq_nonneg (‖g 0 * h2 0‖ - ‖g 1 * h2 1‖)]
  linarith

/-- RVQ beamforming gain ratio $\eta = H_{2,Q} / H_2$ (defined as $1$ when $H_2 = 0$). -/
def rvqRatio (H2 H2Q : ℝ) : ℝ :=
  if H2 = 0 then 1 else H2Q / H2

/-- Unfolding lemma for `rvqRatio`. -/
theorem rvqRatio_def (H2 H2Q : ℝ) :
    rvqRatio H2 H2Q = if H2 = 0 then 1 else H2Q / H2 := rfl

/-- The RVQ beamforming ratio $\eta = H_{2,Q} / H_2$ lies in $[0, 1]$ whenever
$0 \le H_{2,Q} \le H_2$. -/
theorem rvqRatio_mem_Icc {H2 H2Q : ℝ} (hH2Q : 0 ≤ H2Q) (hle : H2Q ≤ H2) :
    0 ≤ rvqRatio H2 H2Q ∧ rvqRatio H2 H2Q ≤ 1 := by
  rw [rvqRatio_def]
  split_ifs with h0
  · exact ⟨by norm_num, le_rfl⟩
  · have hH2 : 0 < H2 := lt_of_le_of_ne (hH2Q.trans hle) (Ne.symm h0)
    exact ⟨div_nonneg hH2Q hH2.le, (div_le_one hH2).2 hle⟩

/-- Multiplicative identity $\eta H_2 = H_{2,Q}$ whenever $0 \le H_{2,Q} \le H_2$. -/
theorem rvqRatio_mul_eq {H2 H2Q : ℝ} (hH2Q : 0 ≤ H2Q) (hle : H2Q ≤ H2) :
    rvqRatio H2 H2Q * H2 = H2Q := by
  rw [rvqRatio_def]
  split_ifs with h0
  · subst h0
    linarith
  · exact div_mul_cancel₀ H2Q h0

/-- For `hadamardCodebook`, the beamforming efficiency satisfies $\eta \ge 1/2$. -/
theorem hadamardCodebook_ratio_ge_half (g h2 : Fin 2 → ℂ) :
    1 / 2 ≤ rvqRatio (risMaxGain h2 g) (rvqQuantizedGain hadamardCodebook g h2) := by
  rw [rvqRatio_def]
  split_ifs with h0
  · norm_num
  · have hpos : 0 < risMaxGain h2 g :=
      lt_of_le_of_ne (risMaxGain_nonneg h2 g) (Ne.symm h0)
    exact (le_div_iff₀ hpos).2 (by linarith [hadamardCodebook_gain_ge_half g h2])

/-! ### NOMA Power Allocation, SNR Loss, and Rate Loss -/

/-- Achievable downlink NOMA rate
$\log_2(1 + P g_{\mathrm{self}} / (P g_{\mathrm{interf}} + 1))$. -/
def nomaRate (P gSelf gInterf : ℝ) : ℝ :=
  Real.logb 2 (1 + P * gSelf / (P * gInterf + 1))

/-- Unfolding lemma for `nomaRate`. -/
theorem nomaRate_def (P gSelf gInterf : ℝ) :
    nomaRate P gSelf gInterf = Real.logb 2 (1 + P * gSelf / (P * gInterf + 1)) := rfl

/-- Optimal NOMA strong-user power allocation factor
$\beta^*(h_{\mathrm{weak}}) =
(P h_{\mathrm{weak}} - \epsilon) / ((1 + \epsilon) P h_{\mathrm{weak}})$. -/
def nomaPowerFactor (P eps hWeak : ℝ) : ℝ :=
  (P * hWeak - eps) / ((1 + eps) * P * hWeak)

/-- Unfolding lemma for `nomaPowerFactor`. -/
theorem nomaPowerFactor_def (P eps hWeak : ℝ) :
    nomaPowerFactor P eps hWeak = (P * hWeak - eps) / ((1 + eps) * P * hWeak) := rfl

/-- For $\epsilon \ge 0$, $P > 0$, $h_{\mathrm{weak}} > 0$, and $\epsilon \le P h_{\mathrm{weak}}$,
the power allocation factor lies in $[0, 1]$. -/
theorem nomaPowerFactor_mem_Icc {P eps hWeak : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hh : 0 < hWeak) (hmin : eps ≤ P * hWeak) :
    0 ≤ nomaPowerFactor P eps hWeak ∧ nomaPowerFactor P eps hWeak ≤ 1 := by
  rw [nomaPowerFactor_def]
  have hden : 0 < (1 + eps) * P * hWeak := by positivity
  refine ⟨div_nonneg (sub_nonneg.2 hmin) hden.le, (div_le_one hden).2 ?_⟩
  nlinarith

/-- For $\epsilon > 0$, $P > 0$, $h_{\mathrm{weak}} > 0$, and $\epsilon \le P h_{\mathrm{weak}}$,
the power allocation factor lies in $[0, 1)$. -/
theorem nomaPowerFactor_mem_Ico {P eps hWeak : ℝ}
    (hP : 0 < P) (heps : 0 < eps) (hh : 0 < hWeak) (hmin : eps ≤ P * hWeak) :
    0 ≤ nomaPowerFactor P eps hWeak ∧ nomaPowerFactor P eps hWeak < 1 := by
  refine ⟨(nomaPowerFactor_mem_Icc hP heps.le hh hmin).1, ?_⟩
  rw [nomaPowerFactor_def]
  have hden : 0 < (1 + eps) * P * hWeak := by positivity
  rw [div_lt_one hden]
  nlinarith

/-- Monotonicity of `nomaPowerFactor` in the weak-user channel gain $h_{\mathrm{weak}} > 0$. -/
theorem nomaPowerFactor_mono {P eps x y : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hx : 0 < x) (hxy : x ≤ y) :
    nomaPowerFactor P eps x ≤ nomaPowerFactor P eps y := by
  have hy : 0 < y := hx.trans_le hxy
  have h1 : 0 < 1 + eps := by linarith
  rw [nomaPowerFactor_def, nomaPowerFactor_def, div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      0 ≤ (P * y - eps) * ((1 + eps) * P * x) - (P * x - eps) * ((1 + eps) * P * y) := by
    have heq :
        (P * y - eps) * ((1 + eps) * P * x) - (P * x - eps) * ((1 + eps) * P * y) =
          eps * (1 + eps) * P * (y - x) := by ring
    rw [heq]
    exact mul_nonneg (mul_nonneg (mul_nonneg heps h1.le) hP.le) (sub_nonneg.2 hxy)
  linarith

/-- With $\beta^* = \mathrm{nomaPowerFactor}(P, \epsilon, H_2)$, User 2 achieves the target rate
$\log_2(1 + \epsilon)$ with equality. -/
theorem nomaRate_weak_eq {P eps H2 : ℝ} (hP : 0 < P) (heps : 0 ≤ eps) (hH2 : 0 < H2) :
    nomaRate P ((1 - nomaPowerFactor P eps H2) * H2) (nomaPowerFactor P eps H2 * H2) =
      Real.logb 2 (1 + eps) := by
  have h1 : 0 < 1 + eps := by linarith
  have hβ : nomaPowerFactor P eps H2 * ((1 + eps) * P * H2) = P * H2 - eps :=
    div_mul_cancel₀ _ (by positivity)
  have hnum : P * ((1 - nomaPowerFactor P eps H2) * H2) =
      eps * (P * (nomaPowerFactor P eps H2 * H2) + 1) := by linarith
  have hd_pos : 0 < (1 + eps) * (P * (nomaPowerFactor P eps H2 * H2) + 1) := by
    linarith [mul_pos hP hH2]
  have hd : P * (nomaPowerFactor P eps H2 * H2) + 1 ≠ 0 := right_ne_zero_of_mul hd_pos.ne'
  rw [nomaRate_def, hnum, mul_div_cancel_right₀ eps hd]

private lemma nomaRate_weak_ge_iff {P eps H2 β : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hH2 : 0 < H2) (hβ0 : 0 ≤ β) :
    Real.logb 2 (1 + eps) ≤ nomaRate P ((1 - β) * H2) (β * H2) ↔
      β ≤ nomaPowerFactor P eps H2 := by
  have h1 : 0 < 1 + eps := by linarith
  have hden : 0 < P * (β * H2) + 1 := by positivity
  have harg : 0 < 1 + P * ((1 - β) * H2) / (P * (β * H2) + 1) := by
    have : 1 + P * ((1 - β) * H2) / (P * (β * H2) + 1) = (1 + P * H2) / (P * (β * H2) + 1) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [nomaRate_def, Real.logb_le_logb (by norm_num) h1 harg, nomaPowerFactor_def,
    le_div_iff₀ (by positivity)]
  constructor
  · intro h
    have hm : eps * (P * (β * H2) + 1) ≤ P * ((1 - β) * H2) :=
      (le_div_iff₀ hden).1 (by linarith)
    nlinarith
  · intro h
    have hm : eps * (P * (β * H2) + 1) ≤ P * ((1 - β) * H2) := by nlinarith
    have : eps ≤ P * ((1 - β) * H2) / (P * (β * H2) + 1) := (le_div_iff₀ hden).2 hm
    linarith

/-- Sum-rate optimality of $\beta^* = \mathrm{nomaPowerFactor}(P, \epsilon, H_2)$ among all
$\beta \in [0, 1]$ satisfying User 2's minimum rate constraint when $H_2 \le H_1$. -/
theorem nomaPowerFactor_sumRate_le {P eps H1 H2 : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hH2 : 0 < H2) (hord : H2 ≤ H1) (hmin : eps ≤ P * H2) :
    let βs := nomaPowerFactor P eps H2
    ∀ β ∈ Set.Icc (0 : ℝ) 1,
      Real.logb 2 (1 + eps) ≤ nomaRate P ((1 - β) * H2) (β * H2) →
      nomaRate P (β * H1) 0 + nomaRate P ((1 - β) * H2) (β * H2) ≤
        nomaRate P (βs * H1) 0 + nomaRate P ((1 - βs) * H2) (βs * H2) := by
  intro βs β ⟨hβ0, _⟩ hβ_rate
  have hβ_le : β ≤ βs := (nomaRate_weak_ge_iff hP heps hH2 hβ0).1 hβ_rate
  have hβs0 : 0 ≤ βs := (nomaPowerFactor_mem_Icc hP heps hH2 hmin).1
  have hH1 : 0 < H1 := hH2.trans_le hord
  have hprod : ∀ t : ℝ, 0 ≤ t →
      (1 + P * (t * H1) / (P * 0 + 1)) * (1 + P * ((1 - t) * H2) / (P * (t * H2) + 1)) =
        (1 + P * H2) * ((1 + P * t * H1) / (1 + P * t * H2)) := by
    intro t ht
    have hd : P * (t * H2) + 1 ≠ 0 := by positivity
    have hd2 : 1 + P * t * H2 ≠ 0 := by positivity
    field_simp
    ring
  have hpos2 : ∀ t : ℝ, 0 ≤ t → 0 < 1 + P * ((1 - t) * H2) / (P * (t * H2) + 1) := by
    intro t ht
    have hd : P * (t * H2) + 1 ≠ 0 := by positivity
    have heq : 1 + P * ((1 - t) * H2) / (P * (t * H2) + 1) = (1 + P * H2) / (P * (t * H2) + 1) := by
      field_simp
      ring
    rw [heq]
    positivity
  have hs1 : 0 < 1 + P * (β * H1) / (P * 0 + 1) := by positivity
  have hs2 := hpos2 β hβ0
  have ht1 : 0 < 1 + P * (βs * H1) / (P * 0 + 1) := by positivity
  have ht2 := hpos2 βs hβs0
  rw [nomaRate_def, nomaRate_def, nomaRate_def, nomaRate_def,
    ← Real.logb_mul hs1.ne' hs2.ne', ← Real.logb_mul ht1.ne' ht2.ne',
    Real.logb_le_logb (by norm_num) (mul_pos hs1 hs2) (mul_pos ht1 ht2),
    hprod β hβ0, hprod βs hβs0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      0 ≤ (1 + P * βs * H1) * (1 + P * β * H2) - (1 + P * β * H1) * (1 + P * βs * H2) := by
    have heq :
        (1 + P * βs * H1) * (1 + P * β * H2) - (1 + P * β * H1) * (1 + P * βs * H2) =
          P * (βs - β) * (H1 - H2) := by ring
    rw [heq]
    exact mul_nonneg (mul_nonneg hP.le (sub_nonneg.2 hβ_le)) (sub_nonneg.2 hord)
  linarith

/-- Full optimality of $\beta^* = \mathrm{nomaPowerFactor}(P, \epsilon, H_2)$ for the constrained
two-user NOMA sum-rate maximization problem when $H_2 \le H_1$ and a feasible power split exists. -/
theorem nomaPowerFactor_optimality {P eps H1 H2 : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hH2 : 0 < H2) (hord : H2 ≤ H1) (hmin : eps ≤ P * H2)
    (hfeas : ∃ β₀ ∈ Set.Icc (0 : ℝ) 1,
      Real.logb 2 (1 + eps) ≤ nomaRate P (β₀ * H1) 0 ∧
      Real.logb 2 (1 + eps) ≤ nomaRate P ((1 - β₀) * H2) (β₀ * H2)) :
    let βs := nomaPowerFactor P eps H2
    Real.logb 2 (1 + eps) ≤ nomaRate P (βs * H1) 0 ∧
      nomaRate P ((1 - βs) * H2) (βs * H2) = Real.logb 2 (1 + eps) ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Real.logb 2 (1 + eps) ≤ nomaRate P ((1 - β) * H2) (β * H2) →
        nomaRate P (β * H1) 0 + nomaRate P ((1 - β) * H2) (β * H2) ≤
          nomaRate P (βs * H1) 0 + nomaRate P ((1 - βs) * H2) (βs * H2) := by
  intro βs
  obtain ⟨β₀, ⟨hβ₀0, _⟩, hβ₀1, hβ₀2⟩ := hfeas
  have hβ₀_le : β₀ ≤ βs := (nomaRate_weak_ge_iff hP heps hH2 hβ₀0).1 hβ₀2
  have hH1 : 0 < H1 := hH2.trans_le hord
  have hr1 : Real.logb 2 (1 + eps) ≤ nomaRate P (βs * H1) 0 := by
    refine hβ₀1.trans ?_
    rw [nomaRate_def, nomaRate_def]
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have : P * 0 + 1 = 1 := by ring
    rw [this, div_one, div_one]
    have hmul : P * (β₀ * H1) ≤ P * (βs * H1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ₀_le hH1.le) hP.le
    linarith
  exact ⟨hr1, nomaRate_weak_eq hP heps hH2, nomaPowerFactor_sumRate_le hP heps hH2 hord hmin⟩

/-- True strong-user normalized SNR $X_i$ under full CSI. -/
def strongUserSNR (P eps H1 H2 : ℝ) : ℝ :=
  if H2 ≤ H1 then nomaPowerFactor P eps H2 * H1 else nomaPowerFactor P eps H1 * H2

/-- Unfolding lemma for `strongUserSNR`. -/
theorem strongUserSNR_def (P eps H1 H2 : ℝ) :
    strongUserSNR P eps H1 H2 =
      if H2 ≤ H1 then nomaPowerFactor P eps H2 * H1 else nomaPowerFactor P eps H1 * H2 := rfl

/-- Quantized strong-user normalized SNR $X_{i,q}$ determined by the quantized ordering between
$q(H_1)$ and $q(H_{2,Q})$ versus the true ordering between $H_1$ and $H_2$. -/
def rawQuantizedStrongUserSNR (P eps H1 H2 H2Q qH1 qH2Q : ℝ) : ℝ :=
  if qH2Q ≤ qH1 then
    if H2 ≤ H1 then nomaPowerFactor P eps qH2Q * H1
    else ((1 - nomaPowerFactor P eps qH2Q) * P * qH2Q) /
      (nomaPowerFactor P eps qH2Q * P * qH2Q + 1)
  else
    if H1 < H2 then nomaPowerFactor P eps qH1 * H2Q
    else ((1 - nomaPowerFactor P eps qH1) * P * qH1) /
      (nomaPowerFactor P eps qH1 * P * qH1 + 1)

/-- Unfolding lemma for `rawQuantizedStrongUserSNR`. -/
theorem rawQuantizedStrongUserSNR_def (P eps H1 H2 H2Q qH1 qH2Q : ℝ) :
    rawQuantizedStrongUserSNR P eps H1 H2 H2Q qH1 qH2Q =
      if qH2Q ≤ qH1 then
        if H2 ≤ H1 then nomaPowerFactor P eps qH2Q * H1
        else ((1 - nomaPowerFactor P eps qH2Q) * P * qH2Q) /
          (nomaPowerFactor P eps qH2Q * P * qH2Q + 1)
      else
        if H1 < H2 then nomaPowerFactor P eps qH1 * H2Q
        else ((1 - nomaPowerFactor P eps qH1) * P * qH1) /
          (nomaPowerFactor P eps qH1 * P * qH1 + 1) := rfl

/-- Raw normalized SNR difference $\Delta X = X_i - X_{i,q}$ prior to NOMA feasibility gating. -/
def rawSnrLoss (P eps H1 H2 H2Q qH1 qH2Q : ℝ) : ℝ :=
  strongUserSNR P eps H1 H2 - rawQuantizedStrongUserSNR P eps H1 H2 H2Q qH1 qH2Q

/-- Unfolding lemma for `rawSnrLoss`. -/
theorem rawSnrLoss_def (P eps H1 H2 H2Q qH1 qH2Q : ℝ) :
    rawSnrLoss P eps H1 H2 H2Q qH1 qH2Q =
      strongUserSNR P eps H1 H2 - rawQuantizedStrongUserSNR P eps H1 H2 H2Q qH1 qH2Q := rfl

/-- Feasibility predicate for quantized NOMA power allocation: both quantized channel gains are
positive and satisfy the minimum-rate power threshold $\epsilon \le P \min(H_1, H_2)$ and
$\epsilon \le P \min(q(H_1), q(H_{2,Q}))$. -/
def nomaFeasible (P eps H1 H2 qH1 qH2Q : ℝ) : Prop :=
  0 < min qH1 qH2Q ∧ eps ≤ P * min H1 H2 ∧ eps ≤ P * min qH1 qH2Q

/-- Unfolding lemma for `nomaFeasible`. -/
theorem nomaFeasible_def (P eps H1 H2 qH1 qH2Q : ℝ) :
    nomaFeasible P eps H1 H2 qH1 qH2Q ↔
      0 < min qH1 qH2Q ∧ eps ≤ P * min H1 H2 ∧ eps ≤ P * min qH1 qH2Q := Iff.rfl

/-- Classical decidability of `nomaFeasible` over real channel gains. -/
noncomputable instance decidableNomaFeasible (P eps H1 H2 qH1 qH2Q : ℝ) :
    Decidable (nomaFeasible P eps H1 H2 qH1 qH2Q) :=
  Classical.propDecidable _

/-- Normalized SNR loss $\Delta X$ (set to $0$ when NOMA is infeasible). -/
def snrLoss (P eps H1 H2 H2Q qH1 qH2Q : ℝ) : ℝ :=
  if nomaFeasible P eps H1 H2 qH1 qH2Q then rawSnrLoss P eps H1 H2 H2Q qH1 qH2Q else 0

/-- Unfolding lemma for `snrLoss`. -/
theorem snrLoss_def (P eps H1 H2 H2Q qH1 qH2Q : ℝ) :
    snrLoss P eps H1 H2 H2Q qH1 qH2Q =
      if nomaFeasible P eps H1 H2 qH1 qH2Q then rawSnrLoss P eps H1 H2 H2Q qH1 qH2Q else 0 := rfl

/-- Positive part $\Delta X^+ = \max(\Delta X, 0)$ of the normalized SNR loss. -/
def snrLossPos (P eps H1 H2 H2Q qH1 qH2Q : ℝ) : ℝ :=
  max (snrLoss P eps H1 H2 H2Q qH1 qH2Q) 0

/-- Unfolding lemma for `snrLossPos`. -/
theorem snrLossPos_def (P eps H1 H2 H2Q qH1 qH2Q : ℝ) :
    snrLossPos P eps H1 H2 H2Q qH1 qH2Q = max (snrLoss P eps H1 H2 H2Q qH1 qH2Q) 0 := rfl

/-- Strong-user achievable rate loss $\Delta R = \log_2(1 + P X_i) - \log_2(1 + P X_{i,q})$
(set to $0$ when NOMA is infeasible). -/
def rateLoss (P eps H1 H2 H2Q qH1 qH2Q : ℝ) : ℝ :=
  if nomaFeasible P eps H1 H2 qH1 qH2Q then
    Real.logb 2 (1 + P * strongUserSNR P eps H1 H2) -
      Real.logb 2 (1 + P * rawQuantizedStrongUserSNR P eps H1 H2 H2Q qH1 qH2Q)
  else 0

/-- Unfolding lemma for `rateLoss`. -/
theorem rateLoss_def (P eps H1 H2 H2Q qH1 qH2Q : ℝ) :
    rateLoss P eps H1 H2 H2Q qH1 qH2Q =
      if nomaFeasible P eps H1 H2 qH1 qH2Q then
        Real.logb 2 (1 + P * strongUserSNR P eps H1 H2) -
          Real.logb 2 (1 + P * rawQuantizedStrongUserSNR P eps H1 H2 H2Q qH1 qH2Q)
      else 0 := rfl

private lemma nomaFeasible_bounds {P eps H1 H2 qH1 qH2Q : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hfeas : nomaFeasible P eps H1 H2 qH1 qH2Q) :
    0 < qH1 ∧ 0 < qH2Q ∧ 0 ≤ H1 ∧ 0 ≤ H2 ∧
      eps ≤ P * qH1 ∧ eps ≤ P * qH2Q ∧
      (0 ≤ nomaPowerFactor P eps H1 ∧ nomaPowerFactor P eps H1 ≤ 1) ∧
      (0 ≤ nomaPowerFactor P eps H2 ∧ nomaPowerFactor P eps H2 ≤ 1) ∧
      (0 ≤ nomaPowerFactor P eps qH1 ∧ nomaPowerFactor P eps qH1 ≤ 1) ∧
      (0 ≤ nomaPowerFactor P eps qH2Q ∧ nomaPowerFactor P eps qH2Q ≤ 1) := by
  obtain ⟨hmin_q, hmin_H, hmin_q_eps⟩ := hfeas
  have hq1_pos : 0 < qH1 := (lt_min_iff.1 hmin_q).1
  have hq2_pos : 0 < qH2Q := (lt_min_iff.1 hmin_q).2
  have hH_nonneg : 0 ≤ min H1 H2 := nonneg_of_mul_nonneg_right (heps.trans hmin_H) hP
  have hH1 : 0 ≤ H1 := hH_nonneg.trans (min_le_left _ _)
  have hH2 : 0 ≤ H2 := hH_nonneg.trans (min_le_right _ _)
  have heps_H1 : eps ≤ P * H1 := hmin_H.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hP.le)
  have heps_H2 : eps ≤ P * H2 := hmin_H.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hP.le)
  have heps_q1 : eps ≤ P * qH1 :=
    hmin_q_eps.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hP.le)
  have heps_q2 : eps ≤ P * qH2Q :=
    hmin_q_eps.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hP.le)
  have hβH1 : 0 ≤ nomaPowerFactor P eps H1 ∧ nomaPowerFactor P eps H1 ≤ 1 := by
    by_cases h0 : H1 = 0
    · subst h0; simp [nomaPowerFactor_def]
    · exact nomaPowerFactor_mem_Icc hP heps (lt_of_le_of_ne hH1 (Ne.symm h0)) heps_H1
  have hβH2 : 0 ≤ nomaPowerFactor P eps H2 ∧ nomaPowerFactor P eps H2 ≤ 1 := by
    by_cases h0 : H2 = 0
    · subst h0; simp [nomaPowerFactor_def]
    · exact nomaPowerFactor_mem_Icc hP heps (lt_of_le_of_ne hH2 (Ne.symm h0)) heps_H2
  exact ⟨hq1_pos, hq2_pos, hH1, hH2, heps_q1, heps_q2, hβH1, hβH2,
    nomaPowerFactor_mem_Icc hP heps hq1_pos heps_q1,
    nomaPowerFactor_mem_Icc hP heps hq2_pos heps_q2⟩

/-- When $\epsilon \le P \delta$, NOMA feasibility under uniform quantization is equivalent to
both quantized gains being at least $\delta$. -/
theorem nomaFeasible_iff_of_eps_le_mul {P eps H1 H2 H2Q δ : ℝ} {B : ℕ}
    (hP : 0 < P) (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q) (hH2Q_le : H2Q ≤ H2)
    (hδ : 0 < δ) (hB : 1 ≤ B) (heps : eps ≤ P * δ) :
    nomaFeasible P eps H1 H2 (uniformQuantizer B δ H1) (uniformQuantizer B δ H2Q) ↔
      δ ≤ uniformQuantizer B δ H1 ∧ δ ≤ uniformQuantizer B δ H2Q := by
  rw [nomaFeasible_def]
  constructor
  · rintro ⟨hmin, _, _⟩
    have hq1_pos : 0 < uniformQuantizer B δ H1 := (lt_min_iff.1 hmin).1
    have hq2_pos : 0 < uniformQuantizer B δ H2Q := (lt_min_iff.1 hmin).2
    have h1 : δ ≤ H1 := by
      by_contra hlt; push Not at hlt
      exact hq1_pos.ne' ((uniformQuantizer_eq_zero_iff hH1 hδ hB).2 hlt)
    have h2 : δ ≤ H2Q := by
      by_contra hlt; push Not at hlt
      exact hq2_pos.ne' ((uniformQuantizer_eq_zero_iff hH2Q hδ hB).2 hlt)
    exact ⟨(delta_le_uniformQuantizer_iff hH1 hδ hB).2 h1,
      (delta_le_uniformQuantizer_iff hH2Q hδ hB).2 h2⟩
  · rintro ⟨hq1, hq2⟩
    have hq1_le := uniformQuantizer_le_self hH1 hδ hB
    have hq2_le := (uniformQuantizer_le_self hH2Q hδ hB).trans hH2Q_le
    refine ⟨lt_min (hδ.trans_le hq1) (hδ.trans_le hq2), ?_, ?_⟩
    · exact heps.trans (mul_le_mul_of_nonneg_left (le_min (hq1.trans hq1_le) (hq2.trans hq2_le))
        hP.le)
    · exact heps.trans (mul_le_mul_of_nonneg_left (le_min hq1 hq2) hP.le)

/-- Under accurate quantized user ordering, the normalized SNR loss is non-negative. -/
theorem snrLoss_nonneg_of_accurate_ordering {P eps H1 H2 H2Q qH1 qH2Q : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hH1 : 0 ≤ H1) (hH2Q : 0 ≤ H2Q)
    (hqH1 : qH1 ≤ H1) (hqH2Q : qH2Q ≤ H2) (hH2Q_le : H2Q ≤ H2)
    (hord : (H2 ≤ H1 ∧ qH2Q ≤ qH1) ∨ (H1 < H2 ∧ qH1 < qH2Q)) :
    0 ≤ snrLoss P eps H1 H2 H2Q qH1 qH2Q := by
  rw [snrLoss_def]
  split_ifs with hfeas
  · obtain ⟨hq1_pos, hq2_pos, _, _, _, _, _, _, hβ1, _⟩ := nomaFeasible_bounds hP heps hfeas
    rw [rawSnrLoss_def, strongUserSNR_def, rawQuantizedStrongUserSNR_def]
    rcases hord with ⟨h12, hq12⟩ | ⟨h12, hq12⟩
    · rw [ite_eq_left h12, ite_eq_left hq12, ite_eq_left h12, ← sub_mul]
      exact mul_nonneg (sub_nonneg.2 (nomaPowerFactor_mono hP heps hq2_pos hqH2Q)) hH1
    · rw [ite_eq_right (not_le.2 h12), ite_eq_right (not_le.2 hq12), ite_eq_left h12, sub_nonneg]
      have hβ_le := nomaPowerFactor_mono hP heps hq1_pos hqH1
      exact mul_le_mul hβ_le hH2Q_le hH2Q (hβ1.1.trans hβ_le)
  · exact le_rfl

/-- Strong-user rate loss is upper bounded by $\log_2(1 + P \Delta X^+)$ where
$\Delta X^+ = \max(\Delta X, 0)$. -/
theorem rateLoss_le_logb_one_add_mul_snrLossPos {P eps H1 H2 H2Q qH1 qH2Q : ℝ}
    (hP : 0 < P) (heps : 0 ≤ eps) (hH2Q : 0 ≤ H2Q) :
    rateLoss P eps H1 H2 H2Q qH1 qH2Q ≤
      Real.logb 2 (1 + P * snrLossPos P eps H1 H2 H2Q qH1 qH2Q) := by
  rw [rateLoss_def, snrLossPos_def, snrLoss_def]
  split_ifs with hfeas
  · obtain ⟨hq1_pos, hq2_pos, hH1, hH2, _, _, hβH1, hβH2, hβ1, hβ2⟩ :=
      nomaFeasible_bounds hP heps hfeas
    have hX_nonneg : 0 ≤ strongUserSNR P eps H1 H2 := by
      rw [strongUserSNR_def]
      split_ifs
      · exact mul_nonneg hβH2.1 hH1
      · exact mul_nonneg hβH1.1 hH2
    have hXq_nonneg : 0 ≤ rawQuantizedStrongUserSNR P eps H1 H2 H2Q qH1 qH2Q := by
      rw [rawQuantizedStrongUserSNR_def]
      split_ifs
      · exact mul_nonneg hβ2.1 hH1
      · exact div_nonneg (by nlinarith) (by nlinarith)
      · exact mul_nonneg hβ1.1 hH2Q
      · exact div_nonneg (by nlinarith) (by nlinarith)
    set X := strongUserSNR P eps H1 H2
    set Xq := rawQuantizedStrongUserSNR P eps H1 H2 H2Q qH1 qH2Q
    have h1PX : 0 < 1 + P * X := by positivity
    have h1PXq : 0 < 1 + P * Xq := by positivity
    rw [← Real.logb_div h1PX.ne' h1PXq.ne']
    refine Real.logb_le_logb_of_le (by norm_num) (div_pos h1PX h1PXq) ?_
    rw [rawSnrLoss_def]
    by_cases hdiff : 0 ≤ X - Xq
    · rw [max_eq_left hdiff, div_le_iff₀ h1PXq]
      have hquad : 0 ≤ (1 + P * (X - Xq)) * (1 + P * Xq) - (1 + P * X) := by
        have heq : (1 + P * (X - Xq)) * (1 + P * Xq) - (1 + P * X) = P ^ 2 * (X - Xq) * Xq := by
          ring
        rw [heq]
        positivity
      linarith
    · push Not at hdiff
      rw [max_eq_right hdiff.le, mul_zero, add_zero, div_le_one h1PXq]
      nlinarith
  · simp

end Papers.arxiv_2301_13243
