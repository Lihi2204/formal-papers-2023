module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Yao, Waleed Abu Laban, Christian
   Häger, Alexandre Graell i Amat, Henry D. Pfister, "Belief Propagation Decoding of Quantum
   LDPC Codes with Guided Decimation", arXiv:2312.10950 (v2), https://arxiv.org/abs/2312.10950v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10950.StabilizerCodes

import Mathlib.Tactic.Linarith

/-!
# CSS Bit-Flip Noise Channel, QML Equivalence, and Sequential Marginal Sampling

This module formalizes Section 2.4 and Section 4.2 of Yao, Abu Laban, Häger, Graell i Amat,
and Pfister, *Belief Propagation Decoding of Quantum LDPC Codes with Guided Decimation*
(`arXiv:2312.10950v2`), under standard Lean axioms on top of the CSS syndrome API of
`Papers.arxiv_2312_10950.StabilizerCodes` (`classicalSyndrome`, `syndromeCoset`, `hammingNorm`).

## Main declarations

* **Section 2.4 — Independent Bit-Flip Noise and QML Equivalence**:
  * `Papers.arxiv_2312_10950.bitFlipPMF`, `bitFlipPMF_eq_prod_pow`,
    `bitFlipPMF_eq_pow_hammingNorm`, `sum_bitFlipPMF`, `bitFlipPMF_le_iff_hammingNorm_le`.
  * `Papers.arxiv_2312_10950.bitFlipSyndromeProb`, `bitFlipSyndromeProb_nonneg`,
    `bitFlipSyndromeProb_pos`.
  * `Papers.arxiv_2312_10950.bitFlipPosterior`, `bitFlipPosterior_nonneg`,
    `bitFlipPosterior_eq_zero_of_ne`, `sum_bitFlipPosterior`.
  * `Papers.arxiv_2312_10950.bitFlipPosterior_le_iff_hammingNorm_le` and
    `Papers.arxiv_2312_10950.forall_bitFlipPosterior_le_iff_forall_hammingNorm_le`:
    equivalence between quantum maximum-likelihood (QML) decoding and minimum-weight syndrome
    decoding in the regime $0 < p < 1/2$.
* **Section 4.2 — Sequential Marginal Sampling and Arbitrary-Order Chain Rule**:
  * `Papers.arxiv_2312_10950.bitFlipPrefixSyndromeProb` and
    `Papers.arxiv_2312_10950.bitFlipPrefixCondMarginal`.
  * `Papers.arxiv_2312_10950.bitFlipPrefixCondMarginal_nonneg`,
    `Papers.arxiv_2312_10950.bitFlipPrefixCondMarginal_le_one`,
    `Papers.arxiv_2312_10950.bitFlipPrefixCondMarginal_sum_two`.
  * `Papers.arxiv_2312_10950.bitFlipPosterior_eq_prod_prefixCondMarginal_perm` and
    `Papers.arxiv_2312_10950.bitFlipPosterior_eq_prod_prefixCondMarginal`:
    exact chain-rule factorization of the bit-flip posterior along any coordinate permutation
    $\sigma \in S_n$ and in natural coordinate order.

## Source correspondence

* Section 2.4 (`main.tex` lines 410–436, Eqs. (15)–(16)): `bitFlipPMF`,
  `bitFlipPMF_eq_prod_pow`, `bitFlipPMF_eq_pow_hammingNorm`, `sum_bitFlipPMF`,
  `bitFlipSyndromeProb`, `bitFlipPosterior`, `bitFlipPosterior_le_iff_hammingNorm_le`,
  `forall_bitFlipPosterior_le_iff_forall_hammingNorm_le`.
* Section 4.2 (`main.tex` lines 782–845, Eqs. (31)–(34)): `bitFlipPrefixSyndromeProb`,
  `bitFlipPrefixCondMarginal`, `bitFlipPrefixCondMarginal_sum_two`,
  `bitFlipPrefixCondMarginal_zero`, `bitFlipPosterior_eq_prod_prefixCondMarginal_perm`,
  `bitFlipPosterior_eq_prod_prefixCondMarginal`.

## Formalization notes

None in Sections 2.4 and 4.2.
-/

public section
noncomputable section

open Finset Function Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2312_10950

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod2_eq_one_iff_ne_zero (a : ZMod 2) : a = 1 ↔ a ≠ 0 := by
  revert a
  decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Independent Bit-Flip Noise and QML Equivalence (Section 2.4) -/

section BitFlipNoise

variable {m n : ℕ}

/-- Independent bit-flip probability mass function on $\mathbb{F}_2^n$ with per-qubit bit-flip
probability $p \in \mathbb{R}$, assigning weight $p$ to each coordinate equal to $1$ and $1 - p$
to each coordinate equal to $0$. -/
def bitFlipPMF (p : ℝ) (x : Fin n → ZMod 2) : ℝ :=
  ∏ i : Fin n, if x i = 1 then p else 1 - p

/-- Definitional expansion of `bitFlipPMF`. -/
theorem bitFlipPMF_def (p : ℝ) (x : Fin n → ZMod 2) :
    bitFlipPMF p x = ∏ i : Fin n, if x i = 1 then p else 1 - p := by rfl

/-- On the all-zero error vector, `bitFlipPMF` evaluates to $(1 - p)^n$. -/
@[simp]
theorem bitFlipPMF_zero (p : ℝ) : bitFlipPMF p (0 : Fin n → ZMod 2) = (1 - p) ^ n := by
  simp [bitFlipPMF_def]

/-- Product-of-powers form $\prod_{i=1}^n p^{x_i} (1 - p)^{1 - x_i}$ of `bitFlipPMF`. -/
theorem bitFlipPMF_eq_prod_pow (p : ℝ) (x : Fin n → ZMod 2) :
    bitFlipPMF p x = ∏ i : Fin n, p ^ (x i).val * (1 - p) ^ (1 - (x i).val) := by
  rw [bitFlipPMF_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h, zmod2_val_one]

/-- Exact Hamming-weight formula for `bitFlipPMF`:
$\Pr(X = x) = p^{\mathrm{wt}(x)} (1 - p)^{n - \mathrm{wt}(x)}$. -/
theorem bitFlipPMF_eq_pow_hammingNorm (p : ℝ) (x : Fin n → ZMod 2) :
    bitFlipPMF p x = p ^ hammingNorm x * (1 - p) ^ (n - hammingNorm x) := by
  rw [bitFlipPMF_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i : Fin n ↦ x i = 1).card = hammingNorm x := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i = 1) =
        Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 := by
      ext i
      simp [zmod2_eq_one_iff_ne_zero]
    rw [hfilt]
    rfl
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ x i = 1)
  rw [Finset.card_univ, Fintype.card_fin, h1] at hpart
  have h0 : (Finset.univ.filter fun i : Fin n ↦ ¬ x i = 1).card = n - hammingNorm x := by
    omega
  rw [h1, h0]

/-- Ratio factorization of `bitFlipPMF` when $p \neq 1$:
$\Pr(X = x) = (1 - p)^n (p / (1 - p))^{\mathrm{wt}(x)}$. -/
theorem bitFlipPMF_eq_mul_div_pow_hammingNorm {p : ℝ} (h1 : p ≠ 1) (x : Fin n → ZMod 2) :
    bitFlipPMF p x = (1 - p) ^ n * (p / (1 - p)) ^ hammingNorm x := by
  have hsub : 1 - p ≠ 0 := sub_ne_zero.mpr h1.symm
  have hle : hammingNorm x ≤ n :=
    (hammingNorm_le_card_fintype (x := x)).trans_eq (Fintype.card_fin n)
  have hn : (1 - p) ^ n = (1 - p) ^ (n - hammingNorm x) * (1 - p) ^ hammingNorm x := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [bitFlipPMF_eq_pow_hammingNorm, hn, div_pow, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ hsub), mul_comm]

/-- For $0 \le p \le 1$, `bitFlipPMF p x` is nonnegative. -/
theorem bitFlipPMF_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Fin n → ZMod 2) :
    0 ≤ bitFlipPMF p x := by
  rw [bitFlipPMF_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs <;> linarith

/-- For $0 < p < 1$, `bitFlipPMF p x` is strictly positive. -/
theorem bitFlipPMF_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (x : Fin n → ZMod 2) :
    0 < bitFlipPMF p x := by
  rw [bitFlipPMF_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs <;> linarith

/-- Total probability identity: `bitFlipPMF p` sums to $1$ over all $x \in \mathbb{F}_2^n$. -/
theorem sum_bitFlipPMF (p : ℝ) : ∑ x : Fin n → ZMod 2, bitFlipPMF p x = 1 := by
  simp only [bitFlipPMF_def]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod 2) ↦ if a = 1 then p else 1 - p)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp

/-- Monotonicity of `bitFlipPMF` in the regime $0 < p < 1/2$:
$\Pr(X = x_2) \le \Pr(X = x_1)$ if and only if $\mathrm{wt}(x_1) \le \mathrm{wt}(x_2)$. -/
theorem bitFlipPMF_le_iff_hammingNorm_le {p : ℝ} (h0 : 0 < p) (hhalf : p < 1 / 2)
    (x₁ x₂ : Fin n → ZMod 2) :
    bitFlipPMF p x₂ ≤ bitFlipPMF p x₁ ↔ hammingNorm x₁ ≤ hammingNorm x₂ := by
  have h1 : p ≠ 1 := by linarith
  have h1pos : 0 < (1 - p) ^ n := pow_pos (by linarith) n
  have hr0 : 0 < p / (1 - p) := div_pos h0 (by linarith)
  have hr1 : p / (1 - p) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [bitFlipPMF_eq_mul_div_pow_hammingNorm h1 x₂, bitFlipPMF_eq_mul_div_pow_hammingNorm h1 x₁,
    mul_le_mul_iff_right₀ h1pos, pow_le_pow_iff_right_of_lt_one₀ hr0 hr1]

/-- Marginal probability $\Pr(S_x = s_x)$ of observing the CSS syndrome $s_x \in \mathbb{F}_2^m$
under independent bit-flip noise with parameter $p$ and parity-check matrix $H_1$. -/
def bitFlipSyndromeProb (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) : ℝ :=
  ∑ x : Fin n → ZMod 2, if classicalSyndrome H1 x = sx then bitFlipPMF p x else 0

/-- Definitional expansion of `bitFlipSyndromeProb`. -/
theorem bitFlipSyndromeProb_def (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) :
    bitFlipSyndromeProb H1 p sx =
      ∑ x : Fin n → ZMod 2, if classicalSyndrome H1 x = sx then bitFlipPMF p x else 0 := by rfl

/-- For $0 \le p \le 1$, `bitFlipSyndromeProb H1 p sx` is nonnegative. -/
theorem bitFlipSyndromeProb_nonneg (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (sx : Fin m → ZMod 2) :
    0 ≤ bitFlipSyndromeProb H1 p sx := by
  rw [bitFlipSyndromeProb_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact bitFlipPMF_nonneg h0 h1 x
  · exact le_rfl

/-- When $0 < p < 1$ and the syndrome $s_x$ is realizable ($\exists x, H_1 x = s_x$), the marginal
syndrome probability `bitFlipSyndromeProb H1 p sx` is strictly positive. -/
theorem bitFlipSyndromeProb_pos (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {sx : Fin m → ZMod 2}
    (hsx : ∃ x : Fin n → ZMod 2, classicalSyndrome H1 x = sx) :
    0 < bitFlipSyndromeProb H1 p sx := by
  obtain ⟨x₀, hx₀⟩ := hsx
  rw [bitFlipSyndromeProb_def]
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · split_ifs
    · exact bitFlipPMF_nonneg h0.le h1.le x
    · exact le_rfl
  · simp [hx₀, bitFlipPMF_pos h0 h1 x₀]

/-- Posterior probability $\Pr(X = x \mid S_x = s_x)$ of a bit-flip error vector
$x \in \mathbb{F}_2^n$ given the observed CSS syndrome $S_x = s_x$. -/
def bitFlipPosterior (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (x : Fin n → ZMod 2) : ℝ :=
  if classicalSyndrome H1 x = sx then bitFlipPMF p x / bitFlipSyndromeProb H1 p sx else 0

/-- Definitional expansion of `bitFlipPosterior`. -/
theorem bitFlipPosterior_def (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    bitFlipPosterior H1 p sx x =
      if classicalSyndrome H1 x = sx then bitFlipPMF p x / bitFlipSyndromeProb H1 p sx
      else 0 := by rfl

/-- When $x$ matches syndrome $s_x$, `bitFlipPosterior` equals the ratio of `bitFlipPMF` to
`bitFlipSyndromeProb`. -/
theorem bitFlipPosterior_of_eq (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    {sx : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hx : classicalSyndrome H1 x = sx) :
    bitFlipPosterior H1 p sx x = bitFlipPMF p x / bitFlipSyndromeProb H1 p sx := by
  simp [bitFlipPosterior_def, hx]

/-- Whenever $x$ does not match syndrome $s_x$, `bitFlipPosterior` vanishes. -/
theorem bitFlipPosterior_eq_zero_of_ne (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    {sx : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hx : classicalSyndrome H1 x ≠ sx) :
    bitFlipPosterior H1 p sx x = 0 := by
  simp [bitFlipPosterior_def, hx]

/-- For $0 \le p \le 1$, `bitFlipPosterior H1 p sx x` is nonnegative. -/
theorem bitFlipPosterior_nonneg (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (sx : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    0 ≤ bitFlipPosterior H1 p sx x := by
  rw [bitFlipPosterior_def]
  split_ifs
  · exact div_nonneg (bitFlipPMF_nonneg h0 h1 x) (bitFlipSyndromeProb_nonneg H1 h0 h1 sx)
  · exact le_rfl

/-- Whenever `0 < bitFlipSyndromeProb H1 p sx`, the posterior distribution sums to $1$ over
$\mathbb{F}_2^n$. -/
theorem sum_bitFlipPosterior_of_pos (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    {sx : Fin m → ZMod 2} (hpos : 0 < bitFlipSyndromeProb H1 p sx) :
    ∑ x : Fin n → ZMod 2, bitFlipPosterior H1 p sx x = 1 := by
  simp only [bitFlipPosterior_def]
  have hpull :
      (∑ x : Fin n → ZMod 2,
        if classicalSyndrome H1 x = sx then bitFlipPMF p x / bitFlipSyndromeProb H1 p sx
        else 0) =
      (∑ x : Fin n → ZMod 2,
        if classicalSyndrome H1 x = sx then bitFlipPMF p x else 0) /
          bitFlipSyndromeProb H1 p sx := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hpull, ← bitFlipSyndromeProb_def, div_self hpos.ne']

/-- When $0 < p < 1$ and the syndrome $s_x$ is realizable, `bitFlipPosterior H1 p sx` sums to $1$
over all $x \in \mathbb{F}_2^n$. -/
theorem sum_bitFlipPosterior (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {sx : Fin m → ZMod 2}
    (hsx : ∃ x : Fin n → ZMod 2, classicalSyndrome H1 x = sx) :
    ∑ x : Fin n → ZMod 2, bitFlipPosterior H1 p sx x = 1 :=
  sum_bitFlipPosterior_of_pos H1 p (bitFlipSyndromeProb_pos H1 h0 h1 hsx)

/-- For $0 < p < 1/2$ and any two vectors $x_1, x_2 \in \mathrm{syndromeCoset}\,H_1\,s_x$,
$\Pr(X = x_2 \mid S_x = s_x) \le \Pr(X = x_1 \mid S_x = s_x)$ if and only if
$\mathrm{wt}(x_1) \le \mathrm{wt}(x_2)$. -/
theorem bitFlipPosterior_le_iff_hammingNorm_le (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 < p) (hhalf : p < 1 / 2) {sx : Fin m → ZMod 2}
    {x₁ x₂ : Fin n → ZMod 2} (hx₁ : x₁ ∈ syndromeCoset H1 sx) (hx₂ : x₂ ∈ syndromeCoset H1 sx) :
    bitFlipPosterior H1 p sx x₂ ≤ bitFlipPosterior H1 p sx x₁ ↔
      hammingNorm x₁ ≤ hammingNorm x₂ := by
  have h1 : p < 1 := by linarith
  have hs₁ : classicalSyndrome H1 x₁ = sx := (mem_syndromeCoset_iff H1 sx x₁).mp hx₁
  have hs₂ : classicalSyndrome H1 x₂ = sx := (mem_syndromeCoset_iff H1 sx x₂).mp hx₂
  have hprob : 0 < bitFlipSyndromeProb H1 p sx := bitFlipSyndromeProb_pos H1 h0 h1 ⟨x₁, hs₁⟩
  simp only [bitFlipPosterior_def, hs₁, hs₂, ↓reduceIte,
    div_le_div_iff_of_pos_right hprob, bitFlipPMF_le_iff_hammingNorm_le h0 hhalf]

/-- QML equivalence for CSS bit-flip noise in the regime $0 < p < 1/2$:
$\widehat{x}$ maximizes $\Pr(X = x \mid S_x = s_x)$ over $\mathbb{F}_2^n$ if and only if
$\widehat{x} \in \mathrm{syndromeCoset}\,H_1\,s_x$ and $\widehat{x}$ minimizes $\mathrm{wt}(x)$
over $\mathrm{syndromeCoset}\,H_1\,s_x$. -/
theorem forall_bitFlipPosterior_le_iff_forall_hammingNorm_le
    (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 < p) (hhalf : p < 1 / 2)
    {sx : Fin m → ZMod 2} (hsx : (syndromeCoset H1 sx).Nonempty) (xHat : Fin n → ZMod 2) :
    (∀ x : Fin n → ZMod 2, bitFlipPosterior H1 p sx x ≤ bitFlipPosterior H1 p sx xHat) ↔
      xHat ∈ syndromeCoset H1 sx ∧
        ∀ x ∈ syndromeCoset H1 sx, hammingNorm xHat ≤ hammingNorm x := by
  have h1 : p < 1 := by linarith
  obtain ⟨x₀, hx₀⟩ := hsx
  have hs₀ : classicalSyndrome H1 x₀ = sx := (mem_syndromeCoset_iff H1 sx x₀).mp hx₀
  have hprob : 0 < bitFlipSyndromeProb H1 p sx := bitFlipSyndromeProb_pos H1 h0 h1 ⟨x₀, hs₀⟩
  constructor
  · intro hmax
    have hxHat : xHat ∈ syndromeCoset H1 sx := by
      rw [mem_syndromeCoset_iff]
      by_contra hne
      have hle := hmax x₀
      simp only [bitFlipPosterior_def, hs₀, hne, ↓reduceIte] at hle
      have hpos : 0 < bitFlipPMF p x₀ / bitFlipSyndromeProb H1 p sx :=
        div_pos (bitFlipPMF_pos h0 h1 x₀) hprob
      linarith
    exact ⟨hxHat, fun x hx ↦
      (bitFlipPosterior_le_iff_hammingNorm_le H1 h0 hhalf hxHat hx).mp (hmax x)⟩
  · rintro ⟨hxHat, hmin⟩ x
    by_cases hx : x ∈ syndromeCoset H1 sx
    · exact (bitFlipPosterior_le_iff_hammingNorm_le H1 h0 hhalf hxHat hx).mpr (hmin x hx)
    · have hne : classicalSyndrome H1 x ≠ sx := by
        simpa [mem_syndromeCoset_iff] using hx
      have hsHat : classicalSyndrome H1 xHat = sx := (mem_syndromeCoset_iff H1 sx xHat).mp hxHat
      simp only [bitFlipPosterior_def, hne, hsHat, ↓reduceIte]
      exact div_nonneg (bitFlipPMF_nonneg h0.le h1.le xHat) hprob.le

/-- In the regime $0 < p < 1/2$, a vector $\widehat{x}$ with syndrome $s_x$ maximizes the bit-flip
posterior if and only if $\widehat{x}$ is a coset leader of $\ker(H_1)$. -/
theorem forall_bitFlipPosterior_le_iff_isCosetLeader
    (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 < p) (hhalf : p < 1 / 2)
    {sx : Fin m → ZMod 2} {xHat : Fin n → ZMod 2} (hxHat : xHat ∈ syndromeCoset H1 sx) :
    (∀ x : Fin n → ZMod 2, bitFlipPosterior H1 p sx x ≤ bitFlipPosterior H1 p sx xHat) ↔
      TauCeti.LinearCode.IsCosetLeader H1.checkedBy xHat := by
  have hsHat : classicalSyndrome H1 xHat = sx := (mem_syndromeCoset_iff H1 sx xHat).mp hxHat
  rw [forall_bitFlipPosterior_le_iff_forall_hammingNorm_le H1 h0 hhalf ⟨xHat, hxHat⟩ xHat,
    isCosetLeader_checkedBy_iff_forall_mem_syndromeCoset, hsHat]
  exact and_iff_right hxHat

end BitFlipNoise

/-! ### 2. Sequential Marginal Sampling and Arbitrary-Order Chain Rule (Section 4.2) -/

section SequentialMarginalSampling

variable {m n : ℕ}

/-- Joint probability
$\Pr(X_{\sigma(0)} = x_{\sigma(0)}, \dots, X_{\sigma(k-1)} = x_{\sigma(k-1)}, S_x = s_x)$
of observing both the CSS syndrome $S_x = s_x$ and agreement with $x$ on the first $k$
coordinates under permutation $\sigma \in S_n$. -/
def bitFlipPrefixSyndromeProb (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n → ZMod 2) : ℝ :=
  ∑ y : Fin n → ZMod 2,
    if classicalSyndrome H1 y = sx ∧ ∀ j : Fin n, j.val < k → y (σ j) = x (σ j)
    then bitFlipPMF p y else 0

/-- Definitional expansion of `bitFlipPrefixSyndromeProb`. -/
theorem bitFlipPrefixSyndromeProb_def (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n → ZMod 2) :
    bitFlipPrefixSyndromeProb H1 p sx σ k x =
      ∑ y : Fin n → ZMod 2,
        if classicalSyndrome H1 y = sx ∧ ∀ j : Fin n, j.val < k → y (σ j) = x (σ j)
        then bitFlipPMF p y else 0 := by rfl

/-- At prefix length $k = 0$, `bitFlipPrefixSyndromeProb` reduces to `bitFlipSyndromeProb`. -/
@[simp]
theorem bitFlipPrefixSyndromeProb_zero (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    bitFlipPrefixSyndromeProb H1 p sx σ 0 x = bitFlipSyndromeProb H1 p sx := by
  simp [bitFlipPrefixSyndromeProb_def, bitFlipSyndromeProb_def]

/-- At full length $k = n$, `bitFlipPrefixSyndromeProb` equals `bitFlipPMF p x` if
$H_1 x = s_x$ and $0$ otherwise. -/
@[simp]
theorem bitFlipPrefixSyndromeProb_self (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    bitFlipPrefixSyndromeProb H1 p sx σ n x =
      if classicalSyndrome H1 x = sx then bitFlipPMF p x else 0 := by
  rw [bitFlipPrefixSyndromeProb_def]
  have hsum :
      (∑ y : Fin n → ZMod 2,
        if classicalSyndrome H1 y = sx ∧ ∀ j : Fin n, j.val < n → y (σ j) = x (σ j)
        then bitFlipPMF p y else 0) =
      ∑ y : Fin n → ZMod 2,
        if y = x then (if classicalSyndrome H1 x = sx then bitFlipPMF p x else 0) else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y = x
    · subst hy
      simp
    · have hnot : ¬ (∀ j : Fin n, y (σ j) = x (σ j)) := by
        intro h
        exact hy (funext fun i ↦ by simpa using h (σ.symm i))
      simp [hy, hnot]
  rw [hsum]
  simp

/-- For $0 \le p \le 1$, `bitFlipPrefixSyndromeProb` is nonnegative. -/
theorem bitFlipPrefixSyndromeProb_nonneg (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (sx : Fin m → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n → ZMod 2) :
    0 ≤ bitFlipPrefixSyndromeProb H1 p sx σ k x := by
  rw [bitFlipPrefixSyndromeProb_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact bitFlipPMF_nonneg h0 h1 y
  · exact le_rfl

/-- For $0 < p < 1$ and any $x$ matching syndrome $s_x$, `bitFlipPrefixSyndromeProb` is strictly
positive for every prefix length $k$. -/
theorem bitFlipPrefixSyndromeProb_pos (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {sx : Fin m → ZMod 2}
    (σ : Equiv.Perm (Fin n)) (k : ℕ) {x : Fin n → ZMod 2}
    (hx : classicalSyndrome H1 x = sx) :
    0 < bitFlipPrefixSyndromeProb H1 p sx σ k x := by
  rw [bitFlipPrefixSyndromeProb_def]
  refine Finset.sum_pos' (fun y _ ↦ ?_) ⟨x, Finset.mem_univ x, ?_⟩
  · split_ifs
    · exact bitFlipPMF_nonneg h0.le h1.le y
    · exact le_rfl
  · simp [hx, bitFlipPMF_pos h0 h1 x]

/-- Conditioning on additional prefix bits cannot increase the joint probability when
$0 \le p \le 1$. -/
theorem bitFlipPrefixSyndromeProb_le_of_le (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (sx : Fin m → ZMod 2)
    (σ : Equiv.Perm (Fin n)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : Fin n → ZMod 2) :
    bitFlipPrefixSyndromeProb H1 p sx σ k₂ x ≤ bitFlipPrefixSyndromeProb H1 p sx σ k₁ x := by
  rw [bitFlipPrefixSyndromeProb_def, bitFlipPrefixSyndromeProb_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h₂ h₁
  · exact le_rfl
  · exact False.elim (h₁ ⟨h₂.1, fun j hj ↦ h₂.2 j (lt_of_lt_of_le hj hk)⟩)
  · exact bitFlipPMF_nonneg h0 h1 y
  · exact le_rfl

/-- Updating coordinate $\sigma(k)$ does not change the prefix-and-syndrome probability of length
$k$. -/
theorem bitFlipPrefixSyndromeProb_update_eq (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2)
    (b : ZMod 2) :
    bitFlipPrefixSyndromeProb H1 p sx σ k.val (Function.update x (σ k) b) =
      bitFlipPrefixSyndromeProb H1 p sx σ k.val x := by
  rw [bitFlipPrefixSyndromeProb_def, bitFlipPrefixSyndromeProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff :
      (∀ j : Fin n, j.val < k.val → y (σ j) = Function.update x (σ k) b (σ j)) ↔
        ∀ j : Fin n, j.val < k.val → y (σ j) = x (σ j) := by
    refine forall₂_congr fun j hj ↦ ?_
    have hne : σ j ≠ σ k := fun h ↦ Nat.ne_of_lt hj (congrArg Fin.val (σ.injective h))
    simp [Function.update_of_ne hne]
  simp only [hiff]

/-- Summing `bitFlipPrefixSyndromeProb` at length $k + 1$ over the two bit assignments
$b \in \{0, 1\}$ at coordinate $\sigma(k)$ recovers the prefix probability at length $k$. -/
theorem bitFlipPrefixSyndromeProb_sum_update (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2) :
    bitFlipPrefixSyndromeProb H1 p sx σ (k.val + 1) (Function.update x (σ k) 0) +
      bitFlipPrefixSyndromeProb H1 p sx σ (k.val + 1) (Function.update x (σ k) 1) =
      bitFlipPrefixSyndromeProb H1 p sx σ k.val x := by
  simp only [bitFlipPrefixSyndromeProb_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpred : ∀ b : ZMod 2,
      (∀ j : Fin n, j.val < k.val + 1 → y (σ j) = Function.update x (σ k) b (σ j)) ↔
        (∀ j : Fin n, j.val < k.val → y (σ j) = x (σ j)) ∧ y (σ k) = b := by
    intro b
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hne : σ j ≠ σ k := fun h' ↦ Nat.ne_of_lt hj (congrArg Fin.val (σ.injective h'))
        simpa [Function.update_of_ne hne] using h j (Nat.lt_succ_of_lt hj)
      · simpa using h k (Nat.lt_succ_self k.val)
    · rintro ⟨hprev, hk⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hne : σ j ≠ σ k := fun h' ↦ Nat.ne_of_lt hlt (congrArg Fin.val (σ.injective h'))
        rw [Function.update_of_ne hne]
        exact hprev j hlt
      · have hjk : j = k := Fin.ext heq
        subst hjk
        simpa using hk
  simp only [hpred 0, hpred 1]
  by_cases hbase : classicalSyndrome H1 y = sx ∧ ∀ j : Fin n, j.val < k.val → y (σ j) = x (σ j)
  · rcases zmod2_eq_zero_or_one (y (σ k)) with hb | hb <;>
      simp [hbase.1, hb]
  · have hnot0 : ¬ (classicalSyndrome H1 y = sx ∧
        (∀ j : Fin n, j.val < k.val → y (σ j) = x (σ j)) ∧ y (σ k) = 0) :=
      fun h ↦ hbase ⟨h.1, h.2.1⟩
    have hnot1 : ¬ (classicalSyndrome H1 y = sx ∧
        (∀ j : Fin n, j.val < k.val → y (σ j) = x (σ j)) ∧ y (σ k) = 1) :=
      fun h ↦ hbase ⟨h.1, h.2.1⟩
    simp only [hbase, hnot0, hnot1, ↓reduceIte, add_zero]

/-- Normalized prefix marginal of the posterior equals the ratio of `bitFlipPrefixSyndromeProb`
to `bitFlipSyndromeProb`. -/
theorem bitFlipPrefixSyndromeProb_div_syndromeProb (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n → ZMod 2) :
    bitFlipPrefixSyndromeProb H1 p sx σ k x / bitFlipSyndromeProb H1 p sx =
      ∑ y : Fin n → ZMod 2,
        if ∀ j : Fin n, j.val < k → y (σ j) = x (σ j)
        then bitFlipPosterior H1 p sx y else 0 := by
  rw [bitFlipPrefixSyndromeProb_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [bitFlipPosterior_def]
  split_ifs <;> simp_all

/-- Conditional bit marginal
$\Pr(X_{\sigma(k)} = x_{\sigma(k)} \mid X_{\sigma(<k)} = x_{\sigma(<k)}, S_x = s_x)$
at step $k \in \mathrm{Fin}\,n$ along coordinate sampling order $\sigma \in S_n$. -/
def bitFlipPrefixCondMarginal (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2) : ℝ :=
  bitFlipPrefixSyndromeProb H1 p sx σ (k.val + 1) x /
    bitFlipPrefixSyndromeProb H1 p sx σ k.val x

/-- Definitional expansion of `bitFlipPrefixCondMarginal`. -/
theorem bitFlipPrefixCondMarginal_def (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2) :
    bitFlipPrefixCondMarginal H1 p sx σ k x =
      bitFlipPrefixSyndromeProb H1 p sx σ (k.val + 1) x /
        bitFlipPrefixSyndromeProb H1 p sx σ k.val x := by rfl

/-- At the initial step $k = 0$, `bitFlipPrefixCondMarginal` equals the single-bit conditional
marginal $\Pr(X_{\sigma(0)} = x_{\sigma(0)} \mid S_x = s_x)$. -/
theorem bitFlipPrefixCondMarginal_zero (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) (x : Fin n → ZMod 2) :
    bitFlipPrefixCondMarginal H1 p sx σ ⟨0, hn⟩ x =
      bitFlipPrefixSyndromeProb H1 p sx σ 1 x / bitFlipSyndromeProb H1 p sx := by
  simp [bitFlipPrefixCondMarginal_def]

/-- For $0 \le p \le 1$, `bitFlipPrefixCondMarginal` is nonnegative. -/
theorem bitFlipPrefixCondMarginal_nonneg (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (sx : Fin m → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2) :
    0 ≤ bitFlipPrefixCondMarginal H1 p sx σ k x := by
  rw [bitFlipPrefixCondMarginal_def]
  exact div_nonneg (bitFlipPrefixSyndromeProb_nonneg H1 h0 h1 sx σ (k.val + 1) x)
    (bitFlipPrefixSyndromeProb_nonneg H1 h0 h1 sx σ k.val x)

/-- For $0 \le p \le 1$, `bitFlipPrefixCondMarginal` is at most $1$. -/
theorem bitFlipPrefixCondMarginal_le_one (H1 : Matrix (Fin m) (Fin n) (ZMod 2))
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (sx : Fin m → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2) :
    bitFlipPrefixCondMarginal H1 p sx σ k x ≤ 1 := by
  rw [bitFlipPrefixCondMarginal_def]
  exact div_le_one_of_le₀
    (bitFlipPrefixSyndromeProb_le_of_le H1 h0 h1 sx σ (Nat.le_succ k.val) x)
    (bitFlipPrefixSyndromeProb_nonneg H1 h0 h1 sx σ k.val x)

/-- Whenever the conditioning prefix-and-syndrome event has positive probability, the two
conditional marginal probabilities for $X_{\sigma(k)} \in \{0, 1\}$ sum to $1$. -/
theorem bitFlipPrefixCondMarginal_sum_two (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2)
    (hpos : 0 < bitFlipPrefixSyndromeProb H1 p sx σ k.val x) :
    bitFlipPrefixCondMarginal H1 p sx σ k (Function.update x (σ k) 0) +
      bitFlipPrefixCondMarginal H1 p sx σ k (Function.update x (σ k) 1) = 1 := by
  simp only [bitFlipPrefixCondMarginal_def, bitFlipPrefixSyndromeProb_update_eq]
  rw [← add_div, bitFlipPrefixSyndromeProb_sum_update, div_self hpos.ne']

/-- Equivalent `Finset.univ` sum form of `bitFlipPrefixCondMarginal_sum_two` over `ZMod 2`. -/
theorem sum_bitFlipPrefixCondMarginal_update (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) (p : ℝ)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (k : Fin n) (x : Fin n → ZMod 2)
    (hpos : 0 < bitFlipPrefixSyndromeProb H1 p sx σ k.val x) :
    ∑ b : ZMod 2, bitFlipPrefixCondMarginal H1 p sx σ k (Function.update x (σ k) b) = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  exact bitFlipPrefixCondMarginal_sum_two H1 p sx σ k x hpos

private lemma bitFlipPrefixSyndromeProb_zero_mul_prod_lt
    (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (sx : Fin m → ZMod 2) (σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    ∀ t : ℕ, t ≤ n →
      bitFlipPrefixSyndromeProb H1 p sx σ 0 x *
        (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < t),
          bitFlipPrefixCondMarginal H1 p sx σ k x) =
        bitFlipPrefixSyndromeProb H1 p sx σ t x
  | 0, _ => by simp
  | t + 1, ht1 => by
    have ht : t < n := Nat.lt_of_succ_le ht1
    let k₀ : Fin n := ⟨t, ht⟩
    have hfilter :
        Finset.univ.filter (fun k : Fin n ↦ k.val < t + 1) =
          insert k₀ (Finset.univ.filter (fun k : Fin n ↦ k.val < t)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
        Fin.ext_iff, k₀]
      omega
    have hk₀ : k₀ ∉ Finset.univ.filter (fun k : Fin n ↦ k.val < t) := by
      simp [k₀]
    rw [hfilter, Finset.prod_insert hk₀, ← mul_assoc,
      mul_comm (bitFlipPrefixSyndromeProb H1 p sx σ 0 x)
        (bitFlipPrefixCondMarginal H1 p sx σ k₀ x),
      mul_assoc,
      bitFlipPrefixSyndromeProb_zero_mul_prod_lt H1 h0 h1 sx σ x t (Nat.le_of_lt ht)]
    change bitFlipPrefixCondMarginal H1 p sx σ k₀ x *
      bitFlipPrefixSyndromeProb H1 p sx σ k₀.val x =
      bitFlipPrefixSyndromeProb H1 p sx σ (k₀.val + 1) x
    rw [bitFlipPrefixCondMarginal_def]
    by_cases hp : bitFlipPrefixSyndromeProb H1 p sx σ k₀.val x = 0
    · have hle := bitFlipPrefixSyndromeProb_le_of_le H1 h0 h1 sx σ (Nat.le_succ k₀.val) x
      have hnn := bitFlipPrefixSyndromeProb_nonneg H1 h0 h1 sx σ (k₀.val + 1) x
      have hp1 : bitFlipPrefixSyndromeProb H1 p sx σ (k₀.val + 1) x = 0 := by linarith
      simp [hp, hp1]
    · exact div_mul_cancel₀ _ hp

/-- Arbitrary-order chain-rule factorization for any vector $x \in \mathbb{F}_2^n$ when
$0 \le p \le 1$ and $\Pr(S_x = s_x) > 0$. -/
theorem bitFlipPosterior_eq_prod_prefixCondMarginal_perm_of_pos
    (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {sx : Fin m → ZMod 2} (hpos : 0 < bitFlipSyndromeProb H1 p sx)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    bitFlipPosterior H1 p sx x =
      ∏ k : Fin n, bitFlipPrefixCondMarginal H1 p sx σ k x := by
  have hstep := bitFlipPrefixSyndromeProb_zero_mul_prod_lt H1 h0 h1 sx σ x n le_rfl
  have huniv : Finset.univ.filter (fun k : Fin n ↦ k.val < n) = Finset.univ := by
    ext k
    simp
  rw [huniv, bitFlipPrefixSyndromeProb_zero, bitFlipPrefixSyndromeProb_self] at hstep
  have hdiv :
      (∏ k : Fin n, bitFlipPrefixCondMarginal H1 p sx σ k x) =
        (if classicalSyndrome H1 x = sx then bitFlipPMF p x else 0) /
          bitFlipSyndromeProb H1 p sx := by
    rw [eq_div_iff hpos.ne', mul_comm]
    exact hstep
  rw [hdiv, bitFlipPosterior_def]
  split_ifs <;> simp

/-- Exact chain rule for sequential marginal sampling along any coordinate permutation
$\sigma \in S_n$: for every $x$ with $H_1 x = s_x$ and $0 < p < 1$,
$$\Pr(X = x \mid S_x = s_x) =
\prod_{k \in \mathrm{Fin}\,n}
\Pr(X_{\sigma(k)} = x_{\sigma(k)} \mid X_{\sigma(<k)} = x_{\sigma(<k)}, S_x = s_x).$$ -/
theorem bitFlipPosterior_eq_prod_prefixCondMarginal_perm
    (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {sx : Fin m → ZMod 2} (σ : Equiv.Perm (Fin n)) {x : Fin n → ZMod 2}
    (hx : classicalSyndrome H1 x = sx) :
    bitFlipPosterior H1 p sx x =
      ∏ k : Fin n, bitFlipPrefixCondMarginal H1 p sx σ k x :=
  bitFlipPosterior_eq_prod_prefixCondMarginal_perm_of_pos H1 h0.le h1.le
    (bitFlipSyndromeProb_pos H1 h0 h1 ⟨x, hx⟩) σ x

/-- Exact chain rule for sequential marginal sampling in the natural coordinate order
$\sigma = \mathrm{Equiv.refl}\,(\mathrm{Fin}\,n)$: for every $x$ with $H_1 x = s_x$ and
$0 < p < 1$,
$$\Pr(X = x \mid S_x = s_x) =
\prod_{k \in \mathrm{Fin}\,n}
\Pr(X_k = x_k \mid X_{<k} = x_{<k}, S_x = s_x).$$ -/
theorem bitFlipPosterior_eq_prod_prefixCondMarginal
    (H1 : Matrix (Fin m) (Fin n) (ZMod 2)) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {sx : Fin m → ZMod 2} {x : Fin n → ZMod 2} (hx : classicalSyndrome H1 x = sx) :
    bitFlipPosterior H1 p sx x =
      ∏ k : Fin n, bitFlipPrefixCondMarginal H1 p sx (Equiv.refl (Fin n)) k x :=
  bitFlipPosterior_eq_prod_prefixCondMarginal_perm H1 h0 h1 (Equiv.refl (Fin n)) hx

end SequentialMarginalSampling

/-! ### 3. Concrete Non-Vacuity Witness on a 3-Bit Single-Parity-Check Code -/

section ConcreteWitness

/-- Non-vacuity witness on the 3-bit single-parity-check matrix $H_1 = [1, 1, 1]$ with
$p = 1/4$ and syndrome $s_x = [1]$: the weight-1 error $[1, 0, 0]$ maximizes the posterior over
$\mathbb{F}_2^3$ and satisfies the chain-rule factorization. -/
theorem bitFlipChannel_nonvacuity_witness :
    let H1 : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 1]]
    let sx : Fin 1 → ZMod 2 := ![1]
    let xHat : Fin 3 → ZMod 2 := ![1, 0, 0]
    xHat ∈ syndromeCoset H1 sx ∧
      0 < bitFlipSyndromeProb H1 (1 / 4) sx ∧
      (∀ x : Fin 3 → ZMod 2,
        bitFlipPosterior H1 (1 / 4) sx x ≤ bitFlipPosterior H1 (1 / 4) sx xHat) ∧
      bitFlipPosterior H1 (1 / 4) sx xHat =
        ∏ k : Fin 3, bitFlipPrefixCondMarginal H1 (1 / 4) sx (Equiv.refl (Fin 3)) k xHat := by
  intro H1 sx xHat
  have hsyn : classicalSyndrome H1 xHat = sx := by
    rw [classicalSyndrome_def]
    decide
  have hmem : xHat ∈ syndromeCoset H1 sx := (mem_syndromeCoset_iff H1 sx xHat).mpr hsyn
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hhalf : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 4 : ℝ) < 1 := by norm_num
  refine ⟨hmem, bitFlipSyndromeProb_pos H1 h0 h1 ⟨xHat, hsyn⟩, ?_,
    bitFlipPosterior_eq_prod_prefixCondMarginal H1 h0 h1 hsyn⟩
  rw [forall_bitFlipPosterior_le_iff_forall_hammingNorm_le H1 h0 hhalf ⟨xHat, hmem⟩ xHat]
  refine ⟨hmem, fun x hx ↦ ?_⟩
  have hxsyn : classicalSyndrome H1 x = sx := (mem_syndromeCoset_iff H1 sx x).mp hx
  have hxne : x ≠ 0 := by
    intro hzero
    rw [hzero, classicalSyndrome_zero] at hxsyn
    exact absurd (congrFun hxsyn 0) (by decide)
  have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hxne
  have hwt : hammingNorm xHat = 1 := by decide
  omega

end ConcreteWitness

end Papers.arxiv_2312_10950
end
end
