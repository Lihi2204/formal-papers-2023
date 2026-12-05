module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewoo Park, Chenghao Quan, Hyungon Moon,
   Jongeun Lee, "Hyperdimensional Computing as a Rescue for Efficient Privacy-Preserving Machine
   Learning-as-a-Service", arXiv:2310.06840, https://arxiv.org/abs/2310.06840. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06840.HDC
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.ZMod.ValMinAbs

import TauCeti.Data.ZMod.ValMinAbs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS Polynomial Algebra, Modulus Chains, Rescale Skipping, and Fixed-Point Quantization

This module formalizes:
* The CKKS / Ring-LWE polynomial ciphertext algebra `(c₀, c₁)` over the negacyclic quotient
  ring `(ZMod Q)[X] / (X^N + 1)` using `Cslib.Negacyclic` and `Cslib.Crypto.negacyclicEquiv`
  (Section III.B, `main.tex:268–270`),
* CKKS modulus-chain parameters and Table II configurations (Tables I–II, `main.tex:249–309`),
* Rescale skipping and universal scale-factor invariance under no-overflow modular decryption
  (Section IV.C, `main.tex:462–470`), and
* Fixed-point quantization `x ↦ ⌊2^Δ · x⌉`, its inner-product approximation bound, and
  end-to-end quantized rescale-skipped modular classification correctness
  (Section IV.D, `main.tex:478–485`).

## Main definitions

* `CkksCiphertext`, `ckksDecrypt`, `ckksAdd`, `ckksPtMul`, `ckksSum`: polynomial-pair RLWE/CKKS
  ciphertexts over `Cslib.Negacyclic (ZMod Q) N`.
* `CkksModulusChain`, `table2LogN11`..`table2LogN14`: CKKS parameter configurations from Table II.
* `quantizeInt`, `dequantize`, `quantizeReal`, `quantizeHypervector`, `quantizedIntDotProduct`:
  fixed-point quantization and unrescaled integer dot products (`main.tex:480`).

## Main results

* `ckksDecrypt_add`, `ckksDecrypt_ptMul`, `ckksDecrypt_sum_ptMul_noise`, and
  `ckksDecrypt_negacyclicEquiv`: exact algebraic homomorphic decryption in `Negacyclic (ZMod Q) N`
  and `AdjoinRoot (X ^ N + 1)`.
* `table2_all_support_rescaleSkippedHeHdc`: all Table II configurations satisfy length-2 chain,
  multiplicative depth 1, and security bit-budget constraints.
* `rescaleSkip_noiseless_preserves_classification` and `rescaleSkip_noisy_preserves_unique_argmax`:
  universal scale-factor invariance and margin-based noise tolerance (`main.tex:469–470`).
* `abs_quantizeReal_sub_le`, `norm_quantizeHypervector_sub_le`, `abs_inner_quantized_sub_le`,
  and `quantized_rescaleSkip_modular_preserves_argmax`: quantization bounds and end-to-end
  modular decoding accuracy under no-overflow and margin hypotheses (`main.tex:469, 480`).
-/

public section

namespace Papers.arxiv_2310_06840

/-! ### CKKS Polynomial-Pair Ciphertext Algebra over `Cslib.Negacyclic` -/

/-- A CKKS ciphertext as a pair of degree-`N` polynomials `(c₀, c₁)` over `ZMod Q` modulo
`X ^ N + 1`, represented via `Cslib.Negacyclic (ZMod Q) N` (`main.tex:269`). -/
abbrev CkksCiphertext (N Q : ℕ) : Type :=
  Cslib.Negacyclic (ZMod Q) N × Cslib.Negacyclic (ZMod Q) N

/-- Linear RLWE/CKKS decryption `Dec_s(c₀, c₁) = c₀ + c₁ · s` in `Negacyclic (ZMod Q) N`. -/
def ckksDecrypt {N Q : ℕ} (s : Cslib.Negacyclic (ZMod Q) N) (ct : CkksCiphertext N Q) :
    Cslib.Negacyclic (ZMod Q) N :=
  ct.1 + ct.2 * s

/-- Pair evaluation formula for `ckksDecrypt`. -/
@[simp]
theorem ckksDecrypt_mk {N Q : ℕ} (s c₀ c₁ : Cslib.Negacyclic (ZMod Q) N) :
    ckksDecrypt s (c₀, c₁) = c₀ + c₁ * s := by
  rfl

/-- Homomorphic ciphertext-ciphertext addition `(c₀, c₁) + (c₀', c₁')`. -/
def ckksAdd {N Q : ℕ} (ct₁ ct₂ : CkksCiphertext N Q) : CkksCiphertext N Q :=
  (ct₁.1 + ct₂.1, ct₁.2 + ct₂.2)

/-- Homomorphic ciphertext-plaintext multiplication `pt · (c₀, c₁) = (pt · c₀, pt · c₁)`
(`main.tex:388, 469`), which keeps ciphertext length 2 without relinearization. -/
def ckksPtMul {N Q : ℕ} (pt : Cslib.Negacyclic (ZMod Q) N) (ct : CkksCiphertext N Q) :
    CkksCiphertext N Q :=
  (pt * ct.1, pt * ct.2)

/-- First component of `ckksPtMul`. -/
@[simp]
theorem ckksPtMul_fst {N Q : ℕ} (pt : Cslib.Negacyclic (ZMod Q) N) (ct : CkksCiphertext N Q) :
    (ckksPtMul pt ct).1 = pt * ct.1 := by
  rfl

/-- Second component of `ckksPtMul`. -/
@[simp]
theorem ckksPtMul_snd {N Q : ℕ} (pt : Cslib.Negacyclic (ZMod Q) N) (ct : CkksCiphertext N Q) :
    (ckksPtMul pt ct).2 = pt * ct.2 := by
  rfl

/-- Homomorphic finite sum of CKKS ciphertexts. -/
def ckksSum {N Q : ℕ} {ι : Type*} (S : Finset ι) (f : ι → CkksCiphertext N Q) :
    CkksCiphertext N Q :=
  (∑ j ∈ S, (f j).1, ∑ j ∈ S, (f j).2)

/-- Decryption is additive under `ckksAdd`. -/
theorem ckksDecrypt_add {N Q : ℕ} (s : Cslib.Negacyclic (ZMod Q) N)
    (ct₁ ct₂ : CkksCiphertext N Q) :
    ckksDecrypt s (ckksAdd ct₁ ct₂) = ckksDecrypt s ct₁ + ckksDecrypt s ct₂ := by
  unfold ckksDecrypt ckksAdd
  ring

/-- Decryption is multiplicative under `ckksPtMul`. -/
theorem ckksDecrypt_ptMul {N Q : ℕ} (s pt : Cslib.Negacyclic (ZMod Q) N)
    (ct : CkksCiphertext N Q) :
    ckksDecrypt s (ckksPtMul pt ct) = pt * ckksDecrypt s ct := by
  unfold ckksDecrypt ckksPtMul
  ring

/-- Decryption commutes with finite ciphertext sums. -/
theorem ckksDecrypt_sum {N Q : ℕ} {ι : Type*} (s : Cslib.Negacyclic (ZMod Q) N)
    (S : Finset ι) (f : ι → CkksCiphertext N Q) :
    ckksDecrypt s (ckksSum S f) = ∑ j ∈ S, ckksDecrypt s (f j) := by
  unfold ckksDecrypt ckksSum
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]

/-- **Multi-ciphertext chunked homomorphic inner product with additive noise**
(`main.tex:282, 445, 469`): if each query chunk ciphertext `ct j` decrypts to `m j + e j`, then
the sum of ciphertext-plaintext products `∑ j, p j · ct j` decrypts exactly to
`(∑ j, p j · m j) + (∑ j, p j · e j)`. -/
theorem ckksDecrypt_sum_ptMul_noise {N Q : ℕ} {ι : Type*} (s : Cslib.Negacyclic (ZMod Q) N)
    (S : Finset ι) (p m e : ι → Cslib.Negacyclic (ZMod Q) N) (ct : ι → CkksCiphertext N Q)
    (hdec : ∀ j ∈ S, ckksDecrypt s (ct j) = m j + e j) :
    ckksDecrypt s (ckksSum S fun j ↦ ckksPtMul (p j) (ct j)) =
      (∑ j ∈ S, p j * m j) + (∑ j ∈ S, p j * e j) := by
  rw [ckksDecrypt_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ckksDecrypt_ptMul, hdec j hj, mul_add]

/-- Polynomial-ring isomorphism view: under `Cslib.Crypto.negacyclicEquiv`
(`Negacyclic (ZMod Q) N ≃ₐ[ZMod Q] AdjoinRoot (X^N + 1)`), `ckksDecrypt` corresponds to
`c₀(X) + c₁(X) · s(X) mod (X^N + 1)` (`main.tex:269`). -/
theorem ckksDecrypt_negacyclicEquiv {N Q : ℕ} [Nontrivial (ZMod Q)] (hN : N ≠ 0)
    (s : Cslib.Negacyclic (ZMod Q) N) (ct : CkksCiphertext N Q) :
    Cslib.Crypto.negacyclicEquiv hN (ckksDecrypt s ct) =
      Cslib.Crypto.negacyclicEquiv hN ct.1 +
        Cslib.Crypto.negacyclicEquiv hN ct.2 * Cslib.Crypto.negacyclicEquiv hN s := by
  unfold ckksDecrypt
  rw [map_add, map_mul]

/-! ### CKKS Modulus Chain Parameters (Tables I–II, `main.tex:249–309, 470`) -/

/-- A CKKS parameter configuration specifying `log₂ N`, the 128-bit security bit-budget
`log₂ q`, and the modulus chain bit-widths `(log₂ Q_i)` (Tables I–II, `main.tex:249–309`). -/
@[ext]
structure CkksModulusChain where
  /-- Base-2 logarithm of the polynomial ring degree `N = 2 ^ log2N`. -/
  log2N : ℕ
  /-- Upper bound on `∑ log₂ Q_i` for the target security level (`log₂ q`). -/
  log2qBudget : ℕ
  /-- Bit-widths `(log₂ Q_1, ..., log₂ Q_l)` of the modulus chain `Q`. -/
  modulusBits : List ℕ
  deriving DecidableEq

/-- Polynomial degree `N = 2 ^ log2N` (`main.tex:252`). -/
def CkksModulusChain.polyDegree (p : CkksModulusChain) : ℕ :=
  2 ^ p.log2N

/-- Number of plaintext slots `N / 2 = 2 ^ (log2N - 1)` (`main.tex:269`). -/
def CkksModulusChain.slotCount (p : CkksModulusChain) : ℕ :=
  2 ^ (p.log2N - 1)

/-- Total modulus chain bit-width `∑_i log₂ Q_i` (`main.tex:293`). -/
def CkksModulusChain.totalModulusBits (p : CkksModulusChain) : ℕ :=
  p.modulusBits.sum

/-- Supported multiplicative depth equals the length of the modulus chain minus one
(`main.tex:283`). -/
def CkksModulusChain.supportedMultDepth (p : CkksModulusChain) : ℕ :=
  p.modulusBits.length - 1

/-- Whether the modulus chain bit-width sum stays within the security budget `log₂ q`
(`main.tex:293, 470`). -/
def CkksModulusChain.FitsSecurityBudget (p : CkksModulusChain) : Prop :=
  p.totalModulusBits ≤ p.log2qBudget

/-- Whether a CKKS configuration supports rescale-skipped HE-HDC (a chain of at least two
moduli, multiplicative depth at least 1, within the security budget; `main.tex:470`). -/
def CkksModulusChain.SupportsRescaleSkippedHeHdc (p : CkksModulusChain) : Prop :=
  2 ≤ p.modulusBits.length ∧ 1 ≤ p.supportedMultDepth ∧ p.FitsSecurityBudget

/-- When `log2N ≥ 1`, the polynomial degree is twice the slot count (`N = 2 · (N / 2)`). -/
theorem CkksModulusChain.polyDegree_eq_two_mul_slotCount (p : CkksModulusChain)
    (h : 1 ≤ p.log2N) :
    p.polyDegree = 2 * p.slotCount := by
  unfold polyDegree slotCount
  conv_lhs => rw [← Nat.sub_add_cancel h]
  rw [Nat.pow_succ, mul_comm]

/-- Table II Row 1 (`main.tex:303`): 128-bit security, `log₂ N = 11` (`N = 2048`), `log₂ q = 54`,
`Q = (27, 27)`. -/
def table2LogN11 : CkksModulusChain := ⟨11, 54, [27, 27]⟩

/-- Table II Row 2 (`main.tex:304`): 128-bit security, `log₂ N = 12` (`N = 4096`), `log₂ q = 109`,
`Q = (54, 54)`. -/
def table2LogN12 : CkksModulusChain := ⟨12, 109, [54, 54]⟩

/-- Table II Row 3 (`main.tex:305`): 128-bit security, `log₂ N = 13` (`N = 8192`), `log₂ q = 218`,
`Q = (60, 60)`. -/
def table2LogN13 : CkksModulusChain := ⟨13, 218, [60, 60]⟩

/-- Table II Row 4 (`main.tex:306`): 128-bit security, `log₂ N = 14` (`N = 16384`), `log₂ q = 438`,
`Q = (60, 60)`. -/
def table2LogN14 : CkksModulusChain := ⟨14, 438, [60, 60]⟩

/-- All four Table II parameter rows (`main.tex:303–306`) use a minimal length-2 modulus chain,
support multiplicative depth 1, and respect the 128-bit security bit budget. -/
theorem table2_all_support_rescaleSkippedHeHdc :
    table2LogN11.SupportsRescaleSkippedHeHdc ∧
      table2LogN12.SupportsRescaleSkippedHeHdc ∧
      table2LogN13.SupportsRescaleSkippedHeHdc ∧
      table2LogN14.SupportsRescaleSkippedHeHdc := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [CkksModulusChain.supportedMultDepth, CkksModulusChain.FitsSecurityBudget,
      CkksModulusChain.totalModulusBits, table2LogN11, table2LogN12, table2LogN13, table2LogN14]

/-- Concrete degree and modulus-chain verification for Table II Rows 1–2 (`main.tex:303–304`),
recording that `log₂ q = 54` with `(27, 27)` belongs to `N = 2048` (`table2LogN11`), whereas
`N = 4096` (`table2LogN12`) has `log₂ q = 109` with `(54, 54)` (cf. `main.tex:480, 552`). -/
theorem table2_row1_row2_degrees :
    table2LogN11.polyDegree = 2048 ∧ table2LogN11.totalModulusBits = 54 ∧
      table2LogN12.polyDegree = 4096 ∧ table2LogN12.totalModulusBits = 108 ∧
      table2LogN12.log2qBudget = 109 := by
  simp [CkksModulusChain.polyDegree, CkksModulusChain.totalModulusBits,
    table2LogN11, table2LogN12]

/-! ### Rescale Skipping, Universal Scale-Factor Invariance, and No-Overflow Decoding -/

/-- **Rescale skipping (weak order)** (Section IV.C, `main.tex:469`): multiplying every class
score by the same positive scale factor `Δq * Δc > 0` preserves all pairwise comparisons of
cosine similarities. -/
theorem rescaleSkip_noiseless_le_iff {D : ℕ} {Δq Δc : ℝ} (hΔq : 0 < Δq) (hΔc : 0 < Δc)
    {hq c₁ c₂ : Hypervector D} (hhq : hq ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    cosineSimilarity hq c₁ ≤ cosineSimilarity hq c₂ ↔
      (Δq * Δc) * inner ℝ hq (normalizeHypervector c₁) ≤
        (Δq * Δc) * inner ℝ hq (normalizeHypervector c₂) := by
  rw [cosineSimilarity_le_iff_normalized_inner_le hhq hc₁ hc₂,
    mul_le_mul_iff_right₀ (mul_pos hΔq hΔc)]

/-- **Rescale skipping (strict order)** (Section IV.C, `main.tex:469`). -/
theorem rescaleSkip_noiseless_lt_iff {D : ℕ} {Δq Δc : ℝ} (hΔq : 0 < Δq) (hΔc : 0 < Δc)
    {hq c₁ c₂ : Hypervector D} (hhq : hq ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    cosineSimilarity hq c₁ < cosineSimilarity hq c₂ ↔
      (Δq * Δc) * inner ℝ hq (normalizeHypervector c₁) <
        (Δq * Δc) * inner ℝ hq (normalizeHypervector c₂) := by
  rw [cosineSimilarity_lt_iff_normalized_inner_lt hhq hc₁ hc₂,
    mul_lt_mul_iff_right₀ (mul_pos hΔq hΔc)]

/-- **Rescale skipping preserves classification** (Section IV.C, `main.tex:469`): omitting
rescaling after the single ciphertext-plaintext multiplication leaves the argmax class label
unchanged in the noiseless no-overflow regime. -/
theorem rescaleSkip_noiseless_preserves_classification {D L : ℕ} [NeZero L]
    {Δq Δc : ℝ} (hΔq : 0 < Δq) (hΔc : 0 < Δc)
    {hq : Hypervector D} {C : Fin L → Hypervector D}
    (hhq : hq ≠ 0) (hC : ∀ l, C l ≠ 0) :
    classifyByScores (fun l ↦ (Δq * Δc) * inner ℝ hq (normalizeHypervector (C l))) =
      classifyByScores (fun l ↦ cosineSimilarity hq (C l)) :=
  classifyByScores_congr_lt fun l₁ l₂ ↦
    (rescaleSkip_noiseless_lt_iff hΔq hΔc hhq (hC l₁) (hC l₂)).symm

/-- **Margin robustness of rescale-skipped noisy CKKS scores** (`main.tex:469`): if `lStar`
beats every other class in normalized inner product by margin `γ > 0`, and every class's
additive decryption/approximation noise satisfies `|noise l| < Δq * Δc * γ / 2`, then
rescale-skipped noisy inference still predicts `lStar`. -/
theorem rescaleSkip_noisy_preserves_unique_argmax {D L : ℕ} [NeZero L]
    {Δq Δc γ : ℝ} (hΔq : 0 < Δq) (hΔc : 0 < Δc)
    {hq : Hypervector D} {C : Fin L → Hypervector D} {lStar : Fin L}
    (hmargin : ∀ l, l ≠ lStar →
      inner ℝ hq (normalizeHypervector (C l)) + γ ≤
        inner ℝ hq (normalizeHypervector (C lStar)))
    {noise : Fin L → ℝ} (hnoise : ∀ l, |noise l| < Δq * Δc * γ / 2) :
    classifyByScores
        (fun l ↦ (Δq * Δc) * inner ℝ hq (normalizeHypervector (C l)) + noise l) = lStar := by
  apply classifyByScores_eq_of_strict_max
  intro l hne
  have hΔ : 0 < Δq * Δc := mul_pos hΔq hΔc
  have hm := hmargin l hne
  have hscaled : (Δq * Δc) * inner ℝ hq (normalizeHypervector (C l)) + Δq * Δc * γ ≤
      (Δq * Δc) * inner ℝ hq (normalizeHypervector (C lStar)) := by
    nlinarith
  have hn₁ := (abs_lt.mp (hnoise l)).2
  have hn₂ := (abs_lt.mp (hnoise lStar)).1
  linarith

private theorem centeredDecode_eq_of_no_overflow {Q : ℕ} {z : ℤ} (hno : 2 * z.natAbs < Q) :
    (((z : ZMod Q).valMinAbs : ℤ) : ℝ) = (z : ℝ) := by
  rw [TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hno]

/-! ### Fixed-Point Quantization and End-to-End Modular Classification (`main.tex:478–485`) -/

/-- Fixed-point integer quantization `⌊2 ^ scaleBits · x⌉` (`main.tex:480`). -/
noncomputable def quantizeInt (scaleBits : ℕ) (x : ℝ) : ℤ :=
  round ((2 : ℝ) ^ scaleBits * x)

/-- Dequantization dividing by `2 ^ scaleBits`. -/
noncomputable def dequantize (scaleBits : ℕ) (z : ℤ) : ℝ :=
  (z : ℝ) / (2 : ℝ) ^ scaleBits

/-- Real-valued fixed-point quantization `⌊2 ^ scaleBits · x⌉ / 2 ^ scaleBits`. -/
noncomputable def quantizeReal (scaleBits : ℕ) (x : ℝ) : ℝ :=
  dequantize scaleBits (quantizeInt scaleBits x)

/-- Coordinatewise fixed-point quantization of a `D`-dimensional hypervector (`main.tex:480`). -/
noncomputable def quantizeHypervector {D : ℕ} (scaleBits : ℕ) (v : Hypervector D) :
    Hypervector D :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm fun i ↦ quantizeReal scaleBits (v.ofLp i)

/-- Coordinate formula for `quantizeHypervector`. -/
@[simp]
theorem quantizeHypervector_apply {D : ℕ} (scaleBits : ℕ) (v : Hypervector D) (i : Fin D) :
    (quantizeHypervector scaleBits v).ofLp i = quantizeReal scaleBits (v.ofLp i) := by
  rfl

/-- Unrescaled integer dot product of fixed-point quantized query and class hypervectors
(`main.tex:469, 480`). -/
noncomputable def quantizedIntDotProduct {D : ℕ} (sq sc : ℕ) (h c : Hypervector D) : ℤ :=
  ∑ i : Fin D, quantizeInt sq (h.ofLp i) * quantizeInt sc (c.ofLp i)

/-- **Unrescaled integer dot product scaling law** (`main.tex:469, 480`): the integer dot
product of `sq`-bit and `sc`-bit quantized hypervectors equals
`(2 ^ sq * 2 ^ sc) * ⟪quantize(h), quantize(c)⟫`. -/
theorem quantizedIntDotProduct_cast_eq {D : ℕ} (sq sc : ℕ) (h c : Hypervector D) :
    (quantizedIntDotProduct sq sc h c : ℝ) =
      ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
        inner ℝ (quantizeHypervector sq h) (quantizeHypervector sc c) := by
  unfold quantizedIntDotProduct
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [star_trivial, quantizeHypervector_apply, quantizeReal, dequantize]
  have hq_ne : (2 : ℝ) ^ sq ≠ 0 := by positivity
  have hc_ne : (2 : ℝ) ^ sc ≠ 0 := by positivity
  field_simp

/-- Scalar rounding error bound: `|quantizeReal s x - x| ≤ 1 / (2 * 2 ^ s)`. -/
theorem abs_quantizeReal_sub_le (s : ℕ) (x : ℝ) :
    |quantizeReal s x - x| ≤ 1 / (2 * (2 : ℝ) ^ s) := by
  unfold quantizeReal dequantize quantizeInt
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hround : |(2 : ℝ) ^ s * x - (round ((2 : ℝ) ^ s * x) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round ((2 : ℝ) ^ s * x)
  have hrew : (round ((2 : ℝ) ^ s * x) : ℝ) / (2 : ℝ) ^ s - x =
      -((2 : ℝ) ^ s * x - (round ((2 : ℝ) ^ s * x) : ℝ)) / (2 : ℝ) ^ s := by
    field_simp
    ring
  rw [hrew, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |(2 : ℝ) ^ s * x - (round ((2 : ℝ) ^ s * x) : ℝ)| ≤ 1 / 2 := hround
    _ = 1 / (2 * (2 : ℝ) ^ s) * (2 : ℝ) ^ s := by field_simp

/-- Hypervector `L²` quantization error bound:
`‖quantizeHypervector s v - v‖ ≤ √D / (2 * 2 ^ s)`. -/
theorem norm_quantizeHypervector_sub_le {D : ℕ} (s : ℕ) (v : Hypervector D) :
    ‖quantizeHypervector s v - v‖ ≤ Real.sqrt D / (2 * (2 : ℝ) ^ s) := by
  have hden : (0 : ℝ) < 2 * (2 : ℝ) ^ s := by positivity
  rw [EuclideanSpace.norm_eq]
  have hrhs : Real.sqrt D / (2 * (2 : ℝ) ^ s) =
      Real.sqrt ((D : ℝ) / (2 * (2 : ℝ) ^ s) ^ 2) := by
    rw [Real.sqrt_div (Nat.cast_nonneg D), Real.sqrt_sq hden.le]
  rw [hrhs]
  apply Real.sqrt_le_sqrt
  calc
    ∑ i : Fin D, ‖(quantizeHypervector s v - v).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin D, (1 / (2 * (2 : ℝ) ^ s)) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsub : (quantizeHypervector s v - v).ofLp i =
            quantizeReal s (v.ofLp i) - v.ofLp i := rfl
        rw [hsub, Real.norm_eq_abs]
        have hcoord := abs_quantizeReal_sub_le s (v.ofLp i)
        nlinarith [abs_nonneg (quantizeReal s (v.ofLp i) - v.ofLp i)]
    _ = (D : ℝ) / (2 * (2 : ℝ) ^ s) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Inner-product quantization error bound via Cauchy–Schwarz: bounds
`|⟪quantize(h), quantize(c)⟫ - ⟪h, c⟫|` explicitly in terms of `D`, `sq`, `sc`, `‖h‖`, `‖c‖`. -/
theorem abs_inner_quantized_sub_le {D : ℕ} (sq sc : ℕ) (h c : Hypervector D) :
    |inner ℝ (quantizeHypervector sq h) (quantizeHypervector sc c) - inner ℝ h c| ≤
      (Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * ‖c‖ +
        (‖h‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * (Real.sqrt D / (2 * (2 : ℝ) ^ sc)) := by
  set qh := quantizeHypervector sq h
  set qc := quantizeHypervector sc c
  have hdecomp : inner ℝ qh qc - inner ℝ h c =
      inner ℝ (qh - h) c + inner ℝ qh (qc - c) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [hdecomp]
  have h1 : |inner ℝ (qh - h) c| ≤ ‖qh - h‖ * ‖c‖ := abs_real_inner_le_norm (qh - h) c
  have h2 : |inner ℝ qh (qc - c)| ≤ ‖qh‖ * ‖qc - c‖ := abs_real_inner_le_norm qh (qc - c)
  have hqh_err : ‖qh - h‖ ≤ Real.sqrt D / (2 * (2 : ℝ) ^ sq) :=
    norm_quantizeHypervector_sub_le sq h
  have hqc_err : ‖qc - c‖ ≤ Real.sqrt D / (2 * (2 : ℝ) ^ sc) :=
    norm_quantizeHypervector_sub_le sc c
  have hqh_norm : ‖qh‖ ≤ ‖h‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq) := by
    have htri : ‖qh‖ ≤ ‖qh - h‖ + ‖h‖ := by
      simpa [sub_add_cancel] using norm_add_le (qh - h) h
    linarith
  have htri_abs : |inner ℝ (qh - h) c + inner ℝ qh (qc - c)| ≤
      |inner ℝ (qh - h) c| + |inner ℝ qh (qc - c)| := abs_add_le _ _
  have hterm1 : ‖qh - h‖ * ‖c‖ ≤ (Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * ‖c‖ :=
    mul_le_mul_of_nonneg_right hqh_err (norm_nonneg c)
  have hterm2 : ‖qh‖ * ‖qc - c‖ ≤
      (‖h‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * (Real.sqrt D / (2 * (2 : ℝ) ^ sc)) :=
    mul_le_mul hqh_norm hqc_err (norm_nonneg _) (by positivity)
  linarith

/-- **End-to-end quantized, rescale-skipped, modular CKKS classification theorem**
(Sections IV.B–IV.D, `main.tex:405–426, 469–470, 480`): if `lStar` uniquely maximizes cosine
similarity with normalized-inner-product margin `γ > 0`, the combined fixed-point quantization
error and CKKS decryption noise for each class stay strictly below `γ / 2` (in unscaled units),
and every encrypted score remains below `Q / 2` in magnitude (no modular overflow), then
centered modular decoding modulo `Q` yields the exact same predicted class `lStar` as plaintext
cosine similarity. -/
theorem quantized_rescaleSkip_modular_preserves_argmax {D L Q sq sc : ℕ} [NeZero L]
    {γ : ℝ} (hγ : 0 < γ)
    {hq : Hypervector D} {C : Fin L → Hypervector D} {lStar : Fin L}
    (hhq : hq ≠ 0) (hC : ∀ l, C l ≠ 0)
    (hmargin : ∀ l, l ≠ lStar →
      inner ℝ hq (normalizeHypervector (C l)) + γ ≤
        inner ℝ hq (normalizeHypervector (C lStar)))
    {ckksErr : Fin L → ℤ}
    (hnoOverflow : ∀ l,
      2 * (quantizedIntDotProduct sq sc hq (normalizeHypervector (C l)) + ckksErr l).natAbs < Q)
    (herrBound : ∀ l,
      (Real.sqrt D / (2 * (2 : ℝ) ^ sq)) +
        (‖hq‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * (Real.sqrt D / (2 * (2 : ℝ) ^ sc)) +
        |(ckksErr l : ℝ)| / ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) < γ / 2) :
    classifyByScores (fun l ↦
        ((((quantizedIntDotProduct sq sc hq (normalizeHypervector (C l)) +
            ckksErr l : ℤ) : ZMod Q).valMinAbs : ℤ) : ℝ)) =
      classifyByScores (fun l ↦ cosineSimilarity hq (C l)) := by
  have hΔq : (0 : ℝ) < (2 : ℝ) ^ sq := by positivity
  have hΔc : (0 : ℝ) < (2 : ℝ) ^ sc := by positivity
  have hΔ : (0 : ℝ) < (2 : ℝ) ^ sq * (2 : ℝ) ^ sc := mul_pos hΔq hΔc
  have hplain : classifyByScores (fun l ↦ cosineSimilarity hq (C l)) = lStar := by
    rw [classifyCosine_eq_classifyNormalizedInner hhq hC]
    apply classifyByScores_eq_of_strict_max
    intro l hne
    linarith [hmargin l hne]
  rw [hplain]
  let totalNoise : Fin L → ℝ := fun l ↦
    ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
      (inner ℝ (quantizeHypervector sq hq) (quantizeHypervector sc (normalizeHypervector (C l))) -
        inner ℝ hq (normalizeHypervector (C l))) + (ckksErr l : ℝ)
  have hscores_eq : (fun l ↦
      ((((quantizedIntDotProduct sq sc hq (normalizeHypervector (C l)) +
          ckksErr l : ℤ) : ZMod Q).valMinAbs : ℤ) : ℝ)) =
      (fun l ↦ ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
        inner ℝ hq (normalizeHypervector (C l)) + totalNoise l) := by
    funext l
    rw [centeredDecode_eq_of_no_overflow (hnoOverflow l)]
    push_cast
    rw [quantizedIntDotProduct_cast_eq]
    dsimp only [totalNoise]
    ring
  rw [hscores_eq]
  apply rescaleSkip_noisy_preserves_unique_argmax hΔq hΔc hmargin
  intro l
  dsimp only [totalNoise]
  have hqerr := abs_inner_quantized_sub_le sq sc hq (normalizeHypervector (C l))
  rw [norm_normalizeHypervector (hC l), mul_one] at hqerr
  have htri : |((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
      (inner ℝ (quantizeHypervector sq hq) (quantizeHypervector sc (normalizeHypervector (C l))) -
        inner ℝ hq (normalizeHypervector (C l))) + (ckksErr l : ℝ)| ≤
      ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
        |inner ℝ (quantizeHypervector sq hq)
          (quantizeHypervector sc (normalizeHypervector (C l))) -
          inner ℝ hq (normalizeHypervector (C l))| + |(ckksErr l : ℝ)| := by
    calc
      |((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
          (inner ℝ (quantizeHypervector sq hq)
            (quantizeHypervector sc (normalizeHypervector (C l))) -
            inner ℝ hq (normalizeHypervector (C l))) + (ckksErr l : ℝ)|
        ≤ |((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
            (inner ℝ (quantizeHypervector sq hq)
              (quantizeHypervector sc (normalizeHypervector (C l))) -
              inner ℝ hq (normalizeHypervector (C l)))| + |(ckksErr l : ℝ)| := abs_add_le _ _
      _ = ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
            |inner ℝ (quantizeHypervector sq hq)
              (quantizeHypervector sc (normalizeHypervector (C l))) -
              inner ℝ hq (normalizeHypervector (C l))| + |(ckksErr l : ℝ)| := by
            rw [abs_mul, abs_of_pos hΔ]
  have hlt := herrBound l
  have hlt_scaled : ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
      ((Real.sqrt D / (2 * (2 : ℝ) ^ sq)) +
        (‖hq‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * (Real.sqrt D / (2 * (2 : ℝ) ^ sc))) +
      |(ckksErr l : ℝ)| < (2 : ℝ) ^ sq * (2 : ℝ) ^ sc * γ / 2 := by
    have hmul := mul_lt_mul_of_pos_left hlt hΔ
    have hrw : ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
        ((Real.sqrt D / (2 * (2 : ℝ) ^ sq)) +
          (‖hq‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * (Real.sqrt D / (2 * (2 : ℝ) ^ sc)) +
          |(ckksErr l : ℝ)| / ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc)) =
        ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
          ((Real.sqrt D / (2 * (2 : ℝ) ^ sq)) +
            (‖hq‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * (Real.sqrt D / (2 * (2 : ℝ) ^ sc))) +
        |(ckksErr l : ℝ)| := by
      field_simp [hΔ.ne']
    rw [hrw] at hmul
    linarith
  have hmul_qerr : ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
      |inner ℝ (quantizeHypervector sq hq)
        (quantizeHypervector sc (normalizeHypervector (C l))) -
        inner ℝ hq (normalizeHypervector (C l))| ≤
      ((2 : ℝ) ^ sq * (2 : ℝ) ^ sc) *
        ((Real.sqrt D / (2 * (2 : ℝ) ^ sq)) +
          (‖hq‖ + Real.sqrt D / (2 * (2 : ℝ) ^ sq)) * (Real.sqrt D / (2 * (2 : ℝ) ^ sc))) :=
    mul_le_mul_of_nonneg_left hqerr hΔ.le
  linarith

end Papers.arxiv_2310_06840

end
