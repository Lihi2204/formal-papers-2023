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
public import Papers.arxiv_2310_06840.ReduceSum
public import Papers.arxiv_2310_06840.CKKS
public import Papers.arxiv_2310_06840.Privacy

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End HE-HDC Correctness and Non-Degenerate Domain Witnesses

This module connects the HDC similarity reductions (`HDC`), multi-ciphertext CKKS straight-line
programs (`ReduceSum`), negacyclic polynomial ciphertext algebra, rescale skipping, and
quantization (`CKKS`), and honest-but-curious query privacy (`Privacy`) into a unified
end-to-end HE-HDC correctness and complexity theorem, paired with unconditional non-degenerate
witnesses on concrete intended-domain objects.

## Main results

* `heHdc_end_to_end_pipeline`: unified correctness, MVM equivalence, rescale-skip invariance,
  multiplicative depth 1, and Case-2 rotation savings for the full HE-HDC inference pipeline.
* `witness_case2_heHdc_pipeline`: concrete 3-class, `D = 6`, `S = 4` (`N = 8`, `k = 2`) Case-2
  witness verifying exact classification, Case-2 rotation reduction (`2 < 4`), depth `1`, and
  quantized rescale-skipped modular decoding modulo `Q = 10007` with nonzero noise.
* `witness_ckks_negacyclic_decrypt`: concrete RLWE/CKKS homomorphic multiplication and addition
  witness over `Cslib.Negacyclic (ZMod 1009) 8` and `AdjoinRoot (X ^ 8 + 1)`.
* `witness_privacy_elgamal_zmod7`: concrete non-degenerate `ExplicitCoinPKE` (ElGamal over
  `(ZMod 7)ˣ` with `DeltaCorrect 0`) instantiating the honest-but-curious HE-HDC privacy
  reduction.
-/

public section

namespace Papers.arxiv_2310_06840

open scoped NNReal

/-- **End-to-end HE-HDC inference correctness, multiplicative depth, and rotation savings**
(Sections IV.A–IV.C, `main.tex:364–470`): for any `D > 0`, `L > 0`, slot exponent `r`, nonzero
query hypervector `hq`, nonzero class hypervectors `C`, and positive unrescaled encoding scales
`Δq, Δc > 0`, executing `heHdcChunkedProgram (numCiphertexts D (2 ^ r)) r` on scaled packed
query and normalized class chunks produces `(Δq * Δc) * ⟪hq, C'^l⟫` in every slot, achieves
exact classification equivalence with plaintext cosine similarity and MVM, has multiplicative
depth `1`, and uses `r` rotations per class (strictly fewer than the naive `k * r` whenever
`2 ^ r < D` and `1 ≤ r`). -/
theorem heHdc_end_to_end_pipeline {D L : ℕ} [NeZero L] (hD : 0 < D) (r : ℕ)
    {Δq Δc : ℝ} (hΔq : 0 < Δq) (hΔc : 0 < Δc)
    {hq : Hypervector D} {C : Fin L → Hypervector D}
    (hhq : hq ≠ 0) (hC : ∀ l, C l ≠ 0) (slot : Fin (2 ^ r)) :
    let k := numCiphertexts D (2 ^ r)
    let prog := heHdcChunkedProgram k r
    let homScores : Fin L → ℝ := fun l ↦
      evalCkksLast (fun j i ↦ Δq * packChunk r hq j i)
        (fun j i ↦ Δc * packChunk r (normalizeHypervector (C l)) j i) prog slot
    (∀ l, homScores l = (Δq * Δc) * inner ℝ hq (normalizeHypervector (C l))) ∧
      classifyByScores homScores = classifyByScores (fun l ↦ cosineSimilarity hq (C l)) ∧
      classifyByScores homScores = classifyByScores (mvmScores hq (classMatrix C)) ∧
      maxMulDepth prog = 1 ∧
      rotCount prog = r ∧
      (2 ^ r < D → 1 ≤ r → rotCount prog < rotCount (naiveChunkedProgram k r)) := by
  intro k prog homScores
  have hk : 1 ≤ k := one_le_numCiphertexts hD (by positivity)
  have hscore : ∀ l, homScores l = (Δq * Δc) * inner ℝ hq (normalizeHypervector (C l)) := by
    intro l
    dsimp only [homScores, prog]
    rw [evalCkksLast_heHdcChunkedProgram hk]
    have hfactor : (∑ j : Fin k, fun i : Fin (2 ^ r) ↦
          (Δq * packChunk r hq j i) * (Δc * packChunk r (normalizeHypervector (C l)) j i)) =
        (Δq * Δc) • ∑ j : Fin k, fun i : Fin (2 ^ r) ↦
          packChunk r hq j i * packChunk r (normalizeHypervector (C l)) j i := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfactor, reduceSum_smul, Pi.smul_apply, smul_eq_mul, reduceSum_eq_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm, sum_packChunk_mul]
  have hfun : homScores = fun l ↦ (Δq * Δc) * inner ℝ hq (normalizeHypervector (C l)) :=
    funext hscore
  have hcos : classifyByScores homScores =
      classifyByScores (fun l ↦ cosineSimilarity hq (C l)) := by
    rw [hfun]
    exact rescaleSkip_noiseless_preserves_classification hΔq hΔc hhq hC
  have hmvm : classifyByScores homScores =
      classifyByScores (mvmScores hq (classMatrix C)) := by
    rw [hcos]
    exact classifyCosine_eq_classifyMVM hhq hC
  have hdepth : maxMulDepth prog = 1 := maxMulDepth_heHdcChunkedProgram hk r
  have hrot : rotCount prog = r := (counts_heHdcChunkedProgram hk r).2.1
  refine ⟨hscore, hcos, hmvm, hdepth, hrot, ?_⟩
  intro hlt hr
  have hk2 : 2 ≤ k := two_le_numCiphertexts_of_lt (by positivity) hlt
  exact (case2_rotation_and_addition_savings hk2 hr).1

/-! ### Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete `D = 6` query hypervector `(2, 0, 1, 0, 2, 0)` with exact Euclidean norm `3`. -/
noncomputable def witnessQuery : Hypervector 6 :=
  WithLp.toLp 2 ![2, 0, 1, 0, 2, 0]

/-- Concrete 3-class `D = 6` hypervector classifier with non-parallel nonzero class vectors of
Pythagorean norms `5`, `3`, and `5`. -/
noncomputable def witnessClasses : Fin 3 → Hypervector 6
  | 0 => WithLp.toLp 2 ![0, 3, 0, 4, 0, 0]
  | 1 => WithLp.toLp 2 ![2, 0, 1, 0, 2, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 3, 0, 0, 4]

private theorem norm_witnessQuery : ‖witnessQuery‖ = 3 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 6, ‖witnessQuery.ofLp i‖ ^ 2 = (9 : ℝ) := by
    simp only [Fin.sum_univ_six, witnessQuery, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hsum, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem norm_witnessClasses_zero : ‖witnessClasses 0‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 6, ‖(witnessClasses 0).ofLp i‖ ^ 2 = (25 : ℝ) := by
    simp only [Fin.sum_univ_six, witnessClasses, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem norm_witnessClasses_one : ‖witnessClasses 1‖ = 3 := norm_witnessQuery

private theorem norm_witnessClasses_two : ‖witnessClasses 2‖ = 5 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 6, ‖(witnessClasses 2).ofLp i‖ ^ 2 = (25 : ℝ) := by
    simp only [Fin.sum_univ_six, witnessClasses, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem inner_witnessQuery_classes :
    inner ℝ witnessQuery (witnessClasses 0) = 0 ∧
      inner ℝ witnessQuery (witnessClasses 1) = 9 ∧
      inner ℝ witnessQuery (witnessClasses 2) = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Fin.sum_univ_six, star_trivial, witnessQuery, witnessClasses,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

private theorem inner_witnessQuery_normalized :
    inner ℝ witnessQuery (normalizeHypervector (witnessClasses 0)) = 0 ∧
      inner ℝ witnessQuery (normalizeHypervector (witnessClasses 1)) = 3 ∧
      inner ℝ witnessQuery (normalizeHypervector (witnessClasses 2)) = 3 / 5 := by
  have ⟨h0, h1, h2⟩ := inner_witnessQuery_classes
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_normalizeHypervector_right, norm_witnessClasses_zero, h0]; norm_num
  · rw [inner_normalizeHypervector_right, norm_witnessClasses_one, h1]; norm_num
  · rw [inner_normalizeHypervector_right, norm_witnessClasses_two, h2]

/-- **Unconditional non-degenerate Case-2 witness** (`D = 6`, `S = 4`, `N = 8`, `k = 2`,
`L = 3`, `Q = 10007`, `sq = sc = 4`, nonzero CKKS noise `![3, -2, 5]`): verifies that all
hypotheses of `heHdc_end_to_end_pipeline` and `quantized_rescaleSkip_modular_preserves_argmax`
are jointly inhabited on a genuine Case-2 3-class instance, recovering class `1` with exact
rotation savings `2 < 4` and multiplicative depth `1`. -/
theorem witness_case2_heHdc_pipeline :
    numCiphertexts 6 (2 ^ 2) = 2 ∧
      rotCount (heHdcChunkedProgram 2 2) = 2 ∧
      rotCount (naiveChunkedProgram 2 2) = 4 ∧
      maxMulDepth (heHdcChunkedProgram 2 2) = 1 ∧
      classifyByScores (fun l ↦ cosineSimilarity witnessQuery (witnessClasses l)) = 1 ∧
      classifyByScores (mvmScores witnessQuery (classMatrix witnessClasses)) = 1 ∧
      classifyByScores (fun l ↦
        ((((quantizedIntDotProduct 4 4 witnessQuery
              (normalizeHypervector (witnessClasses l)) +
            (![3, -2, 5] : Fin 3 → ℤ) l : ℤ) : ZMod 10007).valMinAbs : ℤ) : ℝ)) = 1 := by
  have hhq : witnessQuery ≠ 0 := by
    intro h
    have hn := norm_witnessQuery
    rw [h, norm_zero] at hn
    norm_num at hn
  have hC : ∀ l : Fin 3, witnessClasses l ≠ 0 := by
    intro l
    match l with
    | 0 =>
      intro h; have hn := norm_witnessClasses_zero; rw [h, norm_zero] at hn; norm_num at hn
    | 1 =>
      intro h; have hn := norm_witnessClasses_one; rw [h, norm_zero] at hn; norm_num at hn
    | 2 =>
      intro h; have hn := norm_witnessClasses_two; rw [h, norm_zero] at hn; norm_num at hn
  have ⟨hi0, hi1, hi2⟩ := inner_witnessQuery_normalized
  have hmargin : ∀ l : Fin 3, l ≠ 1 →
      inner ℝ witnessQuery (normalizeHypervector (witnessClasses l)) + (2 : ℝ) ≤
        inner ℝ witnessQuery (normalizeHypervector (witnessClasses 1)) := by
    intro l hne
    match l with
    | 0 => rw [hi0, hi1]; norm_num
    | 1 => exact absurd rfl hne
    | 2 => rw [hi2, hi1]; norm_num
  have hcos : classifyByScores (fun l ↦ cosineSimilarity witnessQuery (witnessClasses l)) = 1 := by
    rw [classifyCosine_eq_classifyNormalizedInner hhq hC]
    apply classifyByScores_eq_of_strict_max
    intro l hne
    linarith [hmargin l hne]
  have hmvm : classifyByScores (mvmScores witnessQuery (classMatrix witnessClasses)) = 1 := by
    rw [← classifyCosine_eq_classifyMVM hhq hC, hcos]
  have hsqrt6 : Real.sqrt (6 : ℝ) < 5 / 2 := by
    have hlt : (6 : ℝ) < (5 / 2 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt (6 : ℝ) < Real.sqrt ((5 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hlt
      _ = 5 / 2 := Real.sqrt_sq (by norm_num)
  have herrBound : ∀ l : Fin 3,
      (Real.sqrt 6 / (2 * (2 : ℝ) ^ 4)) +
        (‖witnessQuery‖ + Real.sqrt 6 / (2 * (2 : ℝ) ^ 4)) * (Real.sqrt 6 / (2 * (2 : ℝ) ^ 4)) +
        |((![3, -2, 5] : Fin 3 → ℤ) l : ℝ)| / ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 4) < (2 : ℝ) / 2 := by
    intro l
    rw [norm_witnessQuery]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (6 : ℝ) := Real.sqrt_nonneg 6
    have habs : |((![3, -2, 5] : Fin 3 → ℤ) l : ℝ)| ≤ 5 := by
      fin_cases l <;> norm_num
    nlinarith
  have hnoOverflow : ∀ l : Fin 3,
      2 * (quantizedIntDotProduct 4 4 witnessQuery
        (normalizeHypervector (witnessClasses l)) + (![3, -2, 5] : Fin 3 → ℤ) l).natAbs <
        10007 := by
    intro l
    have hcast := quantizedIntDotProduct_cast_eq 4 4 witnessQuery
      (normalizeHypervector (witnessClasses l))
    have hqerr := abs_inner_quantized_sub_le 4 4 witnessQuery
      (normalizeHypervector (witnessClasses l))
    rw [norm_normalizeHypervector (hC l), norm_witnessQuery, mul_one] at hqerr
    have hinner_abs : |inner ℝ witnessQuery (normalizeHypervector (witnessClasses l))| ≤ 3 := by
      match l with
      | 0 => rw [hi0]; norm_num
      | 1 => rw [hi1]; norm_num
      | 2 => rw [hi2]; norm_num
    have hq_abs : |inner ℝ (quantizeHypervector 4 witnessQuery)
        (quantizeHypervector 4 (normalizeHypervector (witnessClasses l)))| ≤ 4 := by
      have htri : |inner ℝ (quantizeHypervector 4 witnessQuery)
            (quantizeHypervector 4 (normalizeHypervector (witnessClasses l)))| ≤
          |inner ℝ (quantizeHypervector 4 witnessQuery)
            (quantizeHypervector 4 (normalizeHypervector (witnessClasses l))) -
            inner ℝ witnessQuery (normalizeHypervector (witnessClasses l))| +
          |inner ℝ witnessQuery (normalizeHypervector (witnessClasses l))| := by
        simpa [sub_add_cancel] using abs_add_le
          (inner ℝ (quantizeHypervector 4 witnessQuery)
            (quantizeHypervector 4 (normalizeHypervector (witnessClasses l))) -
            inner ℝ witnessQuery (normalizeHypervector (witnessClasses l)))
          (inner ℝ witnessQuery (normalizeHypervector (witnessClasses l)))
      have hsqrt_nonneg : 0 ≤ Real.sqrt (6 : ℝ) := Real.sqrt_nonneg 6
      nlinarith
    have hdot_abs : |(quantizedIntDotProduct 4 4 witnessQuery
        (normalizeHypervector (witnessClasses l)) : ℝ)| ≤ 1024 := by
      rw [hcast, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4 * (2 : ℝ) ^ 4)]
      nlinarith
    have herr_abs : |((![3, -2, 5] : Fin 3 → ℤ) l : ℝ)| ≤ 5 := by
      fin_cases l <;> norm_num
    have htot_real : |(quantizedIntDotProduct 4 4 witnessQuery
        (normalizeHypervector (witnessClasses l)) + (![3, -2, 5] : Fin 3 → ℤ) l : ℤ)| ≤
        (1029 : ℝ) := by
      push_cast
      have h := abs_add_le
        (quantizedIntDotProduct 4 4 witnessQuery (normalizeHypervector (witnessClasses l)) : ℝ)
        ((![3, -2, 5] : Fin 3 → ℤ) l : ℝ)
      linarith
    have hnat : ((quantizedIntDotProduct 4 4 witnessQuery
        (normalizeHypervector (witnessClasses l)) + (![3, -2, 5] : Fin 3 → ℤ) l).natAbs : ℝ) ≤
        1029 := by
      rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs]
      exact htot_real
    have hnat_lt : (quantizedIntDotProduct 4 4 witnessQuery
        (normalizeHypervector (witnessClasses l)) + (![3, -2, 5] : Fin 3 → ℤ) l).natAbs ≤
        1029 := by
      exact_mod_cast hnat
    omega
  have hmod := quantized_rescaleSkip_modular_preserves_argmax
    (D := 6) (L := 3) (Q := 10007) (sq := 4) (sc := 4)
    (by norm_num : (0 : ℝ) < 2) hhq hC hmargin hnoOverflow herrBound
  rw [hcos] at hmod
  refine ⟨by rw [numCiphertexts_eq_div]; decide, ?_, ?_,
    maxMulDepth_heHdcChunkedProgram (by omega) 2, hcos, hmvm, hmod⟩
  · exact (counts_heHdcChunkedProgram (by omega) 2).2.1
  · exact (counts_naiveChunkedProgram (by omega) 2).2.1

/-- **Non-degenerate RLWE/CKKS negacyclic polynomial witness** over
`Cslib.Negacyclic (ZMod 1009) 8`: verifies nontrivial secret, plaintext, noise, exact
homomorphic multiplication-and-sum decryption, and ring isomorphism to `AdjoinRoot (X ^ 8 + 1)`. -/
theorem witness_ckks_negacyclic_decrypt :
    ∃ (hN : Nontrivial (ZMod 1009)) (s pt m e : Cslib.Negacyclic (ZMod 1009) 8)
      (ct : CkksCiphertext 8 1009),
      s ≠ 0 ∧ pt ≠ 0 ∧ m ≠ 0 ∧ e ≠ 0 ∧
      ckksDecrypt s ct = m + e ∧
      ckksDecrypt s (ckksPtMul pt ct) = pt * m + pt * e ∧
      @Cslib.Crypto.negacyclicEquiv (ZMod 1009) _ hN 8 (by decide : (8 : ℕ) ≠ 0)
          (ckksDecrypt s (ckksPtMul pt ct)) =
        @Cslib.Crypto.negacyclicEquiv (ZMod 1009) _ hN 8 (by decide : (8 : ℕ) ≠ 0) (pt * ct.1) +
        @Cslib.Crypto.negacyclicEquiv (ZMod 1009) _ hN 8 (by decide : (8 : ℕ) ≠ 0) (pt * ct.2) *
        @Cslib.Crypto.negacyclicEquiv (ZMod 1009) _ hN 8 (by decide : (8 : ℕ) ≠ 0) s := by
  let s : Cslib.Negacyclic (ZMod 1009) 8 := Cslib.Negacyclic.ofCoeffs ![1, 2, 0, 0, 0, 0, 0, 0]
  let pt : Cslib.Negacyclic (ZMod 1009) 8 := Cslib.Negacyclic.ofCoeffs ![3, 1, 0, 0, 0, 0, 0, 0]
  let m : Cslib.Negacyclic (ZMod 1009) 8 := Cslib.Negacyclic.ofCoeffs ![5, 0, 1, 0, 0, 0, 0, 0]
  let e : Cslib.Negacyclic (ZMod 1009) 8 := Cslib.Negacyclic.ofCoeffs ![0, 1, 0, 0, 0, 0, 0, 0]
  let c₁ : Cslib.Negacyclic (ZMod 1009) 8 := Cslib.Negacyclic.ofCoeffs ![7, 3, 0, 0, 0, 0, 0, 0]
  let ct : CkksCiphertext 8 1009 := (m + e - c₁ * s, c₁)
  have hdec : ckksDecrypt s ct = m + e := by
    dsimp only [ct]
    rw [ckksDecrypt_mk]
    ring
  have hN : Nontrivial (ZMod 1009) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨hN, s, pt, m, e, ct, ?_, ?_, ?_, ?_, hdec, ?_, ?_⟩
  · intro h
    have := congrArg (fun x : Cslib.Negacyclic (ZMod 1009) 8 ↦ x.coeffs 0) h
    revert this; decide
  · intro h
    have := congrArg (fun x : Cslib.Negacyclic (ZMod 1009) 8 ↦ x.coeffs 0) h
    revert this; decide
  · intro h
    have := congrArg (fun x : Cslib.Negacyclic (ZMod 1009) 8 ↦ x.coeffs 0) h
    revert this; decide
  · intro h
    have := congrArg (fun x : Cslib.Negacyclic (ZMod 1009) 8 ↦ x.coeffs 1) h
    revert this; decide
  · rw [ckksDecrypt_ptMul, hdec, mul_add]
  · have h := @ckksDecrypt_negacyclicEquiv 8 1009 hN (by decide : (8 : ℕ) ≠ 0) s (ckksPtMul pt ct)
    rwa [ckksPtMul_fst, ckksPtMul_snd] at h

/-- Generator `3 ∈ (ZMod 7)ˣ` for a concrete non-degenerate ElGamal `ExplicitCoinPKE` witness. -/
def elgamalGen7 : (ZMod 7)ˣ :=
  Units.mkOfMulEqOne 3 5 (by decide)

/-- Concrete non-degenerate ElGamal `ExplicitCoinPKE` over `(ZMod 7)ˣ` (6 keys, 6 messages,
6 coins, 36 ciphertexts). -/
noncomputable def witnessElGamalPKE :
    Cslib.Crypto.Protocols.ExplicitCoinPKE
      (ZMod 7)ˣ (Fin 6) (ZMod 7)ˣ (Fin 6) ((ZMod 7)ˣ × (ZMod 7)ˣ) where
  keyGen := do
    let sk ← Cslib.ProbComp.uniform (Fin 6)
    pure (elgamalGen7 ^ sk.val, sk)
  sampleCoins := Cslib.ProbComp.uniform (Fin 6)
  encDet pk m r := (elgamalGen7 ^ r.val, m * pk ^ r.val)
  dec sk ct := some (ct.2 * (ct.1 ^ sk.val)⁻¹)

/-- **Non-degenerate privacy reduction witness**: `witnessElGamalPKE` is perfectly decryptable
(`DeltaCorrect 0`) on 6 distinct messages and instantiates `heHdc_client_privacy` unconditionally
on any Case-2 `k = 2` HE-HDC query. -/
theorem witness_privacy_elgamal_zmod7 :
    witnessElGamalPKE.DeltaCorrect 0 ∧
      ∀ (B : Matrix (Fin 6) (Fin 2) ℝ) (b : Fin 6 → ℝ)
        (encodeChunk : (Fin (2 ^ 2) → ℝ) → (ZMod 7)ˣ)
        (x₀ x₁ : Fin 2 → ℝ)
        (A : (ZMod 7)ˣ → (Fin (numCiphertexts 6 (2 ^ 2)) → (ZMod 7)ˣ × (ZMod 7)ˣ) →
          Cslib.ProbComp Bool)
        (ε : ℝ≥0),
        (∀ (a c : (ZMod 7)ˣ) (B' : (ZMod 7)ˣ → (ZMod 7)ˣ × (ZMod 7)ˣ → Cslib.ProbComp Bool),
          witnessElGamalPKE.indCpaAdvantage a c B' ≤ ε) →
        serverViewAdvantage witnessElGamalPKE
            (heHdcClientChunks 2 B b encodeChunk x₀)
            (heHdcClientChunks 2 B b encodeChunk x₁) A ≤
          (2 : ℝ≥0) * ε := by
  constructor
  · apply Cslib.Crypto.Protocols.ExplicitCoinPKE.deltaCorrect_zero_of_perfect
    intro pk sk hkey m r _hr
    simp only [witnessElGamalPKE, Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
    rcases hkey with ⟨sk', _, hpair⟩
    have hpk : pk = elgamalGen7 ^ sk.val := by
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      dsimp at h1 h2
      rw [h1, h2]
    dsimp only [witnessElGamalPKE]
    rw [hpk, ← pow_mul, ← pow_mul, Nat.mul_comm sk.val r.val, mul_inv_cancel_right]
  · intro B b encodeChunk x₀ x₁ A ε hCPA
    have h := heHdc_client_privacy witnessElGamalPKE 2 B b encodeChunk x₀ x₁ A hCPA
    have hk : numCiphertexts 6 (2 ^ 2) = 2 := by rw [numCiphertexts_eq_div]; decide
    calc
      serverViewAdvantage witnessElGamalPKE
          (heHdcClientChunks 2 B b encodeChunk x₀)
          (heHdcClientChunks 2 B b encodeChunk x₁) A
        ≤ (numCiphertexts 6 (2 ^ 2) : ℝ≥0) * ε := h
      _ = (2 : ℝ≥0) * ε := by rw [hk, Nat.cast_ofNat]

end Papers.arxiv_2310_06840

end
