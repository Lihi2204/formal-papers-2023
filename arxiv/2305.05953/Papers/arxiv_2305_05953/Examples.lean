module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze Yu Zhang, Weibo Gao, "Quantum Fourier
   Transform for Image Processing", arXiv:2305.05953, https://arxiv.org/abs/2305.05953. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05953.FilterOracle
public import Papers.arxiv_2305_05953.TwoDimFFT

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Concrete Circuits, Benchmarks, and Non-Vacuity Witnesses

Exact formal verification of the concrete quantum circuits, basis encodings, and signal-processing
examples in Sections 4 and 5 of Ze Yu Zhang and Weibo Gao, *Quantum Fourier Transform for Image
Processing* (`arXiv:2305.05953`), under standard Lean axioms. These also serve as unconditional
non-degenerate joint-hypothesis witnesses for all main predicates and theorems in the paper.

## Main definitions

* `Papers.arxiv_2305_05953.boxcar4Real` and `Papers.arxiv_2305_05953.boxcar4State`: the
  4-qubit boxcar signal `[0,…,0, 1/2, 1/2, 1/2, 1/2, 0,…,0]ᵀ` (§4.2).
* `Papers.arxiv_2305_05953.highPassMask4`, `lowPassMask4`, `bandPassMask4`, `bandStopMask4`:
  the four 4-qubit frequency filter masks (§4.3 and Appendix).
* `Papers.arxiv_2305_05953.paperMatrixB` and `Papers.arxiv_2305_05953.paperMatrixD`: the
  explicit `4 × 4` basis matrices `B` (§5.1, lines 480–485) and `D` (§5.2, lines 617–622).
* `Papers.arxiv_2305_05953.paperExampleX`: the `4 × 4` integer matrix `[[0..3],…,[12..15]]`
  (§5.1.1, §5.2).

## Main results

* `Papers.arxiv_2305_05953.norm_boxcar4State`, `dft_boxcar4State_zero`,
  `iqft_boxcar4State_zero`, `iqft_boxcar4State_two_im`, `postSelectProb_highPass4_pos`,
  `highPass4_output_unit_and_real`: exact verification of the 4-qubit high-pass, low-pass,
  band-pass, and band-stop filtering pipelines (§4.2–§4.3, Appendix).
* `Papers.arxiv_2305_05953.optimizedMark4_card_and_indices` and
  `Papers.arxiv_2305_05953.imageFilter14_marked_card`: exact verification of the 3-gate
  7-state marking scheme (§4.4) and the 2-gate 2048-state 14-qubit image filter (§4.5).
* `Papers.arxiv_2305_05953.paperMatrixB_isTransposeEncoding` and
  `Papers.arxiv_2305_05953.paperExampleX_cnot_sqrt_recover`: exact CNOT transposition of `B`
  and probability-amplitude recovery of `Xᵀ` with normalization factor `120` (§5.1).
* `Papers.arxiv_2305_05953.paperMatrixD_isTransposeEncoding` and
  `Papers.arxiv_2305_05953.paperExampleX_cswap_recover`: exact controlled-SWAP transposition of
  `D` and amplitude recovery of `Xᵀ` with scaling factor `√1240` (§5.2).
* `Papers.arxiv_2305_05953.rectangular_two_by_three_transpose`: minimal `4 × 4` zero-padded
  transposition of any `2 × 3` matrix `E` (§5.3, lines 666–675).
-/

public section

namespace Papers.arxiv_2305_05953

open Matrix Finset ZMod Cslib.Quantum
open scoped Real

/-! ### Section 4.2 & 4.3: The 4-Qubit Boxcar Signal and Frequency Masks -/

private def boxcar4Support : Finset (ZMod 16) := {6, 7, 8, 9}

/-- The 4-qubit real boxcar signal `[0,0,0,0,0,0, 1/2,1/2,1/2,1/2, 0,0,0,0,0,0]ᵀ` (§4.2,
line 144). -/
noncomputable def boxcar4Real (j : ZMod 16) : ℝ :=
  if j ∈ boxcar4Support then (1 / 2 : ℝ) else 0

/-- Support characterization matching `6 ≤ j.val ∧ j.val ≤ 9`. -/
theorem boxcar4Real_eq_ite_val (j : ZMod 16) :
    boxcar4Real j = if 6 ≤ j.val ∧ j.val ≤ 9 then (1 / 2 : ℝ) else 0 := by
  have hiff : j ∈ boxcar4Support ↔ 6 ≤ j.val ∧ j.val ≤ 9 := by
    revert j; decide
  simp [boxcar4Real, hiff]

/-- Complex quantum state representation of `boxcar4Real` (§4.2). -/
noncomputable def boxcar4State : EuclideanSpace ℂ (ZMod 16) :=
  ofRealVec boxcar4Real

private lemma sum_boxcar4Support {M : Type*} [AddCommMonoid M] (f : ZMod 16 → M)
    (hf : ∀ j : ZMod 16, j ∉ boxcar4Support → f j = 0) :
    ∑ j : ZMod 16, f j = f 6 + f 7 + f 8 + f 9 := by
  rw [← Finset.sum_subset (subset_univ boxcar4Support) (fun j _ hj ↦ hf j hj)]
  change ∑ j ∈ ({6, 7, 8, 9} : Finset (ZMod 16)), f j = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

/-- `boxcar4State` is a normalized unit state (`‖boxcar4State‖ = 1`, §4.2). -/
theorem norm_boxcar4State : ‖boxcar4State‖ = 1 := by
  have hsq : ‖boxcar4State‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_boxcar4Support]
    · simp only [boxcar4State, ofRealVec_apply, boxcar4Real, boxcar4Support,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte]
      norm_num
    · intro j hj
      simp [boxcar4State, ofRealVec_apply, boxcar4Real, hj]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- Exact DC component of the unnormalized DFT of `boxcar4State`: `2` (§4.3.1.2, line 230). -/
theorem dft_boxcar4State_zero : 𝓕 boxcar4State.ofLp 0 = 2 := by
  rw [boxcar4State, dft_real_dc, sum_boxcar4Support]
  · simp only [boxcar4Real, boxcar4Support, Finset.mem_insert, Finset.mem_singleton,
      true_or, or_true, ↓reduceIte]
    norm_num
  · intro j hj
    simp [boxcar4Real, hj]

/-- Exact DC component after IQFT: `1 / 2` (§4.3.1.2, line 242: `0.5000 + 0.0000i`). -/
theorem iqft_boxcar4State_zero : (unitaryEquiv (iqft 16) boxcar4State).ofLp 0 = 1 / 2 := by
  rw [unitaryEquiv_iqft_apply, Pi.smul_apply, dft_boxcar4State_zero, smul_eq_mul]
  have hsqrt16 : Real.sqrt (16 : ℕ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt16]
  norm_num

/-- Exact imaginary part of the `k = 2` IQFT frequency component of `boxcar4State`: `1 / 8`
(§4.3.1.2, line 242: `0.3018 + 0.1250i`). -/
theorem iqft_boxcar4State_two_im :
    ((unitaryEquiv (iqft 16) boxcar4State).ofLp 2).im = 1 / 8 := by
  have hsqrt16 : Real.sqrt (16 : ℕ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [unitaryEquiv_iqft_apply, Pi.smul_apply, smul_eq_mul, hsqrt16, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hdft2 : (𝓕 boxcar4State.ofLp 2).im = 1 / 2 := by
    rw [ZMod.dft_apply, sum_boxcar4Support]
    · have hval (j : ZMod 16) (hj : j ∈ boxcar4Support) :
          boxcar4State.ofLp j = ((1 / 2 : ℝ) : ℂ) := by
        simp [boxcar4State, ofRealVec_apply, boxcar4Real, hj]
      rw [hval 6 (by decide), hval 7 (by decide), hval 8 (by decide), hval 9 (by decide)]
      have he6 : -((6 : ZMod 16) * 2) = ((4 : ℕ) : ZMod 16) := by decide
      have he7 : -((7 : ZMod 16) * 2) = ((2 : ℕ) : ZMod 16) := by decide
      have he8 : -((8 : ZMod 16) * 2) = ((0 : ℕ) : ZMod 16) := by decide
      have he9 : -((9 : ZMod 16) * 2) = -((2 : ℕ) : ZMod 16) := by decide
      rw [he6, he7, he8, he9]
      have hc4 : (ZMod.stdAddChar ((4 : ℕ) : ZMod 16)).im = 1 := by
        rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
        have : 2 * π * Complex.I * (4 : ℕ) / (16 : ℕ) = (π / 2 : ℝ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_mul_I]
        simp
      have hc0 : (ZMod.stdAddChar ((0 : ℕ) : ZMod 16)).im = 0 := by simp
      have hc9 : (ZMod.stdAddChar (-((2 : ℕ) : ZMod 16))).im =
          -(ZMod.stdAddChar ((2 : ℕ) : ZMod 16)).im := by
        rw [AddChar.map_neg_eq_conj, Complex.conj_im]
      simp only [smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, add_zero, hc4, hc0, hc9]
      ring
    · intro j hj
      simp [boxcar4State, ofRealVec_apply, boxcar4Real, hj]
  rw [hdft2]
  norm_num

/-- High-pass filter mask of §4.3.1.1: marks `|0000⟩, |0001⟩, |1111⟩` (`{0, 1, 15}`). -/
public def highPassMask4 : Finset (ZMod 16) := {0, 1, 15}

/-- Low-pass filter mask of §4.3.2: marks `|0110⟩, |0111⟩, |1000⟩, |1001⟩, |1010⟩`
(`{6, 7, 8, 9, 10}`). -/
public def lowPassMask4 : Finset (ZMod 16) := {6, 7, 8, 9, 10}

/-- Band-pass filter mask of the Appendix: marks `{0, 1, 7, 8, 9, 15}`. -/
public def bandPassMask4 : Finset (ZMod 16) := {0, 1, 7, 8, 9, 15}

/-- Band-stop (notch) filter mask of the Appendix: marks `{2, 3, 4, 12, 13, 14}`. -/
public def bandStopMask4 : Finset (ZMod 16) := {2, 3, 4, 12, 13, 14}

/-- All four 4-qubit frequency masks are conjugate-symmetric (`-k ∈ M ↔ k ∈ M`). -/
theorem masks4_symmetric :
    (∀ k : ZMod 16, -k ∈ highPassMask4 ↔ k ∈ highPassMask4) ∧
    (∀ k : ZMod 16, -k ∈ lowPassMask4 ↔ k ∈ lowPassMask4) ∧
    (∀ k : ZMod 16, -k ∈ bandPassMask4 ↔ k ∈ bandPassMask4) ∧
    (∀ k : ZMod 16, -k ∈ bandStopMask4 ↔ k ∈ bandStopMask4) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Positive postselection probability for the 4-qubit high-pass filter (§4.3.1.1). -/
theorem postSelectProb_highPass4_pos : 0 < postSelectProb 16 highPassMask4 boxcar4State := by
  rw [postSelectProb_eq_sum_compl]
  have hmem : (2 : ZMod 16) ∈ highPassMask4ᶜ := by decide
  have hterm : 0 < ‖(unitaryEquiv (iqft 16) boxcar4State).ofLp 2‖ ^ 2 := by
    have him := iqft_boxcar4State_two_im
    have hne : (unitaryEquiv (iqft 16) boxcar4State).ofLp 2 ≠ 0 := by
      intro h; rw [h] at him; norm_num at him
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun k ↦ ‖(unitaryEquiv (iqft 16) boxcar4State).ofLp k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem)

/-- Positive postselection probability for the 4-qubit low-pass filter (§4.3.2). -/
theorem postSelectProb_lowPass4_pos : 0 < postSelectProb 16 lowPassMask4 boxcar4State := by
  rw [postSelectProb_eq_sum_compl]
  have hmem : (0 : ZMod 16) ∈ lowPassMask4ᶜ := by decide
  have hterm : 0 < ‖(unitaryEquiv (iqft 16) boxcar4State).ofLp 0‖ ^ 2 := by
    rw [iqft_boxcar4State_zero]; norm_num
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun k ↦ ‖(unitaryEquiv (iqft 16) boxcar4State).ofLp k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem)

/-- Positive postselection probability for the 4-qubit band-pass and band-stop filters
(Appendix). -/
theorem postSelectProb_band_pos :
    0 < postSelectProb 16 bandPassMask4 boxcar4State ∧
    0 < postSelectProb 16 bandStopMask4 boxcar4State := by
  constructor
  · rw [postSelectProb_eq_sum_compl]
    have hmem : (2 : ZMod 16) ∈ bandPassMask4ᶜ := by decide
    have him := iqft_boxcar4State_two_im
    have hne : (unitaryEquiv (iqft 16) boxcar4State).ofLp 2 ≠ 0 := by
      intro h; rw [h] at him; norm_num at him
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hne))
      (Finset.single_le_sum (f := fun k ↦ ‖(unitaryEquiv (iqft 16) boxcar4State).ofLp k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem)
  · rw [postSelectProb_eq_sum_compl]
    have hmem : (0 : ZMod 16) ∈ bandStopMask4ᶜ := by decide
    have hterm : 0 < ‖(unitaryEquiv (iqft 16) boxcar4State).ofLp 0‖ ^ 2 := by
      rw [iqft_boxcar4State_zero]; norm_num
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun k ↦ ‖(unitaryEquiv (iqft 16) boxcar4State).ofLp k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem)

/-- **Joint Non-Vacuity & Output Verification for 4-Qubit High-Pass Filtering (§4.3.1)**:
The postselected output is a real-valued unit state equal to the renormalized classical filtered
signal. -/
theorem highPass4_output_unit_and_real :
    ‖quantumFilterOutput 16 highPassMask4 boxcar4State‖ = 1 ∧
    (∀ j : ZMod 16, ((quantumFilterOutput 16 highPassMask4 boxcar4State).ofLp j).im = 0) ∧
    quantumFilterOutput 16 highPassMask4 boxcar4State =
      (((Real.sqrt (postSelectProb 16 highPassMask4 boxcar4State))⁻¹ : ℝ) : ℂ) •
        classicalFilterOutput 16 highPassMask4 boxcar4State :=
  ⟨norm_quantumFilterOutput 16 highPassMask4 boxcar4State postSelectProb_highPass4_pos,
    quantumFilterOutput_real_of_symmetric_mask 16 highPassMask4 masks4_symmetric.1 boxcar4Real,
    quantumFilterOutput_eq_renormalized_classical 16 highPassMask4 boxcar4State⟩

/-! ### Section 4.4 & 4.5: Concrete Optimized Cluster Marking Examples -/

/-- The 3-subroutine optimized marking specification of §4.4 (lines 341–359):
`Subroutine 1` marks `|00xx⟩`, `Subroutine 2` marks `|11xx⟩`, and `Subroutine 3` unmarks
`|1100⟩`. -/
public def optimizedMark4Clusters : List (Finset (Fin 4) × (Fin 4 → Bool)) :=
  [({2, 3}, fun _ ↦ false),
   ({2, 3}, fun _ ↦ true),
   (univ, fun i ↦ decide (2 ≤ i.val))]

/-- **Verification of the §4.4 Example (lines 341–359)**:
The 3 cluster-marking subroutines mark exactly the 7 low-frequency states
`{|0000⟩, |0001⟩, |0010⟩, |0011⟩, |1101⟩, |1110⟩, |1111⟩}` (binary indices
`{0, 1, 2, 3, 13, 14, 15}`). -/
theorem optimizedMark4_card_and_indices :
    (clusterMarkCircuit 4 optimizedMark4Clusters).length = 3 ∧
    let S := (optimizedMark4Clusters.map fun c ↦ prefixCluster 4 c.1 c.2).foldl symmDiff ∅
    S.card = 7 ∧
    ∀ x : Fin 4 → Bool,
      x ∈ S ↔ (bitsToFinEquiv 4 x).val ∈ ({0, 1, 2, 3, 13, 14, 15} : Finset ℕ) := by
  have hmem : ∀ x : Fin 4 → Bool,
      x ∈ (optimizedMark4Clusters.map fun c ↦ prefixCluster 4 c.1 c.2).foldl symmDiff ∅ ↔
        (bitsToFinEquiv 4 x).val ∈ ({0, 1, 2, 3, 13, 14, 15} : Finset ℕ) := by
    intro x
    have hx : x = (bitsToFinEquiv 4).symm (bitsToFinEquiv 4 x) := by simp
    generalize bitsToFinEquiv 4 x = k at hx ⊢
    subst hx
    simp only [optimizedMark4Clusters, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, Finset.mem_symmDiff, Finset.notMem_empty, false_and, and_true, false_or,
      not_false_eq_true, mem_prefixCluster, bitsToFinEquiv_symm_apply]
    revert k
    decide
  have hcard :
      ((optimizedMark4Clusters.map fun c ↦ prefixCluster 4 c.1 c.2).foldl symmDiff ∅).card = 7 := by
    let target : Finset (Fin 16) := {0, 1, 2, 3, 13, 14, 15}
    have hEq :
        (optimizedMark4Clusters.map fun c ↦ prefixCluster 4 c.1 c.2).foldl symmDiff ∅ =
          target.image (bitsToFinEquiv 4).symm := by
      ext x
      rw [hmem x, Finset.mem_image]
      constructor
      · intro hx
        refine ⟨bitsToFinEquiv 4 x, ?_, by simp⟩
        have hlt := (bitsToFinEquiv 4 x).isLt
        generalize (bitsToFinEquiv 4 x) = k at hx hlt ⊢
        revert k; decide
      · rintro ⟨k, hk, rfl⟩
        rw [Equiv.apply_symm_apply]
        revert k; decide
    rw [hEq, Finset.card_image_of_injective _ (bitsToFinEquiv 4).symm.injective]
    decide
  exact ⟨by rw [clusterMarkCircuit_length]; rfl, hcard, hmem⟩

/-- **Verification of the 14-Qubit Image Filter (§4.5.1.1 & §4.5.2, lines 386, 447)**:
Marking the two 4-qubit prefix clusters `|0000xx…xx⟩` and `|1111xx…xx⟩` on 14 qubits marks
`2 × 2^10 = 2048` states simultaneously using 2 cluster-marking gates. -/
theorem imageFilter14_marked_card :
    let top4 : Finset (Fin 14) := {10, 11, 12, 13}
    let C₀ := prefixCluster 14 top4 (fun _ ↦ false)
    let C₁ := prefixCluster 14 top4 (fun _ ↦ true)
    Disjoint C₀ C₁ ∧ (symmDiff C₀ C₁).card = 2048 := by
  intro top4 C₀ C₁
  have hdisj : Disjoint C₀ C₁ := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have h0' := (mem_prefixCluster.mp h0) ⟨10, by decide⟩ (by decide)
    have h1' := (mem_prefixCluster.mp h1) ⟨10, by decide⟩ (by decide)
    rw [h0'] at h1'
    exact Bool.false_ne_true h1'
  refine ⟨hdisj, ?_⟩
  have hsymm : symmDiff C₀ C₁ = C₀ ∪ C₁ := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_union]
    constructor
    · rintro (⟨h0, _⟩ | ⟨h1, _⟩)
      · exact Or.inl h0
      · exact Or.inr h1
    · rintro (h0 | h1)
      · exact Or.inl ⟨h0, Finset.disjoint_left.mp hdisj h0⟩
      · exact Or.inr ⟨h1, Finset.disjoint_right.mp hdisj h1⟩
  rw [hsymm, Finset.card_union_of_disjoint hdisj, card_prefixCluster, card_prefixCluster]
  have htop : top4.card = 4 := by decide
  rw [htop]
  norm_num

/-! ### Section 5.1 & 5.2: Concrete 4-Qubit Basis Matrices `B`, `D` and Example Matrix `X` -/

private def paperMatrixB_idx (p : Fin 4 × Fin 4) : Fin 16 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 9  | 0, 3 => 4
  | 1, 0 => 3  | 1, 1 => 2  | 1, 2 => 6  | 1, 3 => 5
  | 2, 0 => 11 | 2, 1 => 14 | 2, 2 => 8  | 2, 3 => 13
  | 3, 0 => 12 | 3, 1 => 15 | 3, 2 => 7  | _, _ => 10

private def paperMatrixB_inv (k : Fin 16) : Fin 4 × Fin 4 :=
  match k.val with
  | 0  => (0, 0) | 1  => (0, 1) | 2  => (1, 1) | 3  => (1, 0)
  | 4  => (0, 3) | 5  => (1, 3) | 6  => (1, 2) | 7  => (3, 2)
  | 8  => (2, 2) | 9  => (0, 2) | 10 => (3, 3) | 11 => (2, 0)
  | 12 => (3, 0) | 13 => (2, 3) | 14 => (2, 1) | _  => (3, 1)

private def paperMatrixB_finEquiv : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun := paperMatrixB_idx
  invFun := paperMatrixB_inv
  left_inv := by intro ⟨r, s⟩; revert r s; decide
  right_inv := by intro k; revert k; decide

/-- The paper's explicit `4 × 4` basis matrix `B` for 4-qubit CNOT transposition
(§5.1, lines 480–485). -/
public def paperMatrixB : Fin 4 × Fin 4 ≃ (Fin 4 → Bool) :=
  paperMatrixB_finEquiv.trans (bitsToFinEquiv 4).symm

/-- `paperMatrixB` is transpose-compatible with `cnotPairMap 2` (§5.1, lines 478–507). -/
theorem paperMatrixB_isTransposeEncoding : IsTransposeEncoding (cnotPairMap 2) paperMatrixB := by
  have hbit (k : Fin 16) (j : Fin (2 * 2)) :
      (bitsToFinEquiv 4).symm k j = k.val.testBit j.val :=
    bitsToFinEquiv_symm_apply 4 k j
  rw [isTransposeEncoding_iff]
  intro r s
  funext i
  rw [cnotPairMap_apply]
  simp only [paperMatrixB, Equiv.trans_apply, hbit]
  revert r s i
  decide

/-- `cnotTransposeCircuit 2` transposes every `4 × 4` matrix `A` encoded via `paperMatrixB`
(§5.1). -/
theorem paperMatrixB_cnot_transpose (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (cnotTransposeCircuit 2).eval (encodeMatrix paperMatrixB A) = encodeMatrix paperMatrixB Aᵀ :=
  eval_encodeMatrix_eq_transpose (cnotTransposeCircuit 2) (cnotPairMap_involutive 2)
    (cnotTransposeCircuit_eval_ket 2) paperMatrixB_isTransposeEncoding A

private def paperMatrixD_idx (p : Fin 4 × Fin 4) : Fin 16 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 4  | 0, 3 => 6
  | 1, 0 => 2  | 1, 1 => 3  | 1, 2 => 5  | 1, 3 => 7
  | 2, 0 => 8  | 2, 1 => 10 | 2, 2 => 12 | 2, 3 => 13
  | 3, 0 => 9  | 3, 1 => 11 | 3, 2 => 14 | _, _ => 15

private def paperMatrixD_inv (k : Fin 16) : Fin 4 × Fin 4 :=
  match k.val with
  | 0  => (0, 0) | 1  => (0, 1) | 2  => (1, 0) | 3  => (1, 1)
  | 4  => (0, 2) | 5  => (1, 2) | 6  => (0, 3) | 7  => (1, 3)
  | 8  => (2, 0) | 9  => (3, 0) | 10 => (2, 1) | 11 => (3, 1)
  | 12 => (2, 2) | 13 => (2, 3) | 14 => (3, 2) | _  => (3, 3)

private def paperMatrixD_finEquiv : Fin 4 × Fin 4 ≃ Fin 16 where
  toFun := paperMatrixD_idx
  invFun := paperMatrixD_inv
  left_inv := by intro ⟨r, s⟩; revert r s; decide
  right_inv := by intro k; revert k; decide

/-- The paper's explicit `4 × 4` basis matrix `D` for 4-qubit SWAP transposition
(§5.2, lines 617–622). -/
public def paperMatrixD : Fin 4 × Fin 4 ≃ (Fin 4 → Bool) :=
  paperMatrixD_finEquiv.trans (bitsToFinEquiv 4).symm

/-- `paperMatrixD` is transpose-compatible with `swapPairMap 2` (§5.2, lines 617–622). -/
theorem paperMatrixD_isTransposeEncoding : IsTransposeEncoding (swapPairMap 2) paperMatrixD := by
  have hbit (k : Fin 16) (j : Fin (2 * 2)) :
      (bitsToFinEquiv 4).symm k j = k.val.testBit j.val :=
    bitsToFinEquiv_symm_apply 4 k j
  rw [isTransposeEncoding_iff]
  intro r s
  funext i
  rw [swapPairMap_apply]
  simp only [paperMatrixD, Equiv.trans_apply, hbit]
  revert r s i
  decide

/-- The `4 × 4` example matrix `X = [[0,1,2,3],[4,5,6,7],[8,9,10,11],[12,13,14,15]]` used in both
§5.1.1 (lines 521–526) and §5.2 (lines 628–633). -/
public def paperExampleX : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun r s ↦ 4 * r.val + s.val

/-- Sum of entries of `paperExampleX` is `120` (§5.1.1, line 537). -/
theorem sum_paperExampleX : ∑ r : Fin 4, ∑ s : Fin 4, paperExampleX r s = 120 := by
  decide

/-- Sum of squared entries of `paperExampleX` is `1240` (§5.2, line 638). -/
theorem sum_sq_paperExampleX : ∑ r : Fin 4, ∑ s : Fin 4, (paperExampleX r s) ^ 2 = 1240 := by
  decide

/-- **Verification of the §5.1.1 CNOT Simulation (lines 520–592)**:
Encoding `√(X r s / 120)` onto `paperMatrixB` yields a unit quantum state whose measurement
probabilities after `cnotTransposeCircuit 2`, multiplied by `120`, exactly recover `Xᵀ`. -/
theorem paperExampleX_cnot_sqrt_recover :
    let A : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun r s ↦ (Real.sqrt ((paperExampleX r s : ℝ) / 120) : ℂ)
    ‖encodeMatrix paperMatrixB A‖ = 1 ∧
    ∀ r s : Fin 4,
      120 * measureProb ((cnotTransposeCircuit 2).eval (encodeMatrix paperMatrixB A))
        {paperMatrixB (r, s)} = (paperExampleX s r : ℝ) := by
  intro A
  have hsq : ‖encodeMatrix paperMatrixB A‖ ^ 2 = 1 := by
    rw [norm_sq_encodeMatrix]
    have hterm (r s : Fin 4) : ‖A r s‖ ^ 2 = (paperExampleX r s : ℝ) / 120 := by
      simp only [A, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 120))]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : (∑ r : Fin 4, ∑ s : Fin 4, (paperExampleX r s : ℝ)) = 120 := by
      exact_mod_cast sum_paperExampleX
    rw [hsum]
    norm_num
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq), fun r s ↦ ?_⟩
  rw [measureProb_eval_encodeMatrix_singleton (cnotTransposeCircuit 2) (cnotPairMap_involutive 2)
    (cnotTransposeCircuit_eval_ket 2) paperMatrixB_isTransposeEncoding A r s]
  simp only [A, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 120))]
  ring

/-- **Verification of the §5.2 Controlled-SWAP Simulation (lines 628–661)**:
Encoding `X r s / √1240` onto `paperMatrixD` yields a unit quantum state; with switch gate
`U₃(π, 0, π)`, `cswapTransposeCircuit 2` outputs `Xᵀ / √1240`, and scaling by `√1240` recovers
`Xᵀ` exactly. -/
theorem paperExampleX_cswap_recover :
    let A : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun r s ↦ ((paperExampleX r s : ℝ) / Real.sqrt 1240 : ℂ)
    ‖encodeMatrix paperMatrixD A‖ = 1 ∧
    (cswapTransposeCircuit 2).eval
      (embedSwitch 2 (unitaryEquiv (u3Gate π 0 π) (ket false)) (encodeMatrix paperMatrixD A)) =
      embedSwitch 2 (ket true) (encodeMatrix paperMatrixD Aᵀ) ∧
    ∀ r s : Fin 4, (Real.sqrt 1240 : ℂ) * Aᵀ r s = (paperExampleX s r : ℂ) := by
  intro A
  have hsqrt_ne : (Real.sqrt 1240 : ℝ) ≠ 0 := by positivity
  have hsq : ‖encodeMatrix paperMatrixD A‖ ^ 2 = 1 := by
    rw [norm_sq_encodeMatrix]
    have hterm (r s : Fin 4) : ‖A r s‖ ^ 2 = ((paperExampleX r s : ℝ) ^ 2) / 1240 := by
      simp only [A, Matrix.of_apply, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1240)]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : (∑ r : Fin 4, ∑ s : Fin 4, ((paperExampleX r s : ℝ) ^ 2)) = 1240 := by
      exact_mod_cast sum_sq_paperExampleX
    rw [hsum]
    norm_num
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq),
    cswapTranspose_enabled 2 paperMatrixD_isTransposeEncoding A, fun r s ↦ ?_⟩
  simp only [Matrix.transpose_apply, A, Matrix.of_apply]
  have hne : (Real.sqrt 1240 : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
  rw [mul_div_cancel₀ _ hne, Complex.ofReal_natCast]

/-- **Verification of the §5.3 Rectangular `2 × 3` Matrix Example (lines 666–675)**:
A `2 × 3` matrix `E` requires `minSquareQubitHalf 2 3 = 2` (a `4 × 4` zero-padded matrix on `4`
qubits), and `cnotTransposeCircuit 2` with `paperMatrixB` recovers `Eᵀ` in the top-left `3 × 2`
block. -/
theorem rectangular_two_by_three_transpose (E : Matrix (Fin 2) (Fin 3) ℂ) :
    minSquareQubitHalf 2 3 = 2 ∧
    ∀ (j : Fin 3) (i : Fin 2),
      ((cnotTransposeCircuit 2).eval
        (encodeMatrix paperMatrixB (padMatrixToSquare 4 E))).ofLp
        (paperMatrixB (Fin.castLE (by decide : 3 ≤ 4) j, Fin.castLE (by decide : 2 ≤ 4) i)) =
        Eᵀ j i := by
  have hmin : minSquareQubitHalf 2 3 = 2 := by
    rw [minSquareQubitHalf_eq]
    decide
  refine ⟨hmin, fun j i ↦ ?_⟩
  rw [paperMatrixB_cnot_transpose, encodeMatrix_apply,
    padMatrixToSquare_transpose_extract (by decide : 2 ≤ 4) (by decide : 3 ≤ 4)]

end Papers.arxiv_2305_05953
