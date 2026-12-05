module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2311_11943.BlockMGS
public import Papers.arxiv_2311_11943.EncodingAndMDS
public import Papers.arxiv_2311_11943.SequentialMGS

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Way Checksum Preservation, Output Retrieval, and Householder/Givens Contrast

This module formalizes the two-way vertical and horizontal checksum-preservation invariants for
sequential and block/parallel Modified Gram-Schmidt (MGS / PBMGS), the final block QR factorization
form, the systematic `n × n` output-retrieval bridges for both sequential and block MGS, and the
Householder reflection and Givens rotation vertical-checksum counterexamples from Quang Minh Nguyen,
Iain Weissburg, and Haewon Jeong, *"Coded Computing for Fault-Tolerant Parallel QR Decomposition"*
(`arXiv:2311.11943v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.botRows_seqMGS_eq_mul_topRows`,
  `botRows_blockMGSQ_eq_mul_topRows`, `lem_2way_checksum_seqMGS`,
  `lem_2way_checksum_blockMGS`, `corol_final_form_seqMGS`, `corol_final_form_blockMGS`:
  two-way vertical and horizontal checksum-preservation invariants and final block QR
  factorizations for sequential and parallel MGS.
* `Papers.arxiv_2311_11943.vertEncoded_retrieval_seqMGS`, `vertEncoded_retrieval_blockMGS`,
  `systematic_retrieval_seqMGS`, `systematic_retrieval_blockMGS`: vertically-encoded and systematic
  `n × n` output-retrieval bridges for sequential and parallel MGS.
* `Papers.arxiv_2311_11943.rightCols_mul_encodedMatrix`,
  `rightCols_householder_mul_encodedMatrix`, `rightCols_givensMatrix_mul_encodedMatrix`,
  `rem_householder_breaks_vertical_checksum`, `rem_givens_breaks_vertical_checksum`: universal
  horizontal-checksum preservation under left transformations contrasted with concrete full-rank
  Householder reflection and Givens rotation counterexamples breaking vertical checksums.

## Source correspondence

* Section 3.3 (`sysmod.tex:138-170`, Lemma 3.2 `\label{lem:2way_checksum}`,
  `\eqref{eq:2way_checksum1}`, `\eqref{eq:2way_checksum2}`, Corollary 3.3
  `\label{corol: final_form}`, `\eqref{reduced_QR}`) and Appendix B
  (`ex_article.tex:454-600, 663-696, 723-765`): `botRows_seqMGS_eq_mul_topRows`,
  `botRows_blockMGSQ_eq_mul_topRows`, `lem_2way_checksum_seqMGS`, `lem_2way_checksum_blockMGS`,
  `corol_final_form_seqMGS`, `corol_final_form_blockMGS`.
* Section 3.5 (`sysmod.tex:234`) and Section 5 (`q_factor_protection.tex:13-20`,
  `\eqref{encoded_qr_compute}`): `vertEncoded_retrieval_seqMGS`,
  `vertEncoded_retrieval_blockMGS`, `systematic_retrieval_seqMGS`,
  `systematic_retrieval_blockMGS`.
* Section 3.3 (`sysmod.tex:204-211`, Remark 3.4): `rightCols_mul_encodedMatrix`,
  `rightCols_householder_mul_encodedMatrix`, `rightCols_givensMatrix_mul_encodedMatrix`,
  `rem_householder_breaks_vertical_checksum`, `rem_givens_breaks_vertical_checksum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11943

open PaperLib.Matrix
open scoped Matrix

/-! ### Two-Way Checksum Preservation and Final Block QR Form -/

section ChecksumPreservation

/-- Vertical checksum preservation (`botRows = Gv * topRows`) holds at every step `t` of sequential
MGS on any vertically-encoded `(n + c) × K` matrix `M`. -/
theorem botRows_seqMGS_eq_mul_topRows {n c K : ℕ} (Gv : Matrix (Fin c) (Fin n) ℝ)
    {M : Matrix (Fin (n + c)) (Fin K) ℝ} (hM : botRows M = Gv * topRows M) (t : ℕ) :
    botRows (seqMGSU M t) = Gv * topRows (seqMGSU M t) ∧
    botRows (seqMGSQ M t) = Gv * topRows (seqMGSQ M t) := by
  induction t with
  | zero => simp [hM]
  | succ s ih =>
    by_cases hs : s < K
    · let k : Fin K := ⟨s, hs⟩
      let alpha := (colL2Norm ((seqMGSU M s).col k))⁻¹
      refine ⟨?_, ?_⟩
      · ext i j
        by_cases hkj : k < j
        · let beta := dotProduct (alpha • (seqMGSU M s).col k) ((seqMGSU M s).col j)
          have hbot_u := congrFun (congrFun ih.1 i) j
          have hbot_k := congrFun (congrFun ih.1 i) k
          simp only [botRows_apply, topRows_apply, Matrix.mul_apply] at hbot_u hbot_k ⊢
          rw [seqMGSU_succ_of_lt M hs]
          simp only [Matrix.of_apply, k, hkj, ↓reduceIte]
          have h1 : seqMGSU M s (Fin.natAdd n i) j -
              beta * (alpha • (seqMGSU M s).col k) (Fin.natAdd n i) =
            (∑ x : Fin n, Gv i x * seqMGSU M s (Fin.castAdd c x) j) -
              beta * alpha * ∑ x : Fin n, Gv i x * seqMGSU M s (Fin.castAdd c x) k := by
            rw [hbot_u, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hbot_k]
            ring
          change seqMGSU M s (Fin.natAdd n i) j -
              beta * (alpha • (seqMGSU M s).col k) (Fin.natAdd n i) = _
          rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
          ring
        · have hbot_u := congrFun (congrFun ih.1 i) j
          simp only [botRows_apply, topRows_apply, Matrix.mul_apply] at hbot_u ⊢
          rw [seqMGSU_succ_of_lt M hs]
          simpa [k, hkj] using hbot_u
      · ext i j
        by_cases hjk : j = k
        · subst hjk
          have hbot_k := congrFun (congrFun ih.1 i) k
          simp only [botRows_apply, topRows_apply, Matrix.mul_apply] at hbot_k ⊢
          rw [seqMGSQ_succ_of_lt M hs]
          simp only [Matrix.of_apply, k, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
          rw [hbot_k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        · have hbot_q := congrFun (congrFun ih.2 i) j
          simp only [botRows_apply, topRows_apply, Matrix.mul_apply] at hbot_q ⊢
          rw [seqMGSQ_succ_of_lt M hs]
          simpa [k, hjk] using hbot_q
    · rw [seqMGSU_succ_of_ge M (Nat.not_lt.mp hs), seqMGSQ_succ_of_ge M (Nat.not_lt.mp hs)]
      exact ih

/-- Vertical checksum preservation (`botRows = Gv * topRows`) holds at every block step `t` of
Block / Parallel MGS on any vertically-encoded `(n + c) × K` matrix `M`. -/
theorem botRows_blockMGSQ_eq_mul_topRows {n c K : ℕ} (Gv : Matrix (Fin c) (Fin n) ℝ)
    {M : Matrix (Fin (n + c)) (Fin K) ℝ} (hM : botRows M = Gv * topRows M) (b t : ℕ) :
    botRows (blockMGSQ M b t) = Gv * topRows (blockMGSQ M b t) := by
  induction t with
  | zero => simpa using hM
  | succ s ih =>
    by_cases hs : (s + 1) * b ≤ K
    · let panelIn := (blockMGSQ M b s).submatrix id (blockPanelIdx b s hs)
      let barQ := seqMGSQ panelIn b
      have hpanel : botRows panelIn = Gv * topRows panelIn := by
        ext i u
        have h := congrFun (congrFun ih i) (blockPanelIdx b s hs u)
        simpa [panelIn, Matrix.mul_apply] using h
      have hbarQ : botRows barQ = Gv * topRows barQ :=
        (botRows_seqMGS_eq_mul_topRows Gv hpanel b).2
      ext i j
      by_cases hj1 : j.1 < s * b
      · have h := congrFun (congrFun ih i) j
        simp only [botRows_apply, topRows_apply, Matrix.mul_apply] at h ⊢
        rw [blockMGSQ_succ_of_le M b s hs]
        simpa [hj1] using h
      · by_cases hj2 : j.1 < (s + 1) * b
        · have h := congrFun (congrFun hbarQ i) ⟨j.1 - s * b, blockPanelOffset_lt hj2⟩
          simp only [botRows_apply, topRows_apply, Matrix.mul_apply] at h ⊢
          rw [blockMGSQ_succ_of_le M b s hs]
          simpa [hj1, hj2, barQ, panelIn] using h
        · let B := barQᵀ * blockMGSQ M b s
          have h1 := congrFun (congrFun ih i) j
          have h2_mat : botRows (barQ * B) = Gv * topRows (barQ * B) := by
            rw [botRows_mul, topRows_mul, hbarQ, Matrix.mul_assoc]
          have h2 : (barQ * B) (Fin.natAdd n i) j =
              ∑ x : Fin n, Gv i x * (barQ * B) (Fin.castAdd c x) j := by
            have h2' := congrFun (congrFun h2_mat i) j
            rw [botRows_apply, Matrix.mul_apply (M := Gv)] at h2'
            simpa only [topRows_apply] using h2'
          simp only [botRows_apply, topRows_apply, Matrix.mul_apply] at h1 ⊢
          rw [blockMGSQ_succ_of_le M b s hs]
          simp only [Matrix.of_apply, hj1, ↓reduceIte, hj2, ↓reduceDIte]
          change blockMGSQ M b s (Fin.natAdd n i) j - (barQ * B) (Fin.natAdd n i) j =
            ∑ x : Fin n, Gv i x *
              (blockMGSQ M b s (Fin.castAdd c x) j - (barQ * B) (Fin.castAdd c x) j)
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [h1, h2]
    · rw [blockMGSQ_succ_of_gt M b s hs]
      exact ih

/-- Two-way checksum preservation for sequential Modified Gram-Schmidt: at every step `t : ℕ` on
`A_tilde = encodedMatrix A Gv Gh`, vertical checksums protect `U` and `Q`
(`botRows = Gv * topRows`) and horizontal checksums protect `R` (`rightCols = leftCols * Gh`). -/
theorem lem_2way_checksum_seqMGS {n c d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ) (t : ℕ) :
    let A_tilde := encodedMatrix A Gv Gh
    botRows (seqMGSU A_tilde t) = Gv * topRows (seqMGSU A_tilde t) ∧
    botRows (seqMGSQ A_tilde t) = Gv * topRows (seqMGSQ A_tilde t) ∧
    rightCols (seqMGSR A_tilde t) = leftCols (seqMGSR A_tilde t) * Gh := by
  intro A_tilde
  have hR : rightCols (seqMGSR A_tilde t) = leftCols (seqMGSR A_tilde t) * Gh := by
    induction t with
    | zero => simp
    | succ s ih =>
      by_cases hs : s < n + d
      · let k : Fin (n + d) := ⟨s, hs⟩
        ext i j
        by_cases hik : i = k
        · subst hik
          have hobs := (obs_seqMGS_preserve A_tilde k).2
          have hr_eq : rightCols (seqMGSR A_tilde (s + 1)) k j =
              (Matrix.vecMul ((seqMGSQ A_tilde (s + 1)).col k) (rightCols A_tilde)) j := by
            rw [rightCols_apply, show s = k.1 from rfl, congrFun hobs (Fin.natAdd n j)]
            simp [Matrix.vecMul, dotProduct]
          have hl_eq : (leftCols (seqMGSR A_tilde (s + 1)) * Gh) k j =
              (Matrix.vecMul (Matrix.vecMul ((seqMGSQ A_tilde (s + 1)).col k) (leftCols A_tilde))
                Gh) j := by
            simp only [Matrix.mul_apply, leftCols_apply, Matrix.vecMul, dotProduct]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [show s = k.1 from rfl, congrFun hobs (Fin.castAdd d x)]
            rfl
          rw [hr_eq, hl_eq, rightCols_encodedMatrix A Gv Gh, Matrix.vecMul_vecMul]
        · have hi_old : ∀ u : Fin (n + d),
              seqMGSR A_tilde (s + 1) i u = seqMGSR A_tilde s i u :=
            seqMGSR_succ_of_ne A_tilde hs hik
          have hih := congrFun (congrFun ih i) j
          simp only [rightCols_apply, leftCols_apply, Matrix.mul_apply] at hih ⊢
          simpa [hi_old] using hih
      · rw [seqMGSR_succ_of_ge A_tilde (Nat.not_lt.mp hs)]
        exact ih
  obtain ⟨hU, hQ⟩ := botRows_seqMGS_eq_mul_topRows Gv (botRows_encodedMatrix A Gv Gh) t
  exact ⟨hU, hQ, hR⟩

/-- Two-way checksum preservation for Block / Parallel Modified Gram-Schmidt: at every block step
`t : ℕ` with block width `b` on `A_tilde = encodedMatrix A Gv Gh`, vertical checksums protect `Q`
(`botRows = Gv * topRows`) and horizontal checksums protect `R` (`rightCols = leftCols * Gh`). -/
theorem lem_2way_checksum_blockMGS {n c d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ) (b t : ℕ) :
    let A_tilde := encodedMatrix A Gv Gh
    botRows (blockMGSQ A_tilde b t) = Gv * topRows (blockMGSQ A_tilde b t) ∧
    rightCols (blockMGSR A_tilde b t) = leftCols (blockMGSR A_tilde b t) * Gh := by
  intro A_tilde
  refine ⟨botRows_blockMGSQ_eq_mul_topRows Gv (botRows_encodedMatrix A Gv Gh) b t, ?_⟩
  induction t with
  | zero => simp
  | succ s ih =>
    by_cases hs : (s + 1) * b ≤ n + d
    · ext i j
      by_cases hi : s * b ≤ i.1 ∧ i.1 < (s + 1) * b
      · let s_i : Fin b := ⟨i.1 - s * b, blockPanelOffset_lt hi.2⟩
        have hi_idx : blockPanelIdx b s hs s_i = i := by ext; simp [s_i]; omega
        have hobs := obs_parMGS_preserve_of_le A_tilde hs
        have hrow : ∀ u : Fin (n + d),
            blockMGSR A_tilde b (s + 1) i u = ((blockMGSBarQ A_tilde b s)ᵀ * A_tilde) s_i u := by
          intro u
          have := congrFun (congrFun hobs s_i) u
          simpa [hi_idx] using this
        have hrw : rightCols ((blockMGSBarQ A_tilde b s)ᵀ * A_tilde) =
            leftCols ((blockMGSBarQ A_tilde b s)ᵀ * A_tilde) * Gh := by
          rw [rightCols_mul, leftCols_mul, rightCols_encodedMatrix A Gv Gh, Matrix.mul_assoc]
        have h := congrFun (congrFun hrw s_i) j
        rw [rightCols_apply, Matrix.mul_apply (M := leftCols _)] at h
        rw [rightCols_apply, Matrix.mul_apply, hrow]
        refine h.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
        rw [leftCols_apply, leftCols_apply, hrow]
      · have hi_old : ∀ u : Fin (n + d),
            blockMGSR A_tilde b (s + 1) i u = blockMGSR A_tilde b s i u := fun u ↦ by
          rw [blockMGSR_succ_of_le A_tilde b s hs]
          simp [hi]
        have h := congrFun (congrFun ih i) j
        simp only [rightCols_apply, leftCols_apply, Matrix.mul_apply] at h ⊢
        simpa [hi_old] using h
    · rw [blockMGSR_succ_of_gt A_tilde b s hs]
      exact ih

/-- Final block QR factorization form for sequential Modified Gram-Schmidt:
`A_tilde = [Q₁; Gv * Q₁] * [R₁ | R₁ * Gh]`. -/
theorem corol_final_form_seqMGS {n c d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ) :
    let A_tilde := encodedMatrix A Gv Gh
    let Q₁ := topRows (seqMGSQ A_tilde (n + d))
    let R₁ := leftCols (seqMGSR A_tilde (n + d))
    A_tilde =
      (Matrix.fromRows Q₁ (Gv * Q₁)).reindex finSumFinEquiv (Equiv.refl (Fin (n + d))) *
        (Matrix.fromCols R₁ (R₁ * Gh)).reindex (Equiv.refl (Fin (n + d))) finSumFinEquiv := by
  intro A_tilde Q₁ R₁
  obtain ⟨_, hQ, hR⟩ := lem_2way_checksum_seqMGS A Gv Gh (n + d)
  conv_lhs => rw [seqMGS_mul_eq A_tilde]
  congr 1
  · rw [← fromRows_topRows_botRows_reindex (seqMGSQ A_tilde (n + d)), hQ]
  · rw [← fromCols_leftCols_rightCols_reindex (seqMGSR A_tilde (n + d)), hR]

/-- Final block QR factorization form for Block / Parallel Modified Gram-Schmidt: when
`n + d = T * b`, `A_tilde = [Q₁; Gv * Q₁] * [R₁ | R₁ * Gh]`. -/
theorem corol_final_form_blockMGS {n c d T b : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ) (hN : n + d = T * b) :
    let A_tilde := encodedMatrix A Gv Gh
    let Q₁ := topRows (blockMGSQ A_tilde b T)
    let R₁ := leftCols (blockMGSR A_tilde b T)
    A_tilde =
      (Matrix.fromRows Q₁ (Gv * Q₁)).reindex finSumFinEquiv (Equiv.refl (Fin (n + d))) *
        (Matrix.fromCols R₁ (R₁ * Gh)).reindex (Equiv.refl (Fin (n + d))) finSumFinEquiv := by
  intro A_tilde Q₁ R₁
  obtain ⟨hQ, hR⟩ := lem_2way_checksum_blockMGS A Gv Gh b T
  conv_lhs => rw [blockMGS_mul_eq A_tilde hN]
  congr 1
  · rw [← fromRows_topRows_botRows_reindex (blockMGSQ A_tilde b T), hQ]
  · rw [← fromCols_leftCols_rightCols_reindex (blockMGSR A_tilde b T), hR]

end ChecksumPreservation

/-! ### Systematic `n × n` Output Retrieval Bridges -/

section OutputRetrieval

private lemma leftCols_topRows_comm {m c n d : ℕ} (M : Matrix (Fin (m + c)) (Fin (n + d)) ℝ) :
    leftCols (topRows M) = topRows (leftCols M) := by
  ext i j; simp

private lemma linearIndependent_col_vertEncodedMatrix {n c : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (Gv : Matrix (Fin c) (Fin n) ℝ) :
    LinearIndependent ℝ (vertEncodedMatrix A Gv).col := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hAg : A.mulVec g = 0 := by
    ext i
    have hi := congrFun hg (Fin.castAdd c i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm, ← topRows_apply] using hi
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
  have hg0 : g = 0 := hinj (hAg.trans A.mulVec_zero.symm)
  exact fun j ↦ congrFun hg0 j

/-- Output-retrieval theorem for vertically-encoded sequential MGS: when
`A : Matrix (Fin n) (Fin n) ℝ` has unit determinant, running sequential MGS on
`vertEncodedMatrix A Gv` produces `Q₁` and upper-triangular invertible `R` such that
`seqMGSQ (vertEncodedMatrix A Gv) n = vertEncodedMatrix Q₁ Gv`,
`(vertEncodedMatrix Q₁ Gv).IsUnitaryCols`, and `A = Q₁ * R`. -/
theorem vertEncoded_retrieval_seqMGS {n c : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (Gv : Matrix (Fin c) (Fin n) ℝ) :
    let V := vertEncodedMatrix A Gv
    let Q₁ := topRows (seqMGSQ V n)
    let R := seqMGSR V n
    seqMGSQ V n = vertEncodedMatrix Q₁ Gv ∧
    (vertEncodedMatrix Q₁ Gv).IsUnitaryCols ∧
    R.IsUpperTriangular ∧
    IsUnit R.det ∧
    (∀ k : Fin n, 0 < R k k) ∧
    A = Q₁ * R := by
  intro V Q₁ R
  have hlin : LinearIndependent ℝ V.col := linearIndependent_col_vertEncodedMatrix hA Gv
  have hbot : botRows (seqMGSQ V n) = Gv * Q₁ :=
    (botRows_seqMGS_eq_mul_topRows Gv (by simp [V]) n).2
  have hQeq : seqMGSQ V n = vertEncodedMatrix Q₁ Gv := by
    refine eq_of_topRows_eq_and_botRows_eq ?_ ?_
    · simp [Q₁]
    · rw [hbot, botRows_vertEncodedMatrix]
  have hunit : (vertEncodedMatrix Q₁ Gv).IsUnitaryCols := by
    rw [← hQeq]
    exact isUnitaryCols_seqMGSQ_of_linearIndependent hlin
  have hfac : A = Q₁ * R := by
    have htop := congrArg topRows (seqMGS_mul_eq V)
    simpa [V, Q₁, R, topRows_mul] using htop
  exact ⟨hQeq, hunit, isUpperTriangular_seqMGSR V n,
    isUnit_det_seqMGSR_of_linearIndependent hlin,
    seqMGSR_diag_pos_of_linearIndependent hlin, hfac⟩

/-- Output-retrieval theorem for vertically-encoded Block / Parallel MGS: when `A` has unit
determinant and `n = T * b`, running `T` block iterations of width `b` on `vertEncodedMatrix A Gv`
produces `Q₁` and upper-triangular invertible `R` such that
`blockMGSQ (vertEncodedMatrix A Gv) b T = vertEncodedMatrix Q₁ Gv`,
`(vertEncodedMatrix Q₁ Gv).IsUnitaryCols`, and `A = Q₁ * R`. -/
theorem vertEncoded_retrieval_blockMGS {n c T b : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (Gv : Matrix (Fin c) (Fin n) ℝ) (hn : n = T * b) :
    let V := vertEncodedMatrix A Gv
    let Q₁ := topRows (blockMGSQ V b T)
    let R := blockMGSR V b T
    blockMGSQ V b T = vertEncodedMatrix Q₁ Gv ∧
    (vertEncodedMatrix Q₁ Gv).IsUnitaryCols ∧
    R.IsUpperTriangular ∧
    IsUnit R.det ∧
    (∀ k : Fin n, 0 < R k k) ∧
    A = Q₁ * R := by
  intro V Q₁ R
  have hlin : LinearIndependent ℝ V.col := linearIndependent_col_vertEncodedMatrix hA Gv
  have hbot : botRows (blockMGSQ V b T) = Gv * Q₁ :=
    botRows_blockMGSQ_eq_mul_topRows Gv (by simp [V]) b T
  have hQeq : blockMGSQ V b T = vertEncodedMatrix Q₁ Gv := by
    refine eq_of_topRows_eq_and_botRows_eq ?_ ?_
    · simp [Q₁]
    · rw [hbot, botRows_vertEncodedMatrix]
  have hunit : (vertEncodedMatrix Q₁ Gv).IsUnitaryCols := by
    rw [← hQeq]
    exact isUnitaryCols_blockMGSQ_of_linearIndependent hlin hn
  have hfac : A = Q₁ * R := by
    have htop := congrArg topRows (blockMGS_mul_eq V hn)
    simpa [V, Q₁, R, topRows_mul] using htop
  exact ⟨hQeq, hunit, isUpperTriangular_blockMGSR V b T,
    isUnit_det_blockMGSR_of_linearIndependent hlin hn,
    blockMGSR_diag_pos_of_linearIndependent hlin hn, hfac⟩

/-- Systematic `n × n` output-retrieval bridge for two-way encoded sequential MGS: when `A` has
unit determinant, the systematic `n × n` blocks `Q₁_sys` and `R_sys` extracted after all `n + d`
sequential MGS iterations on `encodedMatrix A Gv Gh` satisfy
`(vertEncodedMatrix Q₁_sys Gv).IsUnitaryCols`, `R_sys.IsUpperTriangular`, `IsUnit R_sys.det`,
`A = Q₁_sys * R_sys`, and the trailing `d` rows of `seqMGSR` vanish identically. -/
theorem systematic_retrieval_seqMGS {n c d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ) :
    let A_tilde := encodedMatrix A Gv Gh
    let Q₁_sys := leftCols (topRows (seqMGSQ A_tilde (n + d)))
    let R_sys := topRows (leftCols (seqMGSR A_tilde (n + d)))
    leftCols (seqMGSQ A_tilde (n + d)) = vertEncodedMatrix Q₁_sys Gv ∧
    (vertEncodedMatrix Q₁_sys Gv).IsUnitaryCols ∧
    R_sys.IsUpperTriangular ∧
    IsUnit R_sys.det ∧
    (∀ k : Fin n, 0 < R_sys k k) ∧
    A = Q₁_sys * R_sys ∧
    botRows (seqMGSR A_tilde (n + d)) = 0 := by
  intro A_tilde Q₁_sys R_sys
  let V := vertEncodedMatrix A Gv
  have hleftA : leftCols A_tilde = V := leftCols_encodedMatrix A Gv Gh
  have hQ_stab : leftCols (seqMGSQ A_tilde (n + d)) = seqMGSQ V n := by
    ext m j
    have hgt : (Fin.castAdd d j).1 < n := j.2
    have h1 := congrFun (col_seqMGSQ_of_gt A_tilde (Fin.castAdd d j) (by omega : j.1 < n + d)) m
    have h2 := congrFun (col_seqMGSQ_of_gt A_tilde (Fin.castAdd d j) hgt) m
    have h3 := congrFun (congrFun (leftCols_seqMGS_of_le A_tilde (le_refl n)).2 m) j
    rw [leftCols_apply]
    change (seqMGSQ A_tilde (n + d)).col (Fin.castAdd d j) m = _
    rw [h1, ← h2]
    simpa [hleftA, Matrix.col_apply] using h3
  have hR_stab : R_sys = seqMGSR V n := by
    ext i j
    have hi1 : (Fin.castAdd d i).1 < n + d := by have := i.2; omega
    have hi2 : (Fin.castAdd d i).1 < n := i.2
    have h1 := congrFun (row_seqMGSR_of_gt A_tilde (Fin.castAdd d i) hi1) (Fin.castAdd d j)
    have h2 := congrFun (row_seqMGSR_of_gt A_tilde (Fin.castAdd d i) hi2) (Fin.castAdd d j)
    have h3 := congrFun (congrFun (topRows_leftCols_seqMGSR_of_le A_tilde (le_refl n)) i) j
    simp only [R_sys, topRows_apply, leftCols_apply]
    rw [h1, ← h2, ← hleftA]
    exact h3
  have hQ₁_eq : Q₁_sys = topRows (seqMGSQ V n) := by
    dsimp only [Q₁_sys]
    rw [leftCols_topRows_comm, hQ_stab]
  obtain ⟨hVQ, hunit, htri, hdet, hpos, hfac⟩ := vertEncoded_retrieval_seqMGS hA Gv
  rw [hQ_stab, hR_stab, hQ₁_eq]
  refine ⟨hVQ, hunit, htri, hdet, hpos, hfac, ?_⟩
  have hU_right_n : rightCols (seqMGSU A_tilde n) = 0 := by
    ext m s
    let j := Fin.natAdd n s
    have hdecomp := congrFun (col_eq_col_seqMGSU_add_sum A_tilde j (Nat.le_add_right n s.1)) m
    have hfilt : Finset.univ.filter (fun i : Fin (n + d) ↦ i.1 < n) =
        Finset.univ.image (Fin.castAdd d) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨x, rfl⟩; exact x.2
    have hinj : Function.Injective (Fin.castAdd d : Fin n → Fin (n + d)) :=
      Fin.castAdd_injective n d
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hdecomp
    have hR_right : ∀ x : Fin n,
        seqMGSR A_tilde (n + d) (Fin.castAdd d x) j = (seqMGSR V n * Gh) x s := by
      intro x
      have hchk := congrFun (congrFun (lem_2way_checksum_seqMGS A Gv Gh (n + d)).2.2
        (Fin.castAdd d x)) s
      simpa [rightCols_apply, leftCols_apply, Matrix.mul_apply, j, ← hR_stab, R_sys] using hchk
    have hsum_eq : (∑ x : Fin n,
          seqMGSR A_tilde (n + d) (Fin.castAdd d x) j •
            (seqMGSQ A_tilde (n + d)).col (Fin.castAdd d x)) m =
        A_tilde m j := by
      have hA_right : rightCols A_tilde = seqMGSQ V n * (seqMGSR V n * Gh) := by
        rw [rightCols_encodedMatrix A Gv Gh, hleftA, ← Matrix.mul_assoc, ← seqMGS_mul_eq V]
      have hentry := congrFun (congrFun hA_right m) s
      rw [rightCols_apply] at hentry
      rw [hentry, Matrix.mul_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hR_right, mul_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      simpa [Matrix.col_apply] using congrFun (congrFun hQ_stab m) x
    rw [rightCols_apply]
    change (seqMGSU A_tilde n).col j m = 0
    rw [Pi.add_apply, hsum_eq, Matrix.col_apply] at hdecomp
    linarith
  have hU_right_ge : ∀ t : ℕ, n ≤ t → rightCols (seqMGSU A_tilde t) = 0 := by
    intro t hnt
    induction t, hnt using Nat.le_induction with
    | base => exact hU_right_n
    | succ u hnu ih =>
      by_cases hu : u < n + d
      · let k : Fin (n + d) := ⟨u, hu⟩
        have huk : k = Fin.natAdd n ⟨u - n, by omega⟩ := by ext; simp [k]; omega
        have hcol_k : (seqMGSU A_tilde u).col k = 0 := by
          ext m
          have hu_idx := congrFun (congrFun ih m) ⟨u - n, by omega⟩
          rw [rightCols_apply, ← huk] at hu_idx
          simpa [Matrix.col_apply] using hu_idx
        ext m s
        rw [rightCols_apply, seqMGSU_succ_of_lt A_tilde hu]
        simp [k, hcol_k,
          show seqMGSU A_tilde u m (Fin.natAdd n s) = 0 by
            simpa using congrFun (congrFun ih m) s]
      · rw [seqMGSU_succ_of_ge A_tilde (Nat.not_lt.mp hu), ih]
  ext s j
  let k := Fin.natAdd n s
  have hk_lt : k.1 < n + d := k.2
  rw [botRows_apply, congrFun (row_seqMGSR_of_gt A_tilde k hk_lt) j]
  have hcol0 : (seqMGSU A_tilde k.1).col k = 0 := by
    ext m
    have h0 := congrFun (congrFun (hU_right_ge k.1 (Nat.le_add_right n s.1)) m) s
    simpa [k, Matrix.col_apply] using h0
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact seqMGSR_succ_below A_tilde hjk
  · simp [seqMGSR_succ_diag, hcol0]
  · rw [seqMGSR_succ_above A_tilde hkj, col_seqMGSQ_succ_self, hcol0]
    simp

/-- Systematic `n × n` output-retrieval bridge for two-way encoded Block / Parallel MGS: when `A`
has unit determinant, `n = T_sys * b`, and `d = T_chk * b`, running all `T_sys + T_chk` block
iterations of width `b` on `encodedMatrix A Gv Gh` produces an exact block QR factorization whose
systematic `n × n` blocks `Q₁_sys` and `R_sys` satisfy
`(vertEncodedMatrix Q₁_sys Gv).IsUnitaryCols`, `R_sys.IsUpperTriangular`, `IsUnit R_sys.det`,
`A = Q₁_sys * R_sys`, and whose trailing `d` rows of `blockMGSR` vanish identically. -/
theorem systematic_retrieval_blockMGS {n c d T_sys T_chk b : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ)
    (hn : n = T_sys * b) (hd : d = T_chk * b) :
    let A_tilde := encodedMatrix A Gv Gh
    let Q₁_sys := leftCols (topRows (blockMGSQ A_tilde b (T_sys + T_chk)))
    let R_sys := topRows (leftCols (blockMGSR A_tilde b (T_sys + T_chk)))
    A_tilde = blockMGSQ A_tilde b (T_sys + T_chk) * blockMGSR A_tilde b (T_sys + T_chk) ∧
    leftCols (blockMGSQ A_tilde b (T_sys + T_chk)) = vertEncodedMatrix Q₁_sys Gv ∧
    (vertEncodedMatrix Q₁_sys Gv).IsUnitaryCols ∧
    R_sys.IsUpperTriangular ∧
    IsUnit R_sys.det ∧
    (∀ k : Fin n, 0 < R_sys k k) ∧
    A = Q₁_sys * R_sys ∧
    botRows (blockMGSR A_tilde b (T_sys + T_chk)) = 0 := by
  intro A_tilde Q₁_sys R_sys
  let V := vertEncodedMatrix A Gv
  have hnd : n + d = (T_sys + T_chk) * b := by rw [hn, hd, Nat.add_mul]
  have hleftA : leftCols A_tilde = V := leftCols_encodedMatrix A Gv Gh
  have hQ_Tsys : leftCols (blockMGSQ A_tilde b T_sys) = blockMGSQ V b T_sys := by
    rw [leftCols_blockMGSQ_of_le A_tilde hn (le_refl T_sys), hleftA]
  have hQ_stab : leftCols (blockMGSQ A_tilde b (T_sys + T_chk)) = blockMGSQ V b T_sys := by
    rw [leftCols_blockMGSQ_of_ge A_tilde hn (Nat.le_add_right T_sys T_chk), hQ_Tsys]
  have hR_Tsys : topRows (leftCols (blockMGSR A_tilde b T_sys)) = blockMGSR V b T_sys := by
    ext i j
    simpa [hleftA] using
      congrFun (congrFun (topRows_leftCols_blockMGSR_of_le A_tilde hn (le_refl T_sys)) i) j
  have hR_stab : R_sys = blockMGSR V b T_sys := by
    dsimp only [R_sys]
    rw [← leftCols_topRows_comm, topRows_blockMGSR_of_ge A_tilde hn (Nat.le_add_right T_sys T_chk),
      leftCols_topRows_comm]
    exact hR_Tsys
  have hQ₁_eq : Q₁_sys = topRows (blockMGSQ V b T_sys) := by
    dsimp only [Q₁_sys]
    rw [leftCols_topRows_comm, hQ_stab]
  obtain ⟨hVQ, hunit, htri, hdet, hpos, hfac⟩ := vertEncoded_retrieval_blockMGS hA Gv hn
  refine ⟨blockMGS_mul_eq A_tilde hnd, ?_⟩
  rw [hQ_stab, hR_stab, hQ₁_eq]
  refine ⟨hVQ, hunit, htri, hdet, hpos, hfac, ?_⟩
  have hQ_right_Tsys : rightCols (blockMGSQ A_tilde b T_sys) = 0 := by
    ext m s
    let j := Fin.natAdd n s
    have hT_le : T_sys * b ≤ n + d := by omega
    have hj_nlt : ¬ j.1 < n := by simp [j]
    have hdecomp := congrFun (col_eq_blockMGS_decomp A_tilde b T_sys hT_le j) m
    rw [Pi.add_apply] at hdecomp
    simp only [← hn, hj_nlt, ↓reduceIte] at hdecomp
    have hfilt : Finset.univ.filter (fun i : Fin (n + d) ↦ i.1 < n) =
        Finset.univ.image (Fin.castAdd d) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨x, rfl⟩; exact x.2
    have hinj : Function.Injective (Fin.castAdd d : Fin n → Fin (n + d)) :=
      Fin.castAdd_injective n d
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hdecomp
    have hR_right : ∀ x : Fin n,
        blockMGSR A_tilde b T_sys (Fin.castAdd d x) j = (blockMGSR V b T_sys * Gh) x s := by
      intro x
      have hchk := congrFun (congrFun (lem_2way_checksum_blockMGS A Gv Gh b T_sys).2
        (Fin.castAdd d x)) s
      simpa [rightCols_apply, leftCols_apply, Matrix.mul_apply, j, ← hR_Tsys] using hchk
    have hsum_eq : (∑ x : Fin n,
          blockMGSR A_tilde b T_sys (Fin.castAdd d x) j •
            (blockMGSQ A_tilde b T_sys).col (Fin.castAdd d x)) m =
        A_tilde m j := by
      have hA_right : rightCols A_tilde =
          blockMGSQ V b T_sys * (blockMGSR V b T_sys * Gh) := by
        rw [rightCols_encodedMatrix A Gv Gh, hleftA, ← Matrix.mul_assoc,
          ← blockMGS_mul_eq V hn]
      have hentry := congrFun (congrFun hA_right m) s
      rw [rightCols_apply] at hentry
      rw [hentry, Matrix.mul_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hR_right, mul_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      simpa [Matrix.col_apply] using congrFun (congrFun hQ_Tsys m) x
    rw [rightCols_apply]
    change (blockMGSQ A_tilde b T_sys).col j m = 0
    rw [hsum_eq, Matrix.col_apply] at hdecomp
    linarith
  have hR_bot_Tsys : botRows (blockMGSR A_tilde b T_sys) = 0 := by
    ext s j
    rw [botRows_apply]
    exact congrFun (row_blockMGSR_of_ge_mul A_tilde b T_sys (by simp [← hn])) j
  have htrail : ∀ t : ℕ, T_sys ≤ t →
      rightCols (blockMGSQ A_tilde b t) = 0 ∧ botRows (blockMGSR A_tilde b t) = 0 := by
    intro t hTt
    induction t, hTt using Nat.le_induction with
    | base => exact ⟨hQ_right_Tsys, hR_bot_Tsys⟩
    | succ u hTu ih =>
      by_cases hu : (u + 1) * b ≤ n + d
      · have hpanel0 : (blockMGSQ A_tilde b u).submatrix id (blockPanelIdx b u hu) = 0 := by
          ext m v
          let idx := blockPanelIdx b u hu v
          have hv_ge : n ≤ idx.1 := by
            have := Nat.mul_le_mul_right b hTu
            simp [idx]; omega
          have hv_lt : idx.1 < n + d := idx.2
          have hidx : idx = Fin.natAdd n ⟨idx.1 - n, by omega⟩ := by
            ext; simp [Fin.natAdd]; omega
          rw [Matrix.submatrix_apply, id_eq]
          change blockMGSQ A_tilde b u m idx = 0
          rw [hidx, ← rightCols_apply (blockMGSQ A_tilde b u)]
          exact congrFun (congrFun ih.1 m) ⟨idx.1 - n, by omega⟩
        refine ⟨?_, ?_⟩
        · ext m s
          rw [rightCols_apply, blockMGSQ_succ_of_le A_tilde b u hu]
          simp only [Matrix.of_apply, hpanel0, seqMGSQ_zero_matrix]
          split_ifs
          · simpa using congrFun (congrFun ih.1 m) s
          · rfl
          · simpa using congrFun (congrFun ih.1 m) s
        · ext s j
          rw [botRows_apply, blockMGSR_succ_of_le A_tilde b u hu]
          simp only [Matrix.of_apply, hpanel0, seqMGSQ_zero_matrix, seqMGSR_zero_matrix]
          split_ifs
          · rfl
          · rfl
          · simp
          · simpa using congrFun (congrFun ih.2 s) j
      · rw [blockMGSQ_succ_of_gt A_tilde b u hu, blockMGSR_succ_of_gt A_tilde b u hu]
        exact ih
  exact (htrail (T_sys + T_chk) (Nat.le_add_right T_sys T_chk)).2

end OutputRetrieval

/-! ### Contrast with Householder Reflections and Givens Rotations -/

section HouseholderAndGivensContrast

private lemma isTotallyNonsingular_fin_one_row {d : ℕ} (M : Matrix (Fin 1) (Fin d) ℝ)
    (h : ∀ j : Fin d, M 0 j ≠ 0) : IsTotallyNonsingular M := by
  rw [isTotallyNonsingular_def]
  intro k r c
  have hk : k ≤ 1 := by
    simpa using Fintype.card_le_of_embedding r
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply, Fin.eq_zero (r 0)]
    exact (h (c 0)).isUnit

/-- Any left linear transformation `H` (in particular any Householder reflection or Givens
rotation) preserves the horizontal checksum relation `rightCols = leftCols * Gh` on
`encodedMatrix A Gv Gh`. -/
theorem rightCols_mul_encodedMatrix {n c d m : ℕ} (H : Matrix (Fin m) (Fin (n + c)) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (Gv : Matrix (Fin c) (Fin n) ℝ)
    (Gh : Matrix (Fin n) (Fin d) ℝ) :
    rightCols (H * encodedMatrix A Gv Gh) = leftCols (H * encodedMatrix A Gv Gh) * Gh := by
  rw [rightCols_mul, leftCols_mul, rightCols_encodedMatrix A Gv Gh, Matrix.mul_assoc]

/-- Specialization of horizontal checksum preservation to any Householder reflection
`Matrix.householder v`. -/
theorem rightCols_householder_mul_encodedMatrix {n c d : ℕ}
    (v : EuclideanSpace ℝ (Fin (n + c))) (A : Matrix (Fin n) (Fin n) ℝ)
    (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ) :
    rightCols (Matrix.householder v * encodedMatrix A Gv Gh) =
      leftCols (Matrix.householder v * encodedMatrix A Gv Gh) * Gh :=
  rightCols_mul_encodedMatrix (Matrix.householder v) A Gv Gh

/-- Specialization of horizontal checksum preservation to any planar Givens rotation
`Matrix.givensMatrix p q cos_θ sin_θ`. -/
theorem rightCols_givensMatrix_mul_encodedMatrix {n c d : ℕ}
    (p q : Fin (n + c)) (cos_θ sin_θ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Gv : Matrix (Fin c) (Fin n) ℝ) (Gh : Matrix (Fin n) (Fin d) ℝ) :
    rightCols (Matrix.givensMatrix p q cos_θ sin_θ * encodedMatrix A Gv Gh) =
      leftCols (Matrix.givensMatrix p q cos_θ sin_θ * encodedMatrix A Gv Gh) * Gh :=
  rightCols_mul_encodedMatrix (Matrix.givensMatrix p q cos_θ sin_θ) A Gv Gh

/-- Concrete full-rank `2 × 2` counterexample showing that the first Householder reflection
`H = Matrix.householder (Matrix.householderElimVec 0 x)` on `vertEncodedMatrix A Gv` breaks
vertical checksum preservation (`botRows ≠ Gv * topRows`) on `H`, on its thin `3 × 2` prefix
`leftCols H`, and on `H * vertEncodedMatrix A Gv`, while preserving horizontal checksums
`rightCols = leftCols * Gh` for every `Gh`. -/
theorem rem_householder_breaks_vertical_checksum :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 2 else 1)
    let Gv : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -2 else 2
    let V := vertEncodedMatrix A Gv
    let x : EuclideanSpace ℝ (Fin (2 + 1)) := WithLp.toLp 2 (V.col 0)
    let H := Matrix.householder (Matrix.householderElimVec 0 x)
    IsUnit A.det ∧
    IsTotallyNonsingular Gv ∧
    H ∈ Matrix.unitaryGroup (Fin (2 + 1)) ℝ ∧
    botRows H ≠ Gv * topRows H ∧
    botRows (leftCols H) ≠ Gv * topRows (leftCols H) ∧
    botRows (H * V) ≠ Gv * topRows (H * V) ∧
    ∀ {d : ℕ} (Gh : Matrix (Fin 2) (Fin d) ℝ),
      rightCols (H * encodedMatrix A Gv Gh) = leftCols (H * encodedMatrix A Gv Gh) * Gh := by
  intro A Gv V x H
  have hAdet : IsUnit A.det := by
    rw [Matrix.det_fin_two]; norm_num [A]
  have hGv : IsTotallyNonsingular Gv := by
    refine isTotallyNonsingular_fin_one_row Gv fun j ↦ ?_
    fin_cases j <;> norm_num [Gv]
  have hx0 : x.ofLp 0 = 1 := by
    simpa [x, V, A] using congrFun (congrFun (topRows_vertEncodedMatrix A Gv) 0) 0
  have hx1 : x.ofLp 1 = 2 := by
    simpa [x, V, A] using congrFun (congrFun (topRows_vertEncodedMatrix A Gv) 1) 0
  have hx2 : x.ofLp 2 = 2 := by
    have h := congrFun (congrFun (botRows_vertEncodedMatrix A Gv) 0) 0
    simp only [botRows_apply, Matrix.mul_apply, Fin.sum_univ_two, Gv, A] at h
    exact (show x.ofLp 2 = V 2 0 from rfl).trans (h.trans (by norm_num))
  have hx_norm : ‖x‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Fin.sum_univ_two]
    change Real.sqrt (‖x.ofLp 0‖ ^ 2 + (‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 2‖ ^ 2)) = 3
    rw [hx0, hx1, hx2, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  let u := Matrix.householderElimVec 0 x
  have hu_norm_sq : ‖u‖ ^ 2 = 24 := by
    rw [Matrix.norm_sq_householderElimVec, hx_norm, hx0]
    norm_num
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 : ‖u‖ ^ 2 = 0 := by simp [hu0]
    linarith
  have htgt : Matrix.householderTarget 0 x = -3 := by
    rw [Matrix.householderTarget_def, Matrix.householderPhase_def, hx0, hx_norm]
    norm_num
  have hu0 : u.ofLp 0 = 4 := by
    have h := congrFun (congrArg WithLp.ofLp (Matrix.householderElimVec_def 0 x)) 0
    dsimp [u]; rw [h]; simp [hx0, htgt]; norm_num
  have hu1 : u.ofLp 1 = 2 := by
    have := congrFun (congrArg WithLp.ofLp (Matrix.householderElimVec_def 0 x)) 1
    simpa [u, hx1, htgt] using this
  have hu2 : u.ofLp 2 = 2 := by
    have := congrFun (congrArg WithLp.ofLp (Matrix.householderElimVec_def 0 x)) 2
    simpa [u, hx2, htgt] using this
  have hH01 : H 0 1 = -2 / 3 := by
    simp only [H, Matrix.householder_apply, hu_ne, ↓reduceIte, hu_norm_sq, u, hu0, hu1]
    norm_num
  have hH11 : H 1 1 = 2 / 3 := by
    simp only [H, Matrix.householder_apply, hu_ne, ↓reduceIte, hu_norm_sq, u, hu1]
    norm_num
  have hH21 : H 2 1 = -1 / 3 := by
    simp only [H, Matrix.householder_apply, hu_ne, ↓reduceIte, hu_norm_sq, u, hu2, hu1]
    norm_num
  have hH02 : H 0 2 = -2 / 3 := by
    simp only [H, Matrix.householder_apply, hu_ne, ↓reduceIte, hu_norm_sq, u, hu0, hu2]
    norm_num
  have hH12 : H 1 2 = -1 / 3 := by
    simp only [H, Matrix.householder_apply, hu_ne, ↓reduceIte, hu_norm_sq, u, hu1, hu2]
    norm_num
  have hH22 : H 2 2 = 2 / 3 := by
    simp only [H, Matrix.householder_apply, hu_ne, ↓reduceIte, hu_norm_sq, u, hu2]
    norm_num
  have hleft_fail : botRows (leftCols H) ≠ Gv * topRows (leftCols H) := by
    intro heq
    have h := congrFun (congrFun heq 0) 1
    simp only [botRows_apply, leftCols_apply, topRows_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Gv] at h
    have h' : H 2 1 = (-2 : ℝ) * H 0 1 + 2 * H 1 1 := by simpa using h
    rw [hH21, hH01, hH11] at h'
    norm_num at h'
  have hH_fail : botRows H ≠ Gv * topRows H := by
    intro heq
    apply hleft_fail
    rw [botRows_leftCols, topRows_leftCols, heq, leftCols_mul]
  have hHV_fail : botRows (H * V) ≠ Gv * topRows (H * V) := by
    intro heq
    have hV01 : V 0 1 = 0 := by
      simpa [V, A] using congrFun (congrFun (topRows_vertEncodedMatrix A Gv) 0) 1
    have hV11 : V 1 1 = 1 := by
      simpa [V, A] using congrFun (congrFun (topRows_vertEncodedMatrix A Gv) 1) 1
    have hV21 : V 2 1 = 2 := by
      have h := congrFun (congrFun (botRows_vertEncodedMatrix A Gv) 0) 1
      simp only [botRows_apply, Matrix.mul_apply, Fin.sum_univ_two, Gv, A] at h
      exact h.trans (by norm_num)
    have h := congrFun (congrFun heq 0) 1
    simp only [botRows_apply, topRows_apply, Matrix.mul_apply, Fin.sum_univ_succ, Gv] at h
    have h' : H 2 0 * V 0 1 + (H 2 1 * V 1 1 + H 2 2 * V 2 1) =
        (-2 : ℝ) * (H 0 0 * V 0 1 + (H 0 1 * V 1 1 + H 0 2 * V 2 1)) +
          2 * (H 1 0 * V 0 1 + (H 1 1 * V 1 1 + H 1 2 * V 2 1)) := by simpa using h
    rw [hV01, hV11, hV21, hH01, hH02, hH11, hH12, hH21, hH22] at h'
    norm_num at h'
  exact ⟨hAdet, hGv, Matrix.householder_mem_unitaryGroup u, hH_fail, hleft_fail, hHV_fail,
    fun Gh ↦ rightCols_householder_mul_encodedMatrix u A Gv Gh⟩

/-- Concrete full-rank `2 × 2` counterexample showing that the planar Givens rotation
`G_rot = Matrix.givensMatrix 0 1 (Matrix.givensCos (V 0 0) (V 1 0))
(Matrix.givensSin (V 0 0) (V 1 0))` annihilating `(1, 0)` of `V = vertEncodedMatrix A Gv` lies in
`Matrix.unitaryGroup (Fin 3) ℝ` and preserves horizontal checksums `rightCols = leftCols * Gh` for
all `Gh`, yet breaks vertical checksum preservation (`botRows ≠ Gv * topRows`) on `G_rot`, on the
orthogonal factor prefix `leftCols G_rotᵀ`, and on `G_rot * V`. -/
theorem rem_givens_breaks_vertical_checksum :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else 0) else (if j = 0 then 4 else 1)
    let Gv : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -2 else 2
    let V := vertEncodedMatrix A Gv
    let c_rot := Matrix.givensCos (V 0 0) (V 1 0)
    let s_rot := Matrix.givensSin (V 0 0) (V 1 0)
    let G_rot := Matrix.givensMatrix (0 : Fin (2 + 1)) (1 : Fin (2 + 1)) c_rot s_rot
    IsUnit A.det ∧
    IsTotallyNonsingular Gv ∧
    G_rot ∈ Matrix.unitaryGroup (Fin (2 + 1)) ℝ ∧
    (G_rot * V) 1 0 = 0 ∧
    botRows G_rot ≠ Gv * topRows G_rot ∧
    botRows (leftCols G_rotᵀ) ≠ Gv * topRows (leftCols G_rotᵀ) ∧
    botRows (G_rot * V) ≠ Gv * topRows (G_rot * V) ∧
    ∀ {d : ℕ} (Gh : Matrix (Fin 2) (Fin d) ℝ),
      rightCols (G_rot * encodedMatrix A Gv Gh) =
        leftCols (G_rot * encodedMatrix A Gv Gh) * Gh := by
  intro A Gv V c_rot s_rot G_rot
  have hAdet : IsUnit A.det := by
    rw [Matrix.det_fin_two]; norm_num [A]
  have hGv : IsTotallyNonsingular Gv := by
    refine isTotallyNonsingular_fin_one_row Gv fun j ↦ ?_
    fin_cases j <;> norm_num [Gv]
  have hV00 : V 0 0 = 3 := by
    simpa [V, A] using congrFun (congrFun (topRows_vertEncodedMatrix A Gv) 0) 0
  have hV10 : V 1 0 = 4 := by
    simpa [V, A] using congrFun (congrFun (topRows_vertEncodedMatrix A Gv) 1) 0
  have hV20 : V 2 0 = 2 := by
    have h := congrFun (congrFun (botRows_vertEncodedMatrix A Gv) 0) 0
    simp only [botRows_apply, Matrix.mul_apply, Fin.sum_univ_two, Gv, A] at h
    exact h.trans (by norm_num)
  have hsqrt : Real.sqrt (‖(3 : ℝ)‖ ^ 2 + ‖(4 : ℝ)‖ ^ 2) = 5 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hc_rot : c_rot = 3 / 5 := by
    simp only [c_rot, Matrix.givensCos_def, hV00, hV10, hsqrt]
    norm_num
  have hs_rot : s_rot = 4 / 5 := by
    simp only [s_rot, Matrix.givensSin_def, hV00, hV10, hsqrt]
    norm_num
  have hG_unit : G_rot ∈ Matrix.unitaryGroup (Fin (2 + 1)) ℝ :=
    Matrix.givensMatrix_mem_unitaryGroup (by decide)
      (Matrix.norm_sq_givensCos_add_norm_sq_givensSin (V 0 0) (V 1 0))
  have hG00 : G_rot 0 0 = 3 / 5 := by simp [G_rot, hc_rot]
  have hG01 : G_rot 0 1 = 4 / 5 := by simp [G_rot, hs_rot]
  have hG02 : G_rot 0 2 = 0 := by simp [G_rot]
  have hG10 : G_rot 1 0 = -4 / 5 := by simp [G_rot, hs_rot]; ring
  have hG11 : G_rot 1 1 = 3 / 5 := by simp [G_rot, hc_rot]
  have hG12 : G_rot 1 2 = 0 := by simp [G_rot]
  have hG20 : G_rot 2 0 = 0 := by simp [G_rot]
  have hG21 : G_rot 2 1 = 0 := by simp [G_rot]
  have hG22 : G_rot 2 2 = 1 := by simp [G_rot]
  have hannih : (G_rot * V) 1 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_two]
    change G_rot 1 0 * V 0 0 + (G_rot 1 1 * V 1 0 + G_rot 1 2 * V 2 0) = 0
    rw [hG10, hG11, hG12, hV00, hV10, hV20]
    norm_num
  have hG_fail : botRows G_rot ≠ Gv * topRows G_rot := by
    intro heq
    have h := congrFun (congrFun heq 0) 0
    simp only [botRows_apply, topRows_apply, Matrix.mul_apply, Fin.sum_univ_two, Gv] at h
    have h' : G_rot 2 0 = (-2 : ℝ) * G_rot 0 0 + 2 * G_rot 1 0 := by simpa using h
    rw [hG20, hG00, hG10] at h'
    norm_num at h'
  have hGT_fail : botRows (leftCols G_rotᵀ) ≠ Gv * topRows (leftCols G_rotᵀ) := by
    intro heq
    have h := congrFun (congrFun heq 0) 0
    simp only [botRows_apply, leftCols_apply, topRows_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Gv] at h
    have h' : G_rot 0 2 = (-2 : ℝ) * G_rot 0 0 + 2 * G_rot 0 1 := by simpa using h
    rw [hG02, hG00, hG01] at h'
    norm_num at h'
  have hGV_fail : botRows (G_rot * V) ≠ Gv * topRows (G_rot * V) := by
    intro heq
    have h := congrFun (congrFun heq 0) 0
    simp only [botRows_apply, topRows_apply, Matrix.mul_apply, Fin.sum_univ_succ, Gv] at h
    have h' : G_rot 2 0 * V 0 0 + (G_rot 2 1 * V 1 0 + G_rot 2 2 * V 2 0) =
        (-2 : ℝ) * (G_rot 0 0 * V 0 0 + (G_rot 0 1 * V 1 0 + G_rot 0 2 * V 2 0)) +
          2 * (G_rot 1 0 * V 0 0 + (G_rot 1 1 * V 1 0 + G_rot 1 2 * V 2 0)) := by simpa using h
    rw [hV00, hV10, hV20, hG00, hG01, hG02, hG10, hG11, hG12, hG20, hG21, hG22] at h'
    norm_num at h'
  exact ⟨hAdet, hGv, hG_unit, hannih, hG_fail, hGT_fail, hGV_fail,
    fun Gh ↦ rightCols_givensMatrix_mul_encodedMatrix 0 1 c_rot s_rot A Gv Gh⟩

end HouseholderAndGivensContrast

end Papers.arxiv_2311_11943
