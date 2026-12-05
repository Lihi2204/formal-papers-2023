module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04820.PolynomialRank

import Papers.arxiv_2310_04820.ComputationalEvaluators
import Papers.arxiv_2310_04820.ComputationalRankTheory
import Papers.arxiv_2310_04820.ComputationalCert11TablesA
import Papers.arxiv_2310_04820.ComputationalCert11TablesB
import Papers.arxiv_2310_04820.ComputationalCert11TablesC
import Papers.arxiv_2310_04820.ComputationalCert11CertsA
import Papers.arxiv_2310_04820.ComputationalCert11CertsB

/-!
# Verified Rank Certificate for $F_{11}$ ($t = 7$)

This module proves `polyRank (bchDiffPoly 11 ^ (128 - 1)) < 4 ^ 7` via packed sparse-mask
coverage tables and `ZMod 2` row-basis elimination certificates verified in the Lean kernel
by `by decide` and lifted through `polyRank_bchDiffPoly_lt_of_packed_certs`.

## Main declarations

- `polyRank_bchDiffPoly_eleven`: proves `polyRank (bchDiffPoly 11 ^ (128 - 1)) < 4 ^ 7`.

## Source correspondence

Supports `main.tex` (`arXiv:2310.04820v1`),
Section 5 (L895–900).
-/

public section

namespace Papers.arxiv_2310_04820

private def tblF11At (A : Nat) : Nat :=
  match A / 64 with
  | 0 => tbl0F11 | 1 => tbl1F11 | 2 => tbl2F11 | 3 => tbl3F11
  | 4 => tbl4F11 | 5 => tbl5F11 | 6 => tbl6F11 | 7 => tbl7F11
  | 8 => tbl8F11 | 9 => tbl9F11 | _ => tbl10F11

private def offF11At (A : Nat) : Nat :=
  (A % 64) * 256

private theorem f11_c0 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 0 = true := by
  decide

private theorem f11_c1 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 1 = true := by
  decide

private theorem f11_c2 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 2 = true := by
  decide

private theorem f11_c3 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 3 = true := by
  decide

private theorem f11_c4 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 4 = true := by
  decide

private theorem f11_c5 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 5 = true := by
  decide

private theorem f11_c6 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 6 = true := by
  decide

private theorem f11_c7 :
    checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At 7 = true := by
  decide

private theorem f11_certs0_ok :
    certs_0F11.all (fun b =>
      checkBasisBlock 11 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f11_certs1_ok :
    certs_1F11.all (fun b =>
      checkBasisBlock 11 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f11_certs2_ok :
    certs_2F11.all (fun b =>
      checkBasisBlock 11 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f11_certs3_ok :
    certs_3F11.all (fun b =>
      checkBasisBlock 11 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f11_cov0_ok :
    checkCertsBitCover 698 128 128 tblF11At offF11At certs_0F11 = true := by decide

private theorem f11_cov1_ok :
    checkCertsBitCover 698 128 128 tblF11At offF11At certs_1F11 = true := by decide

private theorem f11_cov2_ok :
    checkCertsBitCover 698 128 128 tblF11At offF11At certs_2F11 = true := by decide

private theorem f11_cov3_ok :
    checkCertsBitCover 698 128 128 tblF11At offF11At certs_3F11 = true := by decide

private def certListF11 :
    List (Nat × Nat × List Nat × List Nat × List Nat × List (Nat × List Nat)) :=
  certs_0F11 ++ certs_1F11 ++ certs_2F11 ++ certs_3F11

private def f11TermPow2 (A : Nat) : Nat :=
  let base := packedBlockRankBoundPow2 7 128 tblF11At offF11At A
  match certListF11.find? (fun b ↦ b.1 == A) with
  | some b => min base b.2.1
  | none => base

private theorem f11_s0 :
    sumNatTree f11TermPow2 0 64 6 = 162 := by decide

private theorem f11_s1 :
    sumNatTree f11TermPow2 64 64 6 = 360 := by decide

private theorem f11_s2 :
    sumNatTree f11TermPow2 128 64 6 = 537 := by decide

private theorem f11_s3 :
    sumNatTree f11TermPow2 192 64 6 = 697 := by decide

private theorem f11_s4 :
    sumNatTree f11TermPow2 256 64 6 = 783 := by decide

private theorem f11_s5 :
    sumNatTree f11TermPow2 320 64 6 = 842 := by decide

private theorem f11_s6 :
    sumNatTree f11TermPow2 384 64 6 = 919 := by decide

private theorem f11_s7 :
    sumNatTree f11TermPow2 448 64 6 = 949 := by decide

private theorem f11_s8 :
    sumNatTree f11TermPow2 512 64 6 = 937 := by decide

private theorem f11_s9 :
    sumNatTree f11TermPow2 576 64 6 = 1054 := by decide

private theorem f11_s10 :
    sumNatTree f11TermPow2 640 59 6 = 951 := by decide

private theorem f11_sum_lt :
    2 * sumNat (fun A ↦
      match certListF11.find? (fun b ↦ b.1 == A) with
      | some b => min (packedBlockRankBound 128 128 tblF11At offF11At A) b.2.1
      | none => packedBlockRankBound 128 128 tblF11At offF11At A) 699 < 4 ^ 7 := by
  have hcongr : ∀ base len,
      sumNat (fun k ↦
        match certListF11.find? (fun b ↦ b.1 == (base + k)) with
        | some b => min (packedBlockRankBound 128 128 tblF11At offF11At (base + k)) b.2.1
        | none => packedBlockRankBound 128 128 tblF11At offF11At (base + k)) len =
      sumNat (fun k ↦ f11TermPow2 (base + k)) len := by
    intro base len
    induction len with
    | zero => rfl
    | succ m ih =>
      rw [sumNat_succ, sumNat_succ, ih]
      congr 1
      have hbd : packedBlockRankBound 128 128 tblF11At offF11At (base + m) =
          packedBlockRankBoundPow2 7 128 tblF11At offF11At (base + m) := by
        change packedBlockRankBound (pow2Fast 7) 128 tblF11At offF11At (base + m) = _
        exact (packedBlockRankBoundPow2_eq 7 128 tblF11At offF11At (base + m)).symm
      simp only [f11TermPow2, hbd]
  have hstep : ∀ a b,
      sumNat (fun A ↦ f11TermPow2 A) (a + b) =
        sumNat (fun A ↦ f11TermPow2 A) a + sumNat (fun k ↦ f11TermPow2 (a + k)) b :=
    sumNat_add f11TermPow2
  have h0 : sumNat (fun A ↦
        match certListF11.find? (fun b ↦ b.1 == A) with
        | some b => min (packedBlockRankBound 128 128 tblF11At offF11At A) b.2.1
        | none => packedBlockRankBound 128 128 tblF11At offF11At A) 699 =
      sumNat (fun A ↦ f11TermPow2 A) 699 := by
    simpa only [Nat.zero_add] using hcongr 0 699
  have hchunk : ∀ base len, sumNat (fun k ↦ f11TermPow2 (base + k)) len =
      sumNatTree f11TermPow2 base len 6 := fun base len ↦ (sumNatTree_eq _ 6 base len).symm
  rw [h0]
  rw [show (699 : ℕ) = 640 + 59 by rfl, hstep 640 59,
    hchunk 640 59, f11_s10]
  rw [show (640 : ℕ) = 576 + 64 by rfl, hstep 576 64,
    hchunk 576 64, f11_s9]
  rw [show (576 : ℕ) = 512 + 64 by rfl, hstep 512 64,
    hchunk 512 64, f11_s8]
  rw [show (512 : ℕ) = 448 + 64 by rfl, hstep 448 64,
    hchunk 448 64, f11_s7]
  rw [show (448 : ℕ) = 384 + 64 by rfl, hstep 384 64,
    hchunk 384 64, f11_s6]
  rw [show (384 : ℕ) = 320 + 64 by rfl, hstep 320 64,
    hchunk 320 64, f11_s5]
  rw [show (320 : ℕ) = 256 + 64 by rfl, hstep 256 64,
    hchunk 256 64, f11_s4]
  rw [show (256 : ℕ) = 192 + 64 by rfl, hstep 192 64,
    hchunk 192 64, f11_s3]
  rw [show (192 : ℕ) = 128 + 64 by rfl, hstep 128 64,
    hchunk 128 64, f11_s2]
  rw [show (128 : ℕ) = 64 + 64 by rfl, hstep 64 64,
    hchunk 64 64, f11_s1]
  have hfirst : sumNat (fun A ↦ f11TermPow2 A) 64 = sumNatTree f11TermPow2 0 64 6 := by
    rw [← hchunk 0 64]; simp only [Nat.zero_add]
  rw [hfirst, f11_s0]
  decide

/-- Section 5 computational bound for `F_11`: `polyRank (bchDiffPoly 11 ^ (128 - 1)) < 4 ^ 7`. -/
theorem polyRank_bchDiffPoly_eleven : polyRank (bchDiffPoly 11 ^ (128 - 1)) < 4 ^ 7 := by
  refine polyRank_bchDiffPoly_lt_of_packed_certs (n := 11) (P := 128) (t := 7) (dS := 4)
    (d1 := 11) (colShift := 128) tblF11At offF11At certListF11
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) ?_ ?_ ?_ ?_
  · intro sHi hsHi
    change checkPackedHalfSparseChunk 11 128 698 4 7 11 128 tblF11At offF11At sHi = true
    have hs8 : sHi < 8 := hsHi
    rcases sHi with _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact f11_c0
    · exact f11_c1
    · exact f11_c2
    · exact f11_c3
    · exact f11_c4
    · exact f11_c5
    · exact f11_c6
    · exact f11_c7
    · exfalso; exact absurd hs8 (by omega)
  · simp only [certListF11, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨f11_certs0_ok, f11_certs1_ok⟩, f11_certs2_ok⟩, f11_certs3_ok⟩
  · change (certListF11.all fun b ↦ Nat.ble b.1 698 &&
      allBitsInList (tblF11At b.1) (offF11At b.1) b.2.2.1 128 &&
      allBitsInList (tblF11At b.1) (offF11At b.1 + 128) b.2.2.2.1 128) = true
    simp only [certListF11, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨f11_cov0_ok, f11_cov1_ok⟩, f11_cov2_ok⟩, f11_cov3_ok⟩
  · rw [show 11 * (128 - 1) / 2 + 1 = 699 by decide]
    convert f11_sum_lt; rfl

end Papers.arxiv_2310_04820
