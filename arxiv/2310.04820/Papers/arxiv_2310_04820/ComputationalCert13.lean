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
import Papers.arxiv_2310_04820.ComputationalCert13TablesA
import Papers.arxiv_2310_04820.ComputationalCert13TablesB
import Papers.arxiv_2310_04820.ComputationalCert13TablesC
import Papers.arxiv_2310_04820.ComputationalCert13Certs

/-!
# Verified Rank Certificate for $F_{13}$ ($t = 7$)

This module proves `polyRank (bchDiffPoly 13 ^ (128 - 1)) < 4 ^ 7` via packed sparse-mask
coverage tables and `ZMod 2` row-basis elimination certificates verified in the Lean kernel
by `by decide` and lifted through `polyRank_bchDiffPoly_lt_of_packed_certs`.

## Main declarations

- `polyRank_bchDiffPoly_thirteen`: proves `polyRank (bchDiffPoly 13 ^ (128 - 1)) < 4 ^ 7`.

## Source correspondence

Supports `main.tex` (`arXiv:2310.04820v1`),
Section 5 (L895–900).
-/

public section

namespace Papers.arxiv_2310_04820

private def tblF13At (A : Nat) : Nat :=
  match A / 64 with
  | 0 => tbl0F13 | 1 => tbl1F13 | 2 => tbl2F13 | 3 => tbl3F13
  | 4 => tbl4F13 | 5 => tbl5F13 | 6 => tbl6F13 | 7 => tbl7F13
  | 8 => tbl8F13 | 9 => tbl9F13 | 10 => tbl10F13 | 11 => tbl11F13
  | _ => tbl12F13

private def offF13At (A : Nat) : Nat :=
  (A % 64) * 256

private theorem f13_c0 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 0 = true := by
  decide

private theorem f13_c1 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 1 = true := by
  decide

private theorem f13_c2 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 2 = true := by
  decide

private theorem f13_c3 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 3 = true := by
  decide

private theorem f13_c4 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 4 = true := by
  decide

private theorem f13_c5 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 5 = true := by
  decide

private theorem f13_c6 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 6 = true := by
  decide

private theorem f13_c7 :
    checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At 7 = true := by
  decide

private theorem f13_certs0_ok :
    certs_0F13.all (fun b =>
      checkBasisBlock 13 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f13_certs1_ok :
    certs_1F13.all (fun b =>
      checkBasisBlock 13 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f13_certs2_ok :
    certs_2F13.all (fun b =>
      checkBasisBlock 13 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f13_certs3_ok :
    certs_3F13.all (fun b =>
      checkBasisBlock 13 128 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) = true := by
  decide

private theorem f13_cov0_ok :
    checkCertsBitCover 825 128 128 tblF13At offF13At certs_0F13 = true := by decide

private theorem f13_cov1_ok :
    checkCertsBitCover 825 128 128 tblF13At offF13At certs_1F13 = true := by decide

private theorem f13_cov2_ok :
    checkCertsBitCover 825 128 128 tblF13At offF13At certs_2F13 = true := by decide

private theorem f13_cov3_ok :
    checkCertsBitCover 825 128 128 tblF13At offF13At certs_3F13 = true := by decide

private def certListF13 :
    List (Nat × Nat × List Nat × List Nat × List Nat × List (Nat × List Nat)) :=
  certs_0F13 ++ certs_1F13 ++ certs_2F13 ++ certs_3F13

private def f13TermPow2 (A : Nat) : Nat :=
  let base := packedBlockRankBoundPow2 7 128 tblF13At offF13At A
  match certListF13.find? (fun b ↦ b.1 == A) with
  | some b => min base b.2.1
  | none => base

private theorem f13_s0 :
    sumNatTree f13TermPow2 0 64 6 = 129 := by decide

private theorem f13_s1 :
    sumNatTree f13TermPow2 64 64 6 = 284 := by decide

private theorem f13_s2 :
    sumNatTree f13TermPow2 128 64 6 = 437 := by decide

private theorem f13_s3 :
    sumNatTree f13TermPow2 192 64 6 = 571 := by decide

private theorem f13_s4 :
    sumNatTree f13TermPow2 256 64 6 = 666 := by decide

private theorem f13_s5 :
    sumNatTree f13TermPow2 320 64 6 = 725 := by decide

private theorem f13_s6 :
    sumNatTree f13TermPow2 384 64 6 = 762 := by decide

private theorem f13_s7 :
    sumNatTree f13TermPow2 448 64 6 = 793 := by decide

private theorem f13_s8 :
    sumNatTree f13TermPow2 512 64 6 = 840 := by decide

private theorem f13_s9 :
    sumNatTree f13TermPow2 576 64 6 = 833 := by decide

private theorem f13_s10 :
    sumNatTree f13TermPow2 640 64 6 = 812 := by decide

private theorem f13_s11 :
    sumNatTree f13TermPow2 704 64 6 = 714 := by decide

private theorem f13_s12 :
    sumNatTree f13TermPow2 768 58 6 = 621 := by decide

private theorem f13_sum_lt :
    2 * sumNat (fun A ↦
      match certListF13.find? (fun b ↦ b.1 == A) with
      | some b => min (packedBlockRankBound 128 128 tblF13At offF13At A) b.2.1
      | none => packedBlockRankBound 128 128 tblF13At offF13At A) 826 < 4 ^ 7 := by
  have hcongr : ∀ base len,
      sumNat (fun k ↦
        match certListF13.find? (fun b ↦ b.1 == (base + k)) with
        | some b => min (packedBlockRankBound 128 128 tblF13At offF13At (base + k)) b.2.1
        | none => packedBlockRankBound 128 128 tblF13At offF13At (base + k)) len =
      sumNat (fun k ↦ f13TermPow2 (base + k)) len := by
    intro base len
    induction len with
    | zero => rfl
    | succ m ih =>
      rw [sumNat_succ, sumNat_succ, ih]
      congr 1
      have hbd : packedBlockRankBound 128 128 tblF13At offF13At (base + m) =
          packedBlockRankBoundPow2 7 128 tblF13At offF13At (base + m) := by
        change packedBlockRankBound (pow2Fast 7) 128 tblF13At offF13At (base + m) = _
        exact (packedBlockRankBoundPow2_eq 7 128 tblF13At offF13At (base + m)).symm
      simp only [f13TermPow2, hbd]
  have hstep : ∀ a b,
      sumNat (fun A ↦ f13TermPow2 A) (a + b) =
        sumNat (fun A ↦ f13TermPow2 A) a + sumNat (fun k ↦ f13TermPow2 (a + k)) b :=
    sumNat_add f13TermPow2
  have h0 : sumNat (fun A ↦
        match certListF13.find? (fun b ↦ b.1 == A) with
        | some b => min (packedBlockRankBound 128 128 tblF13At offF13At A) b.2.1
        | none => packedBlockRankBound 128 128 tblF13At offF13At A) 826 =
      sumNat (fun A ↦ f13TermPow2 A) 826 := by
    simpa only [Nat.zero_add] using hcongr 0 826
  have hchunk : ∀ base len, sumNat (fun k ↦ f13TermPow2 (base + k)) len =
      sumNatTree f13TermPow2 base len 6 := fun base len ↦ (sumNatTree_eq _ 6 base len).symm
  rw [h0]
  rw [show (826 : ℕ) = 768 + 58 by rfl, hstep 768 58,
    hchunk 768 58, f13_s12]
  rw [show (768 : ℕ) = 704 + 64 by rfl, hstep 704 64,
    hchunk 704 64, f13_s11]
  rw [show (704 : ℕ) = 640 + 64 by rfl, hstep 640 64,
    hchunk 640 64, f13_s10]
  rw [show (640 : ℕ) = 576 + 64 by rfl, hstep 576 64,
    hchunk 576 64, f13_s9]
  rw [show (576 : ℕ) = 512 + 64 by rfl, hstep 512 64,
    hchunk 512 64, f13_s8]
  rw [show (512 : ℕ) = 448 + 64 by rfl, hstep 448 64,
    hchunk 448 64, f13_s7]
  rw [show (448 : ℕ) = 384 + 64 by rfl, hstep 384 64,
    hchunk 384 64, f13_s6]
  rw [show (384 : ℕ) = 320 + 64 by rfl, hstep 320 64,
    hchunk 320 64, f13_s5]
  rw [show (320 : ℕ) = 256 + 64 by rfl, hstep 256 64,
    hchunk 256 64, f13_s4]
  rw [show (256 : ℕ) = 192 + 64 by rfl, hstep 192 64,
    hchunk 192 64, f13_s3]
  rw [show (192 : ℕ) = 128 + 64 by rfl, hstep 128 64,
    hchunk 128 64, f13_s2]
  rw [show (128 : ℕ) = 64 + 64 by rfl, hstep 64 64,
    hchunk 64 64, f13_s1]
  have hfirst : sumNat (fun A ↦ f13TermPow2 A) 64 = sumNatTree f13TermPow2 0 64 6 := by
    rw [← hchunk 0 64]; simp only [Nat.zero_add]
  rw [hfirst, f13_s0]
  decide

/-- Section 5 computational bound for `F_13`: `polyRank (bchDiffPoly 13 ^ (128 - 1)) < 4 ^ 7`. -/
theorem polyRank_bchDiffPoly_thirteen : polyRank (bchDiffPoly 13 ^ (128 - 1)) < 4 ^ 7 := by
  refine polyRank_bchDiffPoly_lt_of_packed_certs (n := 13) (P := 128) (t := 7) (dS := 4)
    (d1 := 11) (colShift := 128) tblF13At offF13At certListF13
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) ?_ ?_ ?_ ?_
  · intro sHi hsHi
    change checkPackedHalfSparseChunk 13 128 825 4 7 11 128 tblF13At offF13At sHi = true
    have hs8 : sHi < 8 := hsHi
    rcases sHi with _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact f13_c0
    · exact f13_c1
    · exact f13_c2
    · exact f13_c3
    · exact f13_c4
    · exact f13_c5
    · exact f13_c6
    · exact f13_c7
    · exfalso; exact absurd hs8 (by omega)
  · simp only [certListF13, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨f13_certs0_ok, f13_certs1_ok⟩, f13_certs2_ok⟩, f13_certs3_ok⟩
  · change (certListF13.all fun b ↦ Nat.ble b.1 825 &&
      allBitsInList (tblF13At b.1) (offF13At b.1) b.2.2.1 128 &&
      allBitsInList (tblF13At b.1) (offF13At b.1 + 128) b.2.2.2.1 128) = true
    simp only [certListF13, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨f13_cov0_ok, f13_cov1_ok⟩, f13_cov2_ok⟩, f13_cov3_ok⟩
  · rw [show 13 * (128 - 1) / 2 + 1 = 826 by decide]
    convert f13_sum_lt; rfl

end Papers.arxiv_2310_04820
