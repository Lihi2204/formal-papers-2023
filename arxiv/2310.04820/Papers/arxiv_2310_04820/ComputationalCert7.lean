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

/-!
# Verified Rank Certificate for $F_7$ ($t = 6$)

This module proves `polyRank (bchDiffPoly 7 ^ (64 - 1)) < 4 ^ 6` via packed sparse-mask
coverage tables (`tblF7_0`, `tblF7_1`) verified in the Lean kernel by `by decide` and lifted to
`polyRank` through `polyRank_bchDiffPoly_lt_of_packed_certs`.

## Main declarations

- `polyRank_bchDiffPoly_seven`: proves `polyRank (bchDiffPoly 7 ^ (64 - 1)) < 4 ^ 6`.

## Source correspondence

Supports `main.tex` (`arXiv:2310.04820v1`), Section 5 (L895–900).
-/

public section

namespace Papers.arxiv_2310_04820

private def tblF7_0 : Nat :=
  (bitJoin 8192
    (bitJoin 4096
      (bitJoin 2048
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0xffffffffffffffff0000000000000001
                0x55555555555555550000000000000001)
              (bitJoin 128
                0x66666666666666660000000000000001
                0x44444444444444440000000000000001))
            (bitJoin 256
              (bitJoin 128
                0x78787878787878780000000000000001
                0x50505050505050500000000000000001)
              (bitJoin 128
                0x60606060606060600000000000000001
                0x55555555555555550000000000000003)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x2ad52ad52ad52ad50000000000000001
                0x11551155115511550000000000000003)
              (bitJoin 128
                0x22442244224422440000000000000001
                0x14541454145414540000000000000003))
            (bitJoin 256
              (bitJoin 128
                0x28502850285028500000000000000001
                0x10501050105010500000000000000003)
              (bitJoin 128
                0x33733373337333730000000000000005
                0x15511551155115510000000000000007))))
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x19ddf73319ddf7330000000000000005
                0x11555511115555110000000000000007)
              (bitJoin 128
                0x12567632125676320000000000000005
                0x14545410145454100000000000000007))
            (bitJoin 256
              (bitJoin 128
                0x18587030185870300000000000000005
                0x1151511111515111000000000000000f)
              (bitJoin 128
                0x2716231027162310000000000000005
                0x4555111045551110000000000000007)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x8d5221108d522110000000000000005
                0x155111101551111000000000000000f)
              (bitJoin 128
                0x2542210025422100000000000000005
                0x4541010045410100000000000000007))
            (bitJoin 256
              (bitJoin 128
                0xf5f2f1f0f5f2f1f0000000000000015
                0x555151505551515000000000000001f)
              (bitJoin 128
                0x6773706067737060000000000000015
                0x4551504045515040000000000000017)))))
      (bitJoin 2048
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x7d7f7f7ff3f1f0f0000000000000015
                0x555555555151505000000000000001f)
              (bitJoin 128
                0x6567666663616060000000000000015
                0x5555545451515050000000000000037))
            (bitJoin 256
              (bitJoin 128
                0x25d727d7a3d1a0d0000000000000015
                0x155515551151105000000000000003f)
              (bitJoin 128
                0x2756264623502040000000000000015
                0x1555155551505050000000000000037)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x2d522d52a150a050000000000000015
                0x155115511150105000000000000003f)
              (bitJoin 128
                0x3572347231703070000000000000055
                0x1551155151505050000000000000077))
            (bitJoin 256
              (bitJoin 128
                0x15d2f53291d0f030000000000000055
                0x155155111150501000000000000007f)
              (bitJoin 128
                0x1753773330707030000000000000055
                0x1551551150505010000000000000077))))
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x1d5f733190d07030000000000000055
                0x15555111105050100000000000000ff)
              (bitJoin 128
                0x577633120706030000000000000055
                0x555511140505010000000000000077))
            (bitJoin 256
              (bitJoin 128
                0x5d7231180d02010000000000000055
                0x55511111050101000000000000007f)
              (bitJoin 128
                0x756231020502010000000000000055
                0x555111040501010000000000000077)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0xff22ff08ff02ff0000000000000155
                0x5511550155015500000000000001ff)
              (bitJoin 128
                0x772376026703660000000000000155
                0x551154044501440000000000000177))
            (bitJoin 256
              (bitJoin 128
                0x7d2f7f0f7b01780000000000000155
                0x55155505510150000000000000017f)
              (bitJoin 128
                0x753766066301600000000000000155
                0x551555045501550000000000000377))))))
    (bitJoin 4096
      (bitJoin 2048
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x3ff72fff2bff2a0000000000000155
                0x1555155511551100000000000002ff)
              (bitJoin 128
                0x377626662366220000000000000155
                0x155515451544140000000000000277))
            (bitJoin 256
              (bitJoin 128
                0x3d722d7a2978280000000000000155
                0x15511551115010000000000000027f)
              (bitJoin 128
                0x376237623360330000000000000555
                0x155115551555150000000000000677)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x1d22f72a192af70000000000000555
                0x1511551111115500000000000007ff)
              (bitJoin 128
                0x172377231222760000000000000555
                0x151155151414540000000000000777))
            (bitJoin 256
              (bitJoin 128
                0x1d2f73291828700000000000000555
                0x151551111110510000000000000f7f)
              (bitJoin 128
                0x73763330233620000000000000555
                0x51551150415510000000000000376))))
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0xdf7231908f7220000000000000155
                0x55511110155110000000000000aff)
              (bitJoin 128
                0x77623120276220000000000000555
                0x55511140454100000000000000277))
            (bitJoin 256
              (bitJoin 128
                0xf722f180f702f0000000000001155
                0x55115110551150000000000001a7f)
              (bitJoin 128
                0x76237020662370000000000001555
                0x55115040451150000000000001677)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x722f708ff221f0000000000001555
                0x51155015511150000000000001fff)
              (bitJoin 128
                0x72376026622160000000000001555
                0x51155044510150000000000003773))
            (bitJoin 256
              (bitJoin 128
                0x32f720f7a2f1a0000000000001551
                0x11551055115110000000000002f7a)
              (bitJoin 128
                0x33762066237020000000000001555
                0x11551045515050000000000002376)))))
      (bitJoin 2048
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x3f722ff2a1f0a0000000000001155
                0x15511551115010000000000002aff)
              (bitJoin 128
                0x37623662316030000000000005555
                0x15511451515050000000000006277))
            (bitJoin 256
              (bitJoin 128
                0x1722f7a291a0f0000000000005155
                0x15115511111050000000000007a7f)
              (bitJoin 128
                0x16237623302070000000000005555
                0x15115551505050000000000007667)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x122f72a190a070000000000005555
                0x1115511110105000000000000ffff)
              (bitJoin 128
                0x2376231203060000000000001555
                0x1155151405050000000000003762))
            (bitJoin 256
              (bitJoin 128
                0x2f7229180f020000000000001551
                0x1551111105010000000000002f7a)
              (bitJoin 128
                0x3762330207020000000000001555
                0x1551150405010000000000002376))))
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0xffff1908ffff0000000000011155
                0x5555110155550000000000012aff)
              (bitJoin 128
                0x7667120266670000000000015515
                0x5555140445450000000000016237))
            (bitJoin 256
              (bitJoin 128
                0x7a7f180f7a790000000000015115
                0x5155110551510000000000017a2f)
              (bitJoin 128
                0x6277020662610000000000015515
                0x5555040455550000000000037623)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x2af708ff2aff0000000000015511
                0x115501551155000000000003ff2a)
              (bitJoin 128
                0x2376026623660000000000011555
                0x1555044515540000000000033762))
            (bitJoin 256
              (bitJoin 128
                0x2f720f7a29780000000000011551
                0x1551055111500000000000032f7a)
              (bitJoin 128
                0x3773066233730000000000051555
                0x1551045515550000000000072376)))))))

private def tblF7_1 : Nat :=
  (bitJoin 8192
    (bitJoin 4096
      (bitJoin 2048
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x1fffff2a19ff0000000000051155
                0x1555551111550000000000072aff)
              (bitJoin 128
                0x1677662312760000000000055515
                0x1555451514540000000000076237))
            (bitJoin 256
              (bitJoin 128
                0x1a7f7a2918780000000000055115
                0x11555111115100000000000f7a2f)
              (bitJoin 128
                0x277623302730000000000055515
                0x555551504550000000000077623)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0xaf72a1908f70000000000055511
                0x1551111015500000000000dff2b)
              (bitJoin 128
                0x376231202760000000000051555
                0x555151404540000000000073763))
            (bitJoin 256
              (bitJoin 128
                0xf7f29180f7f0000000000151551
                0x5551111055500000000001d2f7b)
              (bitJoin 128
                0x777330206770000000000151555
                0x555150404550000000000172377))))
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x7f71908ff3f0000000000151155
                0x5551101551500000000001d2aff)
              (bitJoin 128
                0x677120266360000000000155515
                0x555140445150000000000376237))
            (bitJoin 256
              (bitJoin 128
                0x27f180f7a3f0000000000155115
                0x1551105511500000000003d7a2f)
              (bitJoin 128
                0x277020662370000000000155515
                0x155040455150000000000377626)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x2f708ff2a1f0000000000155515
                0x1550155111500000000003fff2f)
              (bitJoin 128
                0x377026623170000000000551555
                0x155044515150000000000773766))
            (bitJoin 256
              (bitJoin 128
                0x17f0f7a291f0000000000551555
                0x1550551111500000000007f2f7f)
              (bitJoin 128
                0x177066233070000000000551554
                0x155045515050000000000772376)))))
      (bitJoin 2048
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x1f7ff2a190f0000000000551155
                0x155551111050000000000ff2aff)
              (bitJoin 128
                0x77662312070000000000555515
                0x55451514050000000000776233))
            (bitJoin 256
              (bitJoin 128
                0x7f7a29180f0000000000555111
                0x555111110500000000005f7a39)
              (bitJoin 128
                0x77623302070000000000555515
                0x55551504050000000000577633)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0xff2a1908ff0000000001555511
                0x55111101550000000001ddff3b)
              (bitJoin 128
                0x77231202670000000001551555
                0x55151404450000000001773773))
            (bitJoin 256
              (bitJoin 128
                0x7f29180f7b0000000001551551
                0x551111055100000000015d2f7b)
              (bitJoin 128
                0x77330206630000000001551555
                0x55150404550000000003572367))))
        (bitJoin 1024
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x3f1908ff2b0000000001551155
                0x15110155110000000002dd2aff)
              (bitJoin 128
                0x37120266230000000001555555
                0x15140445150000000002776266))
            (bitJoin 256
              (bitJoin 128
                0x3f180f7a290000000001555155
                0x151105511100000000027d7a7f)
              (bitJoin 128
                0x37020662330000000005555545
                0x15040455150000000006777666)))
          (bitJoin 512
            (bitJoin 256
              (bitJoin 128
                0x1f08ff2a190000000005555555
                0x15015511110000000007ffffff)
              (bitJoin 128
                0x17026623120000000004551504
                0x15044515140000000006773706))
            (bitJoin 256
              (bitJoin 128
                0x1f0f7a29180000000005551515
                0x1505511111000000000f7f2f1f)
              (bitJoin 128
                0x7066233020000000004551514
                0x5045515040000000002762312))))))
    (bitJoin 2048
      (bitJoin 1024
        (bitJoin 512
          (bitJoin 256
            (bitJoin 128
              0xfff2a19080000000001551111
              0x5551111010000000008ff2a19)
            (bitJoin 128
              0x7662312020000000004555515
              0x5451514040000000002776233))
          (bitJoin 256
            (bitJoin 128
              0xf7a29180f0000000011555111
              0x55111110500000000185f7a39)
            (bitJoin 128
              0x7623302060000000014545515
              0x5551504040000000012567633)))
        (bitJoin 512
          (bitJoin 256
            (bitJoin 128
              0x72a1908ff0000000011555511
              0x5111101550000000019ddff3b)
            (bitJoin 128
              0x7231202660000000015551555
              0x5151404450000000033733773))
          (bitJoin 256
            (bitJoin 128
              0x329180f7a0000000011511551
              0x1111105510000000029582f7a)
            (bitJoin 128
              0x3330206620000000015541455
              0x1150404550000000023562266))))
      (bitJoin 1024
        (bitJoin 512
          (bitJoin 256
            (bitJoin 128
              0x31908ff2a0000000011551155
              0x111015511000000002add2aff)
            (bitJoin 128
              0x3120266230000000055555555
              0x1140445150000000062736266))
          (bitJoin 256
            (bitJoin 128
              0x1180f7a290000000051515155
              0x111055111000000007a79787f)
            (bitJoin 128
              0x1020662330000000045555444
              0x1040455150000000066677666)))
        (bitJoin 512
          (bitJoin 256
            (bitJoin 128
              0x108ff2a190000000055555555
              0x10155111100000000ffffffff)
            (bitJoin 128
              0x26623120000000004551504
              0x44515140000000006623302))
          0xf7a29180000000005511111))))

private def tblF7At (A : Nat) : Nat :=
  if A < 128 then tblF7_0 else tblF7_1

private def offF7At (A : Nat) : Nat :=
  (A % 128) * 128

private theorem f7_c0 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 0 = true := by decide

private theorem f7_c1 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 1 = true := by decide

private theorem f7_c2 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 2 = true := by decide

private theorem f7_c3 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 3 = true := by decide

private theorem f7_c4 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 4 = true := by decide

private theorem f7_c5 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 5 = true := by decide

private theorem f7_c6 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 6 = true := by decide

private theorem f7_c7 :
    checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At 7 = true := by decide

private theorem f7_sum_val :
    sumNatTree (packedBlockRankBoundPow2 6 64 tblF7At offF7At) 0 221 9 = 1840 := by decide

private theorem f7_sum_lt :
    2 * sumNat (fun A ↦ packedBlockRankBound 64 64 tblF7At offF7At A) 221 < 4 ^ 6 := by
  have hcongr : ∀ N,
      sumNat (fun A ↦ packedBlockRankBound 64 64 tblF7At offF7At A) N =
        sumNat (fun k ↦ packedBlockRankBoundPow2 6 64 tblF7At offF7At (0 + k)) N := by
    intro N
    induction N with
    | zero => rfl
    | succ m ih =>
      rw [sumNat_succ, sumNat_succ, ih, Nat.zero_add]
      change _ + packedBlockRankBound (pow2Fast 6) 64 tblF7At offF7At m = _
      rw [← packedBlockRankBoundPow2_eq 6]
  rw [hcongr 221, ← sumNatTree_eq _ 9 0 221, f7_sum_val]
  decide

/-- Section 5 computational bound for `F_7`: `polyRank (bchDiffPoly 7 ^ (64 - 1)) < 4 ^ 6`. -/
theorem polyRank_bchDiffPoly_seven : polyRank (bchDiffPoly 7 ^ (64 - 1)) < 4 ^ 6 := by
  refine polyRank_bchDiffPoly_lt_of_packed_certs (n := 7) (P := 64) (t := 6) (dS := 3)
    (d1 := 10) (colShift := 64) tblF7At offF7At []
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) ?_ rfl rfl ?_
  · intro sHi hsHi
    change checkPackedHalfSparseChunk 7 64 220 3 6 10 64 tblF7At offF7At sHi = true
    have hs8 : sHi < 8 := hsHi
    rcases sHi with _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact f7_c0
    · exact f7_c1
    · exact f7_c2
    · exact f7_c3
    · exact f7_c4
    · exact f7_c5
    · exact f7_c6
    · exact f7_c7
    · exfalso; exact absurd hs8 (by omega)
  · simpa using f7_sum_lt

end Papers.arxiv_2310_04820
