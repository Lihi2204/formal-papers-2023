module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.SuccinctBitvectorProg
public import CslibFrontier.Computability.WordRAM.MapOp
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# Execution Certificates and `WordRAMBitRankSelect` Construction for `𝒱`

This module proves the frame-independent `O(1)`-instruction `Cslib.WordRAM` execution certificates
(`bvRank1Code_execWithin`, `bvRank0Code_execWithin`, `bvSelectCode_execWithin`) and packages them
into the complete `WordRAMBitRankSelect B w base` structure `jacobsonClarkBitvector`
(`main.tex:109`).
-/

public section

namespace Papers.arxiv_2310_19702

open Cslib.WordRAM

/-! ## Execution Certificates for `bvRank1Code`, `bvRank0Code`, `bvSelectCode` -/

/-- Helper to run a single `exactBin` op cleanly on `Data bvRegs`. -/
private theorem exec_exactBin_step {w : ℕ} {f : BinOp} {dst a b : Fin bvRegs} {x : Data bvRegs}
    {v : ℕ} (hev : f.evalExact (x.regs a) (x.regs b) = some v) (hfit : Fits w v) :
    ExecWithin w (.op (.exactBin f dst a b) : Code .exact bvRegs) x (x.set dst v) 1 :=
  (ExactLog.exec_exactBin hev hfit).within

/-- Helper: `bvRank1Code` executes in `≤ bvRank1Time` (`190`) instructions from any bounded
state with `rArg = i ≤ ℓ`, `rBase = base`, returning `bitRank B i true` in `rArg` and preserving
both `M` and `rT5`. -/
theorem bvRank1Code_execWithin {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) {M : ℕ → ℕ}
    (hM : ∀ a, base ≤ a → a < base + bvTotalWords ℓ w → M a = bvMem B w base a)
    {x : Data bvRegs} (hx : x.Bounded w) {i : ℕ} (hi : i ≤ ℓ)
    (harg : x.regs rArg = i) (hbase : x.regs rBase = base) (hmem : x.mem = M) :
    ∃ y : Data bvRegs,
      ExecWithin w bvRank1Code x y bvRank1Time ∧
      y.mem = M ∧ y.regs rArg = bitRank B i true ∧ y.regs rT5 = x.regs rT5 := by
  have hP := bvParams_bounds ℓ
  have hw : 0 < w := by have := hF.L_lt_w; omega
  have hLw : bvL ℓ ≤ w := by have := hF.L_lt_w; omega
  have hBw : bvB ℓ ≤ w := hP.2.2.2.1.trans hLw
  have hKBw : bvKBlk ℓ ≤ w := hP.2.2.2.2.2.2.2.2.2.1.trans hLw
  have hKPw : bvKPop ℓ ≤ w := (hP.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.2.2.1).trans hLw
  have hfit_hdr :
      ∀ k < 42, Fits w k ∧ Fits w (base + k) ∧ M (base + k) = bvHeaderWord ℓ w base k := by
    intro k hk
    have hlt := bvHeader_lt_totalWords (ℓ := ℓ) (w := w) hk
    refine ⟨hF.arena_fits.of_le (by omega), hF.arena_fits.of_le (by omega), ?_⟩
    rw [hM (base + k) (by omega) (by omega), bvMem_header_of_lt42 B hk]
  have hfit_i : Fits w i :=
    lt_of_le_of_lt hi (hP.2.1.trans (Nat.pow_lt_pow_right one_lt_two (by have := hF.L_lt_w; omega)))
  -- Step 1..6: load `w, b, s` and compute `supIdx, blkIdx, off`:
  have he1 :=
    loadHdr_exec (x := x) (dst := rW) (by decide) hbase (hfit_hdr 0 (by omega)).1
      (hfit_hdr 0 (by omega)).2.1
  set x1 := x.set rW (x.mem (base + 0))
  have hx1_w : x1.regs rW = w := by
    rw [show x1.regs rW = M (base + 0) from by simp only [x1, Data.set_regs_self, hmem],
      (hfit_hdr 0 (by omega)).2.2]
    rfl
  have hx1_base : x1.regs rBase = base := by rw [Data.set_regs_of_ne (by decide), hbase]
  have he2 :=
    loadHdr_exec (x := x1) (dst := rT7) (by decide) hx1_base (hfit_hdr 1 (by omega)).1
      (hfit_hdr 1 (by omega)).2.1
  set x2 := x1.set rT7 (x1.mem (base + 1))
  have hx2_b : x2.regs rT7 = bvB ℓ := by
    rw [Data.set_regs_self]; change x.mem (base + 1) = bvB ℓ
    rw [hmem, (hfit_hdr 1 (by omega)).2.2]; rfl
  have hx2_base : x2.regs rBase = base := by rw [Data.set_regs_of_ne (by decide), hx1_base]
  have he3 :=
    loadHdr_exec (x := x2) (dst := rT0) (by decide) hx2_base (hfit_hdr 3 (by omega)).1
      (hfit_hdr 3 (by omega)).2.1
  set x3 := x2.set rT0 (x2.mem (base + 3))
  have hx3_s : x3.regs rT0 = bvS ℓ := by
    rw [Data.set_regs_self]; change x.mem (base + 3) = bvS ℓ
    rw [hmem, (hfit_hdr 3 (by omega)).2.2]; rfl
  have hx3_arg : x3.regs rArg = i := by simp [x3, x2, x1, harg]
  have hx3_b : x3.regs rT7 = bvB ℓ := by rw [Data.set_regs_of_ne (by decide), hx2_b]
  have hx3_w : x3.regs rW = w := by simp [x3, x2, hx1_w]
  have hx3_base : x3.regs rBase = base := by rw [Data.set_regs_of_ne (by decide), hx2_base]
  have hsup_fit : Fits w (i / bvS ℓ) := hfit_i.of_le (Nat.div_le_self _ _)
  have hblk_fit : Fits w (i / bvB ℓ) := hfit_i.of_le (Nat.div_le_self _ _)
  have hoff_fit : Fits w (i % bvB ℓ) := hfit_i.of_le (Nat.mod_le _ _)
  have he4 : ExecWithin w (.op (.exactBin .div rT1 rArg rT0)) x3 (x3.set rT1 (i / bvS ℓ)) 1 :=
    exec_exactBin_step (by simp [BinOp.evalExact, hx3_arg, hx3_s, show bvS ℓ ≠ 0 by omega]) hsup_fit
  set x4 := x3.set rT1 (i / bvS ℓ)
  have he5 : ExecWithin w (.op (.exactBin .div rT3 rArg rT7)) x4 (x4.set rT3 (i / bvB ℓ)) 1 :=
    exec_exactBin_step
      (by simp [BinOp.evalExact, x4, hx3_arg, hx3_b, show bvB ℓ ≠ 0 by omega]) hblk_fit
  set x5 := x4.set rT3 (i / bvB ℓ)
  have he6 : ExecWithin w (.op (.exactBin .mod rT4 rArg rT7)) x5 (x5.set rT4 (i % bvB ℓ)) 1 :=
    exec_exactBin_step
      (by simp [BinOp.evalExact, x5, x4, hx3_arg, hx3_b, show bvB ℓ ≠ 0 by omega]) hoff_fit
  set x6 := x5.set rT4 (i % bvB ℓ)
  have hx6_b : x6.Bounded w := (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq he6))))).bounded hx
  -- Step 7: callPackedHdr rT1 rT1 11 2 (`R_sup[i / s]`)
  have hsup_idx : i / bvS ℓ < bvSupLen ℓ := div_bvS_lt_bvSupLen hi
  have hsup_b := mkBVOffsets_sup_bounds ℓ w base
  have hsup_end : Fits w ((mkBVOffsets ℓ w base).sup + packedWords (bvSupLen ℓ) (bvL ℓ) w) :=
    hF.arena_fits.of_le hsup_b.2
  obtain ⟨x7, he7, hx7_b, hx7_mem, hx7_rT1, hx7_pres⟩ :=
    callPackedHdr_exec (x := x6) (dst := rT1) (idxReg := rT1) (arrHdr := 11) (kHdr := 2)
      (by decide) hw hLw hsup_idx hx6_b
      (by simp [x6, x5, x4, hx3_base]) (by simp [x6, x5, x4, hx3_w]) (by simp [x6, x5, x4])
      (hfit_hdr 11 (by omega)).1 (hfit_hdr 11 (by omega)).2.1
      (hfit_hdr 2 (by omega)).1 (hfit_hdr 2 (by omega)).2.1
      (by change x.mem _ = _; rw [hmem, (hfit_hdr 11 (by omega)).2.2]; rfl)
      (by change x.mem _ = _; rw [hmem, (hfit_hdr 2 (by omega)).2.2]; rfl)
      hsup_end
  have hrSup_eq : x7.regs rT1 = bvSupEntry B (i / bvS ℓ) := by
    rw [hx7_rT1]
    exact readPacked_of_packArray hw hLw hsup_idx (fun j _ ↦ bvSupEntry_lt B j) fun j hj ↦ by
      change x.mem ((mkBVOffsets ℓ w base).sup + j) = _
      rw [hmem, hM _ (by omega) (by omega)]
      exact bvMem_sup B hj
  -- Step 8: callPackedHdr rT2 rT3 12 4 (`R_blk[i / b]`)
  have hblk_idx : i / bvB ℓ < bvBlkLen ℓ := div_bvB_lt_bvBlkLen hi
  have hblk_b := mkBVOffsets_blk_bounds ℓ w base
  have hblk_end : Fits w ((mkBVOffsets ℓ w base).blk + packedWords (bvBlkLen ℓ) (bvKBlk ℓ) w) :=
    hF.arena_fits.of_le hblk_b.2
  obtain ⟨x8, he8, hx8_b, hx8_mem, hx8_rT2, hx8_pres⟩ :=
    callPackedHdr_exec (x := x7) (dst := rT2) (idxReg := rT3) (arrHdr := 12) (kHdr := 4)
      (by decide) hw hKBw hblk_idx hx7_b
      (by rw [hx7_pres rBase (by decide) (by decide)]; simp [x6, x5, x4, hx3_base])
      (by rw [hx7_pres rW (by decide) (by decide)]; simp [x6, x5, x4, hx3_w])
      (by rw [hx7_pres rT3 (by decide) (by decide)]; simp [x6, x5])
      (hfit_hdr 12 (by omega)).1 (hfit_hdr 12 (by omega)).2.1
      (hfit_hdr 4 (by omega)).1 (hfit_hdr 4 (by omega)).2.1
      (by rw [hx7_mem]; change x.mem _ = _; rw [hmem, (hfit_hdr 12 (by omega)).2.2]; rfl)
      (by rw [hx7_mem]; change x.mem _ = _; rw [hmem, (hfit_hdr 4 (by omega)).2.2]; rfl)
      hblk_end
  have hrBlk_eq : x8.regs rT2 = bvBlkEntry B (i / bvB ℓ) := by
    rw [hx8_rT2, hx7_mem]
    exact readPacked_of_packArray hw hKBw hblk_idx (fun j _ ↦ bvBlkEntry_lt B j) fun j hj ↦ by
      change x.mem ((mkBVOffsets ℓ w base).blk + j) = _
      rw [hmem, hM _ (by omega) (by omega)]
      exact bvMem_blk B hj
  -- Step 9: `rT3 = (i / b) * b`
  have hx8_rT3 : x8.regs rT3 = i / bvB ℓ := by
    rw [hx8_pres rT3 (by decide) (by decide), hx7_pres rT3 (by decide) (by decide)]; simp [x6, x5]
  have hx8_rT7 : x8.regs rT7 = bvB ℓ := by
    rw [hx8_pres rT7 (by decide) (by decide), hx7_pres rT7 (by decide) (by decide)]
    simp [x6, x5, x4, hx3_b]
  have hpos_le : (i / bvB ℓ) * bvB ℓ ≤ i := Nat.div_mul_le_self i (bvB ℓ)
  have he9 : ExecWithin w (.op (.exactBin .mul rT3 rT3 rT7)) x8
      (x8.set rT3 ((i / bvB ℓ) * bvB ℓ)) 1 :=
    exec_exactBin_step (by simp [BinOp.evalExact, hx8_rT3, hx8_rT7]) (hfit_i.of_le hpos_le)
  set x9 := x8.set rT3 ((i / bvB ℓ) * bvB ℓ)
  have hx9_b : x9.Bounded w := he9.bounded hx8_b
  -- Step 10: `callReadBits rT8 rT3 rT7` (`chunk = bitsWindow B ((i / b) * b) b`)
  have hraw_b := mkBVOffsets_raw_bounds ℓ w base
  have hraw_end : Fits w ((mkBVOffsets ℓ w base).raw + packedWords (ℓ + bvB ℓ) 1 w) :=
    hF.arena_fits.of_le hraw_b.2
  obtain ⟨x10, he10, hx10_b, hx10_mem, hx10_rT8, hx10_pres⟩ :=
    callReadBits_exec (x := x9) (dst := rT8) (posReg := rT3) (bReg := rT7)
      (by decide) (by decide) hw hP.2.2.1 hBw (hpos_le.trans hi) hx9_b
      (by rw [Data.set_regs_of_ne (by decide), hx8_pres rBase (by decide) (by decide),
          hx7_pres rBase (by decide) (by decide)]; simp [x6, x5, x4, hx3_base])
      (by rw [Data.set_regs_of_ne (by decide), hx8_pres rW (by decide) (by decide),
          hx7_pres rW (by decide) (by decide)]; simp [x6, x5, x4, hx3_w])
      (Data.set_regs_self _ _ _)
      (by rw [Data.set_regs_of_ne (by decide), hx8_rT7])
      (hfit_hdr 10 (by omega)).1 (hfit_hdr 10 (by omega)).2.1
      (by change x8.mem _ = _; rw [hx8_mem, hx7_mem]; change x.mem _ = _
          rw [hmem, (hfit_hdr 10 (by omega)).2.2]; rfl)
      hraw_end
  have hchunk_eq : x10.regs rT8 = bitsWindow B ((i / bvB ℓ) * bvB ℓ) (bvB ℓ) := by
    rw [hx10_rT8]
    have hx9m : x9.mem = M := by change x8.mem = M; rw [hx8_mem, hx7_mem]; exact hmem
    rw [hx9m]
    exact readBitSlice_of_packBits hw hP.2.2.1 hBw (hpos_le.trans hi) fun j hj ↦ by
      rw [hM _ (by omega) (by omega)]
      exact bvMem_raw B hj
  -- Steps 11..15: mask chunk by `2 ^ (i % b) - 1`
  have hoff_lt_b : i % bvB ℓ < bvB ℓ := Nat.mod_lt i hP.2.2.1
  have hfit1 : Fits w 1 := Fits.mono (show Fits 1 1 by decide) hw
  have hfit_pow_off : Fits w (2 ^ (i % bvB ℓ)) :=
    Nat.pow_lt_pow_right one_lt_two (by have := hF.L_lt_w; omega)
  have hfit_mask : Fits w (2 ^ (i % bvB ℓ) - 1) :=
    hfit_pow_off.of_le (Nat.sub_le _ _)
  set masked := bitsWindow B ((i / bvB ℓ) * bvB ℓ) (bvB ℓ) &&& (2 ^ (i % bvB ℓ) - 1)
  have hmasked_lt : masked < 2 ^ bvB ℓ := by
    have hlt : masked < 2 ^ (i % bvB ℓ) := by
      dsimp only [masked]
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact hlt.trans_le (Nat.pow_le_pow_right Nat.two_pos hoff_lt_b.le)
  have hfit_masked : Fits w masked :=
    hmasked_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hBw)
  have hx10_rT4 : x10.regs rT4 = i % bvB ℓ := by
    rw [hx10_pres rT4 (by decide) (by decide), Data.set_regs_of_ne (by decide),
      hx8_pres rT4 (by decide) (by decide), hx7_pres rT4 (by decide) (by decide)]; simp [x6]
  have he11 : ExecWithin (B := .exact) w (.op (.const rT9 1)) x10 (x10.set rT9 1) 1 :=
    ExecWithin.const hfit1
  set x11 := x10.set rT9 1
  have he12 : ExecWithin w (.op (.exactBin .shiftLeft rT9 rT9 rT4)) x11
      (x11.set rT9 (2 ^ (i % bvB ℓ))) 1 :=
    exec_exactBin_step (by
      simp [BinOp.evalExact, x11, hx10_rT4, Nat.one_shiftLeft]) hfit_pow_off
  set x12 := x11.set rT9 (2 ^ (i % bvB ℓ))
  have he13 : ExecWithin (B := .exact) w (.op (.const rT0 1)) x12 (x12.set rT0 1) 1 :=
    ExecWithin.const hfit1
  set x13 := x12.set rT0 1
  have he14 : ExecWithin w (.op (.exactBin .sub rT9 rT9 rT0)) x13
      (x13.set rT9 (2 ^ (i % bvB ℓ) - 1)) 1 :=
    exec_exactBin_step (by
      have h1 : 1 ≤ 2 ^ (i % bvB ℓ) := Nat.one_le_two_pow
      simp [BinOp.evalExact, x13, x12, h1]) hfit_mask
  set x14 := x13.set rT9 (2 ^ (i % bvB ℓ) - 1)
  have he15 : ExecWithin w (.op (.exactBin .and rT9 rT8 rT9)) x14
      (x14.set rT9 masked) 1 :=
    exec_exactBin_step (by
      simp [BinOp.evalExact, x14, x13, x12, x11, hchunk_eq, masked]) hfit_masked
  set x15 := x14.set rT9 masked
  have hx15_b : x15.Bounded w := (he11.seq (he12.seq (he13.seq (he14.seq he15)))).bounded hx10_b
  have hx15_mem : x15.mem = M := by
    change x10.mem = M; rw [hx10_mem]; change x8.mem = M; rw [hx8_mem, hx7_mem]; exact hmem
  -- Step 16: `callPackedHdr rT9 rT9 13 5` (`T_pop[masked]`)
  have hpop_b := mkBVOffsets_pop_bounds ℓ w base
  have hpop_end : Fits w ((mkBVOffsets ℓ w base).pop + packedWords (bvPopLen ℓ) (bvKPop ℓ) w) :=
    hF.arena_fits.of_le hpop_b.2
  obtain ⟨x16, he16, hx16_b, hx16_mem, hx16_rT9, hx16_pres⟩ :=
    callPackedHdr_exec (x := x15) (dst := rT9) (idxReg := rT9) (arrHdr := 13) (kHdr := 5)
      (by decide) hw hKPw hmasked_lt hx15_b
      (by dsimp only [x15, x14, x13, x12, x11]
          rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
            Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
            Data.set_regs_of_ne (by decide), hx10_pres rBase (by decide) (by decide),
            Data.set_regs_of_ne (by decide), hx8_pres rBase (by decide) (by decide),
            hx7_pres rBase (by decide) (by decide)]
          simp [x6, x5, x4, hx3_base])
      (by dsimp only [x15, x14, x13, x12, x11]
          rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
            Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
            Data.set_regs_of_ne (by decide), hx10_pres rW (by decide) (by decide),
            Data.set_regs_of_ne (by decide), hx8_pres rW (by decide) (by decide),
            hx7_pres rW (by decide) (by decide)]
          simp [x6, x5, x4, hx3_w])
      (Data.set_regs_self _ _ _)
      (hfit_hdr 13 (by omega)).1 (hfit_hdr 13 (by omega)).2.1
      (hfit_hdr 5 (by omega)).1 (hfit_hdr 5 (by omega)).2.1
      (by rw [hx15_mem, (hfit_hdr 13 (by omega)).2.2]; rfl)
      (by rw [hx15_mem, (hfit_hdr 5 (by omega)).2.2]; rfl)
      hpop_end
  have hrIn_eq : x16.regs rT9 = chunkPopcount (bvB ℓ) masked := by
    rw [hx16_rT9, hx15_mem]
    exact readPacked_of_packArray hw hKPw hmasked_lt (fun j _ ↦ chunkPopcount_lt j) fun j hj ↦ by
      have hj' : j < packedWords (bvPopLen ℓ) (bvKPop ℓ) w := hj
      rw [hM _ (by omega) (by omega)]
      exact bvMem_pop B hj
  -- Steps 17..18: sum `rSup + rBlk + rIn = bitRank B i true`
  have hformula := bvRank1_formula B hi
  have hx16_rT1 : x16.regs rT1 = bvSupEntry B (i / bvS ℓ) := by
    rw [hx16_pres rT1 (by decide) (by decide)]
    dsimp only [x15, x14, x13, x12, x11]
    rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_of_ne (by decide), hx10_pres rT1 (by decide) (by decide),
      Data.set_regs_of_ne (by decide), hx8_pres rT1 (by decide) (by decide), hrSup_eq]
  have hx16_rT2 : x16.regs rT2 = bvBlkEntry B (i / bvB ℓ) := by
    rw [hx16_pres rT2 (by decide) (by decide)]
    dsimp only [x15, x14, x13, x12, x11]
    rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_of_ne (by decide), hx10_pres rT2 (by decide) (by decide),
      Data.set_regs_of_ne (by decide), hrBlk_eq]
  have hrank_fit : Fits w (bitRank B i true) := hfit_i.of_le (bitRank_le_self B i true)
  have he17 : ExecWithin w (.op (.exactBin .add rArg rT1 rT2)) x16
      (x16.set rArg (bvSupEntry B (i / bvS ℓ) + bvBlkEntry B (i / bvB ℓ))) 1 :=
    exec_exactBin_step (by simp [BinOp.evalExact, hx16_rT1, hx16_rT2])
      (hrank_fit.of_le (by omega))
  set x17 := x16.set rArg (bvSupEntry B (i / bvS ℓ) + bvBlkEntry B (i / bvB ℓ))
  have he18 : ExecWithin w (.op (.exactBin .add rArg rArg rT9)) x17
      (x17.set rArg (bitRank B i true)) 1 :=
    exec_exactBin_step (by
      have hx17_arg : x17.regs rArg = bvSupEntry B (i / bvS ℓ) + bvBlkEntry B (i / bvB ℓ) :=
        Data.set_regs_self _ _ _
      have hx17_rT9 : x17.regs rT9 = chunkPopcount (bvB ℓ) masked := by
        rw [Data.set_regs_of_ne (by decide), hrIn_eq]
      simp only [BinOp.evalExact, hx17_arg, hx17_rT9, masked, ← hformula]) hrank_fit
  set y := x17.set rArg (bitRank B i true)
  have htot : ExecWithin w bvRank1Code x y bvRank1Time :=
    (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq (he8.seq (he9.seq
      (he10.seq (he11.seq (he12.seq (he13.seq (he14.seq (he15.seq (he16.seq
      (he17.seq he18))))))))))))))))).mono (by decide)
  refine ⟨y, htot, ?_, Data.set_regs_self _ _ _, ?_⟩
  · change x16.mem = M; rw [hx16_mem, hx15_mem]
  · simp only [y, x17]
    rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      hx16_pres rT5 (by decide) (by decide)]
    simp only [x15, x14, x13, x12, x11]
    rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
      Data.set_regs_of_ne (by decide), hx10_pres rT5 (by decide) (by decide),
      Data.set_regs_of_ne (by decide), hx8_pres rT5 (by decide) (by decide),
      hx7_pres rT5 (by decide) (by decide)]
    simp [x6, x5, x4, x3, x2, x1]

/-- Execution certificate for `bvRank0Code` (`≤ bvRank0Time = 192` instructions). -/
theorem bvRank0Code_execWithin {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) {M : ℕ → ℕ}
    (hMb : ∀ a, Fits w (M a))
    (hM : ∀ a, base ≤ a → a < base + bvTotalWords ℓ w → M a = bvMem B w base a)
    {i : ℕ} (hi : i ≤ ℓ) :
    ∃ y : Data bvRegs,
      ExecWithin w bvRank0Code (queryData (by decide) i 0 base M) y bvRank0Time ∧
      y.mem = M ∧ y.regs rArg = bitRank B i false := by
  have hP := bvParams_bounds ℓ
  have hfit_i : Fits w i :=
    lt_of_le_of_lt hi (hP.2.1.trans (Nat.pow_lt_pow_right one_lt_two (by have := hF.L_lt_w; omega)))
  have hx0_b : (queryData (by decide : 3 ≤ bvRegs) i 0 base M).Bounded w :=
    queryData_bounded (by decide) hfit_i (fits_zero w) (hF.arena_fits.of_le (by omega)) hMb
  have he0 : ExecWithin w (.op (.copy rT5 rArg) : Code .exact bvRegs)
      (queryData (by decide) i 0 base M)
      ((queryData (by decide) i 0 base M).set rT5 i) 1 := ExecWithin.copy
  set x1 := (queryData (by decide) i 0 base M).set rT5 i
  obtain ⟨x2, he1, hx2_mem, hx2_arg, hx2_rT5⟩ :=
    bvRank1Code_execWithin B hF hM (he0.bounded hx0_b) hi
      (by simp [x1]) (by simp [x1]) rfl
  have hsum := bitRank_true_add_false B i
  rw [min_eq_left hi] at hsum
  have hr0_eq : i - bitRank B i true = bitRank B i false := by omega
  have he2 : ExecWithin w (.op (.exactBin .sub rArg rT5 rArg)) x2
      (x2.set rArg (bitRank B i false)) 1 :=
    exec_exactBin_step (by
      have hle : bitRank B i true ≤ i := bitRank_le_self B i true
      simp [BinOp.evalExact, hx2_rT5, x1, hx2_arg, hle, hr0_eq]) (hfit_i.of_le (by omega))
  exact ⟨x2.set rArg (bitRank B i false),
    (he0.seq (he1.seq he2)).mono (by decide),
    hx2_mem, Data.set_regs_self _ _ _⟩

/-- Execution certificate for `bvSelectCode pol` (`≤ bvSelectTime = 380` instructions). -/
theorem bvSelectCode_execWithin {ℓ w base : ℕ} (B : Cslib.BitString ℓ) (pol : Bool)
    (hF : BVWordFits ℓ w base) {M : ℕ → ℕ}
    (hMb : ∀ a, Fits w (M a))
    (hM : ∀ a, base ≤ a → a < base + bvTotalWords ℓ w → M a = bvMem B w base a)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ bitRank B ℓ pol) :
    ∃ y : Data bvRegs,
      ExecWithin w (bvSelectCode pol) (queryData (by decide) q 0 base M) y bvSelectTime ∧
      y.mem = M ∧ y.regs rArg = bitSelect B q pol := by
  have hP := bvParams_bounds ℓ
  have hw : 0 < w := by have := hF.L_lt_w; omega
  have hLw : bvL ℓ ≤ w := by have := hF.L_lt_w; omega
  have hBw : bvB ℓ ≤ w := hP.2.2.2.1.trans hLw
  have hKPw : bvKPop ℓ ≤ w := (hP.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.2.2.1).trans hLw
  have hKRw : bvKRel ℓ ≤ w := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hLw
  have hKP2w : bvKPtr2 ℓ ≤ w := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hLw
  have hfit_hdr :
      ∀ k < 42, Fits w k ∧ Fits w (base + k) ∧ M (base + k) = bvHeaderWord ℓ w base k := by
    intro k hk
    have hlt := bvHeader_lt_totalWords (ℓ := ℓ) (w := w) hk
    refine ⟨hF.arena_fits.of_le (by omega), hF.arena_fits.of_le (by omega), ?_⟩
    rw [hM (base + k) (by omega) (by omega), bvMem_header_of_lt42 B hk]
  have hq_le_ℓ : q ≤ ℓ := hq2.trans (bitRank_le_len B ℓ pol)
  have hfit_ℓ : Fits w ℓ :=
    hP.2.1.trans (Nat.pow_lt_pow_right one_lt_two (by have := hF.L_lt_w; omega))
  have hfit_q : Fits w q := hfit_ℓ.of_le hq_le_ℓ
  have hfit1 : Fits w 1 := Fits.mono (show Fits 1 1 by decide) hw
  have hpol := bvMem_pol_readPacked B pol hw hF hM
  have hsel := (buildSelTables B pol).select_correct q hq1 hq2
  set po := if pol then 16 else 25
  have hpo_le : po + 8 < 42 := by cases pol <;> dsimp [po] <;> omega
  set x0 := queryData (by decide : 3 ≤ bvRegs) q 0 base M
  have hx0_b : x0.Bounded w :=
    queryData_bounded (by decide) hfit_q (fits_zero w) (hF.arena_fits.of_le (by omega)) hMb
  -- Common prefix (steps 1..8):
  have he1 :=
    loadHdr_exec (x := x0) (base := base) (dst := rW) (by decide) rfl
      (hfit_hdr 0 (by omega)).1 (hfit_hdr 0 (by omega)).2.1
  set x1 := x0.set rW (M (base + 0))
  have hx1_w : x1.regs rW = w := by
    rw [show x1.regs rW = M (base + 0) from Data.set_regs_self _ _ _, (hfit_hdr 0 (by omega)).2.2]
    rfl
  have he2 : ExecWithin (B := .exact) w (.op (.const rT0 1)) x1 (x1.set rT0 1) 1 :=
    ExecWithin.const hfit1
  set x2 := x1.set rT0 1
  set idx := q - 1
  have he3 : ExecWithin w (.op (.exactBin .sub rT0 rArg rT0)) x2 (x2.set rT0 idx) 1 :=
    exec_exactBin_step (by simp [BinOp.evalExact, x2, x1, x0, hq1, idx]) (hfit_q.of_le (by omega))
  set x3 := x2.set rT0 idx
  have he4 := loadHdr_exec (x := x3) (base := base) (dst := rT9) (by decide)
    (by simp [x3, x2, x1, x0]) (hfit_hdr 6 (by omega)).1 (hfit_hdr 6 (by omega)).2.1
  set x4 := x3.set rT9 (x3.mem (base + 6))
  have hx4_S1 : x4.regs rT9 = bvS1 ℓ := by
    rw [show x4.regs rT9 = M (base + 6) from Data.set_regs_self _ _ _, (hfit_hdr 6 (by omega)).2.2]
    rfl
  have hx4_idx : x4.regs rT0 = idx := by simp [x4, x3]
  set j := idx / bvS1 ℓ
  set rem1 := idx % bvS1 ℓ
  have hS1_nz : bvS1 ℓ ≠ 0 := by have := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  have he5 : ExecWithin w (.op (.exactBin .div rT1 rT0 rT9)) x4 (x4.set rT1 j) 1 :=
    exec_exactBin_step (by simp [BinOp.evalExact, hx4_idx, hx4_S1, hS1_nz, j])
      (hfit_q.of_le ((Nat.div_le_self _ _).trans (by omega)))
  set x5 := x4.set rT1 j
  have hx5_idx : x5.regs rT0 = idx := by simp [x5, hx4_idx]
  have hx5_S1 : x5.regs rT9 = bvS1 ℓ := by simp [x5, hx4_S1]
  have he6 : ExecWithin w (.op (.exactBin .mod rT2 rT0 rT9)) x5 (x5.set rT2 rem1) 1 :=
    exec_exactBin_step (by simp [BinOp.evalExact, hx5_idx, hx5_S1, hS1_nz, rem1])
      (hfit_q.of_le ((Nat.mod_le _ _).trans (by omega)))
  set x6 := x5.set rT2 rem1
  have hx6_b : x6.Bounded w := (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq he6))))).bounded hx0_b
  obtain ⟨hj_lt, hsel_body⟩ := hsel
  -- Step 7: read `isSp1[j]`
  obtain ⟨hsp1_read, hsp1_end⟩ := hpol.2.1 j hj_lt
  obtain ⟨x7, he7, hx7_b, hx7_mem, hx7_rT8, hx7_pres⟩ :=
    callPackedOne_exec (x := x6) (dst := rT8) (idxReg := rT1) (arrHdr := po + 1)
      (by decide) hw hj_lt hx6_b
      (by simp [x6, x5, x4, x3, x2, x1, x0]) (by simp [x6, x5, x4, x3, x2, hx1_w])
      (by rw [Data.set_regs_of_ne (by decide), Data.set_regs_self])
      (hfit_hdr (po + 1) (by omega)).1 (hfit_hdr (po + 1) (by omega)).2.1
      rfl hsp1_end
  have hx7_sp1 : x7.regs rT8 = (buildSelTables B pol).isSp1 j := by
    rw [hx7_rT8]; exact hsp1_read
  have he8 : ExecWithin (B := .exact) w (.op (.const rT9 1)) x7 (x7.set rT9 1) 1 :=
    ExecWithin.const hfit1
  set x8 := x7.set rT9 1
  have hx8_b : x8.Bounded w := he8.bounded hx7_b
  have hx8_mem : x8.mem = M := hx7_mem
  have hx8_base : x8.regs rBase = base := by
    rw [Data.set_regs_of_ne (by decide), hx7_pres rBase (by decide) (by decide)]
    simp [x6, x5, x4, x3, x2, x1, x0]
  have hx8_w : x8.regs rW = w := by
    rw [Data.set_regs_of_ne (by decide), hx7_pres rW (by decide) (by decide)]
    simp [x6, x5, x4, x3, x2, hx1_w]
  have hx8_j : x8.regs rT1 = j := by
    rw [Data.set_regs_of_ne (by decide), hx7_pres rT1 (by decide) (by decide)]
    simp [x6, x5, Data.set_regs_of_ne (by decide : rT1 ≠ rT2)]
  have hx8_rem1 : x8.regs rT2 = rem1 := by
    rw [Data.set_regs_of_ne (by decide), hx7_pres rT2 (by decide) (by decide)]; simp [x6]
  let hpre {c : Code .exact bvRegs} {y : Data bvRegs} {t : ℕ} (hc : ExecWithin w c x8 y t) :=
    he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq (he8.seq hc)))))))
  by_cases hsp1 : (buildSelTables B pol).isSp1 j = 1
  · -- Level-1 sparse branch:
    simp only [show idx / bvS1 ℓ = j from rfl, show idx % bvS1 ℓ = rem1 from rfl,
      hsp1, ↓reduceIte] at hsel_body
    obtain ⟨hsp1_idx_lt, hsp1_ans⟩ := hsel_body
    have hcond : (Cond.eq rT8 rT9).Holds x8 := by
      simp [Cond.Holds, x8, hx7_sp1, hsp1]
    obtain ⟨hptr1S_read, hptr1S_end⟩ := hpol.2.2.2.1 j hj_lt
    obtain ⟨x9, he9, hx9_b, hx9_mem, hx9_rT3, hx9_pres⟩ :=
      callPackedHdr_exec (x := x8) (dst := rT3) (idxReg := rT1) (arrHdr := po + 3) (kHdr := 2)
        (by decide) hw hLw hj_lt hx8_b hx8_base hx8_w hx8_j
        (hfit_hdr (po + 3) (by omega)).1 (hfit_hdr (po + 3) (by omega)).2.1
        (hfit_hdr 2 (by omega)).1 (hfit_hdr 2 (by omega)).2.1
        (by rw [hx8_mem]) (by rw [hx8_mem, (hfit_hdr 2 (by omega)).2.2]; rfl) hptr1S_end
    have hx9_base1 : x9.regs rT3 = (buildSelTables B pol).ptr1S j := by
      rw [hx9_rT3, hx8_mem]; exact hptr1S_read
    have hx9_rem1 : x9.regs rT2 = rem1 := by
      rw [hx9_pres rT2 (by decide) (by decide), hx8_rem1]
    have hsp1_sum_fit : Fits w ((buildSelTables B pol).ptr1S j + rem1) :=
      hfit_ℓ.of_le (hsp1_idx_lt.le.trans (min_le_left _ _))
    have he10 : ExecWithin w (.op (.exactBin .add rT3 rT3 rT2)) x9
        (x9.set rT3 ((buildSelTables B pol).ptr1S j + rem1)) 1 :=
      exec_exactBin_step (by simp [BinOp.evalExact, hx9_base1, hx9_rem1]) hsp1_sum_fit
    set x10 := x9.set rT3 ((buildSelTables B pol).ptr1S j + rem1)
    obtain ⟨hsp1a_read, hsp1a_end⟩ := hpol.2.2.2.2.1 _ hsp1_idx_lt
    obtain ⟨x11, he11, hx11_b, hx11_mem, hx11_rT8, _⟩ :=
      callPackedHdr_exec (x := x10) (dst := rT8) (idxReg := rT3) (arrHdr := po + 4) (kHdr := 2)
        (by decide) hw hLw hsp1_idx_lt (he10.bounded hx9_b)
        (by rw [Data.set_regs_of_ne (by decide), hx9_pres rBase (by decide) (by decide), hx8_base])
        (by rw [Data.set_regs_of_ne (by decide), hx9_pres rW (by decide) (by decide), hx8_w])
        (Data.set_regs_self _ _ _)
        (hfit_hdr (po + 4) (by omega)).1 (hfit_hdr (po + 4) (by omega)).2.1
        (hfit_hdr 2 (by omega)).1 (hfit_hdr 2 (by omega)).2.1
        (by change x9.mem _ = _; rw [hx9_mem, hx8_mem])
        (by change x9.mem _ = _; rw [hx9_mem, hx8_mem, (hfit_hdr 2 (by omega)).2.2]; rfl)
        hsp1a_end
    have hx11_ans0 :
        x11.regs rT8 = (buildSelTables B pol).sparse1 ((buildSelTables B pol).ptr1S j + rem1) := by
      rw [hx11_rT8]; change readPacked _ _ _ x9.mem _ = _; rw [hx9_mem, hx8_mem]; exact hsp1a_read
    have he12 : ExecWithin (B := .exact) w (.op (.const rT9 1)) x11 (x11.set rT9 1) 1 :=
      ExecWithin.const hfit1
    set x12 := x11.set rT9 1
    have hsel_fit : Fits w (bitSelect B q pol) :=
      hfit_ℓ.of_le (bitSelect_bounds B pol hq1 hq2).2
    have he13 : ExecWithin w (.op (.exactBin .add rArg rT8 rT9)) x12
        (x12.set rArg (bitSelect B q pol)) 1 :=
      exec_exactBin_step (by simp [BinOp.evalExact, x12, hx11_ans0, hsp1_ans]) hsel_fit
    refine ⟨x12.set rArg (bitSelect B q pol),
      (hpre (ExecWithin.branch_pos hcond
        (he9.seq (he10.seq (he11.seq (he12.seq he13)))))).mono (by decide),
      ?_, Data.set_regs_self _ _ _⟩
    change x11.mem = M; rw [hx11_mem]; change x9.mem = M; rw [hx9_mem, hx8_mem]
  · -- Level-1 dense branch:
    simp only [show idx / bvS1 ℓ = j from rfl, show idx % bvS1 ℓ = rem1 from rfl,
      hsp1, ↓reduceIte] at hsel_body
    obtain ⟨hmIdx_lt, hsel_body2⟩ := hsel_body
    have hcond : ¬ (Cond.eq rT8 rT9).Holds x8 := by
      simp [Cond.Holds, x8, hx7_sp1, hsp1]
    obtain ⟨hp1_read, hp1_end⟩ := hpol.1 j hj_lt
    obtain ⟨x9, he9, hx9_b, hx9_mem, hx9_rT5, hx9_pres⟩ :=
      callPackedHdr_exec (x := x8) (dst := rT5) (idxReg := rT1) (arrHdr := po) (kHdr := 2)
        (by decide) hw hLw hj_lt hx8_b hx8_base hx8_w hx8_j
        (hfit_hdr po (by omega)).1 (hfit_hdr po (by omega)).2.1
        (hfit_hdr 2 (by omega)).1 (hfit_hdr 2 (by omega)).2.1
        (by rw [hx8_mem]) (by rw [hx8_mem, (hfit_hdr 2 (by omega)).2.2]; rfl) hp1_end
    have hx9_p1 : x9.regs rT5 = (buildSelTables B pol).p1 j := by
      rw [hx9_rT5, hx8_mem]; exact hp1_read
    obtain ⟨hm_read, hm_end⟩ := hpol.2.2.1 j hj_lt
    obtain ⟨x10, he10, hx10_b, hx10_mem, hx10_rT6, hx10_pres⟩ :=
      callPackedHdr_exec (x := x9) (dst := rT6) (idxReg := rT1) (arrHdr := po + 2) (kHdr := 2)
        (by decide) hw hLw hj_lt hx9_b
        (by rw [hx9_pres rBase (by decide) (by decide), hx8_base])
        (by rw [hx9_pres rW (by decide) (by decide), hx8_w])
        (by rw [hx9_pres rT1 (by decide) (by decide), hx8_j])
        (hfit_hdr (po + 2) (by omega)).1 (hfit_hdr (po + 2) (by omega)).2.1
        (hfit_hdr 2 (by omega)).1 (hfit_hdr 2 (by omega)).2.1
        (by rw [hx9_mem, hx8_mem])
        (by rw [hx9_mem, hx8_mem, (hfit_hdr 2 (by omega)).2.2]; rfl) hm_end
    have hx10_mBase : x10.regs rT6 = (buildSelTables B pol).ptr1M j := by
      rw [hx10_rT6, hx9_mem, hx8_mem]; exact hm_read
    obtain ⟨hs_read, hs_end⟩ := hpol.2.2.2.1 j hj_lt
    obtain ⟨x11, he11, hx11_b, hx11_mem, hx11_rT7, hx11_pres⟩ :=
      callPackedHdr_exec (x := x10) (dst := rT7) (idxReg := rT1) (arrHdr := po + 3) (kHdr := 2)
        (by decide) hw hLw hj_lt hx10_b
        (by rw [hx10_pres rBase (by decide) (by decide),
            hx9_pres rBase (by decide) (by decide), hx8_base])
        (by rw [hx10_pres rW (by decide) (by decide), hx9_pres rW (by decide) (by decide), hx8_w])
        (by rw [hx10_pres rT1 (by decide) (by decide), hx9_pres rT1 (by decide) (by decide), hx8_j])
        (hfit_hdr (po + 3) (by omega)).1 (hfit_hdr (po + 3) (by omega)).2.1
        (hfit_hdr 2 (by omega)).1 (hfit_hdr 2 (by omega)).2.1
        (by rw [hx10_mem, hx9_mem, hx8_mem])
        (by rw [hx10_mem, hx9_mem, hx8_mem, (hfit_hdr 2 (by omega)).2.2]; rfl) hs_end
    have hx11_sBase : x11.regs rT7 = (buildSelTables B pol).ptr1S j := by
      rw [hx11_rT7, hx10_mem, hx9_mem, hx8_mem]; exact hs_read
    have hx11_memM : x11.mem = M := by rw [hx11_mem, hx10_mem, hx9_mem, hx8_mem]
    have hx11_base : x11.regs rBase = base := by
      rw [hx11_pres rBase (by decide) (by decide), hx10_pres rBase (by decide) (by decide),
        hx9_pres rBase (by decide) (by decide), hx8_base]
    have hx11_w : x11.regs rW = w := by
      rw [hx11_pres rW (by decide) (by decide), hx10_pres rW (by decide) (by decide),
        hx9_pres rW (by decide) (by decide), hx8_w]
    have hx11_rem1 : x11.regs rT2 = rem1 := by
      rw [hx11_pres rT2 (by decide) (by decide), hx10_pres rT2 (by decide) (by decide),
        hx9_pres rT2 (by decide) (by decide), hx8_rem1]
    have hx11_p1 : x11.regs rT5 = (buildSelTables B pol).p1 j := by
      rw [hx11_pres rT5 (by decide) (by decide), hx10_pres rT5 (by decide) (by decide), hx9_p1]
    have hx11_mBase : x11.regs rT6 = (buildSelTables B pol).ptr1M j := by
      rw [hx11_pres rT6 (by decide) (by decide), hx10_mBase]
    have he12 := loadHdr_exec (x := x11) (base := base) (dst := rT9) (by decide) hx11_base
      (hfit_hdr 7 (by omega)).1 (hfit_hdr 7 (by omega)).2.1
    set x12 := x11.set rT9 (x11.mem (base + 7))
    have hx12_S2 : x12.regs rT9 = bvS2 ℓ := by
      rw [show x12.regs rT9 = M (base + 7) from by simp only [x12, Data.set_regs_self, hx11_memM],
        (hfit_hdr 7 (by omega)).2.2]
      rfl
    have hx12_rem1 : x12.regs rT2 = rem1 := by simp [x12, hx11_rem1]
    set q2 := rem1 / bvS2 ℓ
    set rem2 := rem1 % bvS2 ℓ
    set mIdx := (buildSelTables B pol).ptr1M j + q2
    have hS2_nz : bvS2 ℓ ≠ 0 := by have := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
    have he13 : ExecWithin w (.op (.exactBin .div rT3 rT2 rT9)) x12 (x12.set rT3 q2) 1 :=
      exec_exactBin_step (by simp [BinOp.evalExact, hx12_rem1, hx12_S2, hS2_nz, q2])
        (hfit_q.of_le ((Nat.div_le_self _ _).trans ((Nat.mod_le _ _).trans (by omega))))
    set x13 := x12.set rT3 q2
    have hx13_rem1 : x13.regs rT2 = rem1 := by simp [x13, hx12_rem1]
    have hx13_S2 : x13.regs rT9 = bvS2 ℓ := by simp [x13, hx12_S2]
    have he14 : ExecWithin w (.op (.exactBin .mod rT4 rT2 rT9)) x13 (x13.set rT4 rem2) 1 :=
      exec_exactBin_step (by simp [BinOp.evalExact, hx13_rem1, hx13_S2, hS2_nz, rem2])
        (hfit_q.of_le ((Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans (by omega))))
    set x14 := x13.set rT4 rem2
    have hmIdx_fit : Fits w mIdx := hfit_ℓ.of_le (hmIdx_lt.le.trans (min_le_left _ _))
    have he15 : ExecWithin w (.op (.exactBin .add rT6 rT6 rT3)) x14 (x14.set rT6 mIdx) 1 :=
      exec_exactBin_step (by simp [BinOp.evalExact, x14, x13, x12, hx11_mBase, mIdx]) hmIdx_fit
    set x15 := x14.set rT6 mIdx
    have hx15_b : x15.Bounded w := (he12.seq (he13.seq (he14.seq he15))).bounded hx11_b
    obtain ⟨hsp2_read, hsp2_end⟩ := hpol.2.2.2.2.2.2.1 mIdx hmIdx_lt
    obtain ⟨x16, he16, hx16_b, hx16_mem, hx16_rT8, hx16_pres⟩ :=
      callPackedOne_exec (x := x15) (dst := rT8) (idxReg := rT6) (arrHdr := po + 6)
        (by decide) hw hmIdx_lt hx15_b
        (by simp [x15, x14, x13, x12, hx11_base]) (by simp [x15, x14, x13, x12, hx11_w])
        (Data.set_regs_self _ _ _)
        (hfit_hdr (po + 6) (by omega)).1 (hfit_hdr (po + 6) (by omega)).2.1
        (by change x11.mem _ = _; rw [hx11_memM]) hsp2_end
    have hx16_sp2 : x16.regs rT8 = (buildSelTables B pol).isSp2 mIdx := by
      rw [hx16_rT8]; change readPacked _ _ _ x11.mem _ = _; rw [hx11_memM]; exact hsp2_read
    have he17 : ExecWithin (B := .exact) w (.op (.const rT9 1)) x16 (x16.set rT9 1) 1 :=
      ExecWithin.const hfit1
    set x17 := x16.set rT9 1
    have hx17_b : x17.Bounded w := he17.bounded hx16_b
    have hx17_mem : x17.mem = M := by change x16.mem = M; rw [hx16_mem]; exact hx11_memM
    have hx17_base : x17.regs rBase = base := by
      rw [Data.set_regs_of_ne (by decide), hx16_pres rBase (by decide) (by decide)]
      simp [x15, x14, x13, x12, hx11_base]
    have hx17_w : x17.regs rW = w := by
      rw [Data.set_regs_of_ne (by decide), hx16_pres rW (by decide) (by decide)]
      simp [x15, x14, x13, x12, hx11_w]
    have hx17_p1 : x17.regs rT5 = (buildSelTables B pol).p1 j := by
      rw [Data.set_regs_of_ne (by decide), hx16_pres rT5 (by decide) (by decide)]
      simp [x15, x14, x13, x12, hx11_p1]
    have hx17_mIdx : x17.regs rT6 = mIdx := by
      rw [Data.set_regs_of_ne (by decide), hx16_pres rT6 (by decide) (by decide)]
      simp [x15]
    have hx17_sBase : x17.regs rT7 = (buildSelTables B pol).ptr1S j := by
      rw [Data.set_regs_of_ne (by decide), hx16_pres rT7 (by decide) (by decide)]
      simp [x15, x14, x13, x12, hx11_sBase]
    have hx17_rem2 : x17.regs rT4 = rem2 := by
      rw [Data.set_regs_of_ne (by decide), hx16_pres rT4 (by decide) (by decide)]
      simp [x15, x14]
    let hdense1 {c : Code .exact bvRegs} {y : Data bvRegs} {t : ℕ} (hc : ExecWithin w c x17 y t) :=
      he9.seq (he10.seq (he11.seq (he12.seq (he13.seq (he14.seq
        (he15.seq (he16.seq (he17.seq hc))))))))
    have hsel_fit : Fits w (bitSelect B q pol) :=
      hfit_ℓ.of_le (bitSelect_bounds B pol hq1 hq2).2
    by_cases hsp2 : (buildSelTables B pol).isSp2 mIdx = 1
    · -- Level-2 sparse branch:
      simp only [hsp2, ↓reduceIte] at hsel_body2
      obtain ⟨hsp2_idx_lt, hsp2_ans⟩ := hsel_body2
      have hcond2 : (Cond.eq rT8 rT9).Holds x17 := by
        simp [Cond.Holds, x17, hx16_sp2, hsp2]
      obtain ⟨hptr2_read, hptr2_end⟩ := hpol.2.2.2.2.2.2.2.1 mIdx hmIdx_lt
      obtain ⟨x18, he18, hx18_b, hx18_mem, hx18_rT8, hx18_pres⟩ :=
        callPackedHdr_exec (x := x17) (dst := rT8) (idxReg := rT6) (arrHdr := po + 7) (kHdr := 9)
          (by decide) hw hKP2w hmIdx_lt hx17_b hx17_base hx17_w hx17_mIdx
          (hfit_hdr (po + 7) (by omega)).1 (hfit_hdr (po + 7) (by omega)).2.1
          (hfit_hdr 9 (by omega)).1 (hfit_hdr 9 (by omega)).2.1
          (by rw [hx17_mem]) (by rw [hx17_mem, (hfit_hdr 9 (by omega)).2.2]; rfl) hptr2_end
      have hx18_relPtr : x18.regs rT8 = (buildSelTables B pol).ptr2S mIdx := by
        rw [hx18_rT8, hx17_mem]; exact hptr2_read
      have hx18_sBase : x18.regs rT7 = (buildSelTables B pol).ptr1S j := by
        rw [hx18_pres rT7 (by decide) (by decide), hx17_sBase]
      have hx18_rem2 : x18.regs rT4 = rem2 := by
        rw [hx18_pres rT4 (by decide) (by decide), hx17_rem2]
      have hidx2_fit :
          Fits w ((buildSelTables B pol).ptr1S j + (buildSelTables B pol).ptr2S mIdx + rem2) :=
        hfit_ℓ.of_le (hsp2_idx_lt.le.trans (min_le_left _ _))
      have he19 : ExecWithin w (.op (.exactBin .add rT7 rT7 rT8)) x18
          (x18.set rT7 ((buildSelTables B pol).ptr1S j + (buildSelTables B pol).ptr2S mIdx)) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, hx18_sBase, hx18_relPtr])
          (hidx2_fit.of_le (by omega))
      set x19 := x18.set rT7 ((buildSelTables B pol).ptr1S j + (buildSelTables B pol).ptr2S mIdx)
      have he20 : ExecWithin w (.op (.exactBin .add rT7 rT7 rT4)) x19
          (x19.set rT7
            ((buildSelTables B pol).ptr1S j + (buildSelTables B pol).ptr2S mIdx + rem2)) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, x19, hx18_rem2]) hidx2_fit
      set x20 :=
        x19.set rT7 ((buildSelTables B pol).ptr1S j + (buildSelTables B pol).ptr2S mIdx + rem2)
      obtain ⟨hsp2a_read, hsp2a_end⟩ := hpol.2.2.2.2.2.2.2.2 _ hsp2_idx_lt
      obtain ⟨x21, he21, hx21_b, hx21_mem, hx21_rT8, hx21_pres⟩ :=
        callPackedHdr_exec (x := x20) (dst := rT8) (idxReg := rT7) (arrHdr := po + 8) (kHdr := 8)
          (by decide) hw hKRw hsp2_idx_lt ((he19.seq he20).bounded hx18_b)
          (by dsimp only [x20, x19]
              rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
                hx18_pres rBase (by decide) (by decide), hx17_base])
          (by dsimp only [x20, x19]
              rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
                hx18_pres rW (by decide) (by decide), hx17_w])
          (Data.set_regs_self _ _ _)
          (hfit_hdr (po + 8) (by omega)).1 (hfit_hdr (po + 8) (by omega)).2.1
          (hfit_hdr 8 (by omega)).1 (hfit_hdr 8 (by omega)).2.1
          (by change x18.mem _ = _; rw [hx18_mem, hx17_mem])
          (by change x18.mem _ = _; rw [hx18_mem, hx17_mem, (hfit_hdr 8 (by omega)).2.2]; rfl)
          hsp2a_end
      have hx21_relOff : x21.regs rT8 = (buildSelTables B pol).sparse2
          ((buildSelTables B pol).ptr1S j + (buildSelTables B pol).ptr2S mIdx + rem2) := by
        rw [hx21_rT8]; change readPacked _ _ _ x18.mem _ = _
        rw [hx18_mem, hx17_mem]; exact hsp2a_read
      have hx21_p1 : x21.regs rT5 = (buildSelTables B pol).p1 j := by
        rw [hx21_pres rT5 (by decide) (by decide)]
        dsimp only [x20, x19]
        rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
          hx18_pres rT5 (by decide) (by decide), hx17_p1]
      have he22 : ExecWithin w (.op (.exactBin .add rArg rT5 rT8)) x21
          (x21.set rArg ((buildSelTables B pol).p1 j + (buildSelTables B pol).sparse2
            ((buildSelTables B pol).ptr1S j + (buildSelTables B pol).ptr2S mIdx + rem2))) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, hx21_p1, hx21_relOff])
          (hsel_fit.of_le (by omega))
      set x22 := x21.set rArg _
      have he23 : ExecWithin (B := .exact) w (.op (.const rT9 1)) x22 (x22.set rT9 1) 1 :=
        ExecWithin.const hfit1
      set x23 := x22.set rT9 1
      have he24 : ExecWithin w (.op (.exactBin .add rArg rArg rT9)) x23
          (x23.set rArg (bitSelect B q pol)) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, x23, x22, hsp2_ans]) hsel_fit
      refine ⟨x23.set rArg (bitSelect B q pol),
        (hpre (ExecWithin.branch_neg hcond (hdense1 (ExecWithin.branch_pos hcond2
          (he18.seq (he19.seq (he20.seq (he21.seq (he22.seq (he23.seq he24)))))))))).mono
          (by decide),
        ?_, Data.set_regs_self _ _ _⟩
      change x21.mem = M; rw [hx21_mem]; change x18.mem = M; rw [hx18_mem, hx17_mem]
    · -- Level-2 dense branch (Four-Russians lookup):
      simp only [hsp2, ↓reduceIte] at hsel_body2
      obtain ⟨hp2_le_ℓ, hrem2_lt_b, htIdx_lt, hdense_ans⟩ := hsel_body2
      have hcond2 : ¬ (Cond.eq rT8 rT9).Holds x17 := by
        simp [Cond.Holds, x17, hx16_sp2, hsp2]
      obtain ⟨hp2Rel_read, hp2Rel_end⟩ := hpol.2.2.2.2.2.1 mIdx hmIdx_lt
      obtain ⟨x18, he18, hx18_b, hx18_mem, hx18_rT8, hx18_pres⟩ :=
        callPackedHdr_exec (x := x17) (dst := rT8) (idxReg := rT6) (arrHdr := po + 5) (kHdr := 8)
          (by decide) hw hKRw hmIdx_lt hx17_b hx17_base hx17_w hx17_mIdx
          (hfit_hdr (po + 5) (by omega)).1 (hfit_hdr (po + 5) (by omega)).2.1
          (hfit_hdr 8 (by omega)).1 (hfit_hdr 8 (by omega)).2.1
          (by rw [hx17_mem]) (by rw [hx17_mem, (hfit_hdr 8 (by omega)).2.2]; rfl) hp2Rel_end
      have hx18_p2Rel : x18.regs rT8 = (buildSelTables B pol).p2Rel mIdx := by
        rw [hx18_rT8, hx17_mem]; exact hp2Rel_read
      have hx18_p1 : x18.regs rT5 = (buildSelTables B pol).p1 j := by
        rw [hx18_pres rT5 (by decide) (by decide), hx17_p1]
      set p2 := (buildSelTables B pol).p1 j + (buildSelTables B pol).p2Rel mIdx
      have he19 : ExecWithin w (.op (.exactBin .add rT5 rT5 rT8)) x18 (x18.set rT5 p2) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, hx18_p1, hx18_p2Rel, p2])
          (hfit_ℓ.of_le hp2_le_ℓ)
      set x19 := x18.set rT5 p2
      have hx19_base : x19.regs rBase = base := by
        rw [Data.set_regs_of_ne (by decide), hx18_pres rBase (by decide) (by decide), hx17_base]
      have he20 := loadHdr_exec (x := x19) (base := base) (dst := rT7) (by decide) hx19_base
        (hfit_hdr 1 (by omega)).1 (hfit_hdr 1 (by omega)).2.1
      set x20 := x19.set rT7 (x19.mem (base + 1))
      have hx20_b_val : x20.regs rT7 = bvB ℓ := by
        rw [show x20.regs rT7 = M (base + 1) from by
            simp only [x20, Data.set_regs_self]; change x18.mem _ = _; rw [hx18_mem, hx17_mem],
          (hfit_hdr 1 (by omega)).2.2]
        rfl
      have hraw_b := mkBVOffsets_raw_bounds ℓ w base
      have hraw_end : Fits w ((mkBVOffsets ℓ w base).raw + packedWords (ℓ + bvB ℓ) 1 w) :=
        hF.arena_fits.of_le hraw_b.2
      obtain ⟨x21, he21, hx21_b, hx21_mem, hx21_rT8, hx21_pres⟩ :=
        callReadBits_exec (x := x20) (dst := rT8) (posReg := rT5) (bReg := rT7)
          (by decide) (by decide) hw hP.2.2.1 hBw hp2_le_ℓ
          ((he19.seq he20).bounded hx18_b)
          (by rw [Data.set_regs_of_ne (by decide), hx19_base])
          (by dsimp only [x20, x19]
              rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
                hx18_pres rW (by decide) (by decide), hx17_w])
          (by simp [x20, x19]) hx20_b_val
          (hfit_hdr 10 (by omega)).1 (hfit_hdr 10 (by omega)).2.1
          (by change x18.mem _ = _; rw [hx18_mem, hx17_mem, (hfit_hdr 10 (by omega)).2.2]; rfl)
          hraw_end
      have hx21_raw : x21.regs rT8 = bitsWindow B p2 (bvB ℓ) := by
        rw [hx21_rT8]
        have hx20m : x20.mem = M := by change x18.mem = M; rw [hx18_mem, hx17_mem]
        rw [hx20m]
        exact readBitSlice_of_packBits hw hP.2.2.1 hBw hp2_le_ℓ fun k hk ↦ by
          rw [hM _ (by omega) (by omega)]
          exact bvMem_raw B hk
      have hx21_memM : x21.mem = M := by rw [hx21_mem]; change x18.mem = M; rw [hx18_mem, hx17_mem]
      -- Flip slice if `pol = false` (≤ 5 instructions):
      set slice := if pol then bitsWindow B p2 (bvB ℓ)
        else bitsWindow B p2 (bvB ℓ) ^^^ (2 ^ bvB ℓ - 1)
      have hflip : ∃ x22 : Data bvRegs,
          ExecWithin w (if pol then (.op (.copy rT8 rT8) : Code .exact bvRegs) else
            .seq (.op (.const rT9 1))
            (.seq (.op (.exactBin .shiftLeft rT9 rT9 rT7))
            (.seq (.op (.const rT0 1))
            (.seq (.op (.exactBin .sub rT9 rT9 rT0))
                  (.op (.exactBin .xor rT8 rT8 rT9)))))) x21 x22 5 ∧
          x22.Bounded w ∧ x22.mem = M ∧ x22.regs rT8 = slice ∧
          x22.regs rBase = base ∧ x22.regs rW = w ∧ x22.regs rT5 = p2 ∧
          x22.regs rT7 = bvB ℓ ∧ x22.regs rT4 = rem2 := by
        have hx21_base : x21.regs rBase = base := by
          rw [hx21_pres rBase (by decide) (by decide), Data.set_regs_of_ne (by decide), hx19_base]
        have hx21_w : x21.regs rW = w := by
          rw [hx21_pres rW (by decide) (by decide)]
          dsimp only [x20, x19]
          rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
            hx18_pres rW (by decide) (by decide), hx17_w]
        have hx21_p2 : x21.regs rT5 = p2 := by
          rw [hx21_pres rT5 (by decide) (by decide)]; simp [x20, x19]
        have hx21_bval : x21.regs rT7 = bvB ℓ := by
          rw [hx21_pres rT7 (by decide) (by decide), hx20_b_val]
        have hx21_rem2 : x21.regs rT4 = rem2 := by
          rw [hx21_pres rT4 (by decide) (by decide)]
          dsimp only [x20, x19]
          rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
            hx18_pres rT4 (by decide) (by decide), hx17_rem2]
        cases pol with
        | true =>
          have hc : ExecWithin w (.op (.copy rT8 rT8) : Code .exact bvRegs) x21
              (x21.set rT8 (x21.regs rT8)) 1 := ExecWithin.copy
          refine ⟨x21.set rT8 (x21.regs rT8), hc.mono (by omega), hc.bounded hx21_b, hx21_memM,
            by simp [slice, hx21_raw], by simp [hx21_base], by simp [hx21_w], by simp [hx21_p2],
            by simp [hx21_bval], by simp [hx21_rem2]⟩
        | false =>
          have hpowB : Fits w (2 ^ bvB ℓ) :=
            Nat.pow_lt_pow_right one_lt_two (by have := hF.L_lt_w; omega)
          have hmaskB : Fits w (2 ^ bvB ℓ - 1) := hpowB.of_le (Nat.sub_le _ _)
          have hslice_fit : Fits w slice := by
            dsimp only [slice, Bool.false_eq_true, ↓reduceIte]
            exact (Nat.xor_lt_two_pow (bitsWindow_lt B p2 (bvB ℓ))
              (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)).trans_le
                (Nat.pow_le_pow_right Nat.two_pos hBw)
          have ha1 : ExecWithin (B := .exact) w (.op (.const rT9 1)) x21 (x21.set rT9 1) 1 :=
            ExecWithin.const hfit1
          set y1 := x21.set rT9 1
          have ha2 : ExecWithin w (.op (.exactBin .shiftLeft rT9 rT9 rT7)) y1
              (y1.set rT9 (2 ^ bvB ℓ)) 1 :=
            exec_exactBin_step (by simp [BinOp.evalExact, y1, hx21_bval, Nat.one_shiftLeft]) hpowB
          set y2 := y1.set rT9 (2 ^ bvB ℓ)
          have ha3 : ExecWithin (B := .exact) w (.op (.const rT0 1)) y2 (y2.set rT0 1) 1 :=
            ExecWithin.const hfit1
          set y3 := y2.set rT0 1
          have ha4 : ExecWithin w (.op (.exactBin .sub rT9 rT9 rT0)) y3
              (y3.set rT9 (2 ^ bvB ℓ - 1)) 1 :=
            exec_exactBin_step (by
              have := @Nat.one_le_two_pow (bvB ℓ); simp [BinOp.evalExact, y3, y2, this]) hmaskB
          set y4 := y3.set rT9 (2 ^ bvB ℓ - 1)
          have ha5 : ExecWithin w (.op (.exactBin .xor rT8 rT8 rT9)) y4
              (y4.set rT8 slice) 1 :=
            exec_exactBin_step
              (by simp [BinOp.evalExact, y4, y3, y2, y1, hx21_raw, slice]) hslice_fit
          have hall := ha1.seq (ha2.seq (ha3.seq (ha4.seq ha5)))
          refine ⟨y4.set rT8 slice, hall, hall.bounded hx21_b, hx21_memM, Data.set_regs_self _ _ _,
            by simp [y4, y3, y2, y1, hx21_base], by simp [y4, y3, y2, y1, hx21_w],
            by simp [y4, y3, y2, y1, hx21_p2], by simp [y4, y3, y2, y1, hx21_bval],
            by simp [y4, y3, y2, y1, hx21_rem2]⟩
      obtain ⟨x22, he22, hx22_b, hx22_mem, hx22_slice, hx22_base, hx22_w, hx22_p2, hx22_bval,
        hx22_rem2⟩ := hflip
      have htIdx_fit : Fits w (slice * bvB ℓ + rem2) := hF.selTab_fits.of_le htIdx_lt.le
      have he23 : ExecWithin w (.op (.exactBin .mul rT8 rT8 rT7)) x22
          (x22.set rT8 (slice * bvB ℓ)) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, hx22_slice, hx22_bval])
          (htIdx_fit.of_le (by omega))
      set x23 := x22.set rT8 (slice * bvB ℓ)
      have he24 : ExecWithin w (.op (.exactBin .add rT8 rT8 rT4)) x23
          (x23.set rT8 (slice * bvB ℓ + rem2)) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, x23, hx22_rem2]) htIdx_fit
      set x24 := x23.set rT8 (slice * bvB ℓ + rem2)
      have hselTab_b := mkBVOffsets_selTab_bounds ℓ w base
      have hselTab_end : Fits w ((mkBVOffsets ℓ w base).selTab +
          packedWords (bvSelTabLen ℓ) (bvKPop ℓ) w) :=
        hF.arena_fits.of_le hselTab_b.2
      obtain ⟨x25, he25, hx25_b, hx25_mem, hx25_rT8, hx25_pres⟩ :=
        callPackedHdr_exec (x := x24) (dst := rT8) (idxReg := rT8) (arrHdr := 14) (kHdr := 5)
          (by decide) hw hKPw htIdx_lt ((he23.seq he24).bounded hx22_b)
          (by simp [x24, x23, hx22_base]) (by simp [x24, x23, hx22_w]) (Data.set_regs_self _ _ _)
          (hfit_hdr 14 (by omega)).1 (hfit_hdr 14 (by omega)).2.1
          (hfit_hdr 5 (by omega)).1 (hfit_hdr 5 (by omega)).2.1
          (by change x22.mem _ = _; rw [hx22_mem, (hfit_hdr 14 (by omega)).2.2]; rfl)
          (by change x22.mem _ = _; rw [hx22_mem, (hfit_hdr 5 (by omega)).2.2]; rfl)
          hselTab_end
      have hx25_off : x25.regs rT8 = bvSelTabEntry ℓ (slice * bvB ℓ + rem2) := by
        rw [hx25_rT8]; change readPacked _ _ _ x22.mem _ = _; rw [hx22_mem]
        exact readPacked_of_packArray hw hKPw htIdx_lt (fun t _ ↦ bvSelTabEntry_lt ℓ t)
          fun k hk ↦ by
            rw [hM _ (by omega) (by omega)]
            exact bvMem_selTab B hk
      have hx25_p2 : x25.regs rT5 = p2 := by
        rw [hx25_pres rT5 (by decide) (by decide)]; simp [x24, x23, hx22_p2]
      have he26 : ExecWithin w (.op (.exactBin .add rArg rT5 rT8)) x25
          (x25.set rArg (p2 + bvSelTabEntry ℓ (slice * bvB ℓ + rem2))) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, hx25_p2, hx25_off])
          (hsel_fit.of_le (by omega))
      set x26 := x25.set rArg _
      have he27 : ExecWithin (B := .exact) w (.op (.const rT9 1)) x26 (x26.set rT9 1) 1 :=
        ExecWithin.const hfit1
      set x27 := x26.set rT9 1
      have he28 : ExecWithin w (.op (.exactBin .add rArg rArg rT9)) x27
          (x27.set rArg (bitSelect B q pol)) 1 :=
        exec_exactBin_step (by simp [BinOp.evalExact, x27, x26, hdense_ans]) hsel_fit
      refine ⟨x27.set rArg (bitSelect B q pol),
        (hpre (ExecWithin.branch_neg hcond (hdense1 (ExecWithin.branch_neg hcond2
          (he18.seq (he19.seq (he20.seq (he21.seq (he22.seq (he23.seq (he24.seq (he25.seq
            (he26.seq (he27.seq he28)))))))))))))).mono (by decide),
        ?_, Data.set_regs_self _ _ _⟩
      change x25.mem = M; rw [hx25_mem]; change x22.mem = M; exact hx22_mem

/-! ## Complete `WordRAMBitRankSelect` Construction (`jacobsonClarkBitvector`) -/

/-- **Jacobson–Clark succinct bitvector `𝒱` on `Cslib.WordRAM`** (`main.tex:109`):
supports `rank(·, 1)`, `rank(·, 0)`, `select(·, 1)`, and `select(·, 0)` on any bitstring
`B : Cslib.BitString ℓ` in `bvTotalBits ℓ w ≤ ℓ + bvAuxBits ℓ w = ℓ + o(ℓ)` bits and
`O(1)` Word-RAM instructions (`≤ 190 / 192 / 380 / 380`). -/
def jacobsonClarkBitvector {ℓ w base : ℕ} (B : Cslib.BitString ℓ) (hF : BVWordFits ℓ w base) :
    WordRAMBitRankSelect B w base where
  words := bvTotalWords ℓ w
  mem := bvMem B w base
  mem_bounded a _ _ := bvMem_bounded B hF a
  regs := bvRegs
  three_le_regs := by decide
  rank1Code := bvRank1Code.mapSimulates .exactStandard
  rank1Time := bvRank1Time
  rank0Code := bvRank0Code.mapSimulates .exactStandard
  rank0Time := bvRank0Time
  select1Code := (bvSelectCode true).mapSimulates .exactStandard
  select1Time := bvSelectTime
  select0Code := (bvSelectCode false).mapSimulates .exactStandard
  select0Time := bvSelectTime
  rank1_exec M hMb hM i hi := by
    have hP := bvParams_bounds ℓ
    have hfit_i : Fits w i :=
      lt_of_le_of_lt hi
        (hP.2.1.trans (Nat.pow_lt_pow_right one_lt_two (by have := hF.L_lt_w; omega)))
    have hx_b : (queryData (by decide : 3 ≤ bvRegs) i 0 base M).Bounded w :=
      queryData_bounded (by decide) hfit_i (fits_zero w) (hF.arena_fits.of_le (by omega)) hMb
    obtain ⟨y, he, hm, hr, _⟩ := bvRank1Code_execWithin B hF hM hx_b hi rfl rfl rfl
    exact ⟨y, he.mapSimulates .exactStandard, hm, hr⟩
  rank0_exec M hMb hM i hi := by
    obtain ⟨y, he, hm, hr⟩ := bvRank0Code_execWithin B hF hMb hM hi
    exact ⟨y, he.mapSimulates .exactStandard, hm, hr⟩
  select1_exec M hMb hM i hi1 hi2 := by
    obtain ⟨y, he, hm, hr⟩ := bvSelectCode_execWithin B true hF hMb hM hi1 hi2
    exact ⟨y, he.mapSimulates .exactStandard, hm, hr⟩
  select0_exec M hMb hM i hi1 hi2 := by
    obtain ⟨y, he, hm, hr⟩ := bvSelectCode_execWithin B false hF hMb hM hi1 hi2
    exact ⟨y, he.mapSimulates .exactStandard, hm, hr⟩

/-- Exact physical bit-space bound for `jacobsonClarkBitvector`: `spaceBits ≤ ℓ + bvAuxBits ℓ w`. -/
theorem jacobsonClarkBitvector_spaceBits_le {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) :
    (jacobsonClarkBitvector B hF).spaceBits ≤ ℓ + bvAuxBits ℓ w :=
  bvTotalBits_le ℓ w

/-- Exact word count of `jacobsonClarkBitvector`. -/
theorem jacobsonClarkBitvector_words {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) :
    (jacobsonClarkBitvector B hF).words = bvTotalWords ℓ w := by rfl

/-- Exact `rank1` instruction budget of `jacobsonClarkBitvector`. -/
theorem jacobsonClarkBitvector_rank1Time {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) :
    (jacobsonClarkBitvector B hF).rank1Time = bvRank1Time := by rfl

/-- Exact `rank0` instruction budget of `jacobsonClarkBitvector`. -/
theorem jacobsonClarkBitvector_rank0Time {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) :
    (jacobsonClarkBitvector B hF).rank0Time = bvRank0Time := by rfl

/-- Exact `select1` instruction budget of `jacobsonClarkBitvector`. -/
theorem jacobsonClarkBitvector_select1Time {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) :
    (jacobsonClarkBitvector B hF).select1Time = bvSelectTime := by rfl

/-- Exact `select0` instruction budget of `jacobsonClarkBitvector`. -/
theorem jacobsonClarkBitvector_select0Time {ℓ w base : ℕ} (B : Cslib.BitString ℓ)
    (hF : BVWordFits ℓ w base) :
    (jacobsonClarkBitvector B hF).select0Time = bvSelectTime := by rfl

end Papers.arxiv_2310_19702
