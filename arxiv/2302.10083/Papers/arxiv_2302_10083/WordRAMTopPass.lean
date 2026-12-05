module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Udovenko, "DenseQMC: an efficient
   bit-slice implementation of the Quine-McCluskey algorithm", arXiv:2302.10083,
   https://arxiv.org/abs/2302.10083. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import Papers.arxiv_2302_10083.WordRAMLoad
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM DenseQMC: Top-Layer Passes (Phases 2 and 4)

Implements and verifies Phases 2 and 4 (`topPassCode true` and `topPassCode false`) of the uniform
Word-RAM DenseQMC program (Algorithm 4 lines 856–864, `main.tex:856-864`).

## Main definitions

* `topTripleCode`, `topMidBody`, `topOuterBody`, `topPassCode`: in-place top-layer `Merge` and
  `Reduce` across dimensions `1, ..., n - h` over the `3^(n - h)` working blocks.

## Main results

* `topPassCode_execBounded`: frontier-bounded correctness and `16 * (n - h) * 3^(n - h) + 4`
  instruction bound for both top-layer passes.
-/

public section

namespace Papers.arxiv_2302_10083

open Cslib.WordRAM

/-! ### Phases 2 & 4: Top-layer `Merge` / `Reduce` passes -/

/-- Inner triple update for top-layer `Merge` (`isMerge = true`) or `Reduce` (`isMerge = false`). -/
def topTripleCode (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS5 ← rDataBase + rS3;
    rS5 ← rS5 + rS4;
    rS6 ← rS5 + rS1;
    rS7 ← rS6 + rS1;
    rS8 ← *rS5;
    rS9 ← *rS6;
    rS10 ← *rS7;
    ⟪if isMerge then
       ram[
         rS11 ← rS8 &&& rS9;
         rS10 ← rS10 ||| rS11;
         *rS7 ← rS10
       ]
     else
       ram[
         rS11 ← rS8 &&& rS10;
         rS8 ← rS8 ^^^ rS11;
         *rS5 ← rS8;
         rS11 ← rS9 &&& rS10;
         rS9 ← rS9 ^^^ rS11;
         *rS6 ← rS9
       ]⟫;
    rS4 ← rS4 + rOne
  ]

/-- Middle-loop body processing one `3^(dim + 1)`-sized group of `3^dim` triples. -/
def topMidBody (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS4 ← #0;
    while rS4 < rS1 do [
      ⟪topTripleCode isMerge⟫
    ];
    rS3 ← rS3 + rS2
  ]

/-- Outer-loop body processing one top-layer dimension `dim ∈ {0, ..., m - 1}`. -/
def topOuterBody (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS2 ← rS1 * rThree;
    rS3 ← #0;
    while rS3 < rNumBlk do [
      ⟪topMidBody isMerge⟫
    ];
    rS1 ← rS2;
    rS0 ← rS0 + rOne
  ]

/-- **Phases 2 & 4 (`topPassCode`)**: executes `topLayerPass isMerge m` in place on the `3^m`
working words starting at `dataBase` in `O(m · 3^m)` instructions and `< L` memory accesses. -/
def topPassCode (isMerge : Bool) : Code .standard 28 :=
  ram[
    rS0 ← #0;
    rS1 ← #1;
    while rS0 < rM do [
      ⟪topOuterBody isMerge⟫
    ]
  ]

/-- **Phases 2 & 4 (`topPassCode`) specification**: updates the `3^m` working words from `S` to
`topLayerPass isMerge m S` within `16 * m * 3^m + 4` instructions and strictly `< L` memory
accesses, preserving `ParamsHold`, `mem[outBase]`, and the `< 2^(3^h)` block bound. -/
theorem topPassCode_execBounded {w n : ℕ} (isMerge : Bool) (hw : 3 ≤ w)
    (hfit : Fits w (denseQMCStorageBound w n)) (x : Data 28) (hp : ParamsHold w n x)
    (S : Fin (3 ^ (n - min n (Nat.log 3 w))) → ℕ)
    (hS_lt : ∀ k, S k < 2 ^ (3 ^ min n (Nat.log 3 w)))
    (hmem_out : x.mem (2 + (2 ^ n + w - 1) / w) = 3 ^ (n - min n (Nat.log 3 w)))
    (hmem_blk : ∀ k : Fin (3 ^ (n - min n (Nat.log 3 w))),
      x.mem (3 + (2 ^ n + w - 1) / w + k.val) = S k) :
    let h := min n (Nat.log 3 w)
    let m := n - h
    let M := (2 ^ n + w - 1) / w
    let L := denseQMCStorageBound w n
    ∃ y, ExecBounded w L (topPassCode isMerge) x y (16 * m * 3 ^ m + 4) ∧
      ParamsHold w n y ∧
      y.mem (2 + M) = 3 ^ m ∧
      ∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) = topLayerPass isMerge m S k := by
  intro h m M L
  have h3h_le_w : 3 ^ h ≤ w := pow_three_min_log_le (by omega)
  have h2pow_le : 2 ^ (3 ^ h) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h3h_le_w
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := by
    rw [fits_iff]; have : 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; omega
  have hL_eq : L = 3 + M + 3 ^ m := rfl
  have hfit3m : Fits w (3 ^ m) := hfit.of_le (Nat.le_add_left (3 ^ m) (3 + M))
  -- Initialization states: rS0 ← #0; rS1 ← #1
  set x0 := (x.set rS0 0).set rS1 1
  have hx0_p : ParamsHold w n x0 := hp.of_regs_eq fun i hi ↦ by
    have hi0 : i ≠ rS0 := fun heq ↦ absurd (heq ▸ hi) (by decide)
    have hi1 : i ≠ rS1 := fun heq ↦ absurd (heq ▸ hi) (by decide)
    simp only [x0]; wram_simp [hi0, hi1]
  have hx0_r0 : x0.regs rS0 = 0 := by simp only [x0]; wram_simp
  have hx0_r1 : x0.regs rS1 = 1 := by simp only [x0]; wram_simp
  -- State after `dim` outer iterations
  let stAt (dim : ℕ) : Fin (3 ^ m) → ℕ :=
    ((List.range dim).map (· + 1)).foldl (fun acc i ↦ topLayerStep isMerge m i acc) S
  have hst_lt : ∀ dim k, stAt dim k < 2 ^ (3 ^ h) := by
    intro dim
    induction dim with
    | zero => intro k; simpa [stAt] using hS_lt k
    | succ dim ih =>
      intro k
      have hfold : stAt (dim + 1) = topLayerStep isMerge m (dim + 1) (stAt dim) := by
        simp [stAt, List.range_succ, List.foldl_append]
      rw [hfold]
      exact topLayerStep_lt isMerge ih k
  -- Outer-body proof for a single dimension `dim < m`
  have houter (dim : ℕ) (hdim : dim < m) (y : Data 28) (hyp : ParamsHold w n y)
      (hy0 : y.regs rS0 = dim) (hy1 : y.regs rS1 = 3 ^ dim)
      (hy_out : y.mem (2 + M) = 3 ^ m)
      (hy_blk : ∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) = stAt dim k) :
      ∃ z, ExecBounded w L (topOuterBody isMerge) y z (16 * 3 ^ m - 2) ∧
        ParamsHold w n z ∧ z.regs rS0 = dim + 1 ∧ z.regs rS1 = 3 ^ (dim + 1) ∧
        z.mem (2 + M) = 3 ^ m ∧
        ∀ k : Fin (3 ^ m), z.mem (3 + M + k.val) = stAt (dim + 1) k := by
    set step := 3 ^ dim
    set group := 3 ^ (dim + 1)
    set Q := 3 ^ (m - (dim + 1))
    set cur := stAt dim
    set nxt := topLayerStep isMerge m (dim + 1) cur
    have hst_succ : stAt (dim + 1) = nxt := by
      simp [stAt, nxt, cur, List.range_succ, List.foldl_append]
    have hgroup_eq : group = 3 * step := by simp [group, step, pow_succ']
    have hgroup_mul : step * 3 = group := by rw [hgroup_eq]; ring
    have hprod_eq : group * Q = 3 ^ m := by
      dsimp only [group, Q]; rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hstep_pos : 0 < step := by positivity
    have hgroup_pos : 0 < group := by positivity
    have hgroup_le : group ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hfit_group : Fits w group := hfit3m.of_le hgroup_le
    -- Setup: rS2 ← rS1 * rThree; rS3 ← #0
    have hpre1 : ExecBounded w L (.op (.bin .mul rS2 rS1 rThree)) y (y.set rS2 group) 1 := by
      have hb := ExecBounded.bin (w := w) (L := L) (f := .mul) (d := rS2) (i := rS1) (j := rThree)
        (x := y) (by simp only [BinOp.eval, hy1, hyp.three, hgroup_mul]; exact hfit_group)
      simpa only [BinOp.eval, hy1, hyp.three, hgroup_mul] using hb
    set y1 := y.set rS2 group
    have hpre2 : ExecBounded (B := .standard) w L (.op (.const rS3 0)) y1 (y1.set rS3 0) 1 :=
      ExecBounded.const hfit0
    set y2 := y1.set rS3 0
    -- Progress predicate: indices whose group < q, or (group = q ∧ offset < c)
    let Done (q c : ℕ) (k : Fin (3 ^ m)) : Prop :=
      k.val / group < q ∨ (k.val / group = q ∧ k.val % step < c)
    let MidInv (q : ℕ) (u : Data 28) : Prop :=
      ParamsHold w n u ∧ u.regs rS0 = dim ∧ u.regs rS1 = step ∧ u.regs rS2 = group ∧
      u.regs rS3 = group * q ∧ u.mem (2 + M) = 3 ^ m ∧
      ∀ k : Fin (3 ^ m), u.mem (3 + M + k.val) = if Done q 0 k then nxt k else cur k
    let InInv (q c : ℕ) (u : Data 28) : Prop :=
      ParamsHold w n u ∧ u.regs rS0 = dim ∧ u.regs rS1 = step ∧ u.regs rS2 = group ∧
      u.regs rS3 = group * q ∧ u.regs rS4 = c ∧ u.mem (2 + M) = 3 ^ m ∧
      ∀ k : Fin (3 ^ m), u.mem (3 + M + k.val) = if Done q c k then nxt k else cur k
    -- Inner triple execution
    have htriple (q : ℕ) (hq : q < Q) (c : ℕ) (hc : c < step) (u : Data 28) (hu : InInv q c u) :
        ∃ v, ExecBounded w L (topTripleCode isMerge) u v 14 ∧ InInv q (c + 1) v := by
      obtain ⟨hup, hu0, hu1, hu2, hu3, hu4, hu_out, hu_blk⟩ := hu
      have htri := topLayer_triple_indices (m := m) (i := dim + 1) (by omega) (by omega) hq hc
      set k0 : Fin (3 ^ m) := ⟨group * q + c, htri.1⟩
      set k1 : Fin (3 ^ m) := ⟨group * q + c + step, htri.2.1⟩
      set k2 : Fin (3 ^ m) := ⟨group * q + c + 2 * step, htri.2.2.1⟩
      have hdiv_mod : ∀ d < 3,
          (group * q + c + d * step) / group = q ∧ (group * q + c + d * step) % step = c := by
        intro d hd
        have hlt_g : c + d * step < group := by rw [hgroup_eq]; nlinarith
        have h1 : group * q + c + d * step = group * q + (c + d * step) := by omega
        have h2 : group * q + c + d * step = step * (3 * q + d) + c := by rw [hgroup_eq]; ring
        refine ⟨?_, ?_⟩
        · rw [h1, Nat.mul_add_div hgroup_pos, Nat.div_eq_of_lt hlt_g, add_zero]
        · rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hnd0 : ¬Done q c k0 := by
        have hm := hdiv_mod 0 (by decide)
        simp only [Done, k0]
        simp only [zero_mul, add_zero] at hm
        omega
      have hnd1 : ¬Done q c k1 := by
        have hm := hdiv_mod 1 (by decide)
        simp only [Done, k1]
        simp only [one_mul] at hm
        omega
      have hnd2 : ¬Done q c k2 := by
        have hm := hdiv_mod 2 (by decide)
        simp only [Done, k2]
        omega
      have hmem0 : u.mem (3 + M + k0.val) = cur k0 := by rw [hu_blk k0]; simp [hnd0]
      have hmem1 : u.mem (3 + M + k1.val) = cur k1 := by rw [hu_blk k1]; simp [hnd1]
      have hmem2 : u.mem (3 + M + k2.val) = cur k2 := by rw [hu_blk k2]; simp [hnd2]
      have hcur0_lt : cur k0 < 2 ^ (3 ^ h) := hst_lt dim k0
      have hcur1_lt : cur k1 < 2 ^ (3 ^ h) := hst_lt dim k1
      have hcur2_lt : cur k2 < 2 ^ (3 ^ h) := hst_lt dim k2
      have haddr0_lt : 3 + M + k0.val < L := by omega
      have haddr1_lt : 3 + M + k1.val < L := by omega
      have haddr2_lt : 3 + M + k2.val < L := by omega
      have hfit_a0 : Fits w (3 + M + k0.val) := hfit.of_le (le_of_lt haddr0_lt)
      have hfit_b : Fits w (3 + M + group * q) :=
        hfit_a0.of_le (by simp only [k0]; omega)
      have hfit_a1 : Fits w (3 + M + k1.val) := hfit.of_le (le_of_lt haddr1_lt)
      have hfit_a2 : Fits w (3 + M + k2.val) := hfit.of_le (le_of_lt haddr2_lt)
      have hfit_c1 : Fits w (c + 1) := hfit3m.of_le (by omega)
      -- Steps 1–7: compute addrS, addrT, addrU and load s, t, u
      have hs1 : ExecBounded w L (.op (.bin .add rS5 rDataBase rS3)) u
          (u.set rS5 (3 + M + group * q)) 1 := by
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS5) (i := rDataBase)
          (j := rS3) (x := u) (by simp only [BinOp.eval, hup.dataBase, hu3]; exact hfit_b)
        simpa only [BinOp.eval, hup.dataBase, hu3] using hb
      set u1 := u.set rS5 (3 + M + group * q)
      have hs2 : ExecBounded w L (.op (.bin .add rS5 rS5 rS4)) u1
          (u1.set rS5 (3 + M + k0.val)) 1 := by
        have h5 : u1.regs rS5 = 3 + M + group * q := by simp only [u1]; wram_simp
        have h4 : u1.regs rS4 = c := by simp only [u1]; wram_simp [hu4]
        have heq : 3 + M + group * q + c = 3 + M + k0.val := by simp [k0]; omega
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS5) (i := rS5) (j := rS4)
          (x := u1) (by simp only [BinOp.eval, h5, h4, heq]; exact hfit_a0)
        simpa only [BinOp.eval, h5, h4, heq] using hb
      set u2 := u1.set rS5 (3 + M + k0.val)
      have hs3 : ExecBounded w L (.op (.bin .add rS6 rS5 rS1)) u2
          (u2.set rS6 (3 + M + k1.val)) 1 := by
        have h5 : u2.regs rS5 = 3 + M + k0.val := by simp only [u2]; wram_simp
        have h1 : u2.regs rS1 = step := by simp only [u2, u1]; wram_simp [hu1]
        have heq : 3 + M + k0.val + step = 3 + M + k1.val := by simp [k0, k1]; omega
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS6) (i := rS5) (j := rS1)
          (x := u2) (by simp only [BinOp.eval, h5, h1, heq]; exact hfit_a1)
        simpa only [BinOp.eval, h5, h1, heq] using hb
      set u3 := u2.set rS6 (3 + M + k1.val)
      have hs4 : ExecBounded w L (.op (.bin .add rS7 rS6 rS1)) u3
          (u3.set rS7 (3 + M + k2.val)) 1 := by
        have h6 : u3.regs rS6 = 3 + M + k1.val := by simp only [u3]; wram_simp
        have h1 : u3.regs rS1 = step := by simp only [u3, u2, u1]; wram_simp [hu1]
        have heq : 3 + M + k1.val + step = 3 + M + k2.val := by simp [k1, k2]; omega
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS7) (i := rS6) (j := rS1)
          (x := u3) (by simp only [BinOp.eval, h6, h1, heq]; exact hfit_a2)
        simpa only [BinOp.eval, h6, h1, heq] using hb
      set u4 := u3.set rS7 (3 + M + k2.val)
      have hs5 : ExecBounded (B := .standard) w L (.op (.load rS8 rS5)) u4
          (u4.set rS8 (cur k0)) 1 := by
        have h5 : u4.regs rS5 = 3 + M + k0.val := by simp only [u4, u3, u2]; wram_simp
        have hl := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rS8) (a := rS5)
          (x := u4) (by rw [h5]; exact haddr0_lt)
        simpa only [h5, u4, u3, u2, u1, Data.set_mem, hmem0] using hl
      set u5 := u4.set rS8 (cur k0)
      have hs6 : ExecBounded (B := .standard) w L (.op (.load rS9 rS6)) u5
          (u5.set rS9 (cur k1)) 1 := by
        have h6 : u5.regs rS6 = 3 + M + k1.val := by simp only [u5, u4, u3]; wram_simp
        have hl := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rS9) (a := rS6)
          (x := u5) (by rw [h6]; exact haddr1_lt)
        simpa only [h6, u5, u4, u3, u2, u1, Data.set_mem, hmem1] using hl
      set u6 := u5.set rS9 (cur k1)
      have hs7 : ExecBounded (B := .standard) w L (.op (.load rS10 rS7)) u6
          (u6.set rS10 (cur k2)) 1 := by
        have h7 : u6.regs rS7 = 3 + M + k2.val := by simp only [u6, u5, u4]; wram_simp
        have hl := ExecBounded.load (B := .standard) (w := w) (L := L) (d := rS10) (a := rS7)
          (x := u6) (by rw [h7]; exact haddr2_lt)
        simpa only [h7, u6, u5, u4, u3, u2, u1, Data.set_mem, hmem2] using hl
      set u7 := u6.set rS10 (cur k2)
      have hnxt_tri := topLayerStep_at_triple (m := m) isMerge hdim hq hc cur
      -- Helper: Done q (c + 1) k differs from Done q c k only on {k0, k1, k2}
      have hdone_iff : ∀ k : Fin (3 ^ m), k ≠ k0 → k ≠ k1 → k ≠ k2 →
          (Done q (c + 1) k ↔ Done q c k) := by
        intro k hk0 hk1 hk2
        simp only [Done]
        constructor
        · rintro (h | ⟨hqk, hck⟩)
          · exact Or.inl h
          · by_cases heq : k.val % step = c
            · exfalso
              have hdiv_g : (k.val / step) / 3 = q := by
                rw [Nat.div_div_eq_div_mul, mul_comm step 3, ← hgroup_eq]; exact hqk
              set d := (k.val / step) % 3
              have hd_lt : d < 3 := Nat.mod_lt _ (by decide)
              have hdiv_s : k.val / step = 3 * q + d := by
                have := Nat.div_add_mod (k.val / step) 3; omega
              have hk_val : k.val = group * q + c + d * step := by
                have hdm := Nat.div_add_mod k.val step
                rw [hdiv_s, heq] at hdm
                rw [hgroup_eq]; linarith
              interval_cases d
              · exact hk0 (Fin.ext (by simp [k0, hk_val]))
              · exact hk1 (Fin.ext (by simp [k1, hk_val]))
              · exact hk2 (Fin.ext (by simp [k2, hk_val]))
            · exact Or.inr ⟨hqk, by omega⟩
        · rintro (h | ⟨hqk, hck⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hqk, by omega⟩
      have hdone_k0 : Done q (c + 1) k0 := by
        have hm := hdiv_mod 0 (by decide)
        simp only [zero_mul, add_zero] at hm
        exact Or.inr ⟨hm.1, by simp [k0, hm.2]⟩
      have hdone_k1 : Done q (c + 1) k1 := by
        have hm := hdiv_mod 1 (by decide)
        simp only [one_mul] at hm
        exact Or.inr ⟨hm.1, by simp [k1, hm.2]⟩
      have hdone_k2 : Done q (c + 1) k2 := by
        have hm := hdiv_mod 2 (by decide)
        exact Or.inr ⟨hm.1, by simp [k2, hm.2]⟩
      -- Steps 8: Merge vs Reduce update
      have hmid_exec : ∃ u8, ExecBounded w L
          (if isMerge then
             ram[rS11 ← rS8 &&& rS9; rS10 ← rS10 ||| rS11; *rS7 ← rS10]
           else
             ram[rS11 ← rS8 &&& rS10; rS8 ← rS8 ^^^ rS11; *rS5 ← rS8;
                 rS11 ← rS9 &&& rS10; rS9 ← rS9 ^^^ rS11; *rS6 ← rS9]) u7 u8 6 ∧
          (∀ i : Fin 28, i.val < 20 → u8.regs i = u7.regs i) ∧
          u8.mem (2 + M) = 3 ^ m ∧
          ∀ k : Fin (3 ^ m),
            u8.mem (3 + M + k.val) = if Done q (c + 1) k then nxt k else cur k := by
        have h7_8 : u7.regs rS8 = cur k0 := by simp only [u7, u6, u5]; wram_simp
        have h7_9 : u7.regs rS9 = cur k1 := by simp only [u7, u6]; wram_simp
        have h7_10 : u7.regs rS10 = cur k2 := by simp only [u7]; wram_simp
        have h7_5 : u7.regs rS5 = 3 + M + k0.val := by
          simp only [u7, u6, u5, u4, u3, u2]; wram_simp
        have h7_6 : u7.regs rS6 = 3 + M + k1.val := by simp only [u7, u6, u5, u4, u3]; wram_simp
        have h7_7 : u7.regs rS7 = 3 + M + k2.val := by simp only [u7, u6, u5, u4]; wram_simp
        have h7_mem : u7.mem = u.mem := rfl
        cases isMerge with
        | true =>
          simp only [↓reduceIte] at hnxt_tri ⊢
          have hfit_and : Fits w (cur k0 &&& cur k1) := by
            rw [fits_iff]; exact (Nat.and_le_left.trans_lt hcur0_lt).trans_le h2pow_le
          have hfit_or : Fits w (cur k2 ||| (cur k0 &&& cur k1)) := by
            rw [fits_iff]; exact (or_and_lt hcur0_lt hcur1_lt hcur2_lt).trans_le h2pow_le
          have hm1 : ExecBounded w L (.op (.bin .and rS11 rS8 rS9)) u7
              (u7.set rS11 (cur k0 &&& cur k1)) 1 := by
            have hb := ExecBounded.bin (w := w) (L := L) (f := .and) (d := rS11) (i := rS8)
              (j := rS9) (x := u7) (by simp only [BinOp.eval, h7_8, h7_9]; exact hfit_and)
            simpa only [BinOp.eval, h7_8, h7_9] using hb
          set m1 := u7.set rS11 (cur k0 &&& cur k1)
          have hm2 : ExecBounded w L (.op (.bin .or rS10 rS10 rS11)) m1
              (m1.set rS10 (cur k2 ||| (cur k0 &&& cur k1))) 1 := by
            have h10 : m1.regs rS10 = cur k2 := by simp only [m1]; wram_simp [h7_10]
            have h11 : m1.regs rS11 = cur k0 &&& cur k1 := by simp only [m1]; wram_simp
            have hb := ExecBounded.bin (w := w) (L := L) (f := .or) (d := rS10) (i := rS10)
              (j := rS11) (x := m1) (by simp only [BinOp.eval, h10, h11]; exact hfit_or)
            simpa only [BinOp.eval, h10, h11] using hb
          set m2 := m1.set rS10 (cur k2 ||| (cur k0 &&& cur k1))
          have hm3 : ExecBounded (B := .standard) w L (.op (.store rS7 rS10)) m2
              (m2.write (3 + M + k2.val) (cur k2 ||| (cur k0 &&& cur k1))) 1 := by
            have hr7 : m2.regs rS7 = 3 + M + k2.val := by simp only [m2, m1]; wram_simp [h7_7]
            have hr10 : m2.regs rS10 = cur k2 ||| (cur k0 &&& cur k1) := by
              simp only [m2]; wram_simp
            have hs := ExecBounded.store (B := .standard) (w := w) (L := L) (a := rS7) (s := rS10)
              (x := m2) (by rw [hr7]; exact haddr2_lt)
            simpa only [hr7, hr10] using hs
          set m3 := m2.write (3 + M + k2.val) (cur k2 ||| (cur k0 &&& cur k1))
          refine ⟨m3, (hm1.seq (hm2.seq hm3)).mono (by omega), fun i hi ↦ ?_, ?_, fun k ↦ ?_⟩
          · have hne10 : i ≠ rS10 := fun h ↦ absurd (h ▸ hi) (by decide)
            have hne11 : i ≠ rS11 := fun h ↦ absurd (h ▸ hi) (by decide)
            simp only [m3, m2, m1]; wram_simp [hne10, hne11]
          · have hne : 2 + M ≠ 3 + M + k2.val := by omega
            simp only [m3, m2, m1, Data.write_mem, Data.set_mem, Function.update_of_ne hne,
              h7_mem, hu_out]
          · simp only [m3, m2, m1, Data.write_mem, Data.set_mem]
            by_cases hk2 : k = k2
            · subst hk2
              simp only [Function.update_self, hdone_k2, ↓reduceIte]
              exact hnxt_tri.2.2.symm
            · have hne : 3 + M + k.val ≠ 3 + M + k2.val := by
                intro heq; exact hk2 (Fin.ext (by omega))
              rw [Function.update_of_ne hne, h7_mem, hu_blk k]
              by_cases hk0 : k = k0
              · subst hk0; simp only [hnd0, hdone_k0, ↓reduceIte]; exact hnxt_tri.1.symm
              · by_cases hk1 : k = k1
                · subst hk1; simp only [hnd1, hdone_k1, ↓reduceIte]; exact hnxt_tri.2.1.symm
                · simp only [hdone_iff k hk0 hk1 hk2]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hnxt_tri ⊢
          have hfit_a0u : Fits w (cur k0 &&& cur k2) := by
            rw [fits_iff]; exact (Nat.and_le_left.trans_lt hcur0_lt).trans_le h2pow_le
          have hfit_x0 : Fits w (cur k0 ^^^ (cur k0 &&& cur k2)) := by
            rw [fits_iff]; exact (xor_and_lt hcur0_lt).trans_le h2pow_le
          have hfit_a1u : Fits w (cur k1 &&& cur k2) := by
            rw [fits_iff]; exact (Nat.and_le_left.trans_lt hcur1_lt).trans_le h2pow_le
          have hfit_x1 : Fits w (cur k1 ^^^ (cur k1 &&& cur k2)) := by
            rw [fits_iff]; exact (xor_and_lt hcur1_lt).trans_le h2pow_le
          have hr1 : ExecBounded w L (.op (.bin .and rS11 rS8 rS10)) u7
              (u7.set rS11 (cur k0 &&& cur k2)) 1 := by
            have hb := ExecBounded.bin (w := w) (L := L) (f := .and) (d := rS11) (i := rS8)
              (j := rS10) (x := u7) (by simp only [BinOp.eval, h7_8, h7_10]; exact hfit_a0u)
            simpa only [BinOp.eval, h7_8, h7_10] using hb
          set r1 := u7.set rS11 (cur k0 &&& cur k2)
          have hr2 : ExecBounded w L (.op (.bin .xor rS8 rS8 rS11)) r1
              (r1.set rS8 (cur k0 ^^^ (cur k0 &&& cur k2))) 1 := by
            have h8 : r1.regs rS8 = cur k0 := by simp only [r1]; wram_simp [h7_8]
            have h11 : r1.regs rS11 = cur k0 &&& cur k2 := by simp only [r1]; wram_simp
            have hb := ExecBounded.bin (w := w) (L := L) (f := .xor) (d := rS8) (i := rS8)
              (j := rS11) (x := r1) (by simp only [BinOp.eval, h8, h11]; exact hfit_x0)
            simpa only [BinOp.eval, h8, h11] using hb
          set r2 := r1.set rS8 (cur k0 ^^^ (cur k0 &&& cur k2))
          have hr3 : ExecBounded (B := .standard) w L (.op (.store rS5 rS8)) r2
              (r2.write (3 + M + k0.val) (cur k0 ^^^ (cur k0 &&& cur k2))) 1 := by
            have h5 : r2.regs rS5 = 3 + M + k0.val := by simp only [r2, r1]; wram_simp [h7_5]
            have h8 : r2.regs rS8 = cur k0 ^^^ (cur k0 &&& cur k2) := by
              simp only [r2]; wram_simp
            have hs := ExecBounded.store (B := .standard) (w := w) (L := L) (a := rS5) (s := rS8)
              (x := r2) (by rw [h5]; exact haddr0_lt)
            simpa only [h5, h8] using hs
          set r3 := r2.write (3 + M + k0.val) (cur k0 ^^^ (cur k0 &&& cur k2))
          have hr4 : ExecBounded w L (.op (.bin .and rS11 rS9 rS10)) r3
              (r3.set rS11 (cur k1 &&& cur k2)) 1 := by
            have h9 : r3.regs rS9 = cur k1 := by simp only [r3, r2, r1]; wram_simp [h7_9]
            have h10 : r3.regs rS10 = cur k2 := by simp only [r3, r2, r1]; wram_simp [h7_10]
            have hb := ExecBounded.bin (w := w) (L := L) (f := .and) (d := rS11) (i := rS9)
              (j := rS10) (x := r3) (by simp only [BinOp.eval, h9, h10]; exact hfit_a1u)
            simpa only [BinOp.eval, h9, h10] using hb
          set r4 := r3.set rS11 (cur k1 &&& cur k2)
          have hr5 : ExecBounded w L (.op (.bin .xor rS9 rS9 rS11)) r4
              (r4.set rS9 (cur k1 ^^^ (cur k1 &&& cur k2))) 1 := by
            have h9 : r4.regs rS9 = cur k1 := by simp only [r4, r3, r2, r1]; wram_simp [h7_9]
            have h11 : r4.regs rS11 = cur k1 &&& cur k2 := by simp only [r4]; wram_simp
            have hb := ExecBounded.bin (w := w) (L := L) (f := .xor) (d := rS9) (i := rS9)
              (j := rS11) (x := r4) (by simp only [BinOp.eval, h9, h11]; exact hfit_x1)
            simpa only [BinOp.eval, h9, h11] using hb
          set r5 := r4.set rS9 (cur k1 ^^^ (cur k1 &&& cur k2))
          have hr6 : ExecBounded (B := .standard) w L (.op (.store rS6 rS9)) r5
              (r5.write (3 + M + k1.val) (cur k1 ^^^ (cur k1 &&& cur k2))) 1 := by
            have h6 : r5.regs rS6 = 3 + M + k1.val := by
              simp only [r5, r4, r3, r2, r1]; wram_simp [h7_6]
            have h9 : r5.regs rS9 = cur k1 ^^^ (cur k1 &&& cur k2) := by
              simp only [r5]; wram_simp
            have hs := ExecBounded.store (B := .standard) (w := w) (L := L) (a := rS6) (s := rS9)
              (x := r5) (by rw [h6]; exact haddr1_lt)
            simpa only [h6, h9] using hs
          set r6 := r5.write (3 + M + k1.val) (cur k1 ^^^ (cur k1 &&& cur k2))
          refine ⟨r6, hr1.seq (hr2.seq (hr3.seq (hr4.seq (hr5.seq hr6)))),
            fun i hi ↦ ?_, ?_, fun k ↦ ?_⟩
          · have hne8 : i ≠ rS8 := fun h ↦ absurd (h ▸ hi) (by decide)
            have hne9 : i ≠ rS9 := fun h ↦ absurd (h ▸ hi) (by decide)
            have hne11 : i ≠ rS11 := fun h ↦ absurd (h ▸ hi) (by decide)
            simp only [r6, r5, r4, r3, r2, r1]; wram_simp [hne8, hne9, hne11]
          · have hne0 : 2 + M ≠ 3 + M + k0.val := by omega
            have hne1 : 2 + M ≠ 3 + M + k1.val := by omega
            simp only [r6, r5, r4, r3, r2, r1, Data.write_mem, Data.set_mem,
              Function.update_of_ne hne1, Function.update_of_ne hne0, h7_mem, hu_out]
          · simp only [r6, r5, r4, r3, r2, r1, Data.write_mem, Data.set_mem]
            by_cases hk1 : k = k1
            · subst hk1
              simp only [Function.update_self, hdone_k1, ↓reduceIte]
              exact hnxt_tri.2.1.symm
            · have hne1 : 3 + M + k.val ≠ 3 + M + k1.val := fun heq ↦ hk1 (Fin.ext (by omega))
              rw [Function.update_of_ne hne1]
              by_cases hk0 : k = k0
              · subst hk0
                simp only [Function.update_self, hdone_k0, ↓reduceIte]
                exact hnxt_tri.1.symm
              · have hne0 : 3 + M + k.val ≠ 3 + M + k0.val := fun heq ↦ hk0 (Fin.ext (by omega))
                rw [Function.update_of_ne hne0, h7_mem, hu_blk k]
                by_cases hk2 : k = k2
                · subst hk2; simp only [hnd2, hdone_k2, ↓reduceIte]; exact hnxt_tri.2.2.symm
                · simp only [hdone_iff k hk0 hk1 hk2]
      obtain ⟨u8, hu8_eb, hu8_f, hu8_out, hu8_blk⟩ := hmid_exec
      have hu8_4 : u8.regs rS4 = c := by
        rw [hu8_f rS4 (by decide)]; simp only [u7, u6, u5, u4, u3, u2, u1]; wram_simp [hu4]
      have hu8_one : u8.regs rOne = 1 := by
        rw [hu8_f rOne (by decide)]; simp only [u7, u6, u5, u4, u3, u2, u1]; wram_simp [hup.one]
      have hs9 : ExecBounded w L (.op (.bin .add rS4 rS4 rOne)) u8 (u8.set rS4 (c + 1)) 1 := by
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS4) (i := rS4) (j := rOne)
          (x := u8) (by simp only [BinOp.eval, hu8_4, hu8_one]; exact hfit_c1)
        simpa only [BinOp.eval, hu8_4, hu8_one] using hb
      set v := u8.set rS4 (c + 1)
      have hv_f : ∀ i : Fin 28, i.val < 19 → v.regs i = u.regs i := by
        intro i hi
        have hne4 : i ≠ rS4 := fun h ↦ absurd (h ▸ hi) (by decide)
        have hne5 : i ≠ rS5 := fun h ↦ absurd (h ▸ hi) (by decide)
        have hne6 : i ≠ rS6 := fun h ↦ absurd (h ▸ hi) (by decide)
        have hne7 : i ≠ rS7 := fun h ↦ absurd (h ▸ hi) (by decide)
        have hne8 : i ≠ rS8 := fun h ↦ absurd (h ▸ hi) (by decide)
        have hne9 : i ≠ rS9 := fun h ↦ absurd (h ▸ hi) (by decide)
        have hne10 : i ≠ rS10 := fun h ↦ absurd (h ▸ hi) (by decide)
        simp only [v]
        rw [show (u8.set rS4 (c + 1)).regs i = u8.regs i by wram_simp [hne4],
          hu8_f i (by omega)]
        simp only [u7, u6, u5, u4, u3, u2, u1]
        wram_simp [hne5, hne6, hne7, hne8, hne9, hne10]
      refine ⟨v,
        (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq
          (hu8_eb.seq hs9)))))))).mono (by omega),
        hup.of_regs_eq fun i hi ↦ hv_f i (by omega),
        (hv_f rS0 (by decide)).trans hu0, (hv_f rS1 (by decide)).trans hu1,
        (hv_f rS2 (by decide)).trans hu2, (hv_f rS3 (by decide)).trans hu3,
        by simp only [v]; wram_simp, hu8_out, hu8_blk⟩
    -- Inner loop over `c = 0 .. step - 1`
    have hinner (q : ℕ) (hq : q < Q) : ∀ t ≤ step, ∀ u, InInv q (step - t) u →
        ∃ v, ExecBounded w L (.loop (.lt rS4 rS1) (topTripleCode isMerge)) u v (t * 16 + 2) ∧
          InInv q step v := by
      intro t
      induction t with
      | zero =>
        intro _ u hu
        have hstop : ¬(Cond.lt rS4 rS1).Holds u := by
          simp only [Cond.holds_lt, hu.2.2.1, hu.2.2.2.2.2.1]; omega
        exact ⟨u, (ExecBounded.loop_exit hstop).mono (by omega), by simpa using hu⟩
      | succ t ih =>
        intro ht u hu
        have hc_lt : step - (t + 1) < step := by omega
        have hcond : (Cond.lt rS4 rS1).Holds u := by
          simp only [Cond.holds_lt, hu.2.2.1, hu.2.2.2.2.2.1]; exact hc_lt
        obtain ⟨u', hu'_eb, hu'_inv⟩ := htriple q hq (step - (t + 1)) hc_lt u hu
        have hsub : step - (t + 1) + 1 = step - t := by omega
        obtain ⟨v, hv_eb, hv_inv⟩ := ih (by omega) u' (hsub ▸ hu'_inv)
        refine ⟨v, (ExecBounded.loop_iter hcond hu'_eb hv_eb).mono ?_, hv_inv⟩
        ring_nf; omega
    -- Middle-loop body for one group `q < Q`
    have hmid (q : ℕ) (hq : q < Q) (u : Data 28) (hu : MidInv q u) :
        ∃ v, ExecBounded w L (topMidBody isMerge) u v (16 * step + 4) ∧ MidInv (q + 1) v := by
      obtain ⟨hup, hu0, hu1, hu2, hu3, hu_out, hu_blk⟩ := hu
      have hset4 : ExecBounded (B := .standard) w L (.op (.const rS4 0)) u (u.set rS4 0) 1 :=
        ExecBounded.const hfit0
      set u0 := u.set rS4 0
      have hu0_inv : InInv q 0 u0 := by
        refine ⟨hup.of_regs_eq fun i hi ↦ ?_, by simp only [u0]; wram_simp [hu0],
          by simp only [u0]; wram_simp [hu1], by simp only [u0]; wram_simp [hu2],
          by simp only [u0]; wram_simp [hu3], by simp only [u0]; wram_simp, hu_out, hu_blk⟩
        have hne : i ≠ rS4 := fun h ↦ absurd (h ▸ hi) (by decide)
        simp only [u0]; wram_simp [hne]
      obtain ⟨u1, hu1_eb, hu1_p, hu1_0, hu1_1, hu1_2, hu1_3, _, hu1_out, hu1_blk⟩ :=
        hinner q hq step (le_refl _) u0 (by simpa using hu0_inv)
      have hfit_next : Fits w (group * (q + 1)) := by
        have hle : group * (q + 1) ≤ 3 ^ m := by
          calc group * (q + 1) ≤ group * Q := Nat.mul_le_mul_left _ hq
            _ = 3 ^ m := hprod_eq
        exact hfit3m.of_le hle
      have hadd_eq : group * q + group = group * (q + 1) := by ring
      have hinc : ExecBounded w L (.op (.bin .add rS3 rS3 rS2)) u1
          (u1.set rS3 (group * (q + 1))) 1 := by
        have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS3) (i := rS3) (j := rS2)
          (x := u1) (by simp only [BinOp.eval, hu1_3, hu1_2, hadd_eq]; exact hfit_next)
        simpa only [BinOp.eval, hu1_3, hu1_2, hadd_eq] using hb
      set v := u1.set rS3 (group * (q + 1))
      refine ⟨v, (hset4.seq (hu1_eb.seq hinc)).mono (by omega),
        hu1_p.of_regs_eq fun i hi ↦ ?_,
        by simp only [v]; wram_simp [hu1_0], by simp only [v]; wram_simp [hu1_1],
        by simp only [v]; wram_simp [hu1_2], by simp only [v]; wram_simp, hu1_out, fun k ↦ ?_⟩
      · have hne : i ≠ rS3 := fun h ↦ absurd (h ▸ hi) (by decide)
        simp only [v]; wram_simp [hne]
      · rw [show v.mem = u1.mem from rfl, hu1_blk k]
        have hdone_eq : Done q step k ↔ Done (q + 1) 0 k := by
          have hmod : k.val % step < step := Nat.mod_lt _ hstep_pos
          simp only [Done, Nat.not_lt_zero, and_false, or_false]
          omega
        simp only [hdone_eq]
    -- Middle loop over `q = 0 .. Q - 1`
    have hmid_loop : ∀ t ≤ Q, ∀ u, MidInv (Q - t) u →
        ∃ v, ExecBounded w L (.loop (.lt rS3 rNumBlk) (topMidBody isMerge)) u v
          (t * (16 * step + 6) + 2) ∧ MidInv Q v := by
      intro t
      induction t with
      | zero =>
        intro _ u hu
        have hstop : ¬(Cond.lt rS3 rNumBlk).Holds u := by
          simp only [Cond.holds_lt, hu.1.numBlk, hu.2.2.2.2.1, Nat.sub_zero, hprod_eq]
          exact lt_irrefl _
        exact ⟨u, (ExecBounded.loop_exit hstop).mono (by omega), by simpa using hu⟩
      | succ t ih =>
        intro ht u hu
        have hq_lt : Q - (t + 1) < Q := by omega
        have hcond : (Cond.lt rS3 rNumBlk).Holds u := by
          simp only [Cond.holds_lt, hu.1.numBlk, hu.2.2.2.2.1]
          change group * (Q - (t + 1)) < 3 ^ m
          rw [← hprod_eq]
          exact Nat.mul_lt_mul_of_pos_left hq_lt hgroup_pos
        obtain ⟨u', hu'_eb, hu'_inv⟩ := hmid (Q - (t + 1)) hq_lt u hu
        have hsub : Q - (t + 1) + 1 = Q - t := by omega
        obtain ⟨v, hv_eb, hv_inv⟩ := ih (by omega) u' (hsub ▸ hu'_inv)
        refine ⟨v, (ExecBounded.loop_iter hcond hu'_eb hv_eb).mono ?_, hv_inv⟩
        ring_nf; omega
    have hy2_inv : MidInv 0 y2 := by
      refine ⟨hyp.of_regs_eq fun i hi ↦ ?_, by simp only [y2, y1]; wram_simp [hy0],
        by simp only [y2, y1]; wram_simp [hy1], by simp only [y2, y1]; wram_simp,
        by simp only [y2, y1]; wram_simp; simp, hy_out, fun k ↦ ?_⟩
      · have h2 : i ≠ rS2 := fun h ↦ absurd (h ▸ hi) (by decide)
        have h3 : i ≠ rS3 := fun h ↦ absurd (h ▸ hi) (by decide)
        simp only [y2, y1]; wram_simp [h2, h3]
      · have hnd : ¬Done 0 0 k := by simp [Done]
        simp only [y2, y1, Data.set_mem, hnd, ↓reduceIte]
        exact hy_blk k
    obtain ⟨y3, hy3_eb, hy3_p, hy3_0, _, hy3_2, _, hy3_out, hy3_blk⟩ :=
      hmid_loop Q (le_refl _) y2 (by simpa using hy2_inv)
    -- Epilogue: rS1 ← rS2; rS0 ← rS0 + rOne
    have hpost1 : ExecBounded (B := .standard) w L (.op (.copy rS1 rS2)) y3
        (y3.set rS1 group) 1 := by
      simpa only [hy3_2] using ExecBounded.copy (B := .standard) (w := w) (L := L)
        (d := rS1) (s := rS2) (x := y3)
    set y4 := y3.set rS1 group
    have hfit_dim1 : Fits w (dim + 1) := by
      have hm_lt : dim + 1 ≤ 3 ^ m :=
        (Nat.le_of_lt_succ (Nat.lt_succ_of_le (by omega : dim + 1 ≤ m))).trans
          (le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) m)))
      exact hfit3m.of_le hm_lt
    have hpost2 : ExecBounded w L (.op (.bin .add rS0 rS0 rOne)) y4 (y4.set rS0 (dim + 1)) 1 := by
      have hr0 : y4.regs rS0 = dim := by simp only [y4]; wram_simp [hy3_0]
      have hr1 : y4.regs rOne = 1 := by simp only [y4]; wram_simp [hy3_p.one]
      have hb := ExecBounded.bin (w := w) (L := L) (f := .add) (d := rS0) (i := rS0) (j := rOne)
        (x := y4) (by simp only [BinOp.eval, hr0, hr1]; exact hfit_dim1)
      simpa only [BinOp.eval, hr0, hr1] using hb
    set z := y4.set rS0 (dim + 1)
    have htime : 1 + (1 + (Q * (16 * step + 6) + 2 + (1 + 1))) ≤ 16 * 3 ^ m - 2 := by
      have hQstep : Q * step * 3 = 3 ^ m := by
        rw [← hprod_eq, hgroup_eq]; ring
      have hQ1 : Q ≤ Q * step := Nat.le_mul_of_pos_right Q hstep_pos
      have h3m_ge3 : 3 ≤ 3 ^ m := by
        have h1 : 1 ≤ m := by omega
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) h1
      have hmul : Q * (16 * step + 6) = 16 * (Q * step) + 6 * Q := by ring
      omega
    refine ⟨z, (hpre1.seq (hpre2.seq (hy3_eb.seq (hpost1.seq hpost2)))).mono htime,
      hy3_p.of_regs_eq fun i hi ↦ ?_,
      by simp only [z]; wram_simp, by simp only [z, y4]; wram_simp, hy3_out, fun k ↦ ?_⟩
    · have h0 : i ≠ rS0 := fun h ↦ absurd (h ▸ hi) (by decide)
      have h1 : i ≠ rS1 := fun h ↦ absurd (h ▸ hi) (by decide)
      simp only [z, y4]; wram_simp [h0, h1]
    · rw [show z.mem = y3.mem from rfl, hy3_blk k, hst_succ]
      have hdone : Done Q 0 k := Or.inl ((Nat.div_lt_iff_lt_mul hgroup_pos).mpr
        (by rw [mul_comm, hprod_eq]; exact k.isLt))
      simp [hdone]
  -- Outer loop over `dim = 0 .. m - 1`
  let OutInv (dim : ℕ) (y : Data 28) : Prop :=
    ParamsHold w n y ∧ y.regs rS0 = dim ∧ y.regs rS1 = 3 ^ dim ∧
    y.mem (2 + M) = 3 ^ m ∧ ∀ k : Fin (3 ^ m), y.mem (3 + M + k.val) = stAt dim k
  have houter_loop : ∀ t ≤ m, ∀ y, OutInv (m - t) y →
      ∃ z, ExecBounded w L (.loop (.lt rS0 rM) (topOuterBody isMerge)) y z
        (t * (16 * 3 ^ m) + 2) ∧ OutInv m z := by
    intro t
    induction t with
    | zero =>
      intro _ y hy
      have hstop : ¬(Cond.lt rS0 rM).Holds y := by
        simp only [Cond.holds_lt, hy.1.mReg, hy.2.1]; change ¬(m - 0 < m); omega
      exact ⟨y, (ExecBounded.loop_exit hstop).mono (by omega), by simpa using hy⟩
    | succ t ih =>
      intro ht y hy
      have hdim_lt : m - (t + 1) < m := by omega
      have hcond : (Cond.lt rS0 rM).Holds y := by
        simp only [Cond.holds_lt, hy.1.mReg, hy.2.1]; exact hdim_lt
      obtain ⟨u, hu_eb, hu_p, hu_0, hu_1, hu_out, hu_blk⟩ :=
        houter (m - (t + 1)) hdim_lt y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
      have hsub : m - (t + 1) + 1 = m - t := by omega
      have hu_inv : OutInv (m - t) u := by
        refine ⟨hu_p, by omega, by rwa [hsub] at hu_1, hu_out, by rwa [hsub] at hu_blk⟩
      obtain ⟨z, hz_eb, hz_inv⟩ := ih (by omega) u hu_inv
      have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
      refine ⟨z, (ExecBounded.loop_iter hcond hu_eb hz_eb).mono ?_, hz_inv⟩
      have h1 : (t + 1) * (16 * 3 ^ m) = t * (16 * 3 ^ m) + 16 * 3 ^ m := by ring
      omega
  have hinv0 : OutInv 0 x0 := ⟨hx0_p, hx0_r0, hx0_r1, hmem_out, fun k ↦ by
    simp only [x0, Data.set_mem, stAt, List.range_zero, List.map_nil, List.foldl_nil]
    exact hmem_blk k⟩
  obtain ⟨y, hy_eb, hy_p, _, _, hy_out, hy_blk⟩ :=
    houter_loop m (le_refl _) x0 (by simpa using hinv0)
  have hfull : ExecBounded w L (topPassCode isMerge) x y (1 + (1 + (m * (16 * 3 ^ m) + 2))) :=
    (ExecBounded.const hfit0).seq ((ExecBounded.const hfit1).seq hy_eb)
  refine ⟨y, hfull.mono ?_, hy_p, hy_out, hy_blk⟩
  have : 16 * m * 3 ^ m = m * (16 * 3 ^ m) := by ring
  omega

end Papers.arxiv_2302_10083
