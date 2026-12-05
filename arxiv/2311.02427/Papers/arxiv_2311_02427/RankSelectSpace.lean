module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.RankSelectSpaceR12
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regime 3 & Unified Asymptotic Space Bound for Lemma 8 (`RankSelectDS`)

This module proves the uniform Regime 3 (`L ^ 4 < A ≤ N`) word-space bound and combines it with
`RankSelectSpaceR12` to establish the unified `n log₂ A + o(n log₂ A)` space bound of Lemma 8
(`lem:rankselect`, `main.tex:343-345`, Golynski–Munro–Rao 2006) across all three non-trivial
alphabet regimes uniformly over `2 ≤ A ≤ N` and `1 ≤ w ≤ Cw * (Nat.log 2 N + 1)`.

## Main results

* `Papers.arxiv_2311_02427.r3_words_uniform`: uniform Regime 3 two-sided word-space bound.
* `Papers.arxiv_2311_02427.rs_space_uniform_eps`: uniform quantitative `ε`-bound across all
  three non-trivial regimes for all sufficiently large `N`, all `2 ≤ A ≤ N`, and all `S`.
* `Papers.arxiv_2311_02427.lem_rankselect_space_isLittleO`: exact `isLittleO` statement of
  Lemma 8 (`w(n) * rsWords - n log₂ A(n) = o(n log₂ A(n))`).
-/

public section

namespace Papers.arxiv_2311_02427

open Asymptotics Filter

/-! ### Regime 3 Uniform Word-Space Bounds -/

/-- Linear upper bound on `buildBinSelectData B` for every bitvector of length `≥ 256`. -/
private lemma binSelectBits_le_linear {B : List Bool} (hB : 256 ≤ B.length) :
    (buildBinSelectData B).bits.length ≤ 200 * B.length := by
  set M := B.length; set L := Nat.log 2 M; set L2 := Nat.log 2 L
  have hL8 : 8 ≤ L := by
    have := Nat.log_mono_right (b := 2) hB
    have h256 : Nat.log 2 256 = 8 := by decide
    omega
  have hL2_3 : 3 ≤ L2 := by
    have := Nat.log_mono_right (b := 2) hL8
    have h8 : Nat.log 2 8 = 3 := by decide
    omega
  have h2L : 2 ^ L ≤ M := Nat.pow_log_le_self 2 (by omega)
  have h2L2 : 2 ^ L2 ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h1 : 36 * M / L2 ≤ 12 * M := by
    apply Nat.div_le_of_le_mul
    calc 36 * M = 3 * (12 * M) := by ring
      _ ≤ L2 * (12 * M) := Nat.mul_le_mul_right _ hL2_3
  have h2 : 24 * M * L2 ^ 3 / L ≤ 96 * M := by
    apply Nat.div_le_of_le_mul
    have hc := (nat_cube_le_four_two_pow L2).trans (Nat.mul_le_mul_left 4 h2L2)
    calc 24 * M * L2 ^ 3 ≤ 24 * M * (4 * L) := Nat.mul_le_mul_left _ hc
      _ = L * (96 * M) := by ring
  have h3 : Nat.sqrt M * (L + 2) ^ 2 ≤ 20 * M := by
    have hsq := nat_add2_sq_le_20_two_pow_half hL8
    have h2h : 2 ^ (L / 2) ≤ Nat.sqrt M := by
      rw [Nat.le_sqrt]
      calc 2 ^ (L / 2) * 2 ^ (L / 2) = 2 ^ (L / 2 + L / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ M := h2L
    calc Nat.sqrt M * (L + 2) ^ 2 ≤ Nat.sqrt M * (20 * 2 ^ (L / 2)) :=
          Nat.mul_le_mul_left _ hsq
      _ = 20 * (Nat.sqrt M * 2 ^ (L / 2)) := by ring
      _ ≤ 20 * (Nat.sqrt M * Nat.sqrt M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2h)
      _ ≤ 20 * M := Nat.mul_le_mul_left 20 (Nat.sqrt_le M)
  have h4 : 30 * L * L2 + 32 ≤ 31 * M := by
    have hsq2 : ∀ k, 4 ≤ k → k * k ≤ 2 ^ k := by
      intro k hk4
      induction k, hk4 using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ 2 m]; nlinarith
    have hLL2 : L * L2 ≤ M := by
      have hL2_le : L2 ≤ L := Nat.log_le_self 2 L
      calc L * L2 ≤ L * L := Nat.mul_le_mul_left L hL2_le
        _ ≤ 2 ^ L := hsq2 L (by omega)
        _ ≤ M := h2L
    have h30 : 30 * L * L2 = 30 * (L * L2) := by ring
    omega
  have hb := binSelectBits_le B hB
  dsimp only at hb
  change (buildBinSelectData B).bits.length ≤
    M + 36 * M / L2 + 24 * M * L2 ^ 3 / L + Nat.sqrt M * (L + 2) ^ 2 + 30 * L * L2 + 32 at hb
  omega

/-- Helper: sum of chunk lengths equals `S.length`. -/
private lemma r3Chunk_length_sum {A : ℕ} (hA : 1 ≤ A) (S : List ℕ) :
    ((List.range (r3NumChunks A S.length)).map fun r ↦ (r3Chunk A S r).length).sum =
      S.length := by
  have hgen : ∀ m (l : List ℕ),
      ((List.range m).map fun r ↦ (l.drop (r * A)).take A |>.length).sum =
        min (m * A) l.length := by
    intro m; induction m with
    | zero => intro l; simp
    | succ m ih =>
      intro l
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih]
      simp only [List.length_take, List.length_drop]
      have hmul : (m + 1) * A = m * A + A := by ring
      omega
  have h1 := hgen (r3NumChunks A S.length) S
  have hcov : S.length ≤ r3NumChunks A S.length * A := by
    rw [r3NumChunks_eq]
    have hd := Nat.div_add_mod (S.length + A - 1) A
    have hm := Nat.mod_lt (S.length + A - 1) (by omega : 0 < A)
    rw [Nat.mul_comm] at hd; omega
  simpa [r3Chunk_eq, Nat.min_eq_right hcov] using h1

/-- Per-chunk X-fast trie + sample-offset bit-length bound for `LA = Nat.log 2 A ≥ 256`. -/
private lemma r3_xfast_bits_ub {A : ℕ} {T : List ℕ}
    (hT : ∀ v ∈ T, v < A) (hTlen : T.length ≤ A) (hLA_ge : 256 ≤ Nat.log 2 A) :
    let LA := Nat.log 2 A
    let Lx := r3XFastBits A
    let K := r3SampleKeys A T
    (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
      (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hTlen))
      (xfastVal Lx K)).bits.length +
      (encodeArray (bitWidth A) (r3SampleOffs A T)).length ≤
      402 * K.length * LA ^ 2 + 25 * LA := by
  dsimp only
  set LA := Nat.log 2 A; set Lx := r3XFastBits A; set K := r3SampleKeys A T
  have hA256 : 256 ≤ A := by
    by_contra hlt
    have h1 : A < 2 ^ 8 := by omega
    have h2 : Nat.log 2 A < 8 := by
      by_cases h0 : A = 0
      · rw [h0, Nat.log_zero_right]; omega
      · exact Nat.log_lt_of_lt_pow h0 h1
    omega
  have hLx_ge1 : 1 ≤ Lx := by dsimp only [Lx]; rw [r3XFastBits_eq, bitWidth_eq]; omega
  have hLx_le : Lx ≤ 3 * LA := by dsimp only [Lx]; rw [r3XFastBits_eq, bitWidth_eq]; omega
  have hK_le_A : K.length ≤ 2 * A + 1 := by
    have h1 : K.length ≤ 2 * T.length / r3SampleStep A + 1 := r3SampleKeys_length_le hT
    have h2 : 2 * T.length / r3SampleStep A ≤ 2 * A :=
      le_trans (Nat.div_le_self _ _) (by omega)
    omega
  have hxf := xfast_bits_le (L := Lx) (r3SampleKeys_lt (A := A) hTlen)
  set U := (Lx + 1) * 2 ^ Lx
  have h24LA : 24 * LA ≤ 2 ^ LA := by
    have h8 := nat_pow8_le_two_pow (by omega : 64 ≤ LA)
    have h2 : LA ^ 2 ≤ LA ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h24 : 24 * LA ≤ LA ^ 2 := by nlinarith
    omega
  have hU_lt : U < 2 ^ (4 * LA) := by
    have hLx1 : Lx + 1 < 2 ^ LA := by omega
    calc (Lx + 1) * 2 ^ Lx < 2 ^ LA * 2 ^ Lx := Nat.mul_lt_mul_of_pos_right hLx1 (by positivity)
      _ = 2 ^ (LA + Lx) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (4 * LA) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp_le : fksPrime U ≤ 2 * max U 2 := (fksPrime_spec U).2.2
  have hU_ge2 : 2 ≤ U := by
    calc 2 = 2 * 1 := rfl
      _ ≤ (Lx + 1) * 2 ^ Lx := Nat.mul_le_mul (by omega) Nat.one_le_two_pow
  have hA_lt : A < 2 ^ (LA + 1) := Nat.lt_pow_succ_log_self (by omega) A
  have hK_lt2 : K.length < 2 ^ (LA + 3) := by
    have h1 : 2 ^ (LA + 3) = 4 * 2 ^ (LA + 1) := by rw [pow_succ, pow_succ]; ring
    have h2 : 4 ≤ 2 ^ (LA + 1) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (LA + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hK_lt : 6 * ((Lx + 1) * K.length) + 2 < 2 ^ (4 * LA + 1) := by
    have hLx_lt : 6 * (Lx + 1) < 2 ^ LA := by omega
    have hmul : 6 * (Lx + 1) * K.length < 2 ^ (2 * LA + 3) := by
      calc 6 * (Lx + 1) * K.length < 2 ^ LA * 2 ^ (LA + 3) := Nat.mul_lt_mul'' hLx_lt hK_lt2
        _ = 2 ^ (2 * LA + 3) := by rw [← pow_add]; congr 1; omega
    have hpow : 2 ^ (2 * LA + 3) + 2 ≤ 2 ^ (4 * LA + 1) := by
      have h1 : 2 ^ (2 * LA + 3) + 2 ^ (2 * LA + 3) = 2 ^ (2 * LA + 4) := by rw [pow_succ]; ring
      have h2 : 2 ^ (2 * LA + 4) ≤ 2 ^ (4 * LA + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ≤ 2 ^ (2 * LA + 3) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (2 * LA + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have : 6 * ((Lx + 1) * K.length) = 6 * (Lx + 1) * K.length := by ring
    omega
  have hbw1 : bitWidth (max (fksPrime U) (6 * ((Lx + 1) * K.length) + 2)) ≤ 5 * LA := by
    rw [bitWidth_eq]
    have hlt : max (fksPrime U) (6 * ((Lx + 1) * K.length) + 2) < 2 ^ (4 * LA + 2) := by
      apply max_lt
      · have h2p : 2 * 2 ^ (4 * LA) = 2 ^ (4 * LA + 1) := by rw [pow_succ]; ring
        have h2p2 : 2 ^ (4 * LA + 1) < 2 ^ (4 * LA + 2) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        rw [max_eq_left hU_ge2] at hp_le; omega
      · exact lt_trans hK_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hlog : Nat.log 2 (max (fksPrime U) (6 * ((Lx + 1) * K.length) + 2)) < 4 * LA + 2 :=
      Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  have hbw2 : bitWidth (max U (K.length * K.length + 1) + 1) ≤ 5 * LA := by
    rw [bitWidth_eq]
    have hK2_lt : K.length * K.length + 1 < 2 ^ (4 * LA) := by
      have hmul : K.length * K.length < 2 ^ (2 * LA + 6) := by
        calc K.length * K.length < 2 ^ (LA + 3) * 2 ^ (LA + 3) :=
              Nat.mul_lt_mul'' hK_lt2 hK_lt2
          _ = 2 ^ (2 * LA + 6) := by rw [← pow_add]; congr 1; omega
      have : 2 ^ (2 * LA + 6) < 2 ^ (4 * LA) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hlt : max U (K.length * K.length + 1) + 1 < 2 ^ (4 * LA + 1) := by
      have h2p : 2 ^ (4 * LA + 1) = 2 * 2 ^ (4 * LA) := by rw [pow_succ]; ring
      have hm : max U (K.length * K.length + 1) < 2 ^ (4 * LA) := max_lt hU_lt hK2_lt
      omega
    have hlog : Nat.log 2 (max U (K.length * K.length + 1) + 1) < 4 * LA + 1 :=
      Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  have h1 : (6 * ((Lx + 1) * K.length) + 3) *
        bitWidth (max (fksPrime U) (6 * ((Lx + 1) * K.length) + 2)) +
      (12 * ((Lx + 1) * K.length) + 2) *
        bitWidth (max U (K.length * K.length + 1) + 1) ≤
      (18 * ((Lx + 1) * K.length) + 5) * (5 * LA) := by
    have ha := Nat.mul_le_mul_left (6 * ((Lx + 1) * K.length) + 3) hbw1
    have hb := Nat.mul_le_mul_left (12 * ((Lx + 1) * K.length) + 2) hbw2
    have heq : (6 * ((Lx + 1) * K.length) + 3) * (5 * LA) +
        (12 * ((Lx + 1) * K.length) + 2) * (5 * LA) =
        (18 * ((Lx + 1) * K.length) + 5) * (5 * LA) := by ring
    clear * - ha hb heq; omega
  have h2 : (18 * ((Lx + 1) * K.length) + 5) * (5 * LA) ≤
      400 * K.length * LA ^ 2 + 25 * LA := by
    have hLx4 : Lx + 1 ≤ 4 * LA := by omega
    calc (18 * ((Lx + 1) * K.length) + 5) * (5 * LA)
        ≤ (18 * (4 * LA * K.length) + 5) * (5 * LA) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right
            (Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right _ hLx4)) 5)
      _ = 360 * K.length * LA ^ 2 + 25 * LA := by ring
      _ ≤ 400 * K.length * LA ^ 2 + 25 * LA :=
          Nat.add_le_add_right (Nat.mul_le_mul_right (LA ^ 2)
            (Nat.mul_le_mul_right K.length (by omega))) _
  have hoff : (encodeArray (bitWidth A) (r3SampleOffs A T)).length ≤ 2 * K.length * LA ^ 2 := by
    rw [length_encodeArray, r3SampleOffs_length, bitWidth_eq]
    have hLA1 : LA + 1 ≤ 2 * LA ^ 2 := by clear * - hLA_ge; nlinarith
    calc K.length * (LA + 1) ≤ K.length * (2 * LA ^ 2) := Nat.mul_le_mul_left _ hLA1
      _ = 2 * K.length * LA ^ 2 := by ring
  have hxf' : (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
      (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hTlen)) (xfastVal Lx K)).bits.length ≤
      (6 * ((Lx + 1) * K.length) + 3) *
        bitWidth (max (fksPrime U) (6 * ((Lx + 1) * K.length) + 2)) +
      (12 * ((Lx + 1) * K.length) + 2) *
        bitWidth (max U (K.length * K.length + 1) + 1) := hxf
  have h402 : 400 * K.length * LA ^ 2 + 25 * LA + 2 * K.length * LA ^ 2 =
      402 * K.length * LA ^ 2 + 25 * LA := by ring
  change (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
      (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hTlen)) (xfastVal Lx K)).bits.length +
      (encodeArray (bitWidth A) (r3SampleOffs A T)).length ≤
      402 * K.length * LA ^ 2 + 25 * LA
  clear * - hxf' h1 h2 hoff h402; omega

/-- Uniform Regime 3 bounds: for `Nat.log 2 N ≥ 2 ^ 64`, `L ^ 4 < A ≤ N`, and
`1 ≤ w ≤ Cw * (L + 1)`,
`N log₂ A - 2 N ≤ w * r3Words ≤ N log₂ A + 4 N log₂ A / log₂(log₂ A) + (4000 + 200 * Cw) N`. -/
theorem r3_words_uniform {w A Cw : ℕ} {S : List ℕ} {hS : ∀ v ∈ S, v < A}
    (hA_lo : Nat.log 2 S.length ^ 4 < A) (hA_hi : A ≤ S.length)
    (hw1 : 1 ≤ w) (hwU : w ≤ Cw * (Nat.log 2 S.length + 1))
    (hL64 : 2 ^ 64 ≤ Nat.log 2 S.length) :
    let N := S.length
    let LA := Nat.log 2 A
    let LA2 := Nat.log 2 LA
    (N : ℝ) * Real.logb 2 (A : ℝ) - 2 * (N : ℝ) ≤ ((w * r3Words w A S hS : ℕ) : ℝ) ∧
    ((w * r3Words w A S hS : ℕ) : ℝ) ≤ (N : ℝ) * Real.logb 2 (A : ℝ) +
      4 * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (LA2 : ℝ) +
      ((4000 + 200 * Cw : ℕ) : ℝ) * (N : ℝ) := by
  dsimp only
  set N := S.length; set L := Nat.log 2 N; set L2 := Nat.log 2 L
  set LA := Nat.log 2 A; set LA2 := Nat.log 2 LA; set C := r3NumChunks A N
  have hL2_ge : 64 ≤ L2 := by
    have := Nat.log_mono_right (b := 2) hL64
    have h64 : Nat.log 2 (2 ^ 64) = 64 := Nat.log_pow (by omega) 64
    omega
  have hL4_ge : 2 ^ 256 ≤ L ^ 4 := by
    calc 2 ^ 256 = (2 ^ 64) ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left hL64 4
  have hA256 : 256 ≤ A := by
    have : 256 ≤ 2 ^ 256 := by norm_num
    omega
  have hLA_ge : 256 ≤ LA := by
    have h1 : Nat.log 2 (2 ^ 256) ≤ Nat.log 2 A := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by omega) 256] at h1; exact h1
  have hLA_le_L : LA ≤ L := Nat.log_mono_right hA_hi
  have hLA2_ge : 8 ≤ LA2 := by
    have h1 : Nat.log 2 256 ≤ Nat.log 2 LA := Nat.log_mono_right hLA_ge
    have h2 : Nat.log 2 256 = 8 := by decide
    omega
  have hC_le : C ≤ N / A + 1 := by
    dsimp only [C]; rw [r3NumChunks_eq]
    have h1 : (N + A - 1) / A ≤ (N + A) / A := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right N (by omega : 0 < A)] at h1; exact h1
  have hCA_le : C * A ≤ 2 * N := by
    have h1 : (N / A) * A ≤ N := Nat.div_mul_le_self N A
    calc C * A ≤ (N / A + 1) * A := Nat.mul_le_mul_right A hC_le
      _ = N / A * A + A := by ring
      _ ≤ N + N := by omega
      _ = 2 * N := by ring
  have hCL4_le : C * L ^ 4 ≤ 2 * N :=
    (Nat.mul_le_mul_left C (le_of_lt hA_lo)).trans hCA_le
  have hchunk_sum : ((List.range C).map fun r ↦ (r3Chunk A S r).length).sum = N :=
    r3Chunk_length_sum (by omega) S
  have hlo : (N : ℝ) * Real.logb 2 (A : ℝ) - 2 * (N : ℝ) ≤ ((w * r3Words w A S hS : ℕ) : ℝ) := by
    have hchunk_lo : ∀ r, (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length ≤
        w * r3ChunkWords w A S hS r := by
      intro r
      have h1 : (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length ≤
          (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).arrBits.length :=
        permData_arrBits_length_ge (r3ChunkPerm hS r) (r3PermParam A)
      have h2 := rs_m_le_wordCount_mul (w := w)
        (m := (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).arrBits.length) hw1
      have h3 : wordCount w (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).arrBits.length ≤
          r3ChunkWords w A S hS r := by
        rw [r3ChunkWords_eq, r3ChunkOffsAddr_eq, r3ChunkXFAddr_eq, r3ChunkPermAddr_eq,
          permWords_eq, permRankOffset_eq]; omega
      exact h1.trans (h2.trans (Nat.mul_le_mul_left w h3))
    have htot_lo : ((List.range C).map fun r ↦
        (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length).sum ≤
        w * r3Words w A S hS := by
      have hsum := list_sum_map_le (List.range C) _ _ fun r _ ↦ hchunk_lo r
      rw [list_sum_map_mul_left] at hsum
      have hrw : ((List.range C).map fun r ↦ r3ChunkWords w A S hS r).sum ≤
          r3Words w A S hS := by
        rw [r3Words_eq, r3ChunkAddr_eq]
        change ((List.range C).map fun r ↦ r3ChunkWords w A S hS r).sum ≤
          r3X0Addr 0 w A S + binSelectWords w ((r3GlobalX A S).map (!·)) +
          ((List.range C).map fun r ↦ r3ChunkWords w A S hS r).sum
        omega
      exact hsum.trans (Nat.mul_le_mul_left w hrw)
    have hfull : ∀ r < N / A, (r3Chunk A S r).length = A := by
      intro r hr; rw [r3Chunk_eq]; simp only [List.length_take, List.length_drop]
      have h1 : (r + 1) * A ≤ (N / A) * A := Nat.mul_le_mul_right A hr
      have h2 : (N / A) * A ≤ N := Nat.div_mul_le_self N A
      have h3 : (r + 1) * A = r * A + A := by ring
      omega
    have hsum_R : (N : ℝ) * Real.logb 2 (A : ℝ) - 2 * (N : ℝ) ≤
        (((List.range C).map fun r ↦
          (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length).sum : ℝ) := by
      have hfn : ∀ m, ((List.range m).map fun r ↦
          (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length).sum =
          ∑ r ∈ Finset.range m, (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, Finset.sum_range_succ, ih]
      rw [hfn]
      have hq_le_C : N / A ≤ C := by
        dsimp only [C]; rw [r3NumChunks_eq]
        exact Nat.div_le_div_right (by omega)
      have hpart : (N / A * A : ℕ) * bitWidth A ≤
          ∑ r ∈ Finset.range C, (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length := by
        have hsub : Finset.range (N / A) ⊆ Finset.range C := Finset.range_mono hq_le_C
        have h1 := Finset.sum_le_sum_of_subset hsub (f := fun r ↦
          (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length)
        have hsum_c : ∑ r ∈ Finset.range (N / A),
            (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length =
            ∑ _ ∈ Finset.range (N / A), A * bitWidth A :=
          Finset.sum_congr rfl fun r hr ↦ by rw [hfull r (Finset.mem_range.mp hr)]
        rw [hsum_c, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Nat.mul_assoc] at h1
        exact h1
      by_cases hmod0 : N % A = 0
      · have hqA : N / A * A = N := by
          have := Nat.div_add_mod N A; rw [hmod0, Nat.add_zero, Nat.mul_comm] at this; exact this
        rw [hqA] at hpart
        have hbw : Real.logb 2 (A : ℝ) ≤ (bitWidth A : ℝ) := by
          rw [bitWidth_eq]; push_cast; exact le_of_lt (real_logb_lt_nat_log2_succ (by omega))
        have h1 : (N : ℝ) * Real.logb 2 (A : ℝ) ≤ ((N * bitWidth A : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul_of_nonneg_left hbw (by positivity)
        have h2 : ((N * bitWidth A : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hpart
        linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      · have hC_ge : N / A + 1 ≤ C := by
          dsimp only [C]; rw [r3NumChunks_eq]
          have hd := Nat.div_add_mod N A
          have hm : 0 < N % A := by omega
          have h1 : N + A - 1 = A * (N / A + 1) + (N % A - 1) := by
            have : A * (N / A + 1) = A * (N / A) + A := by ring
            omega
          rw [h1, Nat.mul_add_div (by omega : 0 < A)]
          exact Nat.le_add_right _ _
        have hlast_len : (r3Chunk A S (N / A)).length = N % A := by
          rw [r3Chunk_eq]; simp only [List.length_take, List.length_drop]
          have hd := Nat.div_add_mod N A
          have hm := Nat.mod_lt N (by omega : 0 < A)
          rw [Nat.mul_comm] at hd; omega
        have hsub : Finset.range (N / A + 1) ⊆ Finset.range C := Finset.range_mono hC_ge
        have h1 := Finset.sum_le_sum_of_subset hsub (f := fun r ↦
          (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length)
        rw [Finset.sum_range_succ, hlast_len] at h1
        have hsum_c : ∑ r ∈ Finset.range (N / A),
            (r3Chunk A S r).length * bitWidth (r3Chunk A S r).length =
            ∑ _ ∈ Finset.range (N / A), A * bitWidth A :=
          Finset.sum_congr rfl fun r hr ↦ by rw [hfull r (Finset.mem_range.mp hr)]
        rw [hsum_c, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Nat.mul_assoc] at h1
        have hm_pos : 1 ≤ N % A := by omega
        have hm_le_A : N % A ≤ A := le_of_lt (Nat.mod_lt N (by omega))
        have hbwA : Real.logb 2 (A : ℝ) ≤ (bitWidth A : ℝ) := by
          rw [bitWidth_eq]; push_cast; exact le_of_lt (real_logb_lt_nat_log2_succ (by omega))
        have hbwM : Real.logb 2 ((N % A : ℕ) : ℝ) ≤ (bitWidth (N % A) : ℝ) := by
          rw [bitWidth_eq]; push_cast; exact le_of_lt (real_logb_lt_nat_log2_succ hm_pos)
        have hdef := real_mul_logb_div_le hm_pos hm_le_A
        rw [Real.logb_div (by positivity) (by positivity)] at hdef
        have hN_eq : (N : ℝ) = ((N / A * A : ℕ) : ℝ) + ((N % A : ℕ) : ℝ) := by
          have h := Nat.div_add_mod N A; rw [Nat.mul_comm] at h; exact_mod_cast h.symm
        have hA_le_N : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast hA_hi
        have hcast : ((N / A * A : ℕ) : ℝ) * (bitWidth A : ℝ) +
            ((N % A : ℕ) : ℝ) * (bitWidth (N % A) : ℝ) ≤
            ((∑ x ∈ Finset.range C, (r3Chunk A S x).length * bitWidth (r3Chunk A S x).length : ℕ) :
              ℝ) := by
          have hc := Nat.cast_le (α := ℝ).mpr h1
          rw [Nat.cast_add, Nat.cast_mul (N / A * A) (bitWidth A),
            Nat.cast_mul (N % A) (bitWidth (N % A))] at hc
          exact hc
        have hpart1 : ((N / A * A : ℕ) : ℝ) * Real.logb 2 (A : ℝ) ≤
            ((N / A * A : ℕ) : ℝ) * (bitWidth A : ℝ) :=
          mul_le_mul_of_nonneg_left hbwA (by positivity)
        have hpart2 : ((N % A : ℕ) : ℝ) * Real.logb 2 ((N % A : ℕ) : ℝ) ≤
            ((N % A : ℕ) : ℝ) * (bitWidth (N % A) : ℝ) :=
          mul_le_mul_of_nonneg_left hbwM (by positivity)
        have hsplit : (N : ℝ) * Real.logb 2 (A : ℝ) =
            ((N / A * A : ℕ) : ℝ) * Real.logb 2 (A : ℝ) +
            ((N % A : ℕ) : ℝ) * Real.logb 2 (A : ℝ) := by rw [hN_eq]; ring
        clear * - hdef hsplit hA_le_N hcast hpart1 hpart2; linarith
    exact hsum_R.trans (by exact_mod_cast htot_lo)
  refine ⟨hlo, ?_⟩
  have hX_len : (r3GlobalX A S).length = N + A * C := by
    rw [r3GlobalX_eq, unaryEncode_length, r3GlobalCounts_sum (by omega) hS, r3GlobalCounts_length]
  have hX_ge : 256 ≤ (r3GlobalX A S).length := by
    have : 1 ≤ C := r3NumChunks_pos (by omega) (by omega)
    have : A ≤ A * C := Nat.le_mul_of_pos_right A this
    omega
  have hX_le3N : (r3GlobalX A S).length ≤ 3 * N := by rw [hX_len, Nat.mul_comm A C]; omega
  have hX1_b : (buildBinSelectData (r3GlobalX A S)).bits.length ≤ 600 * N :=
    (binSelectBits_le_linear hX_ge).trans (by omega)
  have hX0_b : (buildBinSelectData ((r3GlobalX A S).map (!·))).bits.length ≤ 600 * N := by
    have hlen : ((r3GlobalX A S).map (!·)).length = (r3GlobalX A S).length := List.length_map _
    have h1 := binSelectBits_le_linear (B := (r3GlobalX A S).map (!·)) (by omega)
    rw [hlen] at h1; omega
  have hchunk_mem : ∀ r v, v ∈ r3Chunk A S r → v < A := fun r v hv ↦
    hS v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  have hchunk_ub : ∀ r < C,
      let Nr := (r3Chunk A S r).length
      w * r3ChunkWords w A S hS r ≤
        Nr * (LA + 2) + (Nr / LA2) * (LA + 1) + 416 * Nr + 455 * A +
        402 * (r3SampleKeys A (r3Chunk A S r)).length * LA ^ 2 + 25 * LA + 60 * w := by
    intro r _
    dsimp only
    set T := r3Chunk A S r; set Nr := T.length; set Ar := r3ChunkA A S r
    have hNr_le_A : Nr ≤ A := r3Chunk_length_le A S r
    have hAr_len : Ar.length = Nr + A := r3ChunkA_length hS r
    have hAr_ge : 256 ≤ Ar.length := by omega
    have hA1_b : (buildBinSelectData Ar).bits.length ≤ 200 * (Nr + A) := by
      have := binSelectBits_le_linear hAr_ge; omega
    have hA0_b : (buildBinSelectData (Ar.map (!·))).bits.length ≤ 200 * (Nr + A) := by
      have hlen : (Ar.map (!·)).length = Ar.length := List.length_map _
      have h1 := binSelectBits_le_linear (B := Ar.map (!·)) (by omega)
      rw [hlen] at h1; omega
    have hperm_t : r3PermParam A = LA2 := by
      rw [r3PermParam_eq]
      change max 1 (Nat.log 2 (max 2 LA)) = LA2
      rw [max_eq_right (by omega : 2 ≤ LA)]
      change max 1 LA2 = LA2
      exact max_eq_right (by omega : 1 ≤ LA2)
    have hperm_b : (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).totalBits ≤
        Nr * (LA + 2) + (Nr / LA2) * (LA + 1) + 16 * Nr + 35 * A := by
      have hp := permDataBits_le_all (r3ChunkPerm hS r) (r3PermParam_pos A)
      dsimp only at hp
      set Lr := max 1 (Nat.log 2 Nr)
      have hp' : (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).totalBits ≤
          Nr * (Lr + 2) + (Nr / LA2) * (Lr + 1) +
          16 * Nr * (Nat.log 2 Lr + 2) / Lr + Nat.sqrt Nr * (Lr + 2) ^ 2 + 4 * Lr + 600 := by
        simpa only [← hperm_t] using hp
      have hLr_le : Lr ≤ LA := max_le (by omega) (Nat.log_mono_right hNr_le_A)
      have h1 : Nr * (Lr + 2) ≤ Nr * (LA + 2) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (Nr / LA2) * (Lr + 1) ≤ (Nr / LA2) * (LA + 1) := Nat.mul_le_mul_left _ (by omega)
      have h3 : 16 * Nr * (Nat.log 2 Lr + 2) / Lr ≤ 16 * Nr + 5 * A := by
        by_cases hLr3 : Lr ≤ 3
        · have hlog_le : Nat.log 2 Lr ≤ 1 := by
            have := Nat.log_mono_right (b := 2) hLr3
            have h3l : Nat.log 2 3 = 1 := by decide
            omega
          have hNr16 : Nr < 16 := by
            have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) Nr
            have hpow : 2 ^ (Nat.log 2 Nr + 1) ≤ 2 ^ 4 :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hdiv : 16 * Nr * (Nat.log 2 Lr + 2) / Lr ≤ 16 * Nr * (Nat.log 2 Lr + 2) :=
            Nat.div_le_self _ _
          have hmul : 16 * Nr * (Nat.log 2 Lr + 2) ≤ 16 * 16 * 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 (le_of_lt hNr16)) (by omega)
          clear * - hdiv hmul hA256; omega
        · have hle : 16 * Nr * (Nat.log 2 Lr + 2) / Lr ≤ 16 * Nr := by
            apply Nat.div_le_of_le_mul
            have hlogL : Nat.log 2 Lr + 2 ≤ Lr := by
              have h2p : 2 ^ Nat.log 2 Lr ≤ Lr := Nat.pow_log_le_self 2 (by omega)
              have hgen : ∀ k, 3 ≤ k → k + 2 ≤ 2 ^ k := by
                intro k hk3; induction k, hk3 using Nat.le_induction with
                | base => norm_num
                | succ m hm ih => rw [pow_succ]; omega
              by_cases hk : 3 ≤ Nat.log 2 Lr
              · exact (hgen _ hk).trans h2p
              · omega
            calc 16 * Nr * (Nat.log 2 Lr + 2) ≤ 16 * Nr * Lr := Nat.mul_le_mul_left _ hlogL
              _ = Lr * (16 * Nr) := by ring
          clear * - hle; omega
      have h4 : Nat.sqrt Nr * (Lr + 2) ^ 2 + 4 * Lr + 600 ≤ 30 * A := by
        have hsq : Nat.sqrt A * (LA + 2) ^ 2 ≤ 20 * A := by
          have h2h : 2 ^ (LA / 2) ≤ Nat.sqrt A := by
            rw [Nat.le_sqrt]
            calc 2 ^ (LA / 2) * 2 ^ (LA / 2) = 2 ^ (LA / 2 + LA / 2) := (pow_add 2 _ _).symm
              _ ≤ 2 ^ LA := Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ A := Nat.pow_log_le_self 2 (by omega)
          calc Nat.sqrt A * (LA + 2) ^ 2 ≤ Nat.sqrt A * (20 * 2 ^ (LA / 2)) :=
                Nat.mul_le_mul_left _ (nat_add2_sq_le_20_two_pow_half (by omega))
            _ = 20 * (Nat.sqrt A * 2 ^ (LA / 2)) := by ring
            _ ≤ 20 * (Nat.sqrt A * Nat.sqrt A) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2h)
            _ ≤ 20 * A := Nat.mul_le_mul_left 20 (Nat.sqrt_le A)
        have hLA_le_A : LA ≤ A := Nat.log_le_self 2 A
        have hnr_sq : Nat.sqrt Nr * (Lr + 2) ^ 2 ≤ Nat.sqrt A * (LA + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.sqrt_le_sqrt hNr_le_A) (Nat.pow_le_pow_left (by omega) 2)
        clear * - hsq hnr_sq hLr_le hLA_le_A hA256; omega
      clear * - hp' h1 h2 h3 h4; omega
    set K := r3SampleKeys A T; set Lx := r3XFastBits A
    have hxf_b : (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
        (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hNr_le_A))
        (xfastVal Lx K)).bits.length +
        (encodeArray (bitWidth A) (r3SampleOffs A T)).length ≤
        402 * K.length * LA ^ 2 + 25 * LA :=
      r3_xfast_bits_ub (hchunk_mem r) hNr_le_A hLA_ge
    rw [r3ChunkWords_eq, r3ChunkOffsAddr_eq, r3ChunkXFAddr_eq, r3ChunkPermAddr_eq,
      r3ChunkA0Addr_eq, r3ChunkA1Addr_eq, binSelectWords_eq, binSelectWords_eq, permWords_eq,
      permRankOffset_eq, xfastWords_eq, fksWords_eq]
    have hbr_eq : binRankWords w Nr =
        8 + wordCount w (buildBinRankData
          (permShortcutBits (r3ChunkPerm hS r) (r3PermParam A))).bits.length := by
      have hlen := length_buildBinRankData_bits
        (permShortcutBits (r3ChunkPerm hS r) (r3PermParam A))
      rw [length_permShortcutBits] at hlen
      rw [binRankWords_eq, hlen]
    change w * (0 + 6 + (12 + wordCount w (buildBinSelectData Ar).bits.length) +
        (12 + wordCount w (buildBinSelectData (Ar.map (!·))).bits.length) +
        (4 + wordCount w (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).arrBits.length +
          binRankWords w Nr) +
        (4 + (6 + wordCount w (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
          (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hNr_le_A))
          (xfastVal Lx K)).bits.length)) +
        wordCount w (encodeArray (bitWidth A) (r3SampleOffs A T)).length) ≤ _
    rw [hbr_eq]
    have hwc1 := rs_wordCount_mul_le (m := (buildBinSelectData Ar).bits.length) hw1
    have hwc2 := rs_wordCount_mul_le (m := (buildBinSelectData (Ar.map (!·))).bits.length) hw1
    have hwc3 := rs_wordCount_mul_le
      (m := (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).arrBits.length) hw1
    have hwc4 := rs_wordCount_mul_le
      (m := (buildBinRankData
        (permShortcutBits (r3ChunkPerm hS r) (r3PermParam A))).bits.length) hw1
    have hwc5 := rs_wordCount_mul_le
      (m := (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
        (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hNr_le_A))
        (xfastVal Lx K)).bits.length) hw1
    have hwc6 := rs_wordCount_mul_le
      (m := (encodeArray (bitWidth A) (r3SampleOffs A T)).length) hw1
    have hptot := permData_totalBits_eq (r3ChunkPerm hS r) (r3PermParam A)
    have hexp : w * (0 + 6 + (12 + wordCount w (buildBinSelectData Ar).bits.length) +
        (12 + wordCount w (buildBinSelectData (Ar.map (!·))).bits.length) +
        (4 + wordCount w (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).arrBits.length +
          (8 + wordCount w (buildBinRankData
            (permShortcutBits (r3ChunkPerm hS r) (r3PermParam A))).bits.length)) +
        (4 + (6 + wordCount w (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
          (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hNr_le_A))
          (xfastVal Lx K)).bits.length)) +
        wordCount w (encodeArray (bitWidth A) (r3SampleOffs A T)).length) =
        52 * w +
        w * wordCount w (buildBinSelectData Ar).bits.length +
        w * wordCount w (buildBinSelectData (Ar.map (!·))).bits.length +
        w * wordCount w (buildPermData (r3ChunkPerm hS r) (r3PermParam A)).arrBits.length +
        w * wordCount w (buildBinRankData
          (permShortcutBits (r3ChunkPerm hS r) (r3PermParam A))).bits.length +
        w * wordCount w (buildFKS ((Lx + 1) * 2 ^ Lx) (K.length * K.length + 1)
          (xfastNodes Lx K) (xfastNodes_lt (r3SampleKeys_lt hNr_le_A))
          (xfastVal Lx K)).bits.length +
        w * wordCount w (encodeArray (bitWidth A) (r3SampleOffs A T)).length := by ring
    rw [hexp]
    clear * - hwc1 hwc2 hwc3 hwc4 hwc5 hwc6 hptot hA1_b hA0_b hperm_b hxf_b; omega
  have hchunks_sum : w * ((List.range C).map fun r ↦ r3ChunkWords w A S hS r).sum ≤
      N * (LA + 2) + (N / LA2) * (LA + 1) + 416 * N + 910 * N + 810 * N + 50 * N + 60 * C * w := by
    have hstep := list_sum_map_le (List.range C) (fun r ↦ w * r3ChunkWords w A S hS r)
      (fun r ↦ (r3Chunk A S r).length * (LA + 2) + ((r3Chunk A S r).length / LA2) * (LA + 1) +
        416 * (r3Chunk A S r).length + 455 * A +
        402 * (r3SampleKeys A (r3Chunk A S r)).length * LA ^ 2 + 25 * LA + 60 * w)
      (fun r hr ↦ hchunk_ub r (List.mem_range.mp hr))
    rw [list_sum_map_mul_left] at hstep
    repeat rw [list_sum_map_add] at hstep
    rw [list_sum_map_mul_right, list_sum_map_mul_right, list_sum_map_mul_left,
      list_sum_map_mul_right, list_sum_map_mul_left] at hstep
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range] at hstep
    rw [hchunk_sum] at hstep
    have hK_fac : ((List.range C).map fun r ↦
        402 * (r3SampleKeys A (r3Chunk A S r)).length * LA ^ 2).sum =
        402 * (((List.range C).map fun r ↦
          (r3SampleKeys A (r3Chunk A S r)).length).sum * LA ^ 2) := by
      rw [list_sum_map_mul_right, list_sum_map_mul_left]; ring
    have hdiv_sum : ((List.range C).map fun r ↦ (r3Chunk A S r).length / LA2).sum ≤ N / LA2 := by
      rw [← hchunk_sum]; exact list_sum_div_le (List.range C) _ LA2
    have hK_sum : ((List.range C).map fun r ↦ (r3SampleKeys A (r3Chunk A S r)).length).sum *
        LA ^ 2 ≤ 2 * N := by
      have hk1 : ((List.range C).map fun r ↦ (r3SampleKeys A (r3Chunk A S r)).length).sum ≤
          ((List.range C).map fun r ↦ 2 * (r3Chunk A S r).length / r3SampleStep A + 1).sum :=
        list_sum_map_le _ _ _ fun r _ ↦ r3SampleKeys_length_le (hchunk_mem r)
      rw [list_sum_map_add] at hk1
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range] at hk1
      have hsp_eq : r3SampleStep A = LA ^ 4 := by
        rw [r3SampleStep_eq]
        change max 1 LA ^ 4 = LA ^ 4
        rw [max_eq_right (by omega : 1 ≤ LA)]
      have hd1 : ((List.range C).map fun r ↦ 2 * (r3Chunk A S r).length / r3SampleStep A).sum ≤
          2 * N / LA ^ 4 := by
        rw [hsp_eq]
        have h1 := list_sum_div_le (List.range C) (fun r ↦ 2 * (r3Chunk A S r).length) (LA ^ 4)
        rw [list_sum_map_mul_left, hchunk_sum] at h1
        exact h1
      have hN_LA2 : (2 * N / LA ^ 4) * LA ^ 2 ≤ N := by
        have h1 := Nat.div_mul_le_self (2 * N) (LA ^ 4)
        have h2 : 2 * LA ^ 2 ≤ LA ^ 4 := by
          have : 2 ≤ LA ^ 2 := by clear * - hLA_ge; nlinarith
          calc 2 * LA ^ 2 ≤ LA ^ 2 * LA ^ 2 := Nat.mul_le_mul_right _ this
            _ = LA ^ 4 := by ring
        have h3 : 2 * ((2 * N / LA ^ 4) * LA ^ 2) ≤ 2 * N := by
          calc 2 * ((2 * N / LA ^ 4) * LA ^ 2) = (2 * N / LA ^ 4) * (2 * LA ^ 2) := by ring
            _ ≤ (2 * N / LA ^ 4) * LA ^ 4 := Nat.mul_le_mul_left _ h2
            _ ≤ 2 * N := h1
        omega
      have hC_LA2 : C * LA ^ 2 ≤ N := by
        have hLA2_L4 : 2 * LA ^ 2 ≤ L ^ 4 := by
          have h1 : LA ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hLA_le_L 2
          have h2 : 2 * L ^ 2 ≤ L ^ 4 := by
            have : 2 ≤ L ^ 2 := by clear * - hL64; nlinarith
            calc 2 * L ^ 2 ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ this
              _ = L ^ 4 := by ring
          omega
        have : 2 * (C * LA ^ 2) ≤ 2 * N := by
          calc 2 * (C * LA ^ 2) = C * (2 * LA ^ 2) := by ring
            _ ≤ C * L ^ 4 := Nat.mul_le_mul_left C hLA2_L4
            _ ≤ 2 * N := hCL4_le
        omega
      have hsum_le : ((List.range C).map fun r ↦ (r3SampleKeys A (r3Chunk A S r)).length).sum ≤
          2 * N / LA ^ 4 + C := by clear * - hk1 hd1; omega
      calc ((List.range C).map fun r ↦ (r3SampleKeys A (r3Chunk A S r)).length).sum * LA ^ 2
          ≤ (2 * N / LA ^ 4 + C) * LA ^ 2 := Nat.mul_le_mul_right _ hsum_le
        _ = 2 * N / LA ^ 4 * LA ^ 2 + C * LA ^ 2 := by ring
        _ ≤ N + N := Nat.add_le_add hN_LA2 hC_LA2
        _ = 2 * N := by ring
    have hCLA : C * (25 * LA) ≤ 50 * N := by
      have : 25 * LA ≤ 25 * A := Nat.mul_le_mul_left 25 (Nat.log_le_self 2 A)
      calc C * (25 * LA) ≤ C * (25 * A) := Nat.mul_le_mul_left C this
        _ = 25 * (C * A) := by ring
        _ ≤ 25 * (2 * N) := Nat.mul_le_mul_left 25 hCA_le
        _ = 50 * N := by ring
    have h455 : C * (455 * A) ≤ 910 * N := by
      calc C * (455 * A) = 455 * (C * A) := by ring
        _ ≤ 455 * (2 * N) := Nat.mul_le_mul_left 455 hCA_le
        _ = 910 * N := by ring
    have h402 : 402 * (((List.range C).map fun r ↦
        (r3SampleKeys A (r3Chunk A S r)).length).sum * LA ^ 2) ≤ 810 * N := by
      clear * - hK_sum; omega
    have hdiv_m := Nat.mul_le_mul_right (LA + 1) hdiv_sum
    have h60 : C * (60 * w) = 60 * C * w := by ring
    have h25_eq : 25 * (C * LA) = C * (25 * LA) := by ring
    have h455_eq : C * 455 * A = C * (455 * A) := by ring
    rw [hK_fac, h25_eq, h455_eq] at hstep
    change w * ((List.range C).map fun r ↦ r3ChunkWords w A S hS r).sum ≤ _ at hstep
    clear * - hstep hdiv_m hCLA h455 h402 h60; omega
  have hCw_bound : (61 * C + 35) * w ≤ 200 * Cw * N := by
    have hw_2L : w ≤ 2 * Cw * L := by
      calc w ≤ Cw * (L + 1) := hwU
        _ ≤ Cw * (2 * L) := Nat.mul_le_mul_left Cw (by omega)
        _ = 2 * Cw * L := by ring
    have h2CL : 2 * (C * L) ≤ N := by
      have h4L : 4 * L ≤ L ^ 4 := by
        have h4 : 4 ≤ L ^ 3 := by
          have : 4 ≤ L := le_trans (by norm_num) hL64
          calc 4 ≤ L := this
            _ ≤ L ^ 3 := Nat.le_self_pow (by omega : 3 ≠ 0) L
        calc 4 * L ≤ L ^ 3 * L := Nat.mul_le_mul_right L h4
          _ = L ^ 4 := by ring
      have h4CL : 4 * (C * L) ≤ 2 * N := by
        calc 4 * (C * L) = C * (4 * L) := by ring
          _ ≤ C * L ^ 4 := Nat.mul_le_mul_left C h4L
          _ ≤ 2 * N := hCL4_le
      omega
    have hL_le_N : L ≤ N := Nat.log_le_self 2 N
    have h122 : 122 * (C * L) + 70 * L ≤ 200 * N := by clear * - h2CL hL_le_N; omega
    calc (61 * C + 35) * w ≤ (61 * C + 35) * (2 * Cw * L) := Nat.mul_le_mul_left _ hw_2L
      _ = Cw * (122 * (C * L) + 70 * L) := by ring
      _ ≤ Cw * (200 * N) := Nat.mul_le_mul_left Cw h122
      _ = 200 * Cw * N := by ring
  have htot_nat : w * r3Words w A S hS ≤
      N * (LA + 2) + (N / LA2) * (LA + 1) + 3400 * N + (61 * C + 35) * w := by
    rw [r3Words_eq, r3ChunkAddr_eq, r3X0Addr_eq, r3X1Addr_eq, binSelectWords_eq, binSelectWords_eq]
    change w * (0 + 7 + C +
        (12 + wordCount w (buildBinSelectData (r3GlobalX A S)).bits.length) +
        (12 + wordCount w (buildBinSelectData ((r3GlobalX A S).map (!·))).bits.length) +
        ((List.range C).map fun j ↦ r3ChunkWords w A S hS j).sum) ≤ _
    have hwc1 := rs_wordCount_mul_le (m := (buildBinSelectData (r3GlobalX A S)).bits.length) hw1
    have hwc2 := rs_wordCount_mul_le
      (m := (buildBinSelectData ((r3GlobalX A S).map (!·))).bits.length) hw1
    have hexp : w * (0 + 7 + C +
        (12 + wordCount w (buildBinSelectData (r3GlobalX A S)).bits.length) +
        (12 + wordCount w (buildBinSelectData ((r3GlobalX A S).map (!·))).bits.length) +
        ((List.range C).map fun j ↦ r3ChunkWords w A S hS j).sum) =
        (31 + C) * w +
        w * wordCount w (buildBinSelectData (r3GlobalX A S)).bits.length +
        w * wordCount w (buildBinSelectData ((r3GlobalX A S).map (!·))).bits.length +
        w * ((List.range C).map fun j ↦ r3ChunkWords w A S hS j).sum := by ring
    have hC61 : (31 + C) * w + w + w + 60 * C * w = (61 * C + 33) * w := by ring
    have h61le : (61 * C + 33) * w ≤ (61 * C + 35) * w := Nat.mul_le_mul_right w (by omega)
    rw [hexp]
    clear * - hwc1 hwc2 hX1_b hX0_b hchunks_sum hC61 h61le; omega
  have hLA_le_logA : (LA : ℝ) ≤ Real.logb 2 (A : ℝ) := nat_log2_le_real_logb (by omega)
  have hdiv_R : (((N / LA2) * (LA + 1) : ℕ) : ℝ) ≤
      4 * ((N : ℝ) * Real.logb 2 (A : ℝ)) / (LA2 : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (LA2 : ℝ))]
    have h1 : ((N / LA2 : ℕ) : ℝ) * (LA2 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N LA2
    have hLA1 : (LA : ℝ) + 1 ≤ 2 * Real.logb 2 (A : ℝ) := by
      have : (256 : ℝ) ≤ (LA : ℝ) := by exact_mod_cast hLA_ge
      linarith
    push_cast
    calc ((N / LA2 : ℕ) : ℝ) * ((LA : ℝ) + 1) * (LA2 : ℝ)
        = (((N / LA2 : ℕ) : ℝ) * (LA2 : ℝ)) * ((LA : ℝ) + 1) := by ring
      _ ≤ (N : ℝ) * (2 * Real.logb 2 (A : ℝ)) :=
          mul_le_mul h1 hLA1 (by positivity) (by positivity)
      _ ≤ 4 * ((N : ℝ) * Real.logb 2 (A : ℝ)) := by
          have : 0 ≤ (N : ℝ) * Real.logb 2 (A : ℝ) := by
            have : (256 : ℝ) ≤ (LA : ℝ) := by exact_mod_cast hLA_ge
            nlinarith
          linarith
  have htot_R : ((w * r3Words w A S hS : ℕ) : ℝ) ≤
      ((N * (LA + 2) : ℕ) : ℝ) + (((N / LA2) * (LA + 1) : ℕ) : ℝ) +
      ((3400 * N : ℕ) : ℝ) + ((200 * Cw * N : ℕ) : ℝ) := by
    have hc := Nat.cast_le (α := ℝ).mpr (htot_nat.trans (Nat.add_le_add_left hCw_bound _))
    simp only [Nat.cast_add] at hc
    exact hc
  have hNLA : ((N * (LA + 2) : ℕ) : ℝ) ≤ (N : ℝ) * Real.logb 2 (A : ℝ) + 2 * (N : ℝ) := by
    push_cast; nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have h3400 : ((3400 * N : ℕ) : ℝ) + ((200 * Cw * N : ℕ) : ℝ) + 2 * (N : ℝ) ≤
      ((4000 + 200 * Cw : ℕ) : ℝ) * (N : ℝ) := by
    push_cast; nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  clear * - htot_R hdiv_R hNLA h3400; linarith

/-! ### Unified Quantitative `ε`-Bound & Asymptotic Lemma 8 (`lem_rankselect_space_isLittleO`) -/

/-- Uniform quantitative `ε`-bound across ALL three non-trivial regimes of Lemma 8:
for any `ε > 0` and word-size slope `Cw`, there exists `N₀` (independent of `A` and `S`) such that
for all `N ≥ N₀`, all `2 ≤ A ≤ N`, all `S` with `S.length = N` and `∀ v ∈ S, v < A`, and all
`1 ≤ w ≤ Cw * (Nat.log 2 N + 1)`:
`|w * rsWords w A S hS - N log₂ A| ≤ ε * (N log₂ A)`. -/
theorem rs_space_uniform_eps {ε : ℝ} (hε : 0 < ε) (Cw : ℕ) :
    ∃ N0 : ℕ, ∀ (N A w : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v < A),
      N0 ≤ N → 2 ≤ A → A ≤ N → S.length = N →
      1 ≤ w → w ≤ Cw * (Nat.log 2 N + 1) →
      |((w * rsWords w A S hS : ℕ) : ℝ) - (N : ℝ) * Real.logb 2 (A : ℝ)| ≤
        ε * ((N : ℝ) * Real.logb 2 (A : ℝ)) := by
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((40000 + 400 * (Cw : ℝ)) / ε)
  set K := max (max 64 (M0 + 1)) (2 ^ (M0 + 4))
  refine ⟨2 ^ (2 ^ K), fun N A w S hS hN hA2 hAN hlen hw1 hwU ↦ ?_⟩
  subst hlen
  set L := Nat.log 2 S.length; set L2 := Nat.log 2 L
  have hL_ge_2K : 2 ^ K ≤ L := by
    have h1 := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by omega) (2 ^ K)] at h1
  have hL2_ge_K : K ≤ L2 := by
    have h1 := Nat.log_mono_right (b := 2) hL_ge_2K
    rwa [Nat.log_pow (by omega) K] at h1
  have hL64 : 2 ^ 64 ≤ L :=
    (Nat.pow_le_pow_right (by omega)
      (le_trans (le_max_left 64 _) (le_max_left _ _))).trans hL_ge_2K
  have hr1L : r1L S.length = L := max_eq_right (by omega)
  have hL2_pos : (0 : ℝ) < (L2 : ℝ) := by
    have : 64 ≤ L2 := le_trans (le_trans (le_max_left 64 _) (le_max_left _ _)) hL2_ge_K
    positivity
  have hlogA_ge1 : (1 : ℝ) ≤ Real.logb 2 (A : ℝ) := by
    have h2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hNlogA_nn : 0 ≤ (S.length : ℝ) * Real.logb 2 (A : ℝ) := by positivity
  have hK_eps : (40000 + 400 * (Cw : ℝ)) / (L2 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hL2_pos]
    have h1 : (40000 + 400 * (Cw : ℝ)) / ε < (M0 : ℝ) := hM0
    have h2 : (M0 : ℝ) + 1 ≤ (L2 : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right 64 _) (le_max_left _ _)) hL2_ge_K
    have h3 : 40000 + 400 * (Cw : ℝ) < (M0 : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    nlinarith
  have hnot1 : ¬ A ≤ 1 := by omega
  by_cases hR1 : A ^ 8 ≤ L
  · have hreg : rsRegime A S.length = 1 := by rw [rsRegime_eq, hr1L]; simp [hnot1, hR1]
    have hrs : rsWords w A S hS = 1 + r1Words w A S := by rw [rsWords_eq, hreg] ; rfl
    rw [hrs]
    have hlo_b := r1_bits_ge_nlogA (S := S) hA2
    have hhi_b := r1_bits_le_uniform hA2 hS hL64 hR1
    dsimp only at hhi_b
    change ((buildR1Data A S).bits.length : ℝ) ≤
      (S.length : ℝ) * Real.logb 2 (A : ℝ) + 200 * (S.length : ℝ) / (L2 : ℝ) at hhi_b
    have hlo_w : (buildR1Data A S).bits.length ≤ w * (1 + r1Words w A S) := by
      rw [r1Words_eq]
      have h1 := rs_m_le_wordCount_mul (w := w) (m := (buildR1Data A S).bits.length) hw1
      have h2 : w * wordCount w (buildR1Data A S).bits.length ≤
          w * (1 + (28 + wordCount w (buildR1Data A S).bits.length)) :=
        Nat.mul_le_mul_left w (by omega)
      exact h1.trans h2
    have hhi_w : w * (1 + r1Words w A S) ≤ (buildR1Data A S).bits.length + 30 * w := by
      rw [r1Words_eq]
      have h1 := rs_wordCount_mul_le (w := w) (m := (buildR1Data A S).bits.length) hw1
      have hexp : w * (1 + (28 + wordCount w (buildR1Data A S).bits.length)) =
          29 * w + w * wordCount w (buildR1Data A S).bits.length := by ring
      omega
    have hw30 : 30 * w * L2 ≤ 60 * Cw * S.length := by
      have hw2L : w ≤ 2 * Cw * L := by
        calc w ≤ Cw * (L + 1) := hwU
          _ ≤ Cw * (2 * L) := Nat.mul_le_mul_left Cw (by omega)
          _ = 2 * Cw * L := by ring
      have hLL2 : L * L2 ≤ S.length := by
        have hL_lt : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) L
        have h1 : L * L2 ≤ L * L := Nat.mul_le_mul_left L (Nat.log_le_self 2 L)
        have h2 : L ^ 2 < 2 ^ (2 * (L2 + 1)) := by
          have := Nat.pow_lt_pow_left hL_lt (by omega : 2 ≠ 0)
          rw [← pow_mul, Nat.mul_comm] at this; exact this
        have hL2_8 : L2 ^ 8 ≤ L := (nat_pow8_le_two_pow (by
          have : 64 ≤ K := le_trans (le_max_left 64 _) (le_max_left _ _)
          omega)).trans (Nat.pow_log_le_self 2 (by omega))
        have hexp : 2 * (L2 + 1) ≤ L := by
          have : L2 ^ 2 ≤ L := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)) hL2_8
          nlinarith
        have h3 : L * L ≤ 2 ^ L := by
          have : L * L = L ^ 2 := by ring
          rw [this]; exact (le_of_lt h2).trans (Nat.pow_le_pow_right (by omega) hexp)
        exact h1.trans (h3.trans (Nat.pow_log_le_self 2 (by omega)))
      calc 30 * w * L2 ≤ 30 * (2 * Cw * L) * L2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hw2L)
        _ = 60 * Cw * (L * L2) := by ring
        _ ≤ 60 * Cw * S.length := Nat.mul_le_mul_left _ hLL2
    have hw30R : ((30 * w : ℕ) : ℝ) ≤ (60 * (Cw : ℝ)) * (S.length : ℝ) / (L2 : ℝ) := by
      rw [le_div_iff₀ hL2_pos]; exact_mod_cast hw30
    have hhi_wR : ((w * (1 + r1Words w A S) : ℕ) : ℝ) ≤
        ((buildR1Data A S).bits.length : ℝ) + ((30 * w : ℕ) : ℝ) := by
      have hc := Nat.cast_le (α := ℝ).mpr hhi_w
      rwa [Nat.cast_add] at hc
    have hlo_wR : (S.length : ℝ) * Real.logb 2 (A : ℝ) ≤ ((w * (1 + r1Words w A S) : ℕ) : ℝ) :=
      hlo_b.trans (by exact_mod_cast hlo_w)
    rw [abs_of_nonneg (by linarith)]
    have hN_le : (S.length : ℝ) ≤ (S.length : ℝ) * Real.logb 2 (A : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (S.length : ℝ) by positivity]
    have hbound : (200 + 60 * (Cw : ℝ)) * (S.length : ℝ) / (L2 : ℝ) ≤
        ε * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by
      calc (200 + 60 * (Cw : ℝ)) * (S.length : ℝ) / (L2 : ℝ)
          = ((200 + 60 * (Cw : ℝ)) / (L2 : ℝ)) * (S.length : ℝ) := by ring
        _ ≤ ((40000 + 400 * (Cw : ℝ)) / (L2 : ℝ)) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith) hL2_pos.le)
              hN_le (by positivity) (by positivity)
        _ ≤ ε * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_eps hNlogA_nn
    have hring : 200 * (S.length : ℝ) / (L2 : ℝ) + 60 * (Cw : ℝ) * (S.length : ℝ) / (L2 : ℝ) =
        (200 + 60 * (Cw : ℝ)) * (S.length : ℝ) / (L2 : ℝ) := by ring
    clear * - hhi_wR hhi_b hw30R hbound hring; linarith
  · by_cases hR2 : A ≤ L ^ 4
    · have hreg : rsRegime A S.length = 2 := by
        rw [rsRegime_eq, hr1L]; simp [hnot1, hR1, hR2]
      have hrs : rsWords w A S hS = 1 + r2Words w A S := by rw [rsWords_eq, hreg] ; rfl
      rw [hrs]
      obtain ⟨hlo2, hhi2⟩ := r2_words_uniform hA2 hS hw1 hwU hL64 (by omega) hR2
      change ((w * r2Words w A S : ℕ) : ℝ) ≤ (S.length : ℝ) * Real.logb 2 (A : ℝ) +
        ((30000 + 20 * Cw : ℕ) : ℝ) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) at hhi2
      have hcast30 : ((30000 + 20 * Cw : ℕ) : ℝ) = 30000 + 20 * (Cw : ℝ) := by push_cast; ring
      rw [hcast30] at hhi2
      have hw_split : ((w * (1 + r2Words w A S) : ℕ) : ℝ) =
          (w : ℝ) + ((w * r2Words w A S : ℕ) : ℝ) := by
        have hnat : w * (1 + r2Words w A S) = w + w * r2Words w A S := by ring
        rw [hnat, Nat.cast_add]
      rw [hw_split]
      have hw_le : w * L2 ≤ 2 * Cw * S.length := by
        have hw2L : w ≤ 2 * Cw * L := by
          calc w ≤ Cw * (L + 1) := hwU
            _ ≤ Cw * (2 * L) := Nat.mul_le_mul_left Cw (by omega)
            _ = 2 * Cw * L := by ring
        have hLL2 : L * L2 ≤ S.length := by
          have hL_lt : L < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by omega) L
          have h1 : L * L2 ≤ L * L := Nat.mul_le_mul_left L (Nat.log_le_self 2 L)
          have h2 : L ^ 2 < 2 ^ (2 * (L2 + 1)) := by
            have := Nat.pow_lt_pow_left hL_lt (by omega : 2 ≠ 0)
            rw [← pow_mul, Nat.mul_comm] at this; exact this
          have hL2_8 : L2 ^ 8 ≤ L := (nat_pow8_le_two_pow (by
            have : 64 ≤ K := le_trans (le_max_left 64 _) (le_max_left _ _)
            omega)).trans (Nat.pow_log_le_self 2 (by omega))
          have hexp : 2 * (L2 + 1) ≤ L := by
            have : L2 ^ 2 ≤ L :=
              le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 8)) hL2_8
            nlinarith
          have h3 : L * L ≤ 2 ^ L := by
            have : L * L = L ^ 2 := by ring
            rw [this]; exact (le_of_lt h2).trans (Nat.pow_le_pow_right (by omega) hexp)
          exact h1.trans (h3.trans (Nat.pow_log_le_self 2 (by omega)))
        calc w * L2 ≤ 2 * Cw * L * L2 := Nat.mul_le_mul_right _ hw2L
          _ = 2 * Cw * (L * L2) := by ring
          _ ≤ 2 * Cw * S.length := Nat.mul_le_mul_left _ hLL2
      have hwR : (w : ℝ) ≤ (2 * (Cw : ℝ)) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) := by
        rw [le_div_iff₀ hL2_pos]
        have h1 : (w : ℝ) * (L2 : ℝ) ≤ 2 * (Cw : ℝ) * (S.length : ℝ) := by exact_mod_cast hw_le
        have h2 : 2 * (Cw : ℝ) * (S.length : ℝ) ≤
            2 * (Cw : ℝ) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by
          have : (S.length : ℝ) ≤ (S.length : ℝ) * Real.logb 2 (A : ℝ) := by
            nlinarith [show (0 : ℝ) ≤ (S.length : ℝ) by positivity]
          nlinarith [show (0 : ℝ) ≤ (Cw : ℝ) by positivity]
        linarith
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (w : ℝ) by positivity])]
      have hbound : ((30000 + 22 * (Cw : ℝ)) / (L2 : ℝ)) *
          ((S.length : ℝ) * Real.logb 2 (A : ℝ)) ≤
          ε * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hNlogA_nn
        exact (div_le_div_of_nonneg_right (by linarith) hL2_pos.le).trans hK_eps
      have hring : ((30000 + 20 * (Cw : ℝ)) *
            ((S.length : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ)) +
          2 * (Cw : ℝ) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) / (L2 : ℝ) =
          ((30000 + 22 * (Cw : ℝ)) / (L2 : ℝ)) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by ring
      clear * - hhi2 hwR hbound hring; linarith
    · have hreg : rsRegime A S.length = 3 := by
        rw [rsRegime_eq, hr1L]; simp [hnot1, hR1, hR2]
      have hrs : rsWords w A S hS = 1 + r3Words w A S hS := by rw [rsWords_eq, hreg] ; rfl
      rw [hrs]
      have hL4_lt : Nat.log 2 S.length ^ 4 < A := Nat.lt_of_not_ge hR2
      obtain ⟨hlo3, hhi3⟩ := r3_words_uniform (hS := hS) hL4_lt hAN hw1 hwU hL64
      set LA := Nat.log 2 A; set LA2 := Nat.log 2 LA
      have hcast4 : ((4000 + 200 * Cw : ℕ) : ℝ) = 4000 + 200 * (Cw : ℝ) := by push_cast; ring
      rw [hcast4] at hhi3
      have hLA_ge_4L2 : 4 * L2 ≤ LA := by
        have h1 : 2 ^ (4 * L2) ≤ L ^ 4 := by
          rw [mul_comm, pow_mul]
          exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 4
        have h2 := Nat.log_mono_right (b := 2) (le_trans h1 (le_of_lt (Nat.lt_of_not_ge hR2)))
        rwa [Nat.log_pow (by omega) (4 * L2)] at h2
      have hLA2_ge : M0 + 4 ≤ LA2 := by
        have h1 : 2 ^ (M0 + 4) ≤ K := le_max_right _ _
        have h2 : 2 ^ (M0 + 4) ≤ LA := by omega
        have h3 := Nat.log_mono_right (b := 2) h2
        rwa [Nat.log_pow (by omega) (M0 + 4)] at h3
      have hlogA_ge : (4 * L2 : ℝ) ≤ Real.logb 2 (A : ℝ) := by
        have h1 := nat_log2_le_real_logb (by omega : 1 ≤ A)
        have h2 : (4 * L2 : ℝ) ≤ (LA : ℝ) := by exact_mod_cast hLA_ge_4L2
        linarith
      have h4_LA2 : 4 / (LA2 : ℝ) ≤ ε / 2 := by
        have hLA2_pos : (0 : ℝ) < (LA2 : ℝ) := by
          have : 4 ≤ LA2 := by omega
          positivity
        rw [div_le_div_iff₀ hLA2_pos (by norm_num)]
        have h1 : (40000 + 400 * (Cw : ℝ)) / ε < (M0 : ℝ) := hM0
        have h2 : (M0 : ℝ) + 4 ≤ (LA2 : ℝ) := by exact_mod_cast hLA2_ge
        have h3 : 40000 + 400 * (Cw : ℝ) < (M0 : ℝ) * ε := (div_lt_iff₀ hε).mp h1
        clear * - h2 h3 hε; nlinarith
      have hN_small : ((4000 + 202 * (Cw : ℝ)) * (S.length : ℝ)) ≤
          (ε / 2) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by
        have h1 : (4000 + 202 * (Cw : ℝ)) / (4 * (L2 : ℝ)) ≤ ε / 2 := by
          have h4L2_pos : (0 : ℝ) < 4 * (L2 : ℝ) := by positivity
          rw [div_le_div_iff₀ h4L2_pos (by norm_num)]
          have h2 : (40000 + 400 * (Cw : ℝ)) ≤ ε * (L2 : ℝ) := (div_le_iff₀ hL2_pos).mp hK_eps
          clear * - h2; nlinarith
        calc (4000 + 202 * (Cw : ℝ)) * (S.length : ℝ)
            = ((4000 + 202 * (Cw : ℝ)) / (4 * (L2 : ℝ))) *
                ((S.length : ℝ) * (4 * (L2 : ℝ))) := by field_simp
          _ ≤ (ε / 2) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left hlogA_ge (by positivity))
                (by positivity) (by positivity)
      have hw_le_N : w ≤ 2 * Cw * S.length := by
        calc w ≤ Cw * (L + 1) := hwU
          _ ≤ Cw * (2 * L) := Nat.mul_le_mul_left Cw (by omega)
          _ ≤ Cw * (2 * S.length) := Nat.mul_le_mul_left Cw (by
              have := Nat.log_le_self 2 S.length; omega)
          _ = 2 * Cw * S.length := by ring
      have hw_split : ((w * (1 + r3Words w A S hS) : ℕ) : ℝ) =
          (w : ℝ) + ((w * r3Words w A S hS : ℕ) : ℝ) := by
        have hnat : w * (1 + r3Words w A S hS) = w + w * r3Words w A S hS := by ring
        rw [hnat, Nat.cast_add]
      rw [hw_split]
      have hwR : (w : ℝ) ≤ 2 * (Cw : ℝ) * (S.length : ℝ) := by exact_mod_cast hw_le_N
      have h4term : 4 * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) / (LA2 : ℝ) ≤
          (ε / 2) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by
        calc 4 * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) / (LA2 : ℝ)
            = (4 / (LA2 : ℝ)) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by ring
          _ ≤ (ε / 2) * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) :=
              mul_le_mul_of_nonneg_right h4_LA2 hNlogA_nn
      have h2S : 2 * (S.length : ℝ) ≤ (4000 + 202 * (Cw : ℝ)) * (S.length : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (S.length : ℝ) by positivity]
      have hw0 : (0 : ℝ) ≤ (w : ℝ) := by positivity
      have hNlog0 : (0 : ℝ) ≤ ε * ((S.length : ℝ) * Real.logb 2 (A : ℝ)) := by positivity
      rw [abs_le]
      constructor
      · clear * - hlo3 h2S hN_small hw0 hNlog0; linarith
      · clear * - hhi3 hwR h4term hN_small; linarith

/-- **Lemma 8 (`lem:rankselect`, `main.tex:343-345`, Golynski–Munro–Rao 2006) — Asymptotic Space**:
For any alphabet-size sequence `2 ≤ A n ≤ n`, any string family `S n` of length `n` over
`{0, ..., A n - 1}`, and any word-size sequence `1 ≤ w n ≤ Cw * (Nat.log 2 n + 1)`, the total bit
usage `w n * rsWords (w n) (A n) (S n) (hS n)` satisfies
`w n * rsWords (w n) (A n) (S n) (hS n) - n * log₂ (A n) = o(n * log₂ (A n))`. -/
theorem lem_rankselect_space_isLittleO {A w : ℕ → ℕ} {Cw : ℕ}
    (hA2 : ∀ n, 2 ≤ A n) (hAn : ∀ n, A n ≤ n)
    (hw1 : ∀ n, 1 ≤ w n) (hwU : ∀ n, w n ≤ Cw * (Nat.log 2 n + 1))
    (S : ℕ → List ℕ) (hlen : ∀ n, (S n).length = n) (hS : ∀ n, ∀ v ∈ S n, v < A n) :
    (fun n : ℕ ↦ ((w n * rsWords (w n) (A n) (S n) (hS n) : ℕ) : ℝ) -
        (n : ℝ) * Real.logb 2 (A n : ℝ))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (A n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨N0, hN0⟩ := rs_space_uniform_eps hε Cw
  filter_upwards [eventually_ge_atTop N0] with n hn
  have hbound := hN0 n (A n) (w n) (S n) (hS n) hn (hA2 n) (hAn n) (hlen n) (hw1 n) (hwU n)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by
    have h2 : (2 : ℝ) ≤ (A n : ℝ) := by exact_mod_cast hA2 n
    have : 0 ≤ Real.logb 2 (A n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity)]
  exact hbound

end Papers.arxiv_2311_02427
