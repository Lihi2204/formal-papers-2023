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

public import Papers.arxiv_2311_02427.SmallRankSelect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Medium-Alphabet `B`-ary Wavelet Tree (Lemma 8, Regime 2)

This module formalizes **Regime 2** (`(Nat.log 2 N) ^ (1/8) < A ≤ (Nat.log 2 N) ^ 4`) of
Lemma 8 (`lem:rankselect`, Golynski–Munro–Rao 2006) as a level-concatenated `B`-ary wavelet tree
with branching factor `B = 2 ^ max 1 (Nat.log 2 (max 2 (r1L N)) / 16)`. Each level `ℓ < h` is
stored using Regime 1 (`R1At`), with total height `h ≤ 129` unconditionally for `A ≤ L ^ 4`,
giving worst-case `O(1)` Word-RAM `access`, `rank`, and `select` in `N log₂ A + o(N log₂ A)` bits.
-/

namespace Papers.arxiv_2311_02427

open Cslib.WordRAM

public section

/-! ### Regime 2 Parameters, Prefix/Digit Decomposition, and Level Strings -/

/-- Exponent `k = max 1 (Nat.log 2 (max 2 (r1L N)) / 16)` for branching factor `B = 2 ^ k`. -/
@[expose] def r2Exp (N : ℕ) : ℕ := max 1 (Nat.log 2 (max 2 (r1L N)) / 16)

/-- Branching factor `B = 2 ^ r2Exp N` (`B ≥ 2`, `B ^ 8 ≤ L` for `L ≥ 256`). -/
@[expose] def r2Branch (N : ℕ) : ℕ := 2 ^ r2Exp N

/-- Number of full `B`-ary lower levels `h_big = Nat.log B (A - 1)`. -/
@[expose] def r2HeightBig (A N : ℕ) : ℕ := Nat.log (r2Branch N) (A - 1)

/-- Total wavelet-tree height `h = h_big + 1 ≥ 1`. -/
@[expose] def r2Height (A N : ℕ) : ℕ := r2HeightBig A N + 1

/-- Top-level alphabet size `A₀ = ⌈A / B ^ h_big⌉` (`2 ≤ A₀ ≤ B` for `2 ≤ A`). -/
@[expose] def r2TopAlpha (A N : ℕ) : ℕ :=
  let M := r2Branch N ^ r2HeightBig A N
  (A + M - 1) / M

/-- Alphabet size at level `ℓ`: `A₀` at `ℓ = 0`, `B` at `ℓ ≥ 1`. -/
@[expose] def r2LevelAlpha (A N ℓ : ℕ) : ℕ :=
  if ℓ = 0 then r2TopAlpha A N else r2Branch N

/-- Number of nodes at level `ℓ`: `1` at `ℓ = 0`, `A₀ * B ^ (ℓ - 1)` at `ℓ ≥ 1`. -/
@[expose] def r2NumNodes (A N ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 1 else r2TopAlpha A N * r2Branch N ^ (ℓ - 1)

/-- Power `B ^ (h - ℓ)` used to extract the length-`ℓ` prefix of a symbol `x < A`. -/
@[expose] def r2PowPrefix (A N ℓ : ℕ) : ℕ :=
  r2Branch N ^ (r2Height A N - ℓ)

/-- Length-`ℓ` prefix `x / B ^ (h - ℓ)` of symbol `x` (`0` at `ℓ = 0` for `x < A`). -/
@[expose] def r2Prefix (A N ℓ x : ℕ) : ℕ :=
  x / r2PowPrefix A N ℓ

/-- Digit of symbol `x` at level `ℓ`: `(x / B ^ (h - 1 - ℓ)) % B`. -/
@[expose] def r2Digit (A N ℓ x : ℕ) : ℕ :=
  (x / r2PowPrefix A N (ℓ + 1)) % r2Branch N

/-- Sequence of level-`ℓ` digits belonging to node `p` (symbols with `r2Prefix A N ℓ x = p`). -/
@[expose] def r2NodeSeq (A N : ℕ) (S : List ℕ) (ℓ p : ℕ) : List ℕ :=
  (S.filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ)

/-- Level-`ℓ` concatenated wavelet-tree string `W_ℓ` (length `S.length`). -/
@[expose] def r2LevelString (A N : ℕ) (S : List ℕ) (ℓ : ℕ) : List ℕ :=
  (List.range (r2NumNodes A N ℓ)).flatMap (r2NodeSeq A N S ℓ)

/-- Starting position of node `p` inside `r2LevelString A N S ℓ`. -/
@[expose] def r2NodeStart (A N : ℕ) (S : List ℕ) (ℓ p : ℕ) : ℕ :=
  ((List.range p).map fun q ↦ (r2NodeSeq A N S ℓ q).length).sum

/-! ### Arithmetic & Structural Properties of Regime 2 Parameters -/

theorem two_le_r2Branch (N : ℕ) : 2 ≤ r2Branch N := by
  dsimp only [r2Branch]
  have h : 1 ≤ r2Exp N := le_max_left _ _
  calc 2 = 2 ^ 1 := by rfl
    _ ≤ 2 ^ r2Exp N := Nat.pow_le_pow_right (by omega) h

theorem r2Branch_pow8_le {N : ℕ} (hL : 256 ≤ r1L N) : r2Branch N ^ 8 ≤ r1L N := by
  dsimp only [r2Branch, r2Exp]
  rw [← pow_mul]
  have hmax : max 2 (r1L N) = r1L N := max_eq_right (by omega)
  rw [hmax]
  by_cases h16 : Nat.log 2 (r1L N) < 16
  · have hdiv : Nat.log 2 (r1L N) / 16 = 0 := Nat.div_eq_of_lt h16
    rw [hdiv, max_eq_left (by omega : 0 ≤ 1)]
    omega
  · have hge : 1 ≤ Nat.log 2 (r1L N) / 16 := by omega
    rw [max_eq_right hge]
    have hmul : Nat.log 2 (r1L N) / 16 * 8 ≤ Nat.log 2 (r1L N) := by omega
    calc 2 ^ (Nat.log 2 (r1L N) / 16 * 8)
        ≤ 2 ^ Nat.log 2 (r1L N) := Nat.pow_le_pow_right (by omega) hmul
      _ ≤ r1L N := Nat.pow_log_le_self 2 (by omega)

/-- Unconditional height bound `r2Height A N ≤ 129` whenever `A ≤ (r1L N) ^ 4`. -/
theorem r2Height_le_129 {A N : ℕ} (hA_le : A ≤ r1L N ^ 4) : r2Height A N ≤ 129 := by
  set L := r1L N
  set k := r2Exp N
  set B := r2Branch N
  have hB2 : 2 ≤ B := two_le_r2Branch N
  have hk1 : 1 ≤ k := le_max_left _ _
  have hL1 : 1 ≤ L := le_max_left _ _
  have hlt : A - 1 < B ^ 129 := by
    have hL_lt : L < 2 ^ (Nat.log 2 (max 2 L) + 1) := by
      have h1 : max 2 L < 2 ^ (Nat.log 2 (max 2 L) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (max 2 L)
      have h2 : L ≤ max 2 L := le_max_right _ _
      omega
    have hA_pow : A < 2 ^ (4 * (Nat.log 2 (max 2 L) + 1)) := by
      calc A ≤ L ^ 4 := hA_le
        _ < (2 ^ (Nat.log 2 (max 2 L) + 1)) ^ 4 := Nat.pow_lt_pow_left hL_lt (by omega)
        _ = 2 ^ (4 * (Nat.log 2 (max 2 L) + 1)) := by rw [← pow_mul]; congr 1; ring
    have hexp : 4 * (Nat.log 2 (max 2 L) + 1) ≤ 129 * k := by
      by_cases h16 : Nat.log 2 (max 2 L) < 16
      · omega
      · have hdiv_ge1 : 1 ≤ Nat.log 2 (max 2 L) / 16 := by omega
        have hk_eq : k = Nat.log 2 (max 2 L) / 16 := by
          dsimp only [k, r2Exp]; exact max_eq_right hdiv_ge1
        have hdiv := Nat.div_add_mod (Nat.log 2 (max 2 L)) 16
        have hmod := Nat.mod_lt (Nat.log 2 (max 2 L)) (by omega : 0 < 16)
        omega
    calc A - 1 ≤ A := Nat.sub_le A 1
      _ < 2 ^ (4 * (Nat.log 2 (max 2 L) + 1)) := hA_pow
      _ ≤ 2 ^ (129 * k) := Nat.pow_le_pow_right (by omega) hexp
      _ = B ^ 129 := by dsimp only [B, r2Branch]; rw [← pow_mul, Nat.mul_comm]
  have hlog : r2HeightBig A N < 129 := by
    dsimp only [r2HeightBig]
    by_cases h0 : A - 1 = 0
    · rw [h0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_iff_lt_pow (by omega) h0).mpr hlt
  dsimp only [r2Height]; omega

theorem r2TopAlpha_bounds {A N : ℕ} (hA : 2 ≤ A) :
    2 ≤ r2TopAlpha A N ∧ r2TopAlpha A N ≤ r2Branch N ∧
    A ≤ r2TopAlpha A N * r2Branch N ^ r2HeightBig A N ∧
    r2TopAlpha A N * r2Branch N ^ r2HeightBig A N < 2 * A := by
  set B := r2Branch N
  set hb := r2HeightBig A N
  set M := B ^ hb
  have hB2 : 2 ≤ B := two_le_r2Branch N
  have hM_pos : 1 ≤ M := Nat.one_le_pow hb B (by omega)
  have hM_le : M ≤ A - 1 := Nat.pow_log_le_self B (by omega)
  have hA1_lt : A - 1 < B * M := by
    have h := Nat.lt_pow_succ_log_self (by omega : 1 < B) (A - 1)
    rw [pow_succ, Nat.mul_comm] at h; exact h
  have hA_le_BM : A ≤ B * M := by omega
  have hdiv := Nat.div_add_mod (A + M - 1) M
  have hmod := Nat.mod_lt (A + M - 1) hM_pos
  rw [Nat.mul_comm] at hdiv
  have htop_ge2 : 2 ≤ r2TopAlpha A N := by
    change 2 ≤ (A + M - 1) / M
    apply (Nat.le_div_iff_mul_le hM_pos).mpr
    have : 2 * M = M + M := by ring
    omega
  have htop_leB : r2TopAlpha A N ≤ B := by
    change (A + M - 1) / M ≤ B
    have h1 : A + M - 1 < (B + 1) * M := by
      have : (B + 1) * M = B * M + M := by ring
      omega
    have h2 : (A + M - 1) / M < B + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    omega
  have hprod_ge : A ≤ r2TopAlpha A N * M := by
    change A ≤ ((A + M - 1) / M) * M; omega
  have hprod_lt : r2TopAlpha A N * M < 2 * A := by
    have hle : ((A + M - 1) / M) * M ≤ A + M - 1 := Nat.div_mul_le_self _ _
    change ((A + M - 1) / M) * M < 2 * A; omega
  exact ⟨htop_ge2, htop_leB, hprod_ge, hprod_lt⟩

theorem r2LevelAlpha_bounds {A N ℓ : ℕ} (hA : 2 ≤ A) :
    2 ≤ r2LevelAlpha A N ℓ ∧ r2LevelAlpha A N ℓ ≤ r2Branch N := by
  dsimp only [r2LevelAlpha]
  split_ifs
  · exact ⟨(r2TopAlpha_bounds hA).1, (r2TopAlpha_bounds hA).2.1⟩
  · exact ⟨two_le_r2Branch N, le_rfl⟩

theorem r2NumNodes_lt_two_mul {A N ℓ : ℕ} (hA : 2 ≤ A) (hℓ : ℓ < r2Height A N) :
    r2NumNodes A N ℓ < 2 * A := by
  dsimp only [r2NumNodes]
  split_ifs with h0
  · omega
  · have hle : r2Branch N ^ (ℓ - 1) ≤ r2Branch N ^ r2HeightBig A N :=
      Nat.pow_le_pow_right (by have := two_le_r2Branch N; omega)
        (by dsimp only [r2Height] at hℓ; omega)
    calc r2TopAlpha A N * r2Branch N ^ (ℓ - 1)
        ≤ r2TopAlpha A N * r2Branch N ^ r2HeightBig A N := Nat.mul_le_mul_left _ hle
      _ < 2 * A := (r2TopAlpha_bounds hA).2.2.2

theorem r2Prefix_lt_numNodes {A N ℓ x : ℕ} (hA : 2 ≤ A) (hℓ : ℓ < r2Height A N) (hx : x < A) :
    r2Prefix A N ℓ x < r2NumNodes A N ℓ := by
  set B := r2Branch N; set hb := r2HeightBig A N; set h := r2Height A N
  have hB2 : 2 ≤ B := two_le_r2Branch N
  have htop := r2TopAlpha_bounds (N := N) hA
  dsimp only [r2Prefix, r2PowPrefix, r2NumNodes]
  split_ifs with h0
  · subst h0
    have hlt : x < B ^ h := by
      calc x < A := hx
        _ ≤ r2TopAlpha A N * B ^ hb := htop.2.2.1
        _ ≤ B * B ^ hb := Nat.mul_le_mul_right _ htop.2.1
        _ = B ^ h := by dsimp only [h, r2Height]; rw [pow_succ, Nat.mul_comm]
    rw [Nat.sub_zero, Nat.div_eq_of_lt hlt]; omega
  · apply Nat.div_lt_of_lt_mul
    have hexp : (h - ℓ) + (ℓ - 1) = hb := by
      have hh : h = hb + 1 := rfl
      omega
    calc x < A := hx
      _ ≤ r2TopAlpha A N * B ^ hb := htop.2.2.1
      _ = r2TopAlpha A N * (B ^ (h - ℓ) * B ^ (ℓ - 1)) := by rw [← pow_add, hexp]
      _ = B ^ (h - ℓ) * (r2TopAlpha A N * B ^ (ℓ - 1)) := by ring

theorem r2Digit_lt_levelAlpha {A N ℓ x : ℕ} (hA : 2 ≤ A) (hℓ : ℓ < r2Height A N) (hx : x < A) :
    r2Digit A N ℓ x < r2LevelAlpha A N ℓ := by
  set B := r2Branch N; set hb := r2HeightBig A N
  have hB2 : 2 ≤ B := two_le_r2Branch N
  dsimp only [r2Digit, r2LevelAlpha, r2PowPrefix]
  split_ifs with h0
  · subst h0
    have hexp : r2Height A N - (0 + 1) = hb := by dsimp only [r2Height]; omega
    rw [hexp]
    have hdiv_lt : x / B ^ hb < r2TopAlpha A N := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm]; exact lt_of_lt_of_le hx (r2TopAlpha_bounds hA).2.2.1
    have hmod_eq : (x / B ^ hb) % B = x / B ^ hb :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hdiv_lt (r2TopAlpha_bounds hA).2.1)
    rwa [hmod_eq]
  · exact Nat.mod_lt _ (by omega)

theorem r2Prefix_succ {A N ℓ x : ℕ} (hℓ : ℓ < r2Height A N) :
    r2Prefix A N (ℓ + 1) x = r2Prefix A N ℓ x * r2Branch N + r2Digit A N ℓ x := by
  set B := r2Branch N
  have hB2 : 2 ≤ B := two_le_r2Branch N
  dsimp only [r2Prefix, r2Digit, r2PowPrefix]
  have hpow : B ^ (r2Height A N - ℓ) = B ^ (r2Height A N - (ℓ + 1)) * B := by
    have heq : r2Height A N - ℓ = (r2Height A N - (ℓ + 1)) + 1 := by omega
    rw [heq, pow_succ]
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ B, Nat.div_add_mod]

theorem r2Prefix_zero {A N x : ℕ} (hA : 2 ≤ A) (hx : x < A) : r2Prefix A N 0 x = 0 := by
  have h0 : 0 < r2Height A N := by change 0 < r2HeightBig A N + 1; omega
  have h := r2Prefix_lt_numNodes (N := N) hA h0 hx
  change r2Prefix A N 0 x < 1 at h; omega

theorem r2Prefix_height (A N x : ℕ) : r2Prefix A N (r2Height A N) x = x := by
  simp [r2Prefix, r2PowPrefix]

/-! ### Exact Correctness of Level-Concatenated Wavelet Tree Queries -/

private lemma filter_range_sum_length {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hf : ∀ x ∈ l, f x < M) :
    ((List.range M).map fun p ↦ (l.filter fun x ↦ f x == p).length).sum = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : f a < M := hf a (by simp)
    have has : ∀ x ∈ as, f x < M := fun x hx ↦ hf x (by simp [hx])
    have hstep : ∀ ks : List ℕ,
        (ks.map fun p ↦ ((a :: as).filter fun x ↦ f x == p).length).sum =
          (ks.map fun p ↦ (as.filter fun x ↦ f x == p).length).sum + ks.count (f a) := by
      intro ks; induction ks with
      | nil => simp
      | cons k ks ihk =>
        rw [List.map_cons, List.sum_cons, ihk, List.map_cons, List.sum_cons,
          List.filter_cons, List.count_cons]
        by_cases h : f a = k
        · subst h; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
        · have h1 : (f a == k) = false := beq_false_of_ne h
          have h2 : (k == f a) = false := beq_false_of_ne (Ne.symm h)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    rw [hstep, ih has]
    have hcnt : (List.range M).count (f a) = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    simp [hcnt]

theorem r2LevelString_length {A N : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ x ∈ S, x < A)
    {ℓ : ℕ} (hℓ : ℓ < r2Height A N) :
    (r2LevelString A N S ℓ).length = S.length := by
  dsimp only [r2LevelString]
  rw [List.length_flatMap]
  have h1 : ∀ p, (r2NodeSeq A N S ℓ p).length = (S.filter fun x ↦ r2Prefix A N ℓ x == p).length :=
    fun _ ↦ by simp [r2NodeSeq]
  simp only [h1]
  exact filter_range_sum_length S (r2Prefix A N ℓ) (r2NumNodes A N ℓ)
    fun x hx ↦ r2Prefix_lt_numNodes hA hℓ (hS x hx)

theorem r2LevelString_lt {A N : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ x ∈ S, x < A)
    {ℓ : ℕ} (hℓ : ℓ < r2Height A N) :
    ∀ v ∈ r2LevelString A N S ℓ, v < r2LevelAlpha A N ℓ := by
  intro v hv
  simp only [r2LevelString, r2NodeSeq, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range] at hv
  rcases hv with ⟨_, _, x, ⟨hx, _⟩, rfl⟩
  exact r2Digit_lt_levelAlpha hA hℓ (hS x hx)

/-- Slice identity: inside `W_ℓ`, the sub-list starting at `r2NodeStart A N S ℓ p` of length
`(r2NodeSeq A N S ℓ p).length` equals `r2NodeSeq A N S ℓ p`. -/
theorem r2LevelString_node_slice {A N ℓ p : ℕ} {S : List ℕ} (hp : p < r2NumNodes A N ℓ) :
    let W := r2LevelString A N S ℓ
    let st := r2NodeStart A N S ℓ p
    let ns := r2NodeSeq A N S ℓ p
    st + ns.length ≤ W.length ∧ (W.drop st).take ns.length = ns := by
  intro W st ns
  set M := r2NumNodes A N ℓ
  have hsplit : List.range M =
      List.range p ++ [p] ++ (List.range (M - (p + 1))).map (p + 1 + ·) := by
    rw [← List.range_succ, ← List.range_add]
    congr 1; omega
  have hW : W = (List.range p).flatMap (r2NodeSeq A N S ℓ) ++ ns ++
      ((List.range (M - (p + 1))).map (p + 1 + ·)).flatMap (r2NodeSeq A N S ℓ) := by
    dsimp only [W, r2LevelString, ns]
    rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hpre : ((List.range p).flatMap (r2NodeSeq A N S ℓ)).length = st := by
    rw [List.length_flatMap]; rfl
  rw [hW]
  refine ⟨by simp only [List.length_append, hpre]; omega, ?_⟩
  rw [← hpre, List.append_assoc, List.drop_left, List.take_left]

/-- Prefix-node count: number of elements in `S.take i` routed to node `p` at level `ℓ`. -/
@[expose] def r2PrefixCount (A N ℓ p : ℕ) (S : List ℕ) (i : ℕ) : ℕ :=
  ((S.take i).filter fun x ↦ r2Prefix A N ℓ x == p).length

private lemma filter_take_eq_take_filter {α : Type*} (l : List α) (P : α → Bool) (i : ℕ) :
    (l.filter P).take ((l.take i).filter P).length = (l.take i).filter P := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.filter_cons]
      cases h : P a
      · simp [ih i]
      · simp [ih i]

/-- **Wavelet-tree rank step**: `rank(W_ℓ, d, st + cnt) - rank(W_ℓ, d, st)` advances `r2PrefixCount`
from level `ℓ`, node `p` to level `ℓ + 1`, node `p * B + d`. -/
theorem r2_rank_step {A N ℓ p d i : ℕ} {S : List ℕ} (_hA : 2 ≤ A) (hℓ : ℓ < r2Height A N)
    (hp : p < r2NumNodes A N ℓ) (hd : d < r2Branch N) :
    let W := r2LevelString A N S ℓ
    let st := r2NodeStart A N S ℓ p
    let cnt := r2PrefixCount A N ℓ p S i
    strRank W d (st + cnt) - strRank W d st =
      r2PrefixCount A N (ℓ + 1) (p * r2Branch N + d) S i := by
  intro W st cnt
  have hcnt_le : cnt ≤ (r2NodeSeq A N S ℓ p).length := by
    dsimp only [cnt, r2PrefixCount, r2NodeSeq]
    rw [List.length_map]
    conv_rhs => rw [← List.take_append_drop i S, List.filter_append, List.length_append]
    omega
  have hslice := r2LevelString_node_slice (A := A) (N := N) (S := S) hp
  rw [strRank_add_take_drop, Nat.add_sub_cancel_left]
  have htake : (W.drop st).take cnt = ((r2NodeSeq A N S ℓ p).take cnt) := by
    have h1 := congrArg (List.take cnt) hslice.2
    rw [List.take_take, Nat.min_eq_left hcnt_le] at h1
    exact h1
  rw [htake]
  have hns : (r2NodeSeq A N S ℓ p).take cnt =
      ((S.take i).filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ) := by
    dsimp only [r2NodeSeq, cnt, r2PrefixCount]
    rw [← List.map_take, filter_take_eq_take_filter]
  rw [hns]
  have hcnt_eq : ∀ l : List ℕ,
      ((l.filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ)).count d =
        (l.filter fun x ↦ r2Prefix A N (ℓ + 1) x == p * r2Branch N + d).length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.filter_cons, List.filter_cons]
      have hsucc := r2Prefix_succ (A := A) (N := N) (x := a) hℓ
      have hdig_lt : r2Digit A N ℓ a < r2Branch N :=
        Nat.mod_lt _ (by have := two_le_r2Branch N; omega)
      by_cases hp_a : r2Prefix A N ℓ a = p
      · simp only [hp_a, beq_self_eq_true, ↓reduceIte, List.map_cons, List.count_cons, ih]
        by_cases hd_a : r2Digit A N ℓ a = d
        · have hnext : r2Prefix A N (ℓ + 1) a = p * r2Branch N + d := by rw [hsucc, hp_a, hd_a]
          simp only [hd_a, hnext, beq_self_eq_true, ↓reduceIte, List.length_cons]
        · have hnext : r2Prefix A N (ℓ + 1) a ≠ p * r2Branch N + d := by
            rw [hsucc, hp_a]; omega
          simp only [beq_false_of_ne hd_a, beq_false_of_ne hnext, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero]
      · have hnext : r2Prefix A N (ℓ + 1) a ≠ p * r2Branch N + d := by
          rw [hsucc]
          intro heq
          have hq : r2Prefix A N ℓ a = p := by
            have h1 := congrArg (· / r2Branch N) heq
            rw [Nat.mul_comm _ (r2Branch N), Nat.mul_add_div (by have := two_le_r2Branch N; omega),
              Nat.div_eq_of_lt hdig_lt, Nat.add_zero,
              Nat.mul_comm p (r2Branch N), Nat.mul_add_div (by have := two_le_r2Branch N; omega),
              Nat.div_eq_of_lt hd, Nat.add_zero] at h1
            exact h1
          exact hp_a hq
        simp only [beq_false_of_ne hp_a, beq_false_of_ne hnext, Bool.false_eq_true, ↓reduceIte, ih]
  exact hcnt_eq (S.take i)

/-- **Wavelet-tree access step**: `W_ℓ[st + pos]` equals `r2Digit A N ℓ S[i]`. -/
theorem r2_access_step {A N ℓ i : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ x ∈ S, x < A)
    (hℓ : ℓ < r2Height A N) (hi : i < S.length) :
    let W := r2LevelString A N S ℓ
    let p := r2Prefix A N ℓ (S[i]'hi)
    let st := r2NodeStart A N S ℓ p
    let pos := r2PrefixCount A N ℓ p S i
    ∃ h : st + pos < W.length, W[st + pos]'h = r2Digit A N ℓ (S[i]'hi) := by
  intro W p st pos
  have hp : p < r2NumNodes A N ℓ := r2Prefix_lt_numNodes hA hℓ (hS _ (List.getElem_mem hi))
  have hslice := r2LevelString_node_slice (A := A) (N := N) (S := S) hp
  have hsplit : S = S.take i ++ [S[i]'hi] ++ S.drop (i + 1) := by
    have h1 := (List.take_append_drop i S).symm
    rw [List.drop_eq_getElem_cons hi] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1
  have hns_split : r2NodeSeq A N S ℓ p =
      ((S.take i).filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ) ++
      [r2Digit A N ℓ (S[i]'hi)] ++
      ((S.drop (i + 1)).filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ) := by
    dsimp only [r2NodeSeq]
    conv_lhs => rw [hsplit]
    simp only [List.filter_append, List.map_append, List.filter_cons, List.filter_nil]
    have hself : (r2Prefix A N ℓ (S[i]'hi) == p) = true := beq_self_eq_true p
    rw [hself]; rfl
  have hpos_lt : pos < (r2NodeSeq A N S ℓ p).length := by
    rw [hns_split]; simp [pos, r2PrefixCount]
  have hlt : st + pos < W.length := by
    have h1 : st + (r2NodeSeq A N S ℓ p).length ≤ W.length := hslice.1
    omega
  refine ⟨hlt, ?_⟩
  have hget1 : ((W.drop st).take (r2NodeSeq A N S ℓ p).length)[pos]'(by
      rw [hslice.2]; exact hpos_lt) = (r2NodeSeq A N S ℓ p)[pos]'hpos_lt := by
    congr 1; exact hslice.2
  simp only [List.getElem_take, List.getElem_drop] at hget1
  rw [hget1]
  have hget2 : (r2NodeSeq A N S ℓ p)[pos]'hpos_lt = r2Digit A N ℓ (S[i]'hi) := by
    have hpre_len : (((S.take i).filter fun x ↦ r2Prefix A N ℓ x == p).map
        (r2Digit A N ℓ)).length = pos := by simp [pos, r2PrefixCount]
    have hlen_lt : pos < ((((S.take i).filter fun x ↦ r2Prefix A N ℓ x == p).map
        (r2Digit A N ℓ)) ++ [r2Digit A N ℓ (S[i]'hi)]).length := by simp [hpre_len]
    have heq : (r2NodeSeq A N S ℓ p)[pos]'hpos_lt =
        ((((S.take i).filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ)) ++
          [r2Digit A N ℓ (S[i]'hi)] ++
          ((S.drop (i + 1)).filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ))[pos]'(by
            rw [← hns_split]; exact hpos_lt) := by congr 1
    rw [heq, List.getElem_append_left hlen_lt, List.getElem_append_right (by omega)]
    simp [hpre_len]
  exact hget2

/-- **Wavelet-tree select step**: going up from level `ℓ + 1` to level `ℓ`,
`strSelect W_ℓ d (strRank W_ℓ d st + pos_{ℓ+1}) - st = pos_ℓ`. -/
theorem r2_select_step {A N ℓ c k : ℕ} {S : List ℕ} (hA : 2 ≤ A) (hS : ∀ x ∈ S, x < A)
    (hℓ : ℓ < r2Height A N) (hc : c < A) (hk : k < S.count c) :
    let W := r2LevelString A N S ℓ
    let p := r2Prefix A N ℓ c
    let d := r2Digit A N ℓ c
    let st := r2NodeStart A N S ℓ p
    let i := strSelect S c k
    let posNext := r2PrefixCount A N (ℓ + 1) (p * r2Branch N + d) S i
    let posCur := r2PrefixCount A N ℓ p S i
    strRank W d st + posNext < W.count d ∧
    strSelect W d (strRank W d st + posNext) = st + posCur := by
  intro W p d st i posNext posCur
  have hi : i < S.length := strSelect_lt hk
  have hSi : S[i]'hi = c := strSelect_getElem hk
  have hp : p < r2NumNodes A N ℓ := r2Prefix_lt_numNodes hA hℓ hc
  have hd : d < r2Branch N := Nat.mod_lt _ (by have := two_le_r2Branch N; omega)
  obtain ⟨hlt0, hget0⟩ := r2_access_step (N := N) hA hS hℓ hi
  have hlt : st + posCur < W.length := by simpa [W, st, posCur, p, hSi] using hlt0
  have hget : W[st + posCur]'hlt = d := by simpa [W, st, posCur, p, d, hSi] using hget0
  have hrk_step := r2_rank_step (A := A) (N := N) (S := S) (i := i) hA hℓ hp hd
  have hrk_mono : strRank W d st ≤ strRank W d (st + posCur) := strRank_mono W d (by omega)
  have hrk_eq : strRank W d (st + posCur) = strRank W d st + posNext := by
    dsimp only [W, p, d, st, posNext, posCur] at hrk_step hrk_mono ⊢; omega
  have hcnt : strRank W d st + posNext < W.count d := by
    rw [← hrk_eq]
    have h1 : strRank W d (st + posCur + 1) ≤ W.count d := strRank_le_count W d _
    have h2 : strRank W d (st + posCur + 1) = strRank W d (st + posCur) + 1 := by
      rw [strRank_add_take_drop]
      have hdrop : (W.drop (st + posCur)).take 1 = [W[st + posCur]'hlt] := by
        rw [List.drop_eq_getElem_cons hlt]; rfl
      rw [hdrop, hget]; simp
    omega
  exact ⟨hcnt, strSelect_eq_of_rank_and_get hlt hget hrk_eq⟩

/-! ### Word-RAM Layout for Regime 2 (`R2At`, `packR2Mem`) -/

/-- Starting word address of level `ℓ`'s `R1At` block inside an `R2At` layout. -/
@[expose] def r2R1Addr (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) : ℕ :=
  let N := S.length
  let h := r2Height A N
  addr + 5 + 3 * h + 1 +
    ((List.range ℓ).map fun j ↦ r1Words w (r2LevelAlpha A N j) (r2LevelString A N S j)).sum

/-- Starting word address of level `ℓ`'s `nodeStart` table inside an `R2At` layout. -/
@[expose] def r2NSAddr (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) : ℕ :=
  let N := S.length
  let h := r2Height A N
  r2R1Addr addr w A S h +
    ((List.range ℓ).map fun j ↦ r2NumNodes A N j).sum

/-- Total words occupied by a packed Regime 2 wavelet tree. -/
@[expose] def r2Words (w A : ℕ) (S : List ℕ) : ℕ :=
  r2NSAddr 0 w A S (r2Height A S.length)

/-- Total bit budget accounting for Regime 2 (`∑_ℓ r1Bits + w * (header + nodeStart)`). -/
@[expose] def r2Bits (w A : ℕ) (S : List ℕ) : ℕ :=
  let N := S.length
  let h := r2Height A N
  ((List.range h).map fun ℓ ↦
    (buildR1Data (r2LevelAlpha A N ℓ) (r2LevelString A N S ℓ)).bits.length).sum +
  w * (5 + 3 * h + 1 + 28 * h + ((List.range h).map fun ℓ ↦ r2NumNodes A N ℓ).sum)

/-- Memory layout predicate for a Regime 2 `B`-ary wavelet tree at word address `addr`. -/
@[expose] def R2At (addr w A : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : Prop :=
  let N := S.length
  let B := r2Branch N
  let h := r2Height A N
  mem (addr + 0) = B ∧
  mem (addr + 1) = h ∧
  mem (addr + 2) = addr + 5 ∧
  mem (addr + 3) = addr + 5 + h ∧
  mem (addr + 4) = addr + 5 + 2 * h ∧
  (∀ ℓ < h, mem (addr + 5 + ℓ) = r2R1Addr addr w A S ℓ) ∧
  (∀ ℓ < h, mem (addr + 5 + h + ℓ) = r2NSAddr addr w A S ℓ) ∧
  (∀ ℓ ≤ h, mem (addr + 5 + 2 * h + ℓ) = r2PowPrefix A N ℓ) ∧
  (∀ ℓ < h, ∀ p < r2NumNodes A N ℓ,
    mem (r2NSAddr addr w A S ℓ + p) = r2NodeStart A N S ℓ p) ∧
  (∀ ℓ < h, R1At (r2R1Addr addr w A S ℓ) w (r2LevelAlpha A N ℓ) (r2LevelString A N S ℓ) mem)

theorem r2R1Addr_shift (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) :
    r2R1Addr addr w A S ℓ = addr + r2R1Addr 0 w A S ℓ := by
  dsimp only [r2R1Addr]; omega

theorem r2NSAddr_shift (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) :
    r2NSAddr addr w A S ℓ = addr + r2NSAddr 0 w A S ℓ := by
  dsimp only [r2NSAddr]; rw [r2R1Addr_shift]; omega

theorem r2R1Addr_succ (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) :
    r2R1Addr addr w A S (ℓ + 1) =
      r2R1Addr addr w A S ℓ +
        r1Words w (r2LevelAlpha A S.length ℓ) (r2LevelString A S.length S ℓ) := by
  dsimp only [r2R1Addr]
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  omega

theorem r2NSAddr_succ (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) :
    r2NSAddr addr w A S (ℓ + 1) = r2NSAddr addr w A S ℓ + r2NumNodes A S.length ℓ := by
  dsimp only [r2NSAddr]
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  omega

theorem r2R1Addr_mono (addr w A : ℕ) (S : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    r2R1Addr addr w A S i ≤ r2R1Addr addr w A S j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [r2R1Addr_succ]; omega

theorem r2NSAddr_mono (addr w A : ℕ) (S : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    r2NSAddr addr w A S i ≤ r2NSAddr addr w A S j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [r2NSAddr_succ]; omega

/-- Pack levels `0 .. k - 1` of `R1At` sequentially into memory. -/
private def packR2Levels (addr w A : ℕ) (S : List ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, mem => mem
  | k + 1, mem =>
    packR1Mem (r2R1Addr addr w A S k) w (r2LevelAlpha A S.length k) (r2LevelString A S.length S k)
      (packR2Levels addr w A S k mem)

private lemma packR2Levels_outside (addr w A : ℕ) (S : List ℕ) (k a : ℕ) (mem : ℕ → ℕ)
    (hout : a < r2R1Addr addr w A S 0 ∨ r2R1Addr addr w A S k ≤ a) :
    packR2Levels addr w A S k mem a = mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [packR2Levels]
    have h0 := r2R1Addr_mono addr w A S (Nat.zero_le k)
    have h1 := r2R1Addr_succ addr w A S k
    rw [packR1Mem_eq_of_outside _ _ (by omega)]
    exact ih (by omega)

private lemma packR2Levels_spec (addr w A : ℕ) (S : List ℕ) (k : ℕ) (mem : ℕ → ℕ) :
    ∀ ℓ < k, R1At (r2R1Addr addr w A S ℓ) w (r2LevelAlpha A S.length ℓ)
      (r2LevelString A S.length S ℓ) (packR2Levels addr w A S k mem) := by
  induction k with
  | zero => intro ℓ hℓ; omega
  | succ k ih =>
    intro ℓ hℓ
    dsimp only [packR2Levels]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hℓ) with hlt | rfl
    · apply r1At_of_eq_on (ih ℓ hlt)
      intro a ha1 ha2
      have hle : r2R1Addr addr w A S (ℓ + 1) ≤ r2R1Addr addr w A S k :=
        r2R1Addr_mono addr w A S hlt
      have hsucc := r2R1Addr_succ addr w A S ℓ
      exact packR1Mem_eq_of_outside _ _ (Or.inl (by omega))
    · exact packR1Mem_spec _ _

/-- Explicit memory packer placing a Regime 2 wavelet tree into `[addr, addr + r2Words w A S)`. -/
def packR2Mem (addr w A : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let N := S.length
  let B := r2Branch N
  let h := r2Height A N
  let memR1 := packR2Levels addr w A S h mem
  let nsBase := r2R1Addr addr w A S h
  fun a ↦
    if a = addr + 0 then B
    else if a = addr + 1 then h
    else if a = addr + 2 then addr + 5
    else if a = addr + 3 then addr + 5 + h
    else if a = addr + 4 then addr + 5 + 2 * h
    else if addr + 5 ≤ a ∧ a < addr + 5 + h then r2R1Addr addr w A S (a - (addr + 5))
    else if addr + 5 + h ≤ a ∧ a < addr + 5 + 2 * h then
      r2NSAddr addr w A S (a - (addr + 5 + h))
    else if addr + 5 + 2 * h ≤ a ∧ a ≤ addr + 5 + 3 * h then
      r2PowPrefix A N (a - (addr + 5 + 2 * h))
    else if nsBase ≤ a ∧ a < r2NSAddr addr w A S h then
      let ℓ := ((List.range h).find? fun j ↦
        decide (r2NSAddr addr w A S j ≤ a ∧ a < r2NSAddr addr w A S (j + 1))).getD 0
      r2NodeStart A N S ℓ (a - r2NSAddr addr w A S ℓ)
    else memR1 a

private lemma find_r2NS_unique {addr w A : ℕ} {S : List ℕ} {ℓ p : ℕ}
    (hℓ : ℓ < r2Height A S.length) (hp : p < r2NumNodes A S.length ℓ) :
    ((List.range (r2Height A S.length)).find? fun j ↦
      decide (r2NSAddr addr w A S j ≤ r2NSAddr addr w A S ℓ + p ∧
        r2NSAddr addr w A S ℓ + p < r2NSAddr addr w A S (j + 1))) = some ℓ := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨?_, List.range ℓ, (List.range (r2Height A S.length - (ℓ + 1))).map (ℓ + 1 + ·), ?_, ?_⟩
  · simp only [decide_eq_true_eq, r2NSAddr_succ]; omega
  · rw [← List.singleton_append, ← List.append_assoc, ← List.range_succ, ← List.range_add]
    congr 1; omega
  · intro j hj
    rw [List.mem_range] at hj
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    intro ⟨_, hlt⟩
    have h2 := r2NSAddr_mono addr w A S (show j + 1 ≤ ℓ from hj)
    omega

theorem packR2Mem_spec {addr w A : ℕ} (S : List ℕ) (mem : ℕ → ℕ) :
    R2At addr w A S (packR2Mem addr w A S mem) := by
  have hR10 : r2R1Addr addr w A S 0 = addr + 5 + 3 * r2Height A S.length + 1 := by
    simp [r2R1Addr]
  have hns0 : r2NSAddr addr w A S 0 = r2R1Addr addr w A S (r2Height A S.length) := by
    simp [r2NSAddr]
  have hle_ns : addr + 5 + 3 * r2Height A S.length + 1 ≤
      r2R1Addr addr w A S (r2Height A S.length) := by
    rw [← hR10]; exact r2R1Addr_mono addr w A S (Nat.zero_le _)
  dsimp only [R2At, packR2Mem]
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    have hc1 : addr + 5 + ℓ ≠ addr + 0 := by omega
    have hc2 : addr + 5 + ℓ ≠ addr + 1 := by omega
    have hc3 : addr + 5 + ℓ ≠ addr + 2 := by omega
    have hc4 : addr + 5 + ℓ ≠ addr + 3 := by omega
    have hc5 : addr + 5 + ℓ ≠ addr + 4 := by omega
    have hc6 : addr + 5 ≤ addr + 5 + ℓ ∧
        addr + 5 + ℓ < addr + 5 + r2Height A S.length := by omega
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro ℓ hℓ
    have hc1 : addr + 5 + r2Height A S.length + ℓ ≠ addr + 0 := by omega
    have hc2 : addr + 5 + r2Height A S.length + ℓ ≠ addr + 1 := by omega
    have hc3 : addr + 5 + r2Height A S.length + ℓ ≠ addr + 2 := by omega
    have hc4 : addr + 5 + r2Height A S.length + ℓ ≠ addr + 3 := by omega
    have hc5 : addr + 5 + r2Height A S.length + ℓ ≠ addr + 4 := by omega
    have hc6 : ¬ (addr + 5 ≤ addr + 5 + r2Height A S.length + ℓ ∧
        addr + 5 + r2Height A S.length + ℓ < addr + 5 + r2Height A S.length) := by omega
    have hc7 : addr + 5 + r2Height A S.length ≤ addr + 5 + r2Height A S.length + ℓ ∧
        addr + 5 + r2Height A S.length + ℓ < addr + 5 + 2 * r2Height A S.length := by omega
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  · intro ℓ hℓ
    have hc1 : addr + 5 + 2 * r2Height A S.length + ℓ ≠ addr + 0 := by omega
    have hc2 : addr + 5 + 2 * r2Height A S.length + ℓ ≠ addr + 1 := by omega
    have hc3 : addr + 5 + 2 * r2Height A S.length + ℓ ≠ addr + 2 := by omega
    have hc4 : addr + 5 + 2 * r2Height A S.length + ℓ ≠ addr + 3 := by omega
    have hc5 : addr + 5 + 2 * r2Height A S.length + ℓ ≠ addr + 4 := by omega
    have hc6 : ¬ (addr + 5 ≤ addr + 5 + 2 * r2Height A S.length + ℓ ∧
        addr + 5 + 2 * r2Height A S.length + ℓ < addr + 5 + r2Height A S.length) := by omega
    have hc7 : ¬ (addr + 5 + r2Height A S.length ≤ addr + 5 + 2 * r2Height A S.length + ℓ ∧
        addr + 5 + 2 * r2Height A S.length + ℓ < addr + 5 + 2 * r2Height A S.length) := by omega
    have hc8 : addr + 5 + 2 * r2Height A S.length ≤ addr + 5 + 2 * r2Height A S.length + ℓ ∧
        addr + 5 + 2 * r2Height A S.length + ℓ ≤ addr + 5 + 3 * r2Height A S.length := by omega
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · intro ℓ hℓ p hp
    have hge : r2R1Addr addr w A S (r2Height A S.length) ≤ r2NSAddr addr w A S ℓ + p := by
      have := r2NSAddr_mono addr w A S (Nat.zero_le ℓ); rw [hns0] at this; omega
    have hlt : r2NSAddr addr w A S ℓ + p < r2NSAddr addr w A S (r2Height A S.length) := by
      have h1 := r2NSAddr_succ addr w A S ℓ
      have h2 := r2NSAddr_mono addr w A S (show ℓ + 1 ≤ r2Height A S.length from hℓ)
      omega
    have hfind := find_r2NS_unique (addr := addr) (w := w) (A := A) (S := S) hℓ hp
    have hc1 : r2NSAddr addr w A S ℓ + p ≠ addr + 0 := by omega
    have hc2 : r2NSAddr addr w A S ℓ + p ≠ addr + 1 := by omega
    have hc3 : r2NSAddr addr w A S ℓ + p ≠ addr + 2 := by omega
    have hc4 : r2NSAddr addr w A S ℓ + p ≠ addr + 3 := by omega
    have hc5 : r2NSAddr addr w A S ℓ + p ≠ addr + 4 := by omega
    have hc6 : ¬ (addr + 5 ≤ r2NSAddr addr w A S ℓ + p ∧
        r2NSAddr addr w A S ℓ + p < addr + 5 + r2Height A S.length) := by omega
    have hc7 : ¬ (addr + 5 + r2Height A S.length ≤ r2NSAddr addr w A S ℓ + p ∧
        r2NSAddr addr w A S ℓ + p < addr + 5 + 2 * r2Height A S.length) := by omega
    have hc8 : ¬ (addr + 5 + 2 * r2Height A S.length ≤ r2NSAddr addr w A S ℓ + p ∧
        r2NSAddr addr w A S ℓ + p ≤ addr + 5 + 3 * r2Height A S.length) := by omega
    have hc9 : r2R1Addr addr w A S (r2Height A S.length) ≤ r2NSAddr addr w A S ℓ + p ∧
        r2NSAddr addr w A S ℓ + p < r2NSAddr addr w A S (r2Height A S.length) := ⟨hge, hlt⟩
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, and_self, ↓reduceIte, hfind,
      Option.getD_some, Nat.add_sub_cancel_left]
  · intro ℓ hℓ
    apply r1At_of_eq_on (packR2Levels_spec addr w A S (r2Height A S.length) mem ℓ hℓ)
    intro a ha1 ha2
    have hlo : addr + 5 + 3 * r2Height A S.length + 1 ≤ a := by
      have := r2R1Addr_mono addr w A S (Nat.zero_le ℓ); rw [hR10] at this; omega
    have hhi : a < r2R1Addr addr w A S (r2Height A S.length) := by
      have h1 := r2R1Addr_succ addr w A S ℓ
      have h2 := r2R1Addr_mono addr w A S (show ℓ + 1 ≤ r2Height A S.length from hℓ)
      omega
    have hc1 : a ≠ addr + 0 := by omega
    have hc2 : a ≠ addr + 1 := by omega
    have hc3 : a ≠ addr + 2 := by omega
    have hc4 : a ≠ addr + 3 := by omega
    have hc5 : a ≠ addr + 4 := by omega
    have hc6 : ¬ (addr + 5 ≤ a ∧ a < addr + 5 + r2Height A S.length) := by omega
    have hc7 : ¬ (addr + 5 + r2Height A S.length ≤ a ∧
        a < addr + 5 + 2 * r2Height A S.length) := by omega
    have hc8 : ¬ (addr + 5 + 2 * r2Height A S.length ≤ a ∧
        a ≤ addr + 5 + 3 * r2Height A S.length) := by omega
    have hc9 : ¬ (r2R1Addr addr w A S (r2Height A S.length) ≤ a ∧
        a < r2NSAddr addr w A S (r2Height A S.length)) := by omega
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, ↓reduceIte]

theorem r2At_of_eq_on {addr w A : ℕ} {S : List ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : R2At addr w A S mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + r2Words w A S → mem₂ a = mem₁ a) :
    R2At addr w A S mem₂ := by
  have hshift : addr + r2Words w A S = r2NSAddr addr w A S (r2Height A S.length) := by
    dsimp only [r2Words]; exact (r2NSAddr_shift addr w A S _).symm
  have hR10 : r2R1Addr addr w A S 0 = addr + 5 + 3 * r2Height A S.length + 1 := by
    simp [r2R1Addr]
  have hns0 : r2NSAddr addr w A S 0 = r2R1Addr addr w A S (r2Height A S.length) := by
    simp [r2NSAddr]
  have hle_tot : addr + 5 + 3 * r2Height A S.length + 1 ≤ addr + r2Words w A S := by
    rw [hshift]
    have h1 := r2R1Addr_mono addr w A S (Nat.zero_le (r2Height A S.length))
    have h2 := r2NSAddr_mono addr w A S (Nat.zero_le (r2Height A S.length))
    omega
  rcases h with ⟨m0, m1, m2, m3, m4, mR1A, mNSA, mPow, mNS, mR1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact m0
  · rw [heq _ (by omega) (by omega)]; exact m1
  · rw [heq _ (by omega) (by omega)]; exact m2
  · rw [heq _ (by omega) (by omega)]; exact m3
  · rw [heq _ (by omega) (by omega)]; exact m4
  · intro ℓ hℓ; rw [heq _ (by omega) (by omega)]; exact mR1A ℓ hℓ
  · intro ℓ hℓ; rw [heq _ (by omega) (by omega)]; exact mNSA ℓ hℓ
  · intro ℓ hℓ; rw [heq _ (by omega) (by omega)]; exact mPow ℓ hℓ
  · intro ℓ hℓ p hp
    have h1 := r2NSAddr_mono addr w A S (Nat.zero_le ℓ)
    have h2 := r2NSAddr_succ addr w A S ℓ
    have h3 := r2NSAddr_mono addr w A S (show ℓ + 1 ≤ r2Height A S.length from hℓ)
    have h4 := r2R1Addr_mono addr w A S (Nat.zero_le (r2Height A S.length))
    rw [heq _ (by omega) (by omega)]; exact mNS ℓ hℓ p hp
  · intro ℓ hℓ
    apply r1At_of_eq_on (mR1 ℓ hℓ)
    intro a ha1 ha2
    have h1 := r2R1Addr_mono addr w A S (Nat.zero_le ℓ)
    have h2 := r2R1Addr_succ addr w A S ℓ
    have h3 := r2R1Addr_mono addr w A S (show ℓ + 1 ≤ r2Height A S.length from hℓ)
    have h4 := r2NSAddr_mono addr w A S (Nat.zero_le (r2Height A S.length))
    exact heq a (by omega) (by omega)

theorem packR2Mem_eq_of_outside {addr w A a : ℕ} (S : List ℕ) (mem : ℕ → ℕ)
    (hout : a < addr ∨ addr + r2Words w A S ≤ a) :
    packR2Mem addr w A S mem a = mem a := by
  have hshift : addr + r2Words w A S = r2NSAddr addr w A S (r2Height A S.length) := by
    dsimp only [r2Words]; exact (r2NSAddr_shift addr w A S _).symm
  have hR10 : r2R1Addr addr w A S 0 = addr + 5 + 3 * r2Height A S.length + 1 := by
    simp [r2R1Addr]
  have hns0 : r2NSAddr addr w A S 0 = r2R1Addr addr w A S (r2Height A S.length) := by
    simp [r2NSAddr]
  have hle1 : addr + 5 + 3 * r2Height A S.length + 1 ≤
      r2R1Addr addr w A S (r2Height A S.length) := by
    rw [← hR10]; exact r2R1Addr_mono addr w A S (Nat.zero_le _)
  have hle2 : r2R1Addr addr w A S (r2Height A S.length) ≤
      r2NSAddr addr w A S (r2Height A S.length) := by
    rw [← hns0]; exact r2NSAddr_mono addr w A S (Nat.zero_le _)
  dsimp only [packR2Mem]
  have hc1 : a ≠ addr + 0 := by omega
  have hc2 : a ≠ addr + 1 := by omega
  have hc3 : a ≠ addr + 2 := by omega
  have hc4 : a ≠ addr + 3 := by omega
  have hc5 : a ≠ addr + 4 := by omega
  have hc6 : ¬ (addr + 5 ≤ a ∧ a < addr + 5 + r2Height A S.length) := by omega
  have hc7 : ¬ (addr + 5 + r2Height A S.length ≤ a ∧
      a < addr + 5 + 2 * r2Height A S.length) := by omega
  have hc8 : ¬ (addr + 5 + 2 * r2Height A S.length ≤ a ∧
      a ≤ addr + 5 + 3 * r2Height A S.length) := by omega
  have hc9 : ¬ (r2R1Addr addr w A S (r2Height A S.length) ≤ a ∧
      a < r2NSAddr addr w A S (r2Height A S.length)) := by omega
  simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, ↓reduceIte]
  exact packR2Levels_outside addr w A S (r2Height A S.length) a mem (by omega)

/-- Word-count upper bound: `w * r2Words w A S ≤ r2Bits w A S + w * r2Height A S.length`. -/
theorem r2Words_mul_le (w A : ℕ) (S : List ℕ) (hw : 1 ≤ w) :
    w * r2Words w A S ≤ r2Bits w A S + w * r2Height A S.length := by
  have hwc : ∀ m, w * wordCount w m ≤ m + w := by
    intro m; rw [wordCount_eq]
    have hdiv := Nat.div_mul_le_self (m + w - 1) w
    rw [Nat.mul_comm] at hdiv; omega
  have hsum : w * ((List.range (r2Height A S.length)).map fun ℓ ↦
      r1Words w (r2LevelAlpha A S.length ℓ) (r2LevelString A S.length S ℓ)).sum ≤
      ((List.range (r2Height A S.length)).map fun ℓ ↦
        (buildR1Data (r2LevelAlpha A S.length ℓ)
          (r2LevelString A S.length S ℓ)).bits.length).sum +
      w * (28 * r2Height A S.length) + w * r2Height A S.length := by
    have hgen : ∀ l : List ℕ, w * (l.map fun ℓ ↦
        r1Words w (r2LevelAlpha A S.length ℓ) (r2LevelString A S.length S ℓ)).sum ≤
        (l.map fun ℓ ↦
          (buildR1Data (r2LevelAlpha A S.length ℓ)
            (r2LevelString A S.length S ℓ)).bits.length).sum +
        w * (28 * l.length) + w * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, r1Words_eq]
        have h1 := hwc (buildR1Data (r2LevelAlpha A S.length a)
          (r2LevelString A S.length S a)).bits.length
        have h2 : w * (28 + wordCount w (buildR1Data (r2LevelAlpha A S.length a)
            (r2LevelString A S.length S a)).bits.length +
            (as.map fun ℓ ↦ 28 + wordCount w (buildR1Data (r2LevelAlpha A S.length ℓ)
              (r2LevelString A S.length S ℓ)).bits.length).sum) =
            w * 28 + w * wordCount w (buildR1Data (r2LevelAlpha A S.length a)
              (r2LevelString A S.length S a)).bits.length +
            w * (as.map fun ℓ ↦ r1Words w (r2LevelAlpha A S.length ℓ)
              (r2LevelString A S.length S ℓ)).sum := by
          simp only [r1Words_eq]; ring
        have h3 : w * (28 * (as.length + 1)) + w * (as.length + 1) =
            w * 28 + w + (w * (28 * as.length) + w * as.length) := by ring
        omega
    simpa using hgen (List.range (r2Height A S.length))
  dsimp only [r2Words, r2NSAddr, r2R1Addr, r2Bits]
  have hexp : w * (0 + 5 + 3 * r2Height A S.length + 1 +
      ((List.range (r2Height A S.length)).map fun j ↦
        r1Words w (r2LevelAlpha A S.length j) (r2LevelString A S.length S j)).sum +
      ((List.range (r2Height A S.length)).map fun j ↦ r2NumNodes A S.length j).sum) =
      w * (5 + 3 * r2Height A S.length + 1 +
        ((List.range (r2Height A S.length)).map fun j ↦ r2NumNodes A S.length j).sum) +
      w * ((List.range (r2Height A S.length)).map fun j ↦
        r1Words w (r2LevelAlpha A S.length j) (r2LevelString A S.length S j)).sum := by ring
  have hexp2 : w * (5 + 3 * r2Height A S.length + 1 + 28 * r2Height A S.length +
      ((List.range (r2Height A S.length)).map fun ℓ ↦ r2NumNodes A S.length ℓ).sum) =
      w * (5 + 3 * r2Height A S.length + 1 +
        ((List.range (r2Height A S.length)).map fun ℓ ↦ r2NumNodes A S.length ℓ).sum) +
      w * (28 * r2Height A S.length) := by ring
  omega

/-! ### Semantic Characterization Equations for Regime 2 Parameters -/

theorem r2Height_eq (A N : ℕ) : r2Height A N = r2HeightBig A N + 1 := rfl

theorem r2LevelAlpha_eq (A N ℓ : ℕ) :
    r2LevelAlpha A N ℓ = if ℓ = 0 then r2TopAlpha A N else r2Branch N := rfl

theorem r2NumNodes_eq (A N ℓ : ℕ) :
    r2NumNodes A N ℓ = if ℓ = 0 then 1 else r2TopAlpha A N * r2Branch N ^ (ℓ - 1) := rfl

theorem r2PowPrefix_eq (A N ℓ : ℕ) :
    r2PowPrefix A N ℓ = r2Branch N ^ (r2Height A N - ℓ) := rfl

theorem r2NodeSeq_eq (A N : ℕ) (S : List ℕ) (ℓ p : ℕ) :
    r2NodeSeq A N S ℓ p = (S.filter fun x ↦ r2Prefix A N ℓ x == p).map (r2Digit A N ℓ) := rfl

theorem r2PrefixCount_eq (A N ℓ p : ℕ) (S : List ℕ) (i : ℕ) :
    r2PrefixCount A N ℓ p S i = ((S.take i).filter fun x ↦ r2Prefix A N ℓ x == p).length := rfl

theorem r2R1Addr_eq (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) :
    r2R1Addr addr w A S ℓ =
      addr + 5 + 3 * r2Height A S.length + 1 +
        ((List.range ℓ).map fun j ↦
          r1Words w (r2LevelAlpha A S.length j) (r2LevelString A S.length S j)).sum := rfl

theorem r2R1Addr_zero (addr w A : ℕ) (S : List ℕ) :
    r2R1Addr addr w A S 0 = addr + 5 + 3 * r2Height A S.length + 1 := by
  simp [r2R1Addr]

theorem r2NSAddr_eq (addr w A : ℕ) (S : List ℕ) (ℓ : ℕ) :
    r2NSAddr addr w A S ℓ =
      r2R1Addr addr w A S (r2Height A S.length) +
        ((List.range ℓ).map fun j ↦ r2NumNodes A S.length j).sum := rfl

theorem r2NSAddr_zero (addr w A : ℕ) (S : List ℕ) :
    r2NSAddr addr w A S 0 = r2R1Addr addr w A S (r2Height A S.length) := by
  simp [r2NSAddr]

theorem r2Words_eq (w A : ℕ) (S : List ℕ) :
    r2Words w A S = r2NSAddr 0 w A S (r2Height A S.length) := rfl

theorem r2Bits_eq (w A : ℕ) (S : List ℕ) :
    r2Bits w A S =
      ((List.range (r2Height A S.length)).map fun ℓ ↦
        (buildR1Data (r2LevelAlpha A S.length ℓ) (r2LevelString A S.length S ℓ)).bits.length).sum +
      w * (5 + 3 * r2Height A S.length + 1 + 28 * r2Height A S.length +
        ((List.range (r2Height A S.length)).map fun ℓ ↦ r2NumNodes A S.length ℓ).sum) := rfl

end

end Papers.arxiv_2311_02427
