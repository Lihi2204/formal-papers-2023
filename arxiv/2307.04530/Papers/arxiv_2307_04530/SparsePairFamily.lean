module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04530.StaircaseGames
public import PaperLib.Computability.KolmogorovComplexity.TotalComplexity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Pair Family and Exact Game-Regime Bounds

This module formalizes two ingredients used in Section 3 of Nikolay Vereshchagin's
*"On information content in certain objects"* (`arXiv:2307.04530v1`) to reduce Theorems 2, 3, and
5 to the staircase game winning criteria (Lemmas 1 and 2):

1. The primitive recursive sparse pair family $S = \{(\mathrm{sparseFirst}\,d\,m\,k,
   \mathrm{sparseFirst}\,d\,m\,k + \mathrm{sparseOffset}\,k)\}$ with separation at least
   $3d + 3$ (hence $\ge d$) between all coordinates of distinct pairs, prescribed residue modulo 3
   on the first component, and infinitely many occurrences of every offset $c$.
2. Exact arithmetic bounds verifying the hypotheses of Lemma 1 and Lemma 2 in the `n ≡ 2 (mod 3)`,
   `e = 6` regime (`redGame6_bounds`) and the `n ≡ 1 (mod 3)`, `e = 7` regimes
   (`diagGame7_bounds`, `redGame7_bounds`).

## Main declarations

* `sparseOffset`, `primrec_sparseOffset`, `exists_ge_sparseOffset_eq`: Cantor-unpaired offset
  sequence enumerating every natural number `c` infinitely often.
* `sparseFirst`, `sparsePair`, `primrec_sparseFirst`, `primrec_sparsePair`, `sparseFirst_ge`,
  `sparseFirst_mod_three`, `sparseFirst_step_sep`, `sparseFirst_strictMono`, `sparsePair_sep`,
  `exists_sparsePair_eq_of_ge`, `sparseFirst_infinite_of_offset`: primitive recursive sparse pair
  enumeration `S` with separation and infinitude guarantees.
* `redGame6_bounds`, `diagGame7_bounds`, `redGame7_bounds`: exact arithmetic verifications of the
  Lemma 1 and Lemma 2 game-budget inequalities.

## Source correspondence

* Sparse pair family $S$: Section 3, proof of Theorem 2 (`main-eng.tex`, lines 343–356).
* Parameter regime bounds for Lemma 1: Section 3, `main-eng.tex`, lines 459–468.
* Parameter regime bounds for Lemma 2: Section 3, `main-eng.tex`, lines 608–615.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04530

/-! ### Sparse Pair Family -/

/-- Offset sequence `c_k = k.unpair.1`, in which every natural number `c` appears infinitely
often. -/
def sparseOffset (k : ℕ) : ℕ :=
  k.unpair.1

/-- Definitional characterization of `sparseOffset`. -/
theorem sparseOffset_def (k : ℕ) : sparseOffset k = k.unpair.1 := by
  rfl

/-- Evaluating `sparseOffset` on `Nat.pair c N` recovers `c`. -/
@[simp, grind =]
theorem sparseOffset_pair (c N : ℕ) : sparseOffset (Nat.pair c N) = c := by
  rw [sparseOffset_def, Nat.unpair_pair]

/-- The offset sequence `sparseOffset` is primitive recursive. -/
theorem primrec_sparseOffset : Primrec sparseOffset :=
  Primrec.fst.comp Primrec.unpair

/-- For every offset `c` and threshold `N`, there exists an index `k ≥ N` with
`sparseOffset k = c`. -/
theorem exists_ge_sparseOffset_eq (c N : ℕ) : ∃ k ≥ N, sparseOffset k = c :=
  ⟨Nat.pair c N, Nat.right_le_pair c N, sparseOffset_pair c N⟩

/-- First coordinate `n_k` of the `k`-th sparse pair with separation parameter `d` and residue
`mod3`, starting at `3 * d + 30 + mod3` and increasing by `3 * (sparseOffset k + d + 1)` at each
step. -/
def sparseFirst (d mod3 : ℕ) : ℕ → ℕ
  | 0 => 3 * d + 30 + mod3
  | k + 1 => sparseFirst d mod3 k + 3 * (sparseOffset k + d + 1)

/-- Base value of `sparseFirst` at index `0`. -/
@[simp, grind =]
theorem sparseFirst_zero (d mod3 : ℕ) : sparseFirst d mod3 0 = 3 * d + 30 + mod3 := by
  rfl

/-- Recursive step of `sparseFirst` at index `k + 1`. -/
@[simp, grind =]
theorem sparseFirst_succ (d mod3 k : ℕ) :
    sparseFirst d mod3 (k + 1) = sparseFirst d mod3 k + 3 * (sparseOffset k + d + 1) := by
  rfl

/-- Definitional characterization of `sparseFirst` via `Nat.rec`. -/
theorem sparseFirst_def (d mod3 k : ℕ) :
    sparseFirst d mod3 k =
      Nat.rec (3 * d + 30 + mod3) (fun m acc ↦ acc + 3 * (sparseOffset m + d + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sparseFirst_succ, ih]

/-- The `k`-th pair `(n_k, c_k)` in the sparse family, representing `(n_k, n_k + c_k)`. -/
def sparsePair (d mod3 k : ℕ) : ℕ × ℕ :=
  (sparseFirst d mod3 k, sparseOffset k)

/-- Definitional characterization of `sparsePair`. -/
theorem sparsePair_def (d mod3 k : ℕ) :
    sparsePair d mod3 k = (sparseFirst d mod3 k, sparseOffset k) := by
  rfl

/-- First projection of `sparsePair d mod3 k`. -/
@[simp, grind =]
theorem sparsePair_fst (d mod3 k : ℕ) : (sparsePair d mod3 k).1 = sparseFirst d mod3 k := by
  rfl

/-- Second projection of `sparsePair d mod3 k`. -/
@[simp, grind =]
theorem sparsePair_snd (d mod3 k : ℕ) : (sparsePair d mod3 k).2 = sparseOffset k := by
  rfl

/-- For fixed `d` and `mod3`, the first-coordinate sequence `sparseFirst d mod3` is primitive
recursive. -/
theorem primrec_sparseFirst (d mod3 : ℕ) : Primrec (sparseFirst d mod3) := by
  have hstep : Primrec₂ (fun (m acc : ℕ) ↦ acc + 3 * (sparseOffset m + d + 1)) :=
    Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp (Primrec.const 3)
        (Primrec.succ.comp
          (Primrec.nat_add.comp (primrec_sparseOffset.comp Primrec.fst) (Primrec.const d))))
  exact (Primrec.nat_rec₁ (3 * d + 30 + mod3) hstep).of_eq fun k ↦
    (sparseFirst_def d mod3 k).symm

/-- For fixed `d` and `mod3`, the pair enumeration `sparsePair d mod3` is primitive recursive. -/
theorem primrec_sparsePair (d mod3 : ℕ) : Primrec (sparsePair d mod3) :=
  Primrec.pair (primrec_sparseFirst d mod3) primrec_sparseOffset

/-- Every entry `sparseFirst d mod3 k` is at least `3 * d + 30 + mod3`. -/
theorem sparseFirst_ge (d mod3 k : ℕ) : 3 * d + 30 + mod3 ≤ sparseFirst d mod3 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sparseFirst_succ]
    omega

/-- When `mod3 < 3`, every entry `sparseFirst d mod3 k` satisfies `sparseFirst d mod3 k % 3 =
mod3`. -/
theorem sparseFirst_mod_three (d mod3 k : ℕ) (hmod : mod3 < 3) :
    sparseFirst d mod3 k % 3 = mod3 := by
  induction k with
  | zero =>
    rw [sparseFirst_zero]
    omega
  | succ k ih =>
    rw [sparseFirst_succ]
    omega

/-- One-step separation bound: `sparseFirst d mod3 (k + 1)` exceeds
`sparseFirst d mod3 k + sparseOffset k` by at least `3 * d + 3`. -/
theorem sparseFirst_step_sep (d mod3 k : ℕ) :
    sparseFirst d mod3 k + sparseOffset k + 3 * d + 3 ≤ sparseFirst d mod3 (k + 1) := by
  rw [sparseFirst_succ]
  omega

/-- The sequence `sparseFirst d mod3` is strictly increasing. -/
theorem sparseFirst_strictMono (d mod3 : ℕ) : StrictMono (sparseFirst d mod3) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [sparseFirst_succ]
  omega

/-- Separation between distinct sparse pairs: for `k₁ < k₂`, `sparseFirst d mod3 k₂` exceeds
`sparseFirst d mod3 k₁ + sparseOffset k₁` by at least `d` (hence both first components and
second components `n + c` of distinct pairs differ by at least `d`). -/
theorem sparsePair_sep (d mod3 : ℕ) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    sparseFirst d mod3 k₁ + sparseOffset k₁ + d ≤ sparseFirst d mod3 k₂ := by
  have hstep := sparseFirst_step_sep d mod3 k₁
  have hmono : sparseFirst d mod3 (k₁ + 1) ≤ sparseFirst d mod3 k₂ :=
    (sparseFirst_strictMono d mod3).monotone hk
  omega

/-- For every offset `c` and index bound `N`, there is `k ≥ N` whose sparse pair has offset
`c`. -/
theorem exists_sparsePair_eq_of_ge (d mod3 c N : ℕ) :
    ∃ k ≥ N, sparsePair d mod3 k = (sparseFirst d mod3 k, c) := by
  obtain ⟨k, hkN, hkc⟩ := exists_ge_sparseOffset_eq c N
  exact ⟨k, hkN, by rw [sparsePair_def, hkc]⟩

/-- For every `d`, `mod3`, and `c`, infinitely many first coordinates `n` occur with offset `c`
in the sparse pair family. -/
theorem sparseFirst_infinite_of_offset (d mod3 c : ℕ) :
    {n : ℕ | ∃ k, sparseFirst d mod3 k = n ∧ sparseOffset k = c}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
  obtain ⟨k, hkN, hkc⟩ := exists_ge_sparseOffset_eq c (a + 1)
  have hid : k ≤ sparseFirst d mod3 k := (sparseFirst_strictMono d mod3).id_le k
  exact ⟨sparseFirst d mod3 k, ⟨k, rfl, hkc⟩, by omega⟩

/-! ### Exact Arithmetic Bounds for Lemma 1 and Lemma 2 Regimes -/

/-- Exact arithmetic verification of the Lemma 1 parameter bounds in the
`10 ≤ n`, `n % 3 = 2`, `e = 6` regime (`s = (n - 5) / 3`, `f = 2 ^ c`). -/
theorem redGame6_bounds (n c : ℕ) (hn : 10 ≤ n) (hmod : n % 3 = 2) :
    let s : ℕ := (n - 5) / 3
    let r : ℕ := 2 ^ (n + c)
    let p : ℕ := 2 ^ s
    let f : ℕ := 2 ^ c
    let mv : ℕ := 2 ^ (n - 6) + 2 ^ (n - 6)
    let mh : ℕ := 2 ^ (n + c - 6) + 2 ^ (n + c - 6)
    let kv : ℕ := 2 ^ (n - 1) - 2 ^ (n - 1 - 6)
    let kh : ℕ := 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 6)
    0 < f ∧
    (kh : ℝ) / f - mv ≥ Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) ∧
    (kv : ℝ) - mv - (mh : ℝ) / f ≥ 2 * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) ∧
    ((n : ℝ) - 5) / 3 = (s : ℝ) ∧
    2 ^ s - 1 ≤ p := by
  intro s r p f mv mh kv kh
  have hs3 : 3 * s = n - 5 := by
    dsimp [s]
    omega
  have h11 : 11 ≤ n := by omega
  have hf_pos : 0 < f := Nat.pow_pos (by decide : 0 < 2)
  have hf_real_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
  have hf_ne : (f : ℝ) ≠ 0 := hf_real_pos.ne'
  let A : ℝ := (2 : ℝ) ^ (n - 7)
  have hmv_nat : mv = 4 * 2 ^ (n - 7) := by
    have h1 : n - 6 = (n - 7) + 1 := by omega
    dsimp [mv]
    rw [h1, pow_succ]
    ring
  have hmh_nat : mh = 4 * 2 ^ (n - 7) * 2 ^ c := by
    have h1 : n + c - 6 = (n - 7) + 1 + c := by omega
    dsimp [mh]
    rw [h1, pow_add, pow_succ]
    ring
  have hkv_nat : kv = 63 * 2 ^ (n - 7) := by
    have h2 : n - 1 - 6 = n - 7 := by omega
    have h1 : n - 1 = (n - 7) + 6 := by omega
    dsimp [kv]
    rw [h2, h1, pow_add]
    omega
  have hkh_nat : kh = 63 * (2 ^ (n - 7) * 2 ^ c) := by
    have h2 : n + c - 1 - 6 = (n - 7) + c := by omega
    have h1 : n + c - 1 = (n - 7) + c + 6 := by omega
    dsimp [kh]
    rw [h2, h1, pow_add, pow_add]
    omega
  have hrp_nat : r * p ^ 3 = 512 * (2 ^ (n - 7)) ^ 2 * 2 ^ c := by
    have hpow : n + c + s * 3 = 2 * (n - 7) + 9 + c := by omega
    have hsq : 2 ^ (2 * (n - 7)) = (2 ^ (n - 7)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    dsimp [r, p]
    rw [← pow_mul, ← pow_add, hpow, pow_add, pow_add, hsq]
    ring
  have hmv_real : (mv : ℝ) = 4 * A := by
    rw [hmv_nat]
    push_cast [A]
    rfl
  have hmh_real : (mh : ℝ) = 4 * A * (f : ℝ) := by
    rw [hmh_nat]
    push_cast [A, f]
    rfl
  have hkv_real : (kv : ℝ) = 63 * A := by
    rw [hkv_nat]
    push_cast [A]
    rfl
  have hkh_real : (kh : ℝ) = 63 * A * (f : ℝ) := by
    rw [hkh_nat]
    push_cast [A, f]
    ring
  have hrpf_real : (r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ) = 512 * A ^ 2 := by
    have hrp_real : (r : ℝ) * (p : ℝ) ^ 3 = 512 * A ^ 2 * (f : ℝ) := by
      dsimp [A, f]
      exact_mod_cast hrp_nat
    rw [hrp_real, mul_div_cancel_right₀ _ hf_ne]
  have hsqrt_le : Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) ≤ 24 * A := by
    rw [hrpf_real, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg A]
  have hkh_ge : (kh : ℝ) / (f : ℝ) - (mv : ℝ) ≥
      Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) := by
    rw [hkh_real, mul_div_cancel_right₀ _ hf_ne, hmv_real]
    linarith
  have hkv_ge : (kv : ℝ) - (mv : ℝ) - (mh : ℝ) / (f : ℝ) ≥
      2 * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) := by
    rw [hkv_real, hmv_real, hmh_real, mul_div_cancel_right₀ _ hf_ne]
    linarith
  have hs_real : ((n : ℝ) - 5) / 3 = (s : ℝ) := by
    have hn5 : (5 : ℕ) ≤ n := by omega
    have hcast : (n : ℝ) - 5 = 3 * (s : ℝ) := by
      have h' : ((n - 5 : ℕ) : ℝ) = ((3 * s : ℕ) : ℝ) := congrArg Nat.cast hs3.symm
      rw [Nat.cast_sub hn5, Nat.cast_mul] at h'
      simpa using h'
    linarith
  exact ⟨hf_pos, hkh_ge, hkv_ge, hs_real, Nat.sub_le _ _⟩

/-- Exact arithmetic verification of the Lemma 2 diagonal-game parameter bounds in
the `13 ≤ n`, `n % 3 = 1`, `e = 7` regime (`s = (n - 7) / 3`, `f = 2 ^ (c + 1)`). -/
theorem diagGame7_bounds (n c : ℕ) (hn : 13 ≤ n) (hmod : n % 3 = 1) :
    let s : ℕ := (n - 7) / 3
    let r : ℕ := 2 ^ (n + c)
    let p : ℕ := 2 ^ s
    let f : ℕ := 2 ^ (c + 1)
    let mv : ℕ := 2 ^ (n - 7) + 2 ^ (n - 7)
    let mh : ℕ := 2 ^ (n + c - 7) + 2 ^ (n + c - 7)
    let kh : ℕ := 3 * 2 ^ (n + c - 4)
    let kd : ℕ := 78 * 2 ^ (n - 8)
    1 < f ∧
    (kh : ℝ) / f - mv ≥ Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) ∧
    (kd : ℝ) - 2 * mv - 2 * (mh : ℝ) / f ≥ 4 * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) ∧
    kh + kd ≤ 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7) ∧
    kd ≤ 2 ^ (n - 1) - 2 ^ (n - 1 - 7) ∧
    ((n : ℝ) - 7) / 3 = (s : ℝ) ∧
    2 ^ s - 1 ≤ p := by
  intro s r p f mv mh kh kd
  have hs3 : 3 * s = n - 7 := by
    dsimp [s]
    omega
  have hf_gt : 1 < f := one_lt_pow₀ (by decide : (1 : ℕ) < 2) (Nat.succ_ne_zero c)
  have hf_real_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hf_gt
  have hf_ne : (f : ℝ) ≠ 0 := hf_real_pos.ne'
  let B : ℝ := (2 : ℝ) ^ (n - 8)
  have hmv_nat : mv = 4 * 2 ^ (n - 8) := by
    have h1 : n - 7 = (n - 8) + 1 := by omega
    dsimp [mv]
    rw [h1, pow_succ]
    ring
  have hmh_nat : mh = 4 * 2 ^ (n - 8) * 2 ^ c := by
    have h1 : n + c - 7 = (n - 8) + 1 + c := by omega
    dsimp [mh]
    rw [h1, pow_add, pow_succ]
    ring
  have hkh_nat : kh = 48 * 2 ^ (n - 8) * 2 ^ c := by
    have h1 : n + c - 4 = (n - 8) + 4 + c := by omega
    dsimp [kh]
    rw [h1, pow_add, pow_add]
    ring
  have hbud_h_nat : 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7) = 127 * 2 ^ (n - 8) * 2 ^ c := by
    have h2 : n + c - 1 - 7 = (n - 8) + c := by omega
    have h1 : n + c - 1 = (n - 8) + c + 7 := by omega
    rw [h2, h1, pow_add, pow_add]
    set x := 2 ^ (n - 8) * 2 ^ c
    have h128 : 2 ^ (n - 8) * 2 ^ c * 2 ^ 7 = 128 * x := by dsimp [x]; ring
    have h127 : 127 * 2 ^ (n - 8) * 2 ^ c = 127 * x := by dsimp [x]; ring
    rw [h128, h127]
    omega
  have hbud_v_nat : 2 ^ (n - 1) - 2 ^ (n - 1 - 7) = 127 * 2 ^ (n - 8) := by
    have h2 : n - 1 - 7 = n - 8 := by omega
    have h1 : n - 1 = (n - 8) + 7 := by omega
    rw [h2, h1, pow_add]
    omega
  have hrp_nat : r * p ^ 3 = (16 * 2 ^ (n - 8)) ^ 2 * 2 ^ (c + 1) := by
    have hpow : n + c + s * 3 = 2 * (n - 8) + 8 + (c + 1) := by omega
    have hsq : 2 ^ (2 * (n - 8)) = (2 ^ (n - 8)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    dsimp [r, p]
    rw [← pow_mul, ← pow_add, hpow, pow_add, pow_add, hsq]
    ring
  have hf_real : (f : ℝ) = 2 * (2 : ℝ) ^ c := by
    dsimp [f]
    rw [pow_succ']
    push_cast
    rfl
  have hmv_real : (mv : ℝ) = 4 * B := by
    rw [hmv_nat]
    push_cast [B]
    rfl
  have hmh_real : (mh : ℝ) = 2 * B * (f : ℝ) := by
    rw [hmh_nat]
    push_cast [B]
    rw [hf_real]
    ring
  have hkh_real : (kh : ℝ) = 24 * B * (f : ℝ) := by
    rw [hkh_nat]
    push_cast [B]
    rw [hf_real]
    ring
  have hkd_real : (kd : ℝ) = 78 * B := by
    dsimp [kd]
    push_cast [B]
    rfl
  have hsqrt_eq : Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) = 16 * B := by
    have hrp_real : (r : ℝ) * (p : ℝ) ^ 3 = (16 * B) ^ 2 * (f : ℝ) := by
      dsimp [B, f]
      exact_mod_cast hrp_nat
    rw [hrp_real, mul_div_cancel_right₀ _ hf_ne]
    exact Real.sqrt_sq (by positivity)
  have hkh_ge : (kh : ℝ) / (f : ℝ) - (mv : ℝ) ≥
      Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) := by
    rw [hkh_real, mul_div_cancel_right₀ _ hf_ne, hmv_real, hsqrt_eq]
    linarith
  have hkd_ge : (kd : ℝ) - 2 * (mv : ℝ) - 2 * (mh : ℝ) / (f : ℝ) ≥
      4 * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) := by
    rw [hkd_real, hmv_real, hmh_real, hsqrt_eq]
    field_simp
    linarith
  have hkhd_le : kh + kd ≤ 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7) := by
    rw [hkh_nat, hbud_h_nat]
    have hc_pow : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    dsimp [kd]
    nlinarith
  have hkd_le : kd ≤ 2 ^ (n - 1) - 2 ^ (n - 1 - 7) := by
    rw [hbud_v_nat]
    dsimp [kd]
    omega
  have hs_real : ((n : ℝ) - 7) / 3 = (s : ℝ) := by
    have hn7 : (7 : ℕ) ≤ n := by omega
    have hcast : (n : ℝ) - 7 = 3 * (s : ℝ) := by
      have h' : ((n - 7 : ℕ) : ℝ) = ((3 * s : ℕ) : ℝ) := congrArg Nat.cast hs3.symm
      rw [Nat.cast_sub hn7, Nat.cast_mul] at h'
      simpa using h'
    linarith
  exact ⟨hf_gt, hkh_ge, hkd_ge, hkhd_le, hkd_le, hs_real, Nat.sub_le _ _⟩

/-- Exact arithmetic verification of the Lemma 1 parameter bounds in the
`13 ≤ n`, `1 ≤ c`, `n % 3 = 1`, `e = 7` regime (`s = (n - 7) / 3`, `f = 2 ^ c`). -/
theorem redGame7_bounds (n c : ℕ) (hn : 13 ≤ n) (hc : 1 ≤ c) (hmod : n % 3 = 1) :
    let s : ℕ := (n - 7) / 3
    let r : ℕ := 2 ^ (n + c)
    let p : ℕ := 2 ^ s
    let f : ℕ := 2 ^ c
    let mv : ℕ := 2 ^ (n - 7) + 2 ^ (n - 7)
    let mh : ℕ := 2 ^ (n + c - 7) + 2 ^ (n + c - 7)
    let kv : ℕ := 2 ^ (n - 1) - 2 ^ (n - 1 - 7)
    let kh : ℕ := 2 ^ (n + c - 1) - 2 ^ (n + c - 1 - 7)
    0 < f ∧
    (kh : ℝ) / f - mv ≥ Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) ∧
    (kv : ℝ) - mv - (mh : ℝ) / f ≥ 2 * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / f) ∧
    ((n : ℝ) - 7) / 3 = (s : ℝ) ∧
    2 ^ s - 1 ≤ p := by
  intro s r p f mv mh kv kh
  have hs3 : 3 * s = n - 7 := by
    dsimp [s]
    omega
  have hf_gt : 1 < f := one_lt_pow₀ (by decide : (1 : ℕ) < 2) (by omega)
  have hf_pos : 0 < f := lt_trans Nat.zero_lt_one hf_gt
  have hf_real_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
  have hf_ne : (f : ℝ) ≠ 0 := hf_real_pos.ne'
  let B : ℝ := (2 : ℝ) ^ (n - 8)
  have hmv_nat : mv = 4 * 2 ^ (n - 8) := by
    have h1 : n - 7 = (n - 8) + 1 := by omega
    dsimp [mv]
    rw [h1, pow_succ]
    ring
  have hmh_nat : mh = 4 * 2 ^ (n - 8) * 2 ^ c := by
    have h1 : n + c - 7 = (n - 8) + 1 + c := by omega
    dsimp [mh]
    rw [h1, pow_add, pow_succ]
    ring
  have hkv_nat : kv = 127 * 2 ^ (n - 8) := by
    have h2 : n - 1 - 7 = n - 8 := by omega
    have h1 : n - 1 = (n - 8) + 7 := by omega
    dsimp [kv]
    rw [h2, h1, pow_add]
    omega
  have hkh_nat : kh = 127 * (2 ^ (n - 8) * 2 ^ c) := by
    have h2 : n + c - 1 - 7 = (n - 8) + c := by omega
    have h1 : n + c - 1 = (n - 8) + c + 7 := by omega
    dsimp [kh]
    rw [h2, h1, pow_add, pow_add]
    omega
  have hrp_nat : r * p ^ 3 = 512 * (2 ^ (n - 8)) ^ 2 * 2 ^ c := by
    have hpow : n + c + s * 3 = 2 * (n - 8) + 9 + c := by omega
    have hsq : 2 ^ (2 * (n - 8)) = (2 ^ (n - 8)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    dsimp [r, p]
    rw [← pow_mul, ← pow_add, hpow, pow_add, pow_add, hsq]
    ring
  have hmv_real : (mv : ℝ) = 4 * B := by
    rw [hmv_nat]
    push_cast [B]
    rfl
  have hmh_real : (mh : ℝ) = 4 * B * (f : ℝ) := by
    rw [hmh_nat]
    push_cast [B, f]
    rfl
  have hkv_real : (kv : ℝ) = 127 * B := by
    rw [hkv_nat]
    push_cast [B]
    rfl
  have hkh_real : (kh : ℝ) = 127 * B * (f : ℝ) := by
    rw [hkh_nat]
    push_cast [B, f]
    ring
  have hrpf_real : (r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ) = 512 * B ^ 2 := by
    have hrp_real : (r : ℝ) * (p : ℝ) ^ 3 = 512 * B ^ 2 * (f : ℝ) := by
      dsimp [B, f]
      exact_mod_cast hrp_nat
    rw [hrp_real, mul_div_cancel_right₀ _ hf_ne]
  have hsqrt_le : Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) ≤ 24 * B := by
    rw [hrpf_real, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg B]
  have hkh_ge : (kh : ℝ) / (f : ℝ) - (mv : ℝ) ≥
      Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) := by
    rw [hkh_real, mul_div_cancel_right₀ _ hf_ne, hmv_real]
    linarith
  have hkv_ge : (kv : ℝ) - (mv : ℝ) - (mh : ℝ) / (f : ℝ) ≥
      2 * Real.sqrt ((r : ℝ) * (p : ℝ) ^ 3 / (f : ℝ)) := by
    rw [hkv_real, hmv_real, hmh_real, mul_div_cancel_right₀ _ hf_ne]
    linarith
  have hs_real : ((n : ℝ) - 7) / 3 = (s : ℝ) := by
    have hn7 : (7 : ℕ) ≤ n := by omega
    have hcast : (n : ℝ) - 7 = 3 * (s : ℝ) := by
      have h' : ((n - 7 : ℕ) : ℝ) = ((3 * s : ℕ) : ℝ) := congrArg Nat.cast hs3.symm
      rw [Nat.cast_sub hn7, Nat.cast_mul] at h'
      simpa using h'
    linarith
  exact ⟨hf_pos, hkh_ge, hkv_ge, hs_real, Nat.sub_le _ _⟩

end Papers.arxiv_2307_04530
