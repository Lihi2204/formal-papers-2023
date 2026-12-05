module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20257.Construction
public import Papers.arxiv_2310_20257.TrigPoly

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sub-Block Index-Shift Decomposition and Dyadic Cutoff Scale

This module formalizes the Erdős–Fortet trigonometric combination identity, the sub-block
index-shift error `E_{i,m}`, the slowly fluctuating defect decomposition (together with a
counterexample refuting the missing factor `2` in `\label{many_terms_2}`), and the dyadic
resonant cutoff exponent `h_i` in Section 4 of Christoph Aistleitner, Lorenz Frühwirth, and Joscha
Prochno, *Diophantine conditions in the law of the iterated logarithm for lacunary systems*
(`arXiv:2310.20257`, `LiL_Lacunary.tex`, lines 541–601).

## Main declarations

* `Papers.arxiv_2310_20257.erdosFortet_identity`: exact Erdős–Fortet trigonometric combination
  identity (`\label{erd-fort-2}`).
* `Papers.arxiv_2310_20257.subBlockShiftError`,
  `Papers.arxiv_2310_20257.sum_subBlock_dyadicCosinePoly_eq_double_sum`,
  `Papers.arxiv_2310_20257.sum_subBlock_dyadicCosinePoly_eq_shift`,
  `Papers.arxiv_2310_20257.abs_subBlockShiftError_le_mul_sub_one`,
  `Papers.arxiv_2310_20257.abs_subBlockShiftError_le`,
  `Papers.arxiv_2310_20257.abs_sum_subBlockShiftError_le`: sub-block index-shift error
  `E_{i,m}(x)`
  and uniform bounds `|E_{i,m}(x)| ≤ d (d - 1) ≤ d^2` and `|∑_{m=1}^{M(i)} E_{i,m}(x)| ≤ d^2 i`.
* `Papers.arxiv_2310_20257.slowCosWeight`, `Papers.arxiv_2310_20257.slowSinWeight`,
  `Papers.arxiv_2310_20257.sum_block_subBlockIndex_eq_sum_subBlock`,
  `Papers.arxiv_2310_20257.sum_block_dyadicCosinePoly_nu_decomp`,
  `Papers.arxiv_2310_20257.not_sum_block_dyadicCosinePoly_nu_decomp_without_two`: slowly varying
  defect weights, the exact repaired block decomposition with factor `2`, and a counterexample
  refuting the literal factor-`1` typo in `\label{many_terms_2}`.
* `Papers.arxiv_2310_20257.cutoffExp`, `Papers.arxiv_2310_20257.two_pow_cutoffExp_bounds`,
  `Papers.arxiv_2310_20257.cutoffExp_bounds`,
  `Papers.arxiv_2310_20257.eventually_inv_two_pow_cutoffExp_ge`,
  `Papers.arxiv_2310_20257.eventually_cutoffExp_lt_pow_sub_one`,
  `Papers.arxiv_2310_20257.eventually_cutoffExp_le_pow_sub_one`,
  `Papers.arxiv_2310_20257.eventually_cutoffExp_le_of_mem_block`,
  `Papers.arxiv_2310_20257.div_two_pow_succ_le_inv_cutoffExp_of_lt`: dyadic cutoff exponent `h_i`
  and asymptotic scale domination bounds.

## Source correspondence

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 4
  (`\label{sec_LIL}`):
  - `\label{erd-fort-2}` (lines 542–548): `Papers.arxiv_2310_20257.erdosFortet_identity`.
  - `\label{here_appear}`, `\label{rewritten_as}`, `\label{eim_error}` (lines 551–567):
    `Papers.arxiv_2310_20257.subBlockShiftError`,
    `Papers.arxiv_2310_20257.sum_subBlock_dyadicCosinePoly_eq_shift`,
    `Papers.arxiv_2310_20257.abs_subBlockShiftError_le`,
    `Papers.arxiv_2310_20257.abs_sum_subBlockShiftError_le`.
  - `\label{many_terms_2}`, `\label{many_terms_3}`, `\label{many_terms_4}` (lines 569–582):
    `Papers.arxiv_2310_20257.slowCosWeight`, `Papers.arxiv_2310_20257.slowSinWeight`,
    `Papers.arxiv_2310_20257.sum_block_dyadicCosinePoly_nu_decomp`,
    `Papers.arxiv_2310_20257.not_sum_block_dyadicCosinePoly_nu_decomp_without_two`.
  - Cutoff `h_i` (lines 593–601): `Papers.arxiv_2310_20257.cutoffExp`,
    `Papers.arxiv_2310_20257.cutoffExp_bounds`,
    `Papers.arxiv_2310_20257.eventually_inv_two_pow_cutoffExp_ge`,
    `Papers.arxiv_2310_20257.eventually_cutoffExp_le_pow_sub_one`.

## Formalization notes

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 4, lines 573–582
  (`\label{many_terms_2}`): Line 573 invokes `cos(2π y) = 1 - 2 (sin(π y))^2`, yielding
  `- 2 ∑_{m=1}^{M(i)} ∑_{j=0}^{d-1} (sin(π 2^j m x))^2 ∑_{k ∈ Δ_i^{(m)}} cos(2π 2^k x)`,
  whereas line 579 omits the prefactor `2`. At `(d, R, ε, i, x) = (1, 2, 1 / 2, 1, 1 / 8)`, the
  literal factor-`1` display fails by `sin(π / 8)^2 ≠ 0`, as proved in
  `Papers.arxiv_2310_20257.not_sum_block_dyadicCosinePoly_nu_decomp_without_two`. We prove the
  exact
  repaired identity with prefactor `2` in
  `Papers.arxiv_2310_20257.sum_block_dyadicCosinePoly_nu_decomp`.
-/

public section

namespace Papers.arxiv_2310_20257

/-! ### 1. Erdős–Fortet heuristic trigonometric identity -/

/-- Exact Erdős–Fortet trigonometric combination identity (`\label{erd-fort-2}`): for every `N : ℕ`
and `x : ℝ`, pairing the frequency-`4π` term at index `k` with the frequency-`2π` term at index
`k + 1` rewrites `∑_{k=1}^N (cos(2π (2^k - 1) x) + cos(4π (2^k - 1) x))` as
`2 cos(π x) ∑_{k=1}^N cos(2π (2^k - 3 / 2) x) + cos(2π (2^{N+1} - 2) x) - 1`. -/
theorem erdosFortet_identity (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 N,
        (Real.cos (2 * Real.pi * ((2 ^ k - 1 : ℕ) : ℝ) * x) +
          Real.cos (4 * Real.pi * ((2 ^ k - 1 : ℕ) : ℝ) * x)) =
      2 * Real.cos (Real.pi * x) *
          ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * ((2 ^ k : ℝ) - 3 / 2) * x) +
        Real.cos (2 * Real.pi * ((2 ^ (N + 1) - 2 : ℕ) : ℝ) * x) - 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih]
    have hpow1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
    have hpow2 : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 1 n)
    have hpow2' : 2 ≤ 2 ^ (n + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n + 2)
    rw [Nat.cast_sub hpow1, Nat.cast_sub hpow2, Nat.cast_sub hpow2']
    push_cast
    set u : ℝ := 2 * Real.pi * ((2 : ℝ) ^ (n + 1) - 3 / 2) * x
    rw [show 2 * Real.pi * ((2 : ℝ) ^ (n + 2) - 2) * x =
        4 * Real.pi * ((2 : ℝ) ^ (n + 1) - 1) * x by rw [pow_succ]; ring,
      show 2 * Real.pi * ((2 : ℝ) ^ (n + 1) - 1) * x = u + Real.pi * x by dsimp [u]; ring,
      show 2 * Real.pi * ((2 : ℝ) ^ (n + 1) - 2) * x = u - Real.pi * x by dsimp [u]; ring,
      Real.cos_add, Real.cos_sub]
    ring

/-! ### 2. Sub-block index-shift decomposition -/

/-- Boundary index-shift error `E_{i,m}(x)` on `subBlock R ε i m`, defined as the difference
between `∑_{k ∈ Δ_i^{(m)}} ∑_{j=0}^{d-1} cos(2π (2^{k+j} + 2^j m) x)` and
`∑_{ℓ ∈ Δ_i^{(m)}} ∑_{j=0}^{d-1} cos(2π (2^ℓ + 2^j m) x)`. -/
noncomputable def subBlockShiftError (d R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ subBlock R ε i m, ∑ j ∈ Finset.range d,
      Real.cos (2 * Real.pi * ((2 ^ (k + j) : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x)) -
    ∑ l ∈ subBlock R ε i m, ∑ j ∈ Finset.range d,
      Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x)

/-- Definitional unfolding of `subBlockShiftError`. -/
theorem subBlockShiftError_def (d R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) :
    subBlockShiftError d R ε i m x =
      (∑ k ∈ subBlock R ε i m, ∑ j ∈ Finset.range d,
          Real.cos (2 * Real.pi * ((2 ^ (k + j) : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x)) -
        ∑ l ∈ subBlock R ε i m, ∑ j ∈ Finset.range d,
          Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x) := by
  rfl

@[simp, grind =] theorem subBlockShiftError_zero_left (R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) :
    subBlockShiftError 0 R ε i m x = 0 := by simp [subBlockShiftError]
@[simp, grind =] theorem subBlockShiftError_one_left (R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) :
    subBlockShiftError 1 R ε i m x = 0 := by simp [subBlockShiftError]
@[simp, grind =] theorem subBlockShiftError_zero_block (d R : ℕ) (ε : ℝ) (m : ℕ) (x : ℝ) :
    subBlockShiftError d R ε 0 m x = 0 := by simp [subBlockShiftError]
@[simp, grind =] theorem subBlockShiftError_zero_subBlock (d R : ℕ) (ε : ℝ) (i : ℕ) (x : ℝ) :
    subBlockShiftError d R ε i 0 x = 0 := by simp [subBlockShiftError]

/-- Continuity of `subBlockShiftError d R ε i m` on `ℝ`. -/
@[fun_prop]
theorem continuous_subBlockShiftError (d R : ℕ) (ε : ℝ) (i m : ℕ) :
    Continuous (subBlockShiftError d R ε i m) := by
  rw [funext (subBlockShiftError_def d R ε i m)]; fun_prop

/-- Expansion of `∑_{k ∈ Δ_i^{(m)}} f((2^k + m) x)` into the double cosine sum with frequencies
`2^{k+j} + 2^j m` (`\label{here_appear}`). -/
theorem sum_subBlock_dyadicCosinePoly_eq_double_sum (d R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) :
    ∑ k ∈ subBlock R ε i m, dyadicCosinePoly d (((2 ^ k + m : ℕ) : ℝ) * x) =
      ∑ k ∈ subBlock R ε i m, ∑ j ∈ Finset.range d,
        Real.cos (2 * Real.pi * ((2 ^ (k + j) : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dyadicCosinePoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; push_cast; rw [pow_add]; ring

/-- Sub-block index-shift identity (`\label{rewritten_as}`): on every sub-block `subBlock R ε i m`,
`∑_{k ∈ Δ_i^{(m)}} dyadicCosinePoly d ((2^k + m) x)` equals the aligned double cosine sum plus
`subBlockShiftError d R ε i m x`. -/
theorem sum_subBlock_dyadicCosinePoly_eq_shift (d R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) :
    ∑ k ∈ subBlock R ε i m, dyadicCosinePoly d (((2 ^ k + m : ℕ) : ℝ) * x) =
      (∑ l ∈ subBlock R ε i m, ∑ j ∈ Finset.range d,
          Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x)) +
        subBlockShiftError d R ε i m x := by
  rw [sum_subBlock_dyadicCosinePoly_eq_double_sum, subBlockShiftError_def]; ring

private lemma abs_sum_Ioc_shift_sub_le (u v j : ℕ) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |(∑ k ∈ Finset.Ioc u v, f (k + j)) - ∑ l ∈ Finset.Ioc u v, f l| ≤ 2 * (j : ℝ) := by
  classical
  set S : Finset ℕ := Finset.Ioc u v
  set T : Finset ℕ := S.image (· + j)
  have hsumT : ∑ k ∈ S, f (k + j) = ∑ l ∈ T, f l := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ add_right_cancel hab)]
  have hsplitT : ∑ l ∈ T, f l = ∑ l ∈ T \ S, f l + ∑ l ∈ T ∩ S, f l := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hsplitS : ∑ l ∈ S, f l = ∑ l ∈ S \ T, f l + ∑ l ∈ T ∩ S, f l := by
    rw [Finset.inter_comm T S, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  have hST_sub : S \ T ⊆ Finset.Ioc u (u + j) := fun l hl ↦ by
    rw [Finset.mem_sdiff, Finset.mem_Ioc] at hl
    refine Finset.mem_Ioc.mpr ⟨hl.1.1, ?_⟩
    by_contra hgt; push Not at hgt
    exact hl.2 (Finset.mem_image.mpr ⟨l - j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
  have hcard_ST : (S \ T).card ≤ j := by
    simpa [Nat.card_Ioc] using Finset.card_le_card hST_sub
  have hcard_TS : (T \ S).card ≤ j := by
    have hcard_eq : T.card = S.card := Finset.card_image_of_injective S (add_left_injective j)
    have hT : (T \ S).card + (T ∩ S).card = T.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter T S),
        Finset.sdiff_union_inter]
    have hS : (S \ T).card + (T ∩ S).card = S.card := by
      rw [Finset.inter_comm T S, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S T),
        Finset.sdiff_union_inter]
    omega
  rw [show (∑ k ∈ S, f (k + j)) - ∑ l ∈ S, f l = (∑ l ∈ T \ S, f l) - ∑ l ∈ S \ T, f l by
    rw [hsumT, hsplitT, hsplitS]; ring]
  calc
    |(∑ l ∈ T \ S, f l) - ∑ l ∈ S \ T, f l|
        ≤ |∑ l ∈ T \ S, f l| + |∑ l ∈ S \ T, f l| := abs_sub _ _
    _ ≤ (∑ _l ∈ T \ S, (1 : ℝ)) + ∑ _l ∈ S \ T, (1 : ℝ) :=
        add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n))
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n))
    _ = ((T \ S).card : ℝ) + ((S \ T).card : ℝ) := by simp
    _ ≤ (j : ℝ) + (j : ℝ) := add_le_add (by exact_mod_cast hcard_TS) (by exact_mod_cast hcard_ST)
    _ = 2 * (j : ℝ) := by ring

/-- Sharp boundary-count estimate `|E_{i,m}(x)| ≤ d * (d - 1)` holding unconditionally for all
parameters `d, R, ε, i, m, x` (even when `#Δ_i^{(m)} < d`). -/
theorem abs_subBlockShiftError_le_mul_sub_one (d R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) :
    |subBlockShiftError d R ε i m x| ≤ ((d * (d - 1) : ℕ) : ℝ) := by
  classical
  rw [subBlockShiftError_def, Finset.sum_comm (s := subBlock R ε i m),
    Finset.sum_comm (s := subBlock R ε i m), ← Finset.sum_sub_distrib]
  have hterm (j : ℕ) :
      |(∑ k ∈ subBlock R ε i m,
          Real.cos (2 * Real.pi * ((2 ^ (k + j) : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x)) -
        ∑ l ∈ subBlock R ε i m,
          Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x)| ≤
        ((2 * j : ℕ) : ℝ) := by
    rw [subBlock_def]
    split_ifs
    · rw [Nat.cast_mul, Nat.cast_ofNat]
      exact abs_sum_Ioc_shift_sub_le _ _ j
        (fun n ↦ Real.cos (2 * Real.pi * ((2 : ℝ) ^ n + (2 : ℝ) ^ j * (m : ℝ)) * x))
        fun _ ↦ Real.abs_cos_le_one _
    · simp
  calc
    |∑ j ∈ Finset.range d,
        ((∑ k ∈ subBlock R ε i m,
            Real.cos (2 * Real.pi * ((2 ^ (k + j) : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x)) -
          ∑ l ∈ subBlock R ε i m,
            Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x))|
        ≤ ∑ j ∈ Finset.range d, ((2 * j : ℕ) : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = ((∑ j ∈ Finset.range d, 2 * j : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ = ((d * (d - 1) : ℕ) : ℝ) := by
          congr 1
          rw [show ∑ j ∈ Finset.range d, 2 * j = (∑ j ∈ Finset.range d, j) * 2 by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm 2 j]
          exact Finset.sum_range_id_mul_two d

/-- Uniform sub-block shift error bound `|E_{i,m}(x)| ≤ d^2` for all `d, R, ε, i, m, x`. -/
theorem abs_subBlockShiftError_le (d R : ℕ) (ε : ℝ) (i m : ℕ) (x : ℝ) :
    |subBlockShiftError d R ε i m x| ≤ (d : ℝ) ^ 2 :=
  (abs_subBlockShiftError_le_mul_sub_one d R ε i m x).trans
    (by exact_mod_cast sq d ▸ Nat.mul_le_mul_left d (Nat.sub_le d 1))

/-- Total block shift-error bound `|∑_{m=1}^{M(i)} E_{i,m}(x)| ≤ d^2 i` (`\label{eim_error}`)
whenever `0 ≤ ε`. -/
theorem abs_sum_subBlockShiftError_le (d R : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (i : ℕ) (x : ℝ) :
    |∑ m ∈ Finset.Icc 1 (subBlockCount ε i), subBlockShiftError d R ε i m x| ≤
      (d : ℝ) ^ 2 * (i : ℝ) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hM : (subBlockCount ε i : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast subBlockCount_le_self hε0 (Nat.pos_of_ne_zero hi0)
    calc
      |∑ m ∈ Finset.Icc 1 (subBlockCount ε i), subBlockShiftError d R ε i m x|
          ≤ ∑ _m ∈ Finset.Icc 1 (subBlockCount ε i), (d : ℝ) ^ 2 :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun m _ ↦ abs_subBlockShiftError_le d R ε i m x)
      _ = (subBlockCount ε i : ℝ) * (d : ℝ) ^ 2 := by simp
      _ ≤ (i : ℝ) * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
      _ = (d : ℝ) ^ 2 * (i : ℝ) := mul_comm _ _

/-! ### 3. Cosine/sine slow-fast separation and erratum counterexample -/

/-- Slowly varying cosine-squared defect weight
`slowCosWeight d m x = ∑_{j=0}^{d-1} (sin(π 2^j m x))^2` in the block decomposition. -/
noncomputable def slowCosWeight (d m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, (Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x)) ^ 2

/-- Definitional unfolding of `slowCosWeight`. -/
theorem slowCosWeight_def (d m : ℕ) (x : ℝ) :
    slowCosWeight d m x =
      ∑ j ∈ Finset.range d, (Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x)) ^ 2 := by
  rfl

@[simp, grind =] theorem slowCosWeight_zero_left (m : ℕ) (x : ℝ) : slowCosWeight 0 m x = 0 := by
  simp [slowCosWeight]
@[simp, grind =] theorem slowCosWeight_zero_right (d : ℕ) (x : ℝ) : slowCosWeight d 0 x = 0 := by
  simp [slowCosWeight]
@[simp, grind =] theorem slowCosWeight_zero (d m : ℕ) : slowCosWeight d m 0 = 0 := by
  simp [slowCosWeight]

/-- Nonnegativity of `slowCosWeight d m x`. -/
theorem slowCosWeight_nonneg (d m : ℕ) (x : ℝ) : 0 ≤ slowCosWeight d m x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Continuity of `slowCosWeight d m` on `ℝ`. -/
@[fun_prop]
theorem continuous_slowCosWeight (d m : ℕ) : Continuous (slowCosWeight d m) := by
  rw [funext (slowCosWeight_def d m)]; fun_prop

/-- Slowly varying sine defect weight `slowSinWeight d m x = ∑_{j=0}^{d-1} sin(2π 2^j m x)` in
the block decomposition. -/
noncomputable def slowSinWeight (d m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x)

/-- Definitional unfolding of `slowSinWeight`. -/
theorem slowSinWeight_def (d m : ℕ) (x : ℝ) :
    slowSinWeight d m x =
      ∑ j ∈ Finset.range d, Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x) := by rfl

@[simp, grind =] theorem slowSinWeight_zero_left (m : ℕ) (x : ℝ) : slowSinWeight 0 m x = 0 := by
  simp [slowSinWeight]
@[simp, grind =] theorem slowSinWeight_zero_right (d : ℕ) (x : ℝ) : slowSinWeight d 0 x = 0 := by
  simp [slowSinWeight]
@[simp, grind =] theorem slowSinWeight_zero (d m : ℕ) : slowSinWeight d m 0 = 0 := by
  simp [slowSinWeight]

/-- Continuity of `slowSinWeight d m` on `ℝ`. -/
@[fun_prop]
theorem continuous_slowSinWeight (d m : ℕ) : Continuous (slowSinWeight d m) := by
  rw [funext (slowSinWeight_def d m)]; fun_prop

/-- Partition re-indexing on `block R i`: for `2 ≤ R`, summing `g k (subBlockIndex R ε k)` over
`k ∈ block R i` equals the double sum over `m ∈ {1, ..., subBlockCount ε i}` and
`k ∈ subBlock R ε i m`. -/
theorem sum_block_subBlockIndex_eq_sum_subBlock {R : ℕ} (hR : 2 ≤ R) (ε : ℝ) (i : ℕ)
    (g : ℕ → ℕ → ℝ) :
    ∑ k ∈ block R i, g k (subBlockIndex R ε k) =
      ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ∑ k ∈ subBlock R ε i m, g k m := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rw [← biUnion_Icc_subBlock R ε (Nat.pos_of_ne_zero hi0),
      Finset.sum_biUnion ((pairwiseDisjoint_subBlock R ε i).subset (Set.subset_univ _))]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hk ↦
      by rw [(subBlockIndex_eq_of_mem_subBlock hR hk).2]

private lemma sum_subBlock_eq_sum_block (R : ℕ) (ε : ℝ) {i : ℕ} (hi : 1 ≤ i) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ∑ k ∈ subBlock R ε i m, f k =
      ∑ k ∈ block R i, f k := by
  rw [← biUnion_Icc_subBlock R ε hi,
    ← Finset.sum_biUnion ((pairwiseDisjoint_subBlock R ε i).subset (Set.subset_univ _))]

/-- Exact repaired block trigonometric decomposition (`\label{many_terms_2}`,
`\label{many_terms_3}`, `\label{many_terms_4}` with the missing factor `2` restored):
`∑_{m=1}^{M(i)} ∑_{k ∈ Δ_i^{(m)}} dyadicCosinePoly d ((2^k + m) x)` decomposes into
`d ∑_{k ∈ Δ_i} cos(2π 2^k x)`, minus `2` times the `slowCosWeight`-weighted cosine sum, minus the
`slowSinWeight`-weighted sine sum, plus the shift error sum. -/
theorem sum_block_dyadicCosinePoly_nu_decomp (d R : ℕ) (ε : ℝ) (i : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), ∑ k ∈ subBlock R ε i m,
        dyadicCosinePoly d (((2 ^ k + m : ℕ) : ℝ) * x) =
      (d : ℝ) * (∑ k ∈ block R i, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
        2 * (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          slowCosWeight d m x *
            ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
        (∑ m ∈ Finset.Icc 1 (subBlockCount ε i),
          slowSinWeight d m x *
            ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)) +
        ∑ m ∈ Finset.Icc 1 (subBlockCount ε i), subBlockShiftError d R ε i m x := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hcos_sum (m : ℕ) :
        ∑ j ∈ Finset.range d, Real.cos (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x) =
          (d : ℝ) - 2 * slowCosWeight d m x := by
      have hdouble (j : ℕ) :
          Real.cos (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x) =
            1 - 2 * (Real.sin (Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x)) ^ 2 := by
        set y : ℝ := Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x
        rw [show 2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x = 2 * y by dsimp [y]; ring,
          Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq y]
      simp_rw [hdouble, Finset.sum_sub_distrib, ← Finset.mul_sum, ← slowCosWeight_def]
      simp
    have hsub (m : ℕ) :
        ∑ l ∈ subBlock R ε i m, ∑ j ∈ Finset.range d,
            Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x) =
          (d : ℝ) * (∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
            2 * (slowCosWeight d m x *
              ∑ k ∈ subBlock R ε i m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
            slowSinWeight d m x *
              ∑ k ∈ subBlock R ε i m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x) := by
      have hinner (l : ℕ) :
          ∑ j ∈ Finset.range d,
              Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x) =
            ((d : ℝ) - 2 * slowCosWeight d m x) * Real.cos (2 * Real.pi * (2 ^ l : ℝ) * x) -
              slowSinWeight d m x * Real.sin (2 * Real.pi * (2 ^ l : ℝ) * x) := by
        have hsplit (j : ℕ) :
            Real.cos (2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x) =
              Real.cos (2 * Real.pi * (2 ^ l : ℝ) * x) *
                Real.cos (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x) -
              Real.sin (2 * Real.pi * (2 ^ l : ℝ) * x) *
                Real.sin (2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x) := by
          rw [show 2 * Real.pi * ((2 ^ l : ℝ) + (2 ^ j : ℝ) * (m : ℝ)) * x =
              2 * Real.pi * (2 ^ l : ℝ) * x + 2 * Real.pi * (2 ^ j : ℝ) * (m : ℝ) * x by ring,
            Real.cos_add]
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hcos_sum m, ← slowSinWeight_def]
        ring
      simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    simp_rw [sum_subBlock_dyadicCosinePoly_eq_shift, hsub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_subBlock_eq_sum_block R ε hi]

/-- Explicit counterexample refuting the literal factor-`1` display in `\label{many_terms_2}` at
`d = 1`, `R = 2`, `ε = 1 / 2`, `i = 1`, and `x = 1 / 8`: on `Δ_1 = {1, 2}` (`M(1) = 1`,
`E_{1,1} = 0`), `∑_{k ∈ {1, 2}} cos(2π 2^k / 8) = -1` and `slowCosWeight 1 1 (1 / 8) =
sin(π / 8)^2 > 0`, so omitting the prefactor `2` produces a nonzero discrepancy `sin(π / 8)^2`. -/
theorem not_sum_block_dyadicCosinePoly_nu_decomp_without_two :
    ∑ m ∈ Finset.Icc 1 (subBlockCount (1 / 2) 1), ∑ k ∈ subBlock 2 (1 / 2) 1 m,
        dyadicCosinePoly 1 (((2 ^ k + m : ℕ) : ℝ) * (1 / 8 : ℝ)) ≠
      (1 : ℝ) * (∑ k ∈ block 2 1, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * (1 / 8 : ℝ))) -
        (∑ m ∈ Finset.Icc 1 (subBlockCount (1 / 2) 1),
          slowCosWeight 1 m (1 / 8 : ℝ) *
            ∑ k ∈ subBlock 2 (1 / 2) 1 m,
              Real.cos (2 * Real.pi * (2 ^ k : ℝ) * (1 / 8 : ℝ))) -
        (∑ m ∈ Finset.Icc 1 (subBlockCount (1 / 2) 1),
          slowSinWeight 1 m (1 / 8 : ℝ) *
            ∑ k ∈ subBlock 2 (1 / 2) 1 m,
              Real.sin (2 * Real.pi * (2 ^ k : ℝ) * (1 / 8 : ℝ))) +
        ∑ m ∈ Finset.Icc 1 (subBlockCount (1 / 2) 1),
          subBlockShiftError 1 2 (1 / 2) 1 m (1 / 8 : ℝ) := by
  intro hbad
  have hexact := sum_block_dyadicCosinePoly_nu_decomp 1 2 (1 / 2) 1 (1 / 8 : ℝ)
  have hzero :
      ∑ m ∈ Finset.Icc 1 (subBlockCount (1 / 2) 1),
        slowCosWeight 1 m (1 / 8 : ℝ) *
          ∑ k ∈ subBlock 2 (1 / 2) 1 m,
            Real.cos (2 * Real.pi * (2 ^ k : ℝ) * (1 / 8 : ℝ)) = 0 := by linarith
  rw [subBlockCount_one, Finset.Icc_self, Finset.sum_singleton] at hzero
  have hsub_eq : subBlock 2 (1 / 2) 1 1 = {1, 2} := by
    have hu := biUnion_Icc_subBlock 2 (1 / 2) (le_refl 1)
    rw [subBlockCount_one, Finset.Icc_self, Finset.singleton_biUnion] at hu
    rw [hu, block_eq_Ioc (le_refl 1), blockEnd_zero, blockEnd_one]
    decide
  rw [hsub_eq, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hzero
  have hc1 : Real.cos (2 * Real.pi * (2 ^ (1 : ℕ) : ℝ) * (1 / 8 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (2 ^ (1 : ℕ) : ℝ) * (1 / 8 : ℝ) = Real.pi / 2 by ring]
    exact Real.cos_pi_div_two
  have hc2 : Real.cos (2 * Real.pi * (2 ^ (2 : ℕ) : ℝ) * (1 / 8 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (2 ^ (2 : ℕ) : ℝ) * (1 / 8 : ℝ) = Real.pi by ring]
    exact Real.cos_pi
  have hsin_pos : 0 < slowCosWeight 1 1 (1 / 8 : ℝ) := by
    rw [slowCosWeight_def, Finset.range_one, Finset.sum_singleton]
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])) 2
  rw [hc1, hc2] at hzero
  linarith

/-! ### 4. Dyadic cutoff exponent `cutoffExp` (`h_i`) -/

/-- Dyadic cutoff exponent `h_i = Nat.clog 2 (10 * d * 2^d * subBlockCount ε i)` defining the
near-zero resonant interval `[0, 2^{-h_i}]`. -/
noncomputable def cutoffExp (d : ℕ) (ε : ℝ) (i : ℕ) : ℕ :=
  Nat.clog 2 (10 * d * 2 ^ d * subBlockCount ε i)

/-- Definitional unfolding of `cutoffExp`. -/
theorem cutoffExp_def (d : ℕ) (ε : ℝ) (i : ℕ) :
    cutoffExp d ε i = Nat.clog 2 (10 * d * 2 ^ d * subBlockCount ε i) := by
  rfl

@[simp, grind =]
theorem cutoffExp_zero_left (ε : ℝ) (i : ℕ) : cutoffExp 0 ε i = 0 := by simp [cutoffExp]

/-- Natural-number power sandwich
`10 * d * 2^d * M(i) ≤ 2^{h_i} ≤ 20 * d * 2^d * M(i)` for `1 ≤ d` and `1 ≤ i`. -/
theorem two_pow_cutoffExp_bounds {d i : ℕ} (hd : 1 ≤ d) (ε : ℝ) (hi : 1 ≤ i) :
    10 * d * 2 ^ d * subBlockCount ε i ≤ 2 ^ cutoffExp d ε i ∧
      2 ^ cutoffExp d ε i ≤ 20 * d * 2 ^ d * subBlockCount ε i := by
  set N : ℕ := 10 * d * 2 ^ d * subBlockCount ε i
  have hM : 1 ≤ subBlockCount ε i := one_le_subBlockCount ε hi
  have h2d : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd
  have h20 : 20 ≤ N := calc
    20 = 10 * 1 * 2 * 1 := by norm_num
    _ ≤ 10 * d * 2 ^ d * subBlockCount ε i :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 10 hd) h2d) hM
  have hN_gt : 1 < N := lt_of_lt_of_le (by decide : 1 < 20) h20
  rw [cutoffExp_def]
  change N ≤ 2 ^ Nat.clog 2 N ∧ 2 ^ Nat.clog 2 N ≤ 20 * d * 2 ^ d * subBlockCount ε i
  refine ⟨Nat.le_pow_clog Nat.one_lt_two N, ?_⟩
  have hpos : 1 ≤ Nat.clog 2 N := Nat.clog_pos Nat.one_lt_two hN_gt
  have hpred : 2 ^ (Nat.clog 2 N - 1) ≤ N := by
    by_contra hlt; push Not at hlt
    have hle : Nat.clog 2 N ≤ Nat.clog 2 N - 1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hlt.le
    omega
  calc
    2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    _ ≤ 2 * N := Nat.mul_le_mul_left 2 hpred
    _ = 20 * d * 2 ^ d * subBlockCount ε i := by dsimp [N]; ring

/-- Two-sided dyadic cutoff bound
`1 / (20 d 2^d M(i)) ≤ 2^{-h_i} ≤ 1 / (10 d 2^d M(i))` for `1 ≤ d` and `1 ≤ i`. -/
theorem cutoffExp_bounds {d i : ℕ} (hd : 1 ≤ d) (ε : ℝ) (hi : 1 ≤ i) :
    1 / (20 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ)) ≤
        (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) ∧
      (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) ≤
        1 / (10 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ)) := by
  obtain ⟨hlo_nat, hhi_nat⟩ := two_pow_cutoffExp_bounds hd ε hi
  have hM : (1 : ℝ) ≤ (subBlockCount ε i : ℝ) := by exact_mod_cast one_le_subBlockCount ε hi
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlo : 10 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ) ≤
      (2 : ℝ) ^ cutoffExp d ε i := by exact_mod_cast hlo_nat
  have hhi : (2 : ℝ) ^ cutoffExp d ε i ≤
      20 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ) := by exact_mod_cast hhi_nat
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact ⟨one_div_le_one_div_of_le (by positivity) hhi,
    one_div_le_one_div_of_le (by positivity) hlo⟩

/-- Polynomial lower bound on the resonant interval length: for `1 ≤ d` and `0 < ε ≤ 1`,
eventually in `i`, `i^{-1 + 5ε / 6} ≤ 2^{-h_i}`. -/
theorem eventually_inv_two_pow_cutoffExp_ge {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ i : ℕ in Filter.atTop,
      (i : ℝ) ^ (-1 + 5 * ε / 6) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set C : ℝ := 40 * (d : ℝ) * (2 ^ d : ℝ)
  have htend : Filter.Tendsto (fun i : ℕ ↦ (i : ℝ) ^ (ε / 6)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually_ge_atTop C] with i hi hCi
  have hiR : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  have h1_le : (1 : ℝ) ≤ (i : ℝ) ^ (1 - ε) := Real.one_le_rpow hiR (by linarith)
  have hM_le : (subBlockCount ε i : ℝ) ≤ 2 * (i : ℝ) ^ (1 - ε) := by
    linarith [subBlockCount_lt_rpow_add_one ε i]
  have hM_pos : (1 : ℝ) ≤ (subBlockCount ε i : ℝ) := by exact_mod_cast one_le_subBlockCount ε hi
  have hdenom :
      20 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ) ≤ (i : ℝ) ^ (1 - 5 * ε / 6) := calc
    20 * (d : ℝ) * (2 ^ d : ℝ) * (subBlockCount ε i : ℝ)
        ≤ 20 * (d : ℝ) * (2 ^ d : ℝ) * (2 * (i : ℝ) ^ (1 - ε)) := by gcongr
    _ = C * (i : ℝ) ^ (1 - ε) := by dsimp [C]; ring
    _ ≤ (i : ℝ) ^ (ε / 6) * (i : ℝ) ^ (1 - ε) := by gcongr
    _ = (i : ℝ) ^ (ε / 6 + (1 - ε)) := (Real.rpow_add hi_pos _ _).symm
    _ = (i : ℝ) ^ (1 - 5 * ε / 6) := by congr 1; ring
  rw [show -1 + 5 * ε / 6 = -(1 - 5 * ε / 6) by ring, Real.rpow_neg hi_pos.le, ← one_div]
  exact (one_div_le_one_div_of_le (by positivity) hdenom).trans (cutoffExp_bounds hd ε hi).1

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    exact (by nlinarith : (k + 1) ^ 2 ≤ 2 * k ^ 2).trans
      ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 k).symm)

private lemma self_le_pow_sub_one {R i : ℕ} (hR : 2 ≤ R) (hi : 1 ≤ i) : i ≤ R ^ (i - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel]
  exact (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans (Nat.pow_le_pow_left hR n)

/-- Strict scale domination `cutoffExp d ε i < R ^ (i - 1)` eventually in `i` (`2 ≤ R`,
`0 ≤ ε`). -/
theorem eventually_cutoffExp_lt_pow_sub_one (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in Filter.atTop, cutoffExp d ε i < R ^ (i - 1) := by
  set C : ℕ := 10 * d * 2 ^ d
  filter_upwards [Filter.eventually_ge_atTop (max 6 (C + 1))] with i hi
  have hi6 : 6 ≤ i := (le_max_left 6 (C + 1)).trans hi
  have hi1 : 1 ≤ i := by omega
  have hK_ge_i : i ≤ R ^ (i - 1) := self_le_pow_sub_one hR hi1
  have hKC : C ≤ R ^ (i - 1) - 1 := by
    have := ((le_max_right 6 (C + 1)).trans hi).trans hK_ge_i; omega
  have hMi : subBlockCount ε i ≤ R ^ (i - 1) - 1 := by
    have hsq : (i - 1) ^ 2 ≤ R ^ (i - 1) :=
      (sq_le_two_pow_of_four_le (by omega)).trans (Nat.pow_le_pow_left hR (i - 1))
    have hi_lt : i < (i - 1) ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi6
      have : k + 6 - 1 = k + 5 := by omega
      rw [this]; nlinarith
    have hM_le := subBlockCount_le_self hε0 hi1
    omega
  have hle : cutoffExp d ε i ≤ R ^ (i - 1) - 1 := by
    rw [cutoffExp_def, Nat.clog_le_iff_le_pow Nat.one_lt_two]
    calc
      C * subBlockCount ε i ≤ (R ^ (i - 1) - 1) * (R ^ (i - 1) - 1) := Nat.mul_le_mul hKC hMi
      _ = (R ^ (i - 1) - 1) ^ 2 := (sq _).symm
      _ ≤ 2 ^ (R ^ (i - 1) - 1) := sq_le_two_pow_of_four_le (by omega)
  omega

/-- Scale domination `cutoffExp d ε i ≤ R ^ (i - 1)` eventually in `i` for `2 ≤ R` and `0 ≤ ε`. -/
theorem eventually_cutoffExp_le_pow_sub_one (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in Filter.atTop, cutoffExp d ε i ≤ R ^ (i - 1) :=
  (eventually_cutoffExp_lt_pow_sub_one d hR hε0).mono fun _ h ↦ h.le

/-- Every index `k ∈ block R i` is at least `R ^ (i - 1)` when `2 ≤ R`. -/
theorem pow_sub_one_le_of_mem_block {R i k : ℕ} (hR : 2 ≤ R) (hk : k ∈ block R i) :
    R ^ (i - 1) ≤ k := by
  simpa [blockIndex_eq_of_mem_block hR hk] using
    pow_blockIndex_sub_one_le hR (one_le_of_mem_block hk)

/-- Eventually in `i`, `cutoffExp d ε i ≤ k` for every `k ∈ block R i` (`2 ≤ R`, `0 ≤ ε`). -/
theorem eventually_cutoffExp_le_of_mem_block (d : ℕ) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    ∀ᶠ i : ℕ in Filter.atTop, ∀ k ∈ block R i, cutoffExp d ε i ≤ k := by
  filter_upwards [eventually_cutoffExp_le_pow_sub_one d hR hε0] with i hi k hk
  exact hi.trans (pow_sub_one_le_of_mem_block hR hk)

/-- Dyadic sub-cell inclusion: if `cutoffExp d ε i ≤ R ^ (i - 1)` and
`a < 2 ^ (R ^ (i - 1) - cutoffExp d ε i)`, then `(a + 1) / 2^{R^{i-1}} ≤ 2^{-h_i}`. -/
theorem div_two_pow_succ_le_inv_cutoffExp_of_lt {d R a i : ℕ} {ε : ℝ}
    (hle : cutoffExp d ε i ≤ R ^ (i - 1))
    (ha : a < 2 ^ (R ^ (i - 1) - cutoffExp d ε i)) :
    ((a : ℝ) + 1) / (2 : ℝ) ^ (R ^ (i - 1)) ≤ (2 : ℝ) ^ (-(cutoffExp d ε i : ℤ)) := by
  have hmul_nat : (a + 1) * 2 ^ cutoffExp d ε i ≤ 2 ^ (R ^ (i - 1)) := calc
    (a + 1) * 2 ^ cutoffExp d ε i
        ≤ 2 ^ (R ^ (i - 1) - cutoffExp d ε i) * 2 ^ cutoffExp d ε i := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (R ^ (i - 1) - cutoffExp d ε i + cutoffExp d ε i) := (pow_add _ _ _).symm
    _ = 2 ^ (R ^ (i - 1)) := by rw [Nat.sub_add_cancel hle]
  have hmul : ((a : ℝ) + 1) * (2 : ℝ) ^ cutoffExp d ε i ≤ (2 : ℝ) ^ (R ^ (i - 1)) := by
    exact_mod_cast hmul_nat
  rw [zpow_neg, zpow_natCast, div_le_iff₀ (by positivity)]
  calc
    ((a : ℝ) + 1) = (((a : ℝ) + 1) * (2 : ℝ) ^ cutoffExp d ε i) *
        ((2 : ℝ) ^ cutoffExp d ε i)⁻¹ := by rw [mul_inv_cancel_right₀ (by positivity)]
    _ ≤ (2 : ℝ) ^ (R ^ (i - 1)) * ((2 : ℝ) ^ cutoffExp d ε i)⁻¹ := by gcongr
    _ = ((2 : ℝ) ^ cutoffExp d ε i)⁻¹ * (2 : ℝ) ^ (R ^ (i - 1)) := mul_comm _ _


end Papers.arxiv_2310_20257
