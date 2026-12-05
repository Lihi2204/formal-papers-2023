module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.ConstantDepth
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Guarded Functional Recursion Preliminaries, Depth Bounds, and Normal Forms

This module formalizes the combinatorial, number-theoretic, and circuit-normal-form core of
Section 4 (`\label{section:gfr}`) of Timon Barlag, Florian Chudigiewitsch, and Sabrina Alexandra
Gaube, *"Logical Characterization of Algebraic Circuit Classes over Integral Domains"*
(`arXiv:2302.13764`):

* **Observation 4.1** (`obs_polylog_halving_factor`, `arxiv_ringcircs.tex:1002-1008`):
  multiplying `n ≥ 2` by `2 ^ (-(log₂ n / (log₂ n)^i))` exactly `(log₂ n)^i` times yields `1`.
* **Definitions 4.2 & 4.4, Example 4.3** (`bitNat`, `tupleVal`, `valToTuple`, `bitTuple`,
  `example_tupleVal_base4`, `arxiv_ringcircs.tex:1049-1070`): MSB-first `BIT` predicates and
  bijective base-`n` numerical interpretation of `k`-tuples over `Fin n`. (In Example 4.3, the
  base-`4` tuple `(1, 3, 2, 0)` evaluates to `120` rather than `60`.)
* **Guarded halving relation & Lemma 4.7** (`strictLexHalfRel`, `nonStrictLexHalfRel_self_zero`,
  `gfrRank`, `gfrRank_lt_of_strictLexHalfRel`, `gfr_recursion_depth_bound`,
  `arxiv_ringcircs.tex:1119-1193`): well-foundedness and `O((log₂ n)^i)` recursion depth bound
  for strict lexicographic halving, matching Figure 1 (`gfrRank 4 ![4, 4, 4] = 63`), together
  with the boundary counterexample showing that literal `z_j ≤ y_j / 2` admits a self-loop at `0`.
* **Definitions 4.10–4.12, Lemma 4.14, Observation 4.15** (`unaryEnc`, `uval`, `binVal`, `seqD`,
  `seqD_length`, `seqD_step_strictLexHalfRel`, `obs_two_pow_sub_one_lt_pow`,
  `arxiv_ringcircs.tex:1224-1375`): unary-padded countdown sequence `d(n, c, i)` of exact length
  `c^i * (⌊log₂ n⌋)^i` whose consecutive elements satisfy `strictLexHalfRel` and fit in `c`
  base-`n` digits.
* **Lemmas 4.16 & 4.17** (`exists_balanced_family_AC`, `exists_balanced_family_NC`,
  `exists_seqD_normal_form_AC`, `exists_seqD_normal_form_NC`, `arxiv_ringcircs.tex:1392-1451`):
  balanced simple-DAG circuit families and `seqD`-prefixed gate numberings in which every edge
  strictly decreases the `seqD` prefix under `strictLexHalfRel`.
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits PaperLib.OrderedRingCircuit

public section

universe u

/-! ## Observation 4.1: Polylogarithmic Halving Factor -/

/-- **Observation 4.1** (`arxiv_ringcircs.tex:1002-1008`): for `n ≥ 2` and `i ∈ ℕ`, multiplying
`n` by `2 ^ (-(log₂ n / (log₂ n)^i))` exactly `(log₂ n)^i` times reaches `1`. -/
theorem obs_polylog_halving_factor {n i : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((2 : ℝ) ^ (-(Real.logb 2 n / (Real.logb 2 n) ^ i))) ^ ((Real.logb 2 n) ^ i) = 1 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogPos : (0 : ℝ) < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn1
  have hpowNe : (Real.logb 2 (n : ℝ)) ^ i ≠ 0 := pow_ne_zero i (ne_of_gt hlogPos)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul, div_mul_cancel₀ _ hpowNe,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hn0,
    mul_inv_cancel₀ (ne_of_gt hn0)]

/-! ## Definitions 4.2 & 4.4, Example 4.3: `BIT` and Base-`n` Tuple Interpretations -/

/-- **Definition 4.2** (`\label{definition:bitN}`, `arxiv_ringcircs.tex:1049-1054`): `bitNat i j`
holds iff the `i`-th bit of the binary representation of `j` (with the most significant bit at
index `1`) is `1`. -/
def bitNat (i j : ℕ) : Prop :=
  0 < j ∧ 1 ≤ i ∧ i ≤ Nat.log 2 j + 1 ∧ Nat.testBit j (Nat.log 2 j + 1 - i) = true

theorem bitNat_zero_right (i : ℕ) : ¬ bitNat i 0 := by
  intro h
  exact Nat.lt_irrefl 0 h.1

theorem bitNat_one_iff (i : ℕ) : bitNat i 1 ↔ i = 1 := by
  unfold bitNat
  simp only [Nat.log_one_right, Nat.reduceAdd, zero_lt_one, true_and]
  constructor
  · rintro ⟨h1, h2, _⟩
    omega
  · rintro rfl
    decide

/-- Numerical interpretation of a `k`-tuple `t : Fin k → Fin n` as a base-`n` natural number
(most significant digit at index `0`). -/
def tupleVal {n k : ℕ} (t : Fin k → Fin n) : ℕ :=
  ∑ j : Fin k, (t j).val * n ^ (k - 1 - j.val)

@[simp]
theorem tupleVal_zero {n : ℕ} (t : Fin 0 → Fin n) : tupleVal t = 0 := by
  simp [tupleVal]

theorem tupleVal_succ {n k : ℕ} (t : Fin (k + 1) → Fin n) :
    tupleVal t = (t 0).val * n ^ k + tupleVal (fun j : Fin k => t j.succ) := by
  unfold tupleVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : k - (j.val + 1) = k - 1 - j.val := by omega
  rw [hsub]

/-- **Example 4.3** (`\label{example:tuples_as_numbers}`, `arxiv_ringcircs.tex:1058-1060`):
in base `4`, the tuple `(1, 3, 2, 0)` evaluates to `1·4³ + 3·4² + 2·4¹ + 0·4⁰ = 120`
(correcting the informal arithmetic typo `60` in the paper, which corresponds to base `3`). -/
theorem example_tupleVal_base4 :
    tupleVal (n := 4) (![⟨1, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩] :
      Fin 4 → Fin 4) = 120 := by
  decide

theorem tupleVal_lt {n : ℕ} (hn : 0 < n) :
    ∀ {k : ℕ} (t : Fin k → Fin n), tupleVal t < n ^ k
  | 0, t => by simp [tupleVal_zero]
  | k + 1, t => by
    rw [tupleVal_succ]
    have htail := tupleVal_lt hn (fun j : Fin k => t j.succ)
    have h0 : (t 0).val + 1 ≤ n := (t 0).isLt
    calc (t 0).val * n ^ k + tupleVal (fun j : Fin k => t j.succ)
        < (t 0).val * n ^ k + n ^ k := Nat.add_lt_add_left htail _
      _ = ((t 0).val + 1) * n ^ k := by ring
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ h0
      _ = n ^ (k + 1) := by rw [pow_succ']

/-- Inverse base-`n` encoding `valToTuple hn k m : Fin k → Fin n` of `m < n ^ k`. -/
def valToTuple {n : ℕ} (hn : 0 < n) (k m : ℕ) : Fin k → Fin n :=
  fun j => ⟨(m / n ^ (k - 1 - j.val)) % n, Nat.mod_lt _ hn⟩

private theorem valToTuple_succ_tail {n : ℕ} (hn : 0 < n) (k m : ℕ) (j : Fin k) :
    valToTuple hn (k + 1) m j.succ = valToTuple hn k (m % n ^ k) j := by
  apply Fin.ext
  dsimp only [valToTuple]
  have hsub : k + 1 - 1 - j.succ.val = k - 1 - j.val := by
    simp only [Fin.val_succ]
    omega
  rw [hsub]
  set d := k - 1 - j.val
  have hdk : d < k := by
    have := j.isLt
    omega
  have hpowPos : 0 < n ^ d := pow_pos hn d
  have hdiv : m = n ^ d * ((m / n ^ k) * n ^ (k - d)) + m % n ^ k := by
    have hdecomp : n ^ k = n ^ d * n ^ (k - d) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdk)]
    calc m = n ^ k * (m / n ^ k) + m % n ^ k := (Nat.div_add_mod m (n ^ k)).symm
      _ = n ^ d * n ^ (k - d) * (m / n ^ k) + m % n ^ k := by rw [hdecomp]
      _ = n ^ d * ((m / n ^ k) * n ^ (k - d)) + m % n ^ k := by ring
  have hstep : m / n ^ d = (m / n ^ k) * n ^ (k - d) + (m % n ^ k) / n ^ d := by
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_div hpowPos]
  rw [hstep]
  have hkmd : 1 ≤ k - d := by omega
  have hpowMod : n ^ (k - d) = n * n ^ (k - d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hkmd]
  rw [hpowMod, show (m / n ^ k) * (n * n ^ (k - d - 1)) =
      n * ((m / n ^ k) * n ^ (k - d - 1)) by ring, Nat.mul_add_mod]

theorem tupleVal_valToTuple {n : ℕ} (hn : 0 < n) :
    ∀ {k m : ℕ}, m < n ^ k → tupleVal (valToTuple hn k m) = m
  | 0, m, hm => by
    simp only [pow_zero] at hm
    simp [tupleVal_zero, Nat.lt_one_iff.mp hm]
  | k + 1, m, hm => by
    rw [tupleVal_succ]
    have htailEq : (fun j : Fin k => valToTuple hn (k + 1) m j.succ) =
        valToTuple hn k (m % n ^ k) := by
      funext j
      exact valToTuple_succ_tail hn k m j
    rw [htailEq, tupleVal_valToTuple hn (Nat.mod_lt m (pow_pos hn k))]
    have hdivLt : m / n ^ k < n := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hn k)]
      simpa [pow_succ'] using hm
    have h0 : (valToTuple hn (k + 1) m 0).val = m / n ^ k := by
      simp only [valToTuple, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      exact Nat.mod_eq_of_lt hdivLt
    rw [h0, mul_comm, Nat.div_add_mod]

theorem valToTuple_tupleVal {n : ℕ} (hn : 0 < n) :
    ∀ {k : ℕ} (t : Fin k → Fin n), valToTuple hn k (tupleVal t) = t
  | 0, t => funext fun j => j.elim0
  | k + 1, t => by
    have htailLt : tupleVal (fun j : Fin k => t j.succ) < n ^ k :=
      tupleVal_lt hn (fun j : Fin k => t j.succ)
    have hpowPos : 0 < n ^ k := pow_pos hn k
    have hdiv : tupleVal t / n ^ k = (t 0).val := by
      rw [tupleVal_succ, mul_comm, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt htailLt, add_zero]
    have hmod : tupleVal t % n ^ k = tupleVal (fun j : Fin k => t j.succ) := by
      rw [tupleVal_succ, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htailLt]
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · apply Fin.ext
      simp only [valToTuple, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hdiv]
      exact Nat.mod_eq_of_lt (t 0).isLt
    · rw [valToTuple_succ_tail hn k (tupleVal t) j', hmod]
      exact congrFun (valToTuple_tupleVal hn (fun i : Fin k => t i.succ)) j'

theorem tupleVal_injective {n k : ℕ} (hn : 0 < n) :
    Function.Injective (tupleVal (n := n) (k := k)) := by
  intro t₁ t₂ h
  have := congrArg (valToTuple hn k) h
  rwa [valToTuple_tupleVal hn t₁, valToTuple_tupleVal hn t₂] at this

/-- **Definition 4.4** (`\label{definition:bitA}`, `arxiv_ringcircs.tex:1064-1070`): the `BIT`
relation on finite tuples over `Fin n`, lifted via their base-`n` numerical interpretations. -/
def bitTuple {n k₁ k₂ : ℕ} (t₁ : Fin k₁ → Fin n) (t₂ : Fin k₂ → Fin n) : Prop :=
  bitNat (tupleVal t₁) (tupleVal t₂)

/-! ## Guarded Halving Relation and Lemma 4.7 (`O((log₂ n)^i)` Recursion Depth) -/

/-- The literal unguarded lexicographic halving relation from Definition 4.6
(`arxiv_ringcircs.tex:1136`): `∃ j, z j ≤ y j / 2 ∧ ∀ k < j, z k ≤ y k`. -/
def nonStrictLexHalfRel {i : ℕ} (y z : Fin i → ℕ) : Prop :=
  ∃ j : Fin i, z j ≤ y j / 2 ∧ ∀ k : Fin i, k < j → z k ≤ y k

/-- **Boundary counterexample for Definition 4.6 (`arxiv_ringcircs.tex:1136`)**: because
`0 ≤ 0 / 2`, the literal non-strict halving guard permits a self-loop at the all-zero tuple. -/
theorem nonStrictLexHalfRel_self_zero {i : ℕ} (hi : 0 < i) :
    nonStrictLexHalfRel (fun _ : Fin i => 0) (fun _ : Fin i => 0) :=
  ⟨⟨0, hi⟩, by simp, fun _ _ => le_rfl⟩

/-- The sharpened strict lexicographic halving relation (`0 < y j ∧ z j ≤ y j / 2` at the
halving coordinate `j`, with `z k ≤ y k` at all more significant coordinates `k < j`), which
rules out the self-loop at `0` while holding on every step of `seqD` and Figure 1. -/
def strictLexHalfRel {i : ℕ} (y z : Fin i → ℕ) : Prop :=
  ∃ j : Fin i, 0 < y j ∧ z j ≤ y j / 2 ∧ ∀ k : Fin i, k < j → z k ≤ y k

/-- Number of halvings required to reduce `m : ℕ` to `0`: `0` if `m = 0`, else `⌊log₂ m⌋ + 1`. -/
def halvingRank (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log 2 m + 1

@[simp]
theorem halvingRank_zero : halvingRank 0 = 0 := by
  simp [halvingRank]

theorem halvingRank_mono {a b : ℕ} (h : a ≤ b) : halvingRank a ≤ halvingRank b := by
  unfold halvingRank
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    exact Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem halvingRank_lt_of_half_pos {y z : ℕ} (hy : 0 < y) (hz : z ≤ y / 2) :
    halvingRank z < halvingRank y := by
  unfold halvingRank
  have hyne : y ≠ 0 := by omega
  simp only [hyne, ↓reduceIte]
  by_cases hzn : z = 0
  · simp [hzn]
  · simp only [hzn, ↓reduceIte]
    have h2z : 2 * z ≤ y := by omega
    have hlog2 : Nat.log 2 z + 1 = Nat.log 2 (2 * z) := by
      have hzpos : 0 < z := by omega
      rw [mul_comm 2 z, Nat.log_mul_base (by omega) (by omega)]
    have hmono : Nat.log 2 (2 * z) ≤ Nat.log 2 y := Nat.log_mono_right h2z
    omega

theorem halvingRank_lt_base {m M : ℕ} (hm : m ≤ M) : halvingRank m < Nat.log 2 M + 2 := by
  have hmono := halvingRank_mono hm
  unfold halvingRank at hmono ⊢
  split_ifs at hmono ⊢ <;> omega

/-- Base-`(⌊log₂ M⌋ + 2)` rank of an `i`-tuple `y : Fin i → ℕ` whose coordinates lie in `[0, M]`,
measuring the worst-case number of strict lexicographic halving steps remaining before `0`. -/
def gfrRank (M : ℕ) {i : ℕ} (y : Fin i → ℕ) : ℕ :=
  ∑ j : Fin i, halvingRank (y j) * (Nat.log 2 M + 2) ^ (i - 1 - j.val)

@[simp]
theorem gfrRank_zero (M : ℕ) (y : Fin 0 → ℕ) : gfrRank M y = 0 := by
  simp [gfrRank]

theorem gfrRank_succ (M : ℕ) {i : ℕ} (y : Fin (i + 1) → ℕ) :
    gfrRank M y =
      halvingRank (y 0) * (Nat.log 2 M + 2) ^ i + gfrRank M (fun j : Fin i => y j.succ) := by
  unfold gfrRank
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : i - (j.val + 1) = i - 1 - j.val := by omega
  rw [hsub]

/-- **Figure 1 check** (`arxiv_ringcircs.tex:1042`): for base `5` (`M = 4`, `i = 3`), the initial
tuple `444` has exact rank `63 = (⌊log₂ 4⌋ + 2)³ - 1`. -/
theorem example_figure1_gfrRank :
    gfrRank 4 (![4, 4, 4] : Fin 3 → ℕ) = 63 := by
  have hlog4 : Nat.log 2 4 = 2 := by decide
  simp [gfrRank, halvingRank, Fin.sum_univ_three, hlog4]

theorem gfrRank_lt_pow (M : ℕ) :
    ∀ {i : ℕ} {y : Fin i → ℕ}, (∀ j, y j ≤ M) → gfrRank M y < (Nat.log 2 M + 2) ^ i
  | 0, y, _ => by simp [gfrRank_zero]
  | i + 1, y, hy => by
    rw [gfrRank_succ]
    have htail := gfrRank_lt_pow M (fun j : Fin i => hy j.succ)
    have h0 : halvingRank (y 0) + 1 ≤ Nat.log 2 M + 2 := halvingRank_lt_base (hy 0)
    calc halvingRank (y 0) * (Nat.log 2 M + 2) ^ i + gfrRank M (fun j : Fin i => y j.succ)
        < halvingRank (y 0) * (Nat.log 2 M + 2) ^ i + (Nat.log 2 M + 2) ^ i :=
          Nat.add_lt_add_left htail _
      _ = (halvingRank (y 0) + 1) * (Nat.log 2 M + 2) ^ i := by ring
      _ ≤ (Nat.log 2 M + 2) * (Nat.log 2 M + 2) ^ i := Nat.mul_le_mul_right _ h0
      _ = (Nat.log 2 M + 2) ^ (i + 1) := by rw [pow_succ']

theorem gfrRank_le_max (M : ℕ) {i : ℕ} {y : Fin i → ℕ} (hy : ∀ j, y j ≤ M) :
    gfrRank M y ≤ (Nat.log 2 M + 2) ^ i - 1 := by
  have hlt := gfrRank_lt_pow M hy
  omega

/-- Every strict lexicographic halving step strictly decreases `gfrRank M`. -/
theorem gfrRank_lt_of_strictLexHalfRel (M : ℕ) :
    ∀ {i : ℕ} {y z : Fin i → ℕ},
      (∀ j, y j ≤ M) → (∀ j, z j ≤ M) → strictLexHalfRel y z → gfrRank M z < gfrRank M y
  | 0, _, _, _, _, ⟨j, _⟩ => j.elim0
  | i + 1, y, z, hy, hz, ⟨j, hypos, hhalf, hpre⟩ => by
    rw [gfrRank_succ, gfrRank_succ]
    refine Fin.cases
      (motive := fun j => 0 < y j → z j ≤ y j / 2 → (∀ k : Fin (i + 1), k < j → z k ≤ y k) → _)
      (fun hy0 hhalf0 _ => ?_) (fun j' hyj hhalfj hprej => ?_) j hypos hhalf hpre
    · have h0 : halvingRank (z 0) + 1 ≤ halvingRank (y 0) :=
        halvingRank_lt_of_half_pos hy0 hhalf0
      have hztail := gfrRank_lt_pow M (fun k : Fin i => hz k.succ)
      calc halvingRank (z 0) * (Nat.log 2 M + 2) ^ i + gfrRank M (fun k : Fin i => z k.succ)
          < halvingRank (z 0) * (Nat.log 2 M + 2) ^ i + (Nat.log 2 M + 2) ^ i :=
            Nat.add_lt_add_left hztail _
        _ = (halvingRank (z 0) + 1) * (Nat.log 2 M + 2) ^ i := by ring
        _ ≤ halvingRank (y 0) * (Nat.log 2 M + 2) ^ i := Nat.mul_le_mul_right _ h0
        _ ≤ halvingRank (y 0) * (Nat.log 2 M + 2) ^ i + gfrRank M (fun k : Fin i => y k.succ) :=
            Nat.le_add_right _ _
    · have h0le : halvingRank (z 0) ≤ halvingRank (y 0) :=
        halvingRank_mono (hprej 0 (Fin.succ_pos j'))
      have htailRel : strictLexHalfRel (fun k : Fin i => y k.succ) (fun k : Fin i => z k.succ) :=
        ⟨j', hyj, hhalfj, fun k hk => hprej k.succ (Fin.succ_lt_succ_iff.mpr hk)⟩
      have htailLt := gfrRank_lt_of_strictLexHalfRel M
        (fun k : Fin i => hy k.succ) (fun k : Fin i => hz k.succ) htailRel
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h0le) htailLt

/-- Well-foundedness of strict lexicographic halving on tuples of `c`-digit base-`n` indices. -/
theorem strictLexHalfRel_tuple_wf (n c i : ℕ) (hn : 0 < n) :
    WellFounded (fun z y : Fin i → Fin c → Fin n =>
      strictLexHalfRel (fun j => tupleVal (y j)) (fun j => tupleVal (z j))) := by
  refine Subrelation.wf ?_ (InvImage.wf
    (fun y : Fin i → Fin c → Fin n => gfrRank (n ^ c - 1) (fun j => tupleVal (y j)))
    Nat.lt_wfRel.wf)
  intro z y hrel
  have hle : ∀ u : Fin i → Fin c → Fin n, ∀ j, tupleVal (u j) ≤ n ^ c - 1 := fun u j => by
    have hlt := tupleVal_lt hn (u j)
    omega
  exact gfrRank_lt_of_strictLexHalfRel (n ^ c - 1) (hle y) (hle z) hrel

private theorem nat_log_pow_le (n c : ℕ) : Nat.log 2 (n ^ c) ≤ c * (Nat.log 2 n + 1) := by
  cases c with
  | zero => simp
  | succ c =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      have hpow : n ^ (c + 1) < (2 ^ (Nat.log 2 n + 1)) ^ (c + 1) :=
        Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero c)
      rw [← pow_mul, mul_comm] at hpow
      exact le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hpow)

/-- **Lemma 4.7** (`\label{lemma:gfr-yields-logarithmic-depth}`, `arxiv_ringcircs.tex:1165-1193`):
every strict lexicographic halving chain over `i`-tuples of `c`-digit base-`n` indices has
length at most `(⌊log₂ (n^c - 1)⌋ + 2)^i - 1 ≤ (c + 2)^i · (⌊log₂ n⌋ + 1)^i = O((log₂ n)^i)`. -/
theorem gfr_recursion_depth_bound {n c i L : ℕ} (hn : 0 < n)
    (chain : ℕ → Fin i → Fin c → Fin n)
    (hstep : ∀ t < L,
      strictLexHalfRel (fun j => tupleVal (chain t j)) (fun j => tupleVal (chain (t + 1) j))) :
    L ≤ (Nat.log 2 (n ^ c - 1) + 2) ^ i - 1 ∧
      L ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := by
  have hle : ∀ t j, tupleVal (chain t j) ≤ n ^ c - 1 := fun t j => by
    have hlt := tupleVal_lt hn (chain t j)
    omega
  have hdesc : ∀ t ≤ L,
      gfrRank (n ^ c - 1) (fun j => tupleVal (chain t j)) + t ≤
        gfrRank (n ^ c - 1) (fun j => tupleVal (chain 0 j)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (by omega)
      have hlt := gfrRank_lt_of_strictLexHalfRel (n ^ c - 1) (hle t) (hle (t +
        1)) (hstep t (by omega))
      omega
  have hL1 : L ≤ (Nat.log 2 (n ^ c - 1) + 2) ^ i - 1 := by
    have h0 := hdesc L le_rfl
    have hmax := gfrRank_le_max (n ^ c - 1) (hle 0)
    omega
  have hbase : Nat.log 2 (n ^ c - 1) + 2 ≤ (c + 2) * (Nat.log 2 n + 1) := by
    have h1 : Nat.log 2 (n ^ c - 1) ≤ Nat.log 2 (n ^ c) := Nat.log_mono_right (Nat.sub_le _ _)
    have h2 : Nat.log 2 (n ^ c) ≤ c * (Nat.log 2 n + 1) := nat_log_pow_le n c
    have h3 : 2 ≤ 2 * (Nat.log 2 n + 1) := by omega
    calc Nat.log 2 (n ^ c - 1) + 2
        ≤ c * (Nat.log 2 n + 1) + 2 * (Nat.log 2 n + 1) := by omega
      _ = (c + 2) * (Nat.log 2 n + 1) := by ring
  have hL2 : L ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := by
    calc L ≤ (Nat.log 2 (n ^ c - 1) + 2) ^ i - 1 := hL1
      _ ≤ (Nat.log 2 (n ^ c - 1) + 2) ^ i := Nat.sub_le _ _
      _ ≤ ((c + 2) * (Nat.log 2 n + 1)) ^ i := Nat.pow_le_pow_left hbase i
      _ = (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := mul_pow _ _ _
  exact ⟨hL1, hL2⟩

/-! ## Definitions 4.10–4.12, Lemma 4.14, and Observation 4.15: The Sequence `d(n, c, i)` -/

/-- **Definition 4.10** (`arxiv_ringcircs.tex:1224-1231`): length-`ℓ` unary encoding
`un_ℓ(m) = 0^{ℓ - m} 1^m`. -/
def unaryEnc (ℓ m : ℕ) : List Bool :=
  List.replicate (ℓ - m) false ++ List.replicate m true

theorem unaryEnc_length {ℓ m : ℕ} (hm : m ≤ ℓ) : (unaryEnc ℓ m).length = ℓ := by
  simp [unaryEnc]
  omega

/-- **Definition 4.11** (`arxiv_ringcircs.tex:1233-1243`): value `uval(a)` of a unary-encoded
binary string `0^{k-m} 1^m`, returning `m`. -/
def uval (w : List Bool) : ℕ :=
  w.count true

@[simp]
theorem uval_unaryEnc (ℓ m : ℕ) : uval (unaryEnc ℓ m) = m := by
  simp [uval, unaryEnc, List.count_append, List.count_replicate]

/-- Binary (MSB-first) numerical value of a bit list. -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + binVal bs

theorem binVal_append (u v : List Bool) :
    binVal (u ++ v) = binVal u * 2 ^ v.length + binVal v := by
  induction u with
  | nil => simp [binVal]
  | cons b bs ih =>
    simp only [List.cons_append, binVal, List.length_append, pow_add, ih]
    ring

theorem binVal_replicate_false (k : ℕ) : binVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, binVal, ih]

theorem binVal_replicate_true (m : ℕ) : binVal (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, binVal, ↓reduceIte, one_mul, List.length_replicate, ih]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [pow_succ']
    omega

/-- **Remark 4.13 foundation** (`arxiv_ringcircs.tex:1338-1340`): the binary value of
`unaryEnc ℓ m` is `2^m - 1`, so decrementing `m` by `1` corresponds to integer division by `2`. -/
theorem binVal_unaryEnc (ℓ m : ℕ) : binVal (unaryEnc ℓ m) = 2 ^ m - 1 := by
  rw [unaryEnc, binVal_append, binVal_replicate_false, zero_mul, zero_add, binVal_replicate_true]

theorem binVal_unaryEnc_pred (ℓ m : ℕ) (hm : 0 < m) :
    binVal (unaryEnc ℓ (m - 1)) = binVal (unaryEnc ℓ m) / 2 := by
  rw [binVal_unaryEnc, binVal_unaryEnc]
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ']
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-- Base-`B` digit vector of the `t`-th countdown element (`B^i - 1 - t`) in `seqD`. -/
def seqDDigit (B i t : ℕ) (j : Fin i) : ℕ :=
  ((B ^ i - 1 - t) / B ^ (i - 1 - j.val)) % B

/-- **Definition 4.12** (`\label{definition:sequence_d}`, `arxiv_ringcircs.tex:1247-1263`):
the sequence `d(n, c, i)` of `i`-tuples of length-`(c · ⌊log₂ n⌋ - 1)` unary encodings counting
down from `(1⋯1, …, 1⋯1)` to `(0⋯0, …, 0⋯0)`. -/
def seqD (n c i : ℕ) : List (Fin i → List Bool) :=
  let B := c * Nat.log 2 n
  List.ofFn fun t : Fin (B ^ i) =>
    fun j : Fin i => unaryEnc (B - 1) (seqDDigit B i t.val j)

/-- **Lemma 4.14** (`\label{lemma:seq_d_length}`, `arxiv_ringcircs.tex:1351-1357`):
`d(n, c, i)` has exact length `c^i · ⌊log₂ n⌋^i`. -/
theorem seqD_length (n c i : ℕ) : (seqD n c i).length = c ^ i * (Nat.log 2 n) ^ i := by
  simp [seqD, mul_pow]

/-- **Figures 2 & 3 length checks** (`arxiv_ringcircs.tex:1342-1348`): `|d(8, 1, 2)| = 9` and
`|d(8, 2, 2)| = 36`. -/
theorem seqD_examples_length :
    (seqD 8 1 2).length = 9 ∧ (seqD 8 2 2).length = 36 := by
  rw [seqD_length, seqD_length]
  have hlog8 : Nat.log 2 8 = 3 := by decide
  rw [hlog8]
  norm_num

private theorem baseDigits_pred_step {B : ℕ} (hB : 1 ≤ B) :
    ∀ {i r : ℕ}, 0 < r → r < B ^ i →
      ∃ j : Fin i,
        0 < (r / B ^ (i - 1 - j.val)) % B ∧
        ((r - 1) / B ^ (i - 1 - j.val)) % B = (r / B ^ (i - 1 - j.val)) % B - 1 ∧
        ∀ k : Fin i, k < j →
          ((r - 1) / B ^ (i - 1 - k.val)) % B = (r / B ^ (i - 1 - k.val)) % B
  | 0, r, hr, hlt => by simp at hlt; omega
  | i + 1, r, hr, hlt => by
    have hBpow : 0 < B ^ i := pow_pos (by omega) i
    have hdivLt : r / B ^ i < B := by
      rw [Nat.div_lt_iff_lt_mul hBpow]
      simpa [pow_succ'] using hlt
    have hdivPredLt : (r - 1) / B ^ i < B := lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le r 1))
      hdivLt
    by_cases hmod : 0 < r % B ^ i
    · have hmodLt : r % B ^ i < B ^ i := Nat.mod_lt r hBpow
      have hdivEq : (r - 1) / B ^ i = r / B ^ i := by
        have hdecomp : r - 1 = B ^ i * (r / B ^ i) + (r % B ^ i - 1) := by
          have := Nat.div_add_mod r (B ^ i)
          omega
        have hzero : (r % B ^ i - 1) / B ^ i = 0 := Nat.div_eq_of_lt (by omega)
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_div hBpow, hzero, add_zero]
      have hmodEq : (r - 1) % B ^ i = r % B ^ i - 1 := by
        have hdecomp : r - 1 = B ^ i * (r / B ^ i) + (r % B ^ i - 1) := by
          have := Nat.div_add_mod r (B ^ i)
          omega
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨j', hjpos, hjdec, hjpre⟩ := baseDigits_pred_step hB hmod hmodLt
      have hmodTail : ∀ (x : ℕ) (k : Fin i),
          (x / B ^ (i - 1 - k.val)) % B = ((x % B ^ i) / B ^ (i - 1 - k.val)) % B := fun x k => by
        have hk := congrArg Fin.val (valToTuple_succ_tail (by omega : 0 < B) i x k)
        simp only [valToTuple, Nat.add_sub_cancel, Fin.val_succ] at hk
        have hsub : i - (k.val + 1) = i - 1 - k.val := by omega
        rwa [hsub] at hk
      refine ⟨j'.succ, ?_, ?_, ?_⟩
      · have hsub : i + 1 - 1 - j'.succ.val = i - 1 - j'.val := by
          simp only [Fin.val_succ]; omega
        rw [hsub, hmodTail r j']
        exact hjpos
      · have hsub : i + 1 - 1 - j'.succ.val = i - 1 - j'.val := by
          simp only [Fin.val_succ]; omega
        rw [hsub, hmodTail (r - 1) j', hmodTail r j', hmodEq]
        exact hjdec
      · intro k hk
        refine Fin.cases
          (motive := fun k => k < j'.succ →
            (r - 1) / B ^ (i + 1 - 1 - k.val) % B = r / B ^ (i + 1 - 1 - k.val) % B)
          (fun _ => by simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hdivEq])
          (fun k' hk' => ?_) k hk
        have hsub : i + 1 - 1 - k'.succ.val = i - 1 - k'.val := by
          simp only [Fin.val_succ]; omega
        rw [hsub, hmodTail (r - 1) k', hmodTail r k', hmodEq]
        exact hjpre k' (Fin.succ_lt_succ_iff.mp hk')
    · have hmod0 : r % B ^ i = 0 := Nat.eq_zero_of_not_pos hmod
      have hdivPos : 0 < r / B ^ i := by
        by_contra h0
        have hq : r / B ^ i = 0 := Nat.eq_zero_of_not_pos h0
        have h1 := Nat.div_add_mod r (B ^ i)
        rw [hq, hmod0] at h1
        omega
      have hdivPred : (r - 1) / B ^ i = r / B ^ i - 1 := by
        have hdecomp : r - 1 = B ^ i * (r / B ^ i - 1) + (B ^ i - 1) := by
          have h1 := Nat.div_add_mod r (B ^ i)
          rw [hmod0, add_zero] at h1
          have hmul : B ^ i * (r / B ^ i - 1) + B ^ i = B ^ i * (r / B ^ i) := by
            rw [← mul_add_one, Nat.sub_add_cancel (show 1 ≤ r / B ^ i from hdivPos)]
          omega
        have hzero : (B ^ i - 1) / B ^ i = 0 := Nat.div_eq_of_lt (by omega)
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_div hBpow, hzero, add_zero]
      refine ⟨0, ?_, ?_, fun k hk => absurd hk (Fin.not_lt_zero k)⟩
      · simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Nat.mod_eq_of_lt hdivLt]
        exact hdivPos
      · simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Nat.mod_eq_of_lt hdivLt,
          hdivPred]
        exact Nat.mod_eq_of_lt (by omega)

/-- Every consecutive transition `t → t + 1` in `seqD n c i` strictly decreases the tuple of
binary values under `strictLexHalfRel`. -/
theorem seqD_step_strictLexHalfRel {n c i t : ℕ} (ht : t + 1 < (c * Nat.log 2 n) ^ i) :
    let B := c * Nat.log 2 n
    strictLexHalfRel
      (fun j : Fin i => binVal (unaryEnc (B - 1) (seqDDigit B i t j)))
      (fun j : Fin i => binVal (unaryEnc (B - 1) (seqDDigit B i (t + 1) j))) := by
  intro B
  have hBpos : 1 ≤ B := by
    dsimp only [B]
    by_contra h0
    have hB0 : c * Nat.log 2 n = 0 := by omega
    rw [hB0] at ht
    cases i with
    | zero => simp only [pow_zero] at ht; omega
    | succ i => simp only [zero_pow (Nat.succ_ne_zero i)] at ht; omega
  set r := B ^ i - 1 - t
  have hltB : t + 1 < B ^ i := ht
  have hrpos : 0 < r := by omega
  have hrlt : r < B ^ i := by omega
  have hr1 : B ^ i - 1 - (t + 1) = r - 1 := by omega
  obtain ⟨j, hjpos, hjdec, hjpre⟩ := baseDigits_pred_step hBpos hrpos hrlt
  refine ⟨j, ?_, ?_, ?_⟩
  · dsimp only
    rw [binVal_unaryEnc]
    have hpow : 2 ≤ 2 ^ seqDDigit B i t j := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ seqDDigit B i t j := Nat.pow_le_pow_right (by omega) hjpos
    omega
  · dsimp only
    have hdig : seqDDigit B i (t + 1) j = seqDDigit B i t j - 1 := by
      dsimp only [seqDDigit]
      rw [hr1]
      exact hjdec
    rw [hdig, binVal_unaryEnc_pred _ (seqDDigit B i t j) hjpos]
  · intro k hk
    dsimp only
    have hdig : seqDDigit B i (t + 1) k = seqDDigit B i t k := by
      dsimp only [seqDDigit]
      rw [hr1]
      exact hjpre k hk
    rw [hdig]

/-- **Observation 4.15** (`arxiv_ringcircs.tex:1364-1372`): for `n ≥ 1`, `c : ℕ`, and
`ℓ ≤ c · ⌊log₂ n⌋`, we have `2^ℓ - 1 < n^c`, so `2^ℓ - 1` fits in a length-`c` base-`n` tuple. -/
theorem obs_two_pow_sub_one_lt_pow {n c ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ c * Nat.log 2 n) :
    2 ^ ℓ - 1 < n ^ c := by
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow : 2 ^ ℓ ≤ n ^ c := by
    calc 2 ^ ℓ ≤ 2 ^ (c * Nat.log 2 n) := Nat.pow_le_pow_right (by omega) hℓ
      _ = (2 ^ Nat.log 2 n) ^ c := by rw [mul_comm, pow_mul]
      _ ≤ n ^ c := Nat.pow_le_pow_left hlog c
  have h1 : 1 ≤ n ^ c := Nat.one_le_pow c n hn
  omega

/-- Base-`n` encoding of the `t`-th element of `seqD n c i` as an `i`-tuple of `c`-digit base-`n`
tuples. -/
def seqDCode {n : ℕ} (hn : 0 < n) (c i t : ℕ) : Fin i → Fin c → Fin n :=
  let B := c * Nat.log 2 n
  fun j => valToTuple hn c (binVal (unaryEnc (B - 1) (seqDDigit B i t j)))

theorem tupleVal_seqDCode {n : ℕ} (hn : 0 < n) (c i t : ℕ) (j : Fin i) :
    tupleVal (seqDCode hn c i t j) =
      binVal (unaryEnc (c * Nat.log 2 n - 1) (seqDDigit (c * Nat.log 2 n) i t j)) := by
  unfold seqDCode
  rw [binVal_unaryEnc]
  refine tupleVal_valToTuple hn (obs_two_pow_sub_one_lt_pow hn ?_)
  by_cases hB : c * Nat.log 2 n = 0
  · cases i with
    | zero => exact j.elim0
    | succ i' =>
      simp only [seqDDigit, hB, zero_pow (Nat.succ_ne_zero i'), Nat.zero_sub, Nat.zero_div,
        Nat.zero_mod, le_refl]
  · exact le_of_lt (Nat.mod_lt _ (by omega))

theorem seqDCode_step_strictLexHalfRel {n : ℕ} (hn : 0 < n) {c i t : ℕ}
    (ht : t + 1 < (c * Nat.log 2 n) ^ i) :
    strictLexHalfRel
      (fun j => tupleVal (seqDCode hn c i t j))
      (fun j => tupleVal (seqDCode hn c i (t + 1) j)) := by
  have h1 : (fun j => tupleVal (seqDCode hn c i t j)) =
      fun j => binVal (unaryEnc (c * Nat.log 2 n - 1) (seqDDigit (c * Nat.log 2 n) i t j)) := by
    funext j; exact tupleVal_seqDCode hn c i t j
  have h2 : (fun j => tupleVal (seqDCode hn c i (t + 1) j)) =
      fun j => binVal (unaryEnc (c * Nat.log 2 n - 1) (seqDDigit (c * Nat.log 2 n) i (t +
        1) j)) := by
    funext j; exact tupleVal_seqDCode hn c i (t + 1) j
  rw [h1, h2]
  exact seqD_step_strictLexHalfRel ht

/-- Strict lexicographic halving is transitive. -/
theorem strictLexHalfRel_trans {i : ℕ} {a b c : Fin i → ℕ}
    (hab : strictLexHalfRel a b) (hbc : strictLexHalfRel b c) :
    strictLexHalfRel a c := by
  obtain ⟨j₁, ha₁, hhalf₁, hpre₁⟩ := hab
  obtain ⟨j₂, hb₂, hhalf₂, hpre₂⟩ := hbc
  by_cases hle : j₁ ≤ j₂
  · refine ⟨j₁, ha₁, ?_, fun k hk => (hpre₂ k (lt_of_lt_of_le hk hle)).trans (hpre₁ k hk)⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact (hhalf₂.trans (Nat.div_le_self _ 2)).trans hhalf₁
    · exact (hpre₂ j₁ hlt).trans hhalf₁
  · have hlt : j₂ < j₁ := lt_of_not_ge hle
    have hba₂ : b j₂ ≤ a j₂ := hpre₁ j₂ hlt
    refine ⟨j₂, lt_of_lt_of_le hb₂ hba₂, hhalf₂.trans (Nat.div_le_div_right hba₂),
      fun k hk => (hpre₂ k hk).trans (hpre₁ k (hk.trans hlt))⟩

/-- Any strictly increasing pair of positions `t₁ < t₂ < (c * ⌊log₂ n⌋) ^ i` in `seqDCode`
satisfies `strictLexHalfRel`. -/
theorem seqDCode_lt_strictLexHalfRel {n : ℕ} (hn : 0 < n) {c i t₁ t₂ : ℕ}
    (hlt : t₁ < t₂) (ht₂ : t₂ < (c * Nat.log 2 n) ^ i) :
    strictLexHalfRel
      (fun j => tupleVal (seqDCode hn c i t₁ j))
      (fun j => tupleVal (seqDCode hn c i t₂ j)) := by
  induction t₂ with
  | zero => omega
  | succ m ih =>
    have hstep := seqDCode_step_strictLexHalfRel hn (c := c) (i := i) (t := m) ht₂
    by_cases hEq : t₁ = m
    · subst hEq; exact hstep
    · exact strictLexHalfRel_trans (ih (by omega) (by omega)) hstep

/-! ## Lemmas 4.16 & 4.17: Balanced DAGs and `seqD`-Prefixed Circuit Normal Form -/

/-- **Lemma 4.16 (AC case)** (`\label{lemma:balanced_dag}`, `arxiv_ringcircs.tex:1392-1418`):
every `AC^i_R` language is decided by an `AC^i_R` family of balanced simple-DAG circuits. -/
theorem exists_balanced_family_AC {R : Type u} [CommRing R] [LT R] {i : ℕ}
    {L : Language R} (hL : L ∈ ACRing R i) :
    ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : AlgebraicCircuit R n 1,
        IsSimpleDAG C ∧ IsBalancedDAG C ∧ ProgramHasUniformDepths C.program ∧
        DecidesSlice C (L.slice n) ∧
        C.depth ≤ c_depth * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n :=
  exists_balanced_family_of_mem_AC hL

/-- **Lemma 4.16 (NC case)** (`\label{lemma:balanced_dag}`, `arxiv_ringcircs.tex:1392-1418`):
every `NC^i_R` language is decided by an `NC^i_R` family of balanced fan-in-2 simple-DAG
circuits. -/
theorem exists_balanced_family_NC {R : Type u} [CommRing R] [LT R] {i : ℕ}
    {L : Language R} (hL : L ∈ NCRing R i) :
    ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : AlgebraicCircuit R n 1,
        IsSimpleDAG C ∧ IsBalancedDAG C ∧ ProgramHasUniformDepths C.program ∧
        C.FanInAtMost 2 ∧ DecidesSlice C (L.slice n) ∧
        C.depth ≤ c_depth * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n :=
  exists_balanced_family_of_mem_NC hL

/-- Append `k` unary identity (`add 0`) padding gates on top of the output wire of `C`. -/
def padOutput {R : Type u} [CommSemiring R] {n : ℕ} (C : AlgebraicCircuit R n 1) :
    ℕ → AlgebraicCircuit R n 1
  | 0 => C
  | k + 1 =>
    let C' := padOutput C k
    { size := C'.size + 1
      program := .gate C'.program { op := .add 0, wires := fun _ => C'.outputs 0 }
      outputs := fun _ => Wire.gate (Fin.last C'.size) }

private theorem padOutput_eval {R : Type u} [CommSemiring R] [LT R] {n : ℕ}
    (C : AlgebraicCircuit R n 1) (k : ℕ) (x : Fin n → R) :
    (padOutput C k).eval (algInterpretation R) x 0 = C.eval (algInterpretation R) x 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((padOutput C k).program.gate
        ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).trace (algInterpretation R) x
        (.gate (Fin.last (padOutput C k).size)) = _
    rw [Program.trace_gate_last, algInterpretation_add, Fin.sum_univ_one]
    exact ih

private theorem padOutput_size {R : Type u} [CommSemiring R] {n : ℕ}
    (C : AlgebraicCircuit R n 1) (k : ℕ) :
    (padOutput C k).size = C.size + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (padOutput C k).size + 1 = C.size + (k + 1)
    omega

private theorem wire_renaming_castSucc_inj_core {n g : ℕ} :
    Function.Injective (Wire.Renaming.castSucc : Wire n g → Wire n (g + 1)) := by
  intro a b h
  cases a with
  | input i =>
    cases b with
    | input j => exact congrArg Wire.input (Wire.input.inj h)
    | gate j => cases h
  | gate i =>
    cases b with
    | input j => cases h
    | gate j =>
      change Wire.gate i.castSucc = Wire.gate j.castSucc at h
      exact congrArg Wire.gate (Fin.castSucc_inj.mp (Wire.gate.inj h))

private theorem padOutput_isSimpleDAG {R : Type u} [CommSemiring R] {n : ℕ}
    (C : AlgebraicCircuit R n 1) (hsimp : IsSimpleDAG C) (k : ℕ) :
    IsSimpleDAG (padOutput C k) := by
  induction k with
  | zero => exact hsimp
  | succ k ih =>
    rw [isSimpleDAG_iff] at ih ⊢
    intro m
    induction m using Fin.lastCases with
    | last =>
      change Function.Injective (((padOutput C k).program.gate
        ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).lines (Fin.last (padOutput C k).size)).wires
      rw [Program.lines_gate_last]
      dsimp only [Line.mapWires_op]
      intro a b _
      apply Fin.ext
      have ha : a.1 < 1 := a.isLt
      have hb : b.1 < 1 := b.isLt
      omega
    | cast m' =>
      change Function.Injective (((padOutput C k).program.gate
        ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).lines m'.castSucc).wires
      rw [Program.lines_gate_castSucc]
      intro a b hab
      exact ih m' (wire_renaming_castSucc_inj_core hab)

private theorem padOutput_fanIn {R : Type u} [CommSemiring R] {n b : ℕ}
    (C : AlgebraicCircuit R n 1) (hfan : C.FanInAtMost b) (hb : 1 ≤ b) (k : ℕ) :
    (padOutput C k).FanInAtMost b := by
  induction k with
  | zero => exact hfan
  | succ k ih =>
    exact ⟨ih, hb⟩

private theorem line_depth_unary_add_core {R : Type u} {n g : ℕ}
    (p : Program (algSignature R) n g) (w : Wire n g) :
    Line.depth (σ := algSignature R) ⟨AlgOp.add 0, fun _ => w⟩ p.wireDepths =
      p.wireDepths w + 1 := by
  set L : Line (algSignature R) n g := ⟨AlgOp.add 0, fun _ => w⟩
  apply le_antisymm
  · exact (Line.depth_le_add_one_iff L p.wireDepths).mpr fun _ => le_rfl
  · have hp : 0 < L.depth p.wireDepths := Line.depth_pos L p.wireDepths
    have h0 : p.wireDepths w ≤ L.depth p.wireDepths - 1 :=
      (Line.depth_le_add_one_iff L p.wireDepths (d := L.depth p.wireDepths - 1)).mp (by omega) 0
    omega

private theorem wire_renaming_castSucc_eq_core {n g : ℕ} (u : Wire n g) :
    (Wire.Renaming.castSucc : Wire n g → Wire n (g + 1)) u = u.castSucc := by
  cases u <;> rfl

private theorem padOutput_uniformDepths {R : Type u} [CommSemiring R] {n : ℕ}
    (C : AlgebraicCircuit R n 1) (hunif : ProgramHasUniformDepths C.program) (k : ℕ) :
    ProgramHasUniformDepths (padOutput C k).program := by
  induction k with
  | zero => exact hunif
  | succ k ih =>
    rw [programHasUniformDepths_iff] at ih ⊢
    intro m
    induction m using Fin.lastCases with
    | last =>
      change ∀ a, ((padOutput C k).program.gate
          ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).wireDepths
          ((((padOutput C k).program.gate
            ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).lines
            (Fin.last (padOutput C k).size)).wires a) + 1 =
        ((padOutput C k).program.gate
          ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).wireDepths
          (.gate (Fin.last (padOutput C k).size))
      rw [Program.lines_gate_last, Program.wireDepths_gateWire, Program.depths_gate_last]
      dsimp only [Line.mapWires_op]
      intro a
      rw [Line.mapWires_wires, wire_renaming_castSucc_eq_core, Program.wireDepths_gate_castSucc,
        line_depth_unary_add_core]
    | cast m' =>
      change ∀ a, ((padOutput C k).program.gate
          ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).wireDepths
          ((((padOutput C k).program.gate
            ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).lines m'.castSucc).wires a) + 1 =
        ((padOutput C k).program.gate
          ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).wireDepths (.gate m'.castSucc)
      rw [Program.lines_gate_castSucc, Program.wireDepths_gateWire, Program.depths_gate_castSucc]
      dsimp only [Line.mapWires_op]
      intro a
      rw [Line.mapWires_wires, wire_renaming_castSucc_eq_core, Program.wireDepths_gate_castSucc,
        ← Program.wireDepths_gateWire]
      exact ih m' a

private theorem circuit_depth_eq_outDepth {R : Type u} {n : ℕ} (C : AlgebraicCircuit R n 1) :
    C.depth = C.program.wireDepths (C.outputs 0) :=
  le_antisymm
    ((Circuit.depth_le_iff C).mpr fun j => by rw [Subsingleton.elim j 0]; rfl)
    (C.outputDepths_le_depth 0)

private theorem padOutput_outDepth {R : Type u} [CommSemiring R] {n : ℕ}
    (C : AlgebraicCircuit R n 1) (k : ℕ) :
    (padOutput C k).program.wireDepths ((padOutput C k).outputs 0) =
      C.program.wireDepths (C.outputs 0) + k := by
  induction k with
  | zero => simp [padOutput]
  | succ k ih =>
    change ((padOutput C k).program.gate
        ⟨.add 0, fun _ => (padOutput C k).outputs 0⟩).wireDepths
        (.gate (Fin.last (padOutput C k).size)) = _
    rw [Program.wireDepths_gateWire, Program.depths_gate_last, line_depth_unary_add_core, ih]
    omega

private theorem padOutput_depth {R : Type u} [CommSemiring R] {n : ℕ}
    (C : AlgebraicCircuit R n 1) (k : ℕ) :
    (padOutput C k).depth = C.depth + k := by
  rw [circuit_depth_eq_outDepth, circuit_depth_eq_outDepth, padOutput_outDepth]

/-- **Lemma 4.17** (`\label{lemma:normal_form_seq_d}`, `arxiv_ringcircs.tex:1425-1451`, AC case):
for `i ≥ 1` and `L ∈ AC^i_R`, there exist constants `c ≥ 1`, `m ≥ 1`, and a polynomially bounded
`s` such that for every `n ≥ 2` there is a balanced simple-DAG circuit `C` deciding `L.slice n`
of size `≤ s n` and depth `≤ (c · ⌊log₂ n⌋)^i - 1`, together with an injective gate numbering
`enc : Wire n C.size ↪ (Fin i → Fin c → Fin n) × (Fin m → Fin n)` whose `i · c`-digit prefix
encodes `seqD n c i` at index `(c · ⌊log₂ n⌋)^i - 1 - depth(w)` — hence strictly decreasing
under `strictLexHalfRel` along every edge from a gate to its predecessors, with every
input-to-output path traversing the full sequence `seqD n c i` from `0` to `(c · ⌊log₂ n⌋)^i -
  1`. -/
theorem exists_seqD_normal_form_AC {R : Type u} [CommRing R] [LT R] {i : ℕ} (hi : 1 ≤ i)
    {L : Language R} (hL : L ∈ ACRing R i) :
    ∃ (c k₀ : ℕ) (s : ℕ → ℕ), 1 ≤ c ∧ PolynomiallyBounded s ∧
      ∀ (n : ℕ) (hn : 2 ≤ n),
        let B := c * Nat.log 2 n
        ∃ (C : AlgebraicCircuit R n 1)
          (enc : Wire n C.size ↪ (Fin i → Fin c → Fin n) × (Fin (k₀ + 1) → Fin n)),
          IsSimpleDAG C ∧ ProgramHasUniformDepths C.program ∧
          DecidesSlice C (L.slice n) ∧
          C.depth ≤ B ^ i - 1 ∧
          C.program.wireDepths (C.outputs 0) = B ^ i - 1 ∧
          C.size ≤ s n ∧
          (∀ w : Wire n C.size,
            (enc w).1 = seqDCode (by omega : 0 < n) c i (B ^ i - 1 - C.program.wireDepths w)) ∧
          (∀ j : Fin n, (enc (.input j)).2 (Fin.last k₀) = j) ∧
          (∀ (g : Fin C.size) (a : Fin (C.program.lines g).op.arity),
            C.program.wireDepths (.gate g) ≤ C.depth →
            strictLexHalfRel
              (fun k => tupleVal ((enc (.gate g)).1 k))
              (fun k => tupleVal ((enc ((C.program.lines g).wires a)).1 k))) := by
  obtain ⟨cd, s₀, hs₀, hC⟩ := exists_balanced_family_AC hL
  let c : ℕ := 2 * cd + 2
  have hc1 : 1 ≤ c := by omega
  let s : ℕ → ℕ := fun n => s₀ n + (c * (n + 1)) ^ i
  have hs : PolynomiallyBounded s := by
    dsimp only [s]
    fun_prop
  obtain ⟨k₀, _, hk₀⟩ := exists_pow_ge_add_of_poly hs
  refine ⟨c, k₀, s, hc1, hs, fun n hn => ?_⟩
  have hnPos : 0 < n := by omega
  have hlogPos : 1 ≤ Nat.log 2 n := by
    have h1 : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right hn
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  let B := c * Nat.log 2 n
  have hBge : 2 * (Nat.log 2 n) ≥ Nat.log 2 n + 1 := by omega
  have hDepthBound : cd * (Nat.log 2 n + 1) ^ i < B ^ i := by
    have h1 : (Nat.log 2 n + 1) ^ i ≤ (2 * Nat.log 2 n) ^ i := Nat.pow_le_pow_left hBge i
    have h2 : (cd + 1) * (2 * Nat.log 2 n) ^ i ≤ (c * Nat.log 2 n) ^ i := by
      have hcd : cd + 1 ≤ (cd + 1) ^ i := le_self_pow₀ (by omega) (by omega)
      calc (cd + 1) * (2 * Nat.log 2 n) ^ i
          ≤ (cd + 1) ^ i * (2 * Nat.log 2 n) ^ i := Nat.mul_le_mul_right _ hcd
        _ = ((cd + 1) * (2 * Nat.log 2 n)) ^ i := (mul_pow _ _ _).symm
        _ = ((2 * cd + 2) * Nat.log 2 n) ^ i := by ring_nf
        _ = (c * Nat.log 2 n) ^ i := rfl
    have hpowPos : 0 < (2 * Nat.log 2 n) ^ i := pow_pos (by omega) i
    calc cd * (Nat.log 2 n + 1) ^ i
        ≤ cd * (2 * Nat.log 2 n) ^ i := Nat.mul_le_mul_left cd h1
      _ < (cd + 1) * (2 * Nat.log 2 n) ^ i := by nlinarith
      _ ≤ B ^ i := h2
  obtain ⟨C₀, hsimp₀, -, hunif₀, hdec₀, hd₀, hsz₀⟩ := hC n
  have hd₀lt : C₀.depth < B ^ i := lt_of_le_of_lt hd₀ hDepthBound
  have houtLe : C₀.program.wireDepths (C₀.outputs 0) ≤ B ^ i - 1 := by
    rw [← circuit_depth_eq_outDepth]
    omega
  let pad := B ^ i - 1 - C₀.program.wireDepths (C₀.outputs 0)
  let C := padOutput C₀ pad
  have hCsimp : IsSimpleDAG C := padOutput_isSimpleDAG C₀ hsimp₀ pad
  have hCunif : ProgramHasUniformDepths C.program := padOutput_uniformDepths C₀ hunif₀ pad
  have hCdec : DecidesSlice C (L.slice n) := by
    rw [decidesSlice_iff]
    intro x
    rw [padOutput_eval]
    exact decidesSlice_iff.mp hdec₀ x
  have hCout : C.program.wireDepths (C.outputs 0) = B ^ i - 1 := by
    rw [padOutput_outDepth]
    omega
  have hCd : C.depth ≤ B ^ i - 1 := by
    rw [circuit_depth_eq_outDepth, hCout]
  have hCsz : C.size ≤ s n := by
    rw [padOutput_size]
    have hlogLe : Nat.log 2 n ≤ n + 1 := (Nat.log_le_self 2 n).trans (Nat.le_succ n)
    have hBpow : B ^ i ≤ (c * (n + 1)) ^ i :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left c hlogLe) i
    dsimp only [s, pad]
    omega
  have hcardLe : Fintype.card (Wire n C.size) ≤ Fintype.card (Fin k₀ → Fin n) := by
    have hwireCard : Fintype.card (Wire n C.size) = n + C.size := by
      let e : Wire n C.size ≃ Fin n ⊕ Fin C.size :=
        { toFun := fun | .input j => .inl j | .gate m => .inr m
          invFun := fun | .inl j => .input j | .inr m => .gate m
          left_inv := fun w => by cases w <;> rfl
          right_inv := fun w => by cases w <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [hwireCard, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    exact (Nat.add_le_add_left hCsz n).trans (hk₀ n hn)
  obtain ⟨baseEnc⟩ := Function.Embedding.nonempty_of_card_le hcardLe
  let suffix : Wire n C.size → (Fin (k₀ + 1) → Fin n) := fun w =>
    match w with
    | .input j => Fin.snoc (baseEnc (.input j)) j
    | .gate g => Fin.snoc (baseEnc (.gate g)) ⟨0, hnPos⟩
  have hsuffixInj : Function.Injective suffix := by
    intro w₁ w₂ h
    have hinit : baseEnc w₁ = baseEnc w₂ := by
      funext r
      have hr := congrFun h r.castSucc
      cases w₁ <;> cases w₂ <;> simpa [suffix, Fin.snoc_castSucc] using hr
    exact baseEnc.injective hinit
  let enc : Wire n C.size ↪ (Fin i → Fin c → Fin n) × (Fin (k₀ + 1) → Fin n) :=
    ⟨fun w => (seqDCode hnPos c i (B ^ i - 1 - C.program.wireDepths w), suffix w),
      fun w₁ w₂ h => hsuffixInj (congrArg Prod.snd h)⟩
  refine ⟨C, enc, hCsimp, hCunif, hCdec, hCd, hCout, hCsz, fun w => rfl, fun j => ?_, fun g a => ?_⟩
  · exact Fin.snoc_last (α := fun _ => Fin n) j (baseEnc (.input j))
  · intro hgDepth
    have hstepD : C.program.wireDepths ((C.program.lines g).wires a) + 1 =
        C.program.wireDepths (.gate g) :=
      programHasUniformDepths_iff.mp hCunif g a
    have hgLe : C.program.wireDepths (.gate g) ≤ B ^ i - 1 := hgDepth.trans hCd
    have hgPos : 1 ≤ C.program.wireDepths (.gate g) := by omega
    have hidx : B ^ i - 1 - C.program.wireDepths ((C.program.lines g).wires a) =
        (B ^ i - 1 - C.program.wireDepths (.gate g)) + 1 := by omega
    change strictLexHalfRel
      (fun k => tupleVal (seqDCode hnPos c i (B ^ i - 1 - C.program.wireDepths (.gate g)) k))
      (fun k => tupleVal (seqDCode hnPos c i
        (B ^ i - 1 - C.program.wireDepths ((C.program.lines g).wires a)) k))
    rw [hidx]
    exact seqDCode_step_strictLexHalfRel hnPos (by dsimp only [B] at *; omega)

/-- **Lemma 4.17** (`\label{lemma:normal_form_seq_d}`, `arxiv_ringcircs.tex:1425-1451`, NC case):
the same `seqD`-prefixed normal form preserving fan-in at most `2`. -/
theorem exists_seqD_normal_form_NC {R : Type u} [CommRing R] [LT R] {i : ℕ} (hi : 1 ≤ i)
    {L : Language R} (hL : L ∈ NCRing R i) :
    ∃ (c k₀ : ℕ) (s : ℕ → ℕ), 1 ≤ c ∧ PolynomiallyBounded s ∧
      ∀ (n : ℕ) (hn : 2 ≤ n),
        let B := c * Nat.log 2 n
        ∃ (C : AlgebraicCircuit R n 1)
          (enc : Wire n C.size ↪ (Fin i → Fin c → Fin n) × (Fin (k₀ + 1) → Fin n)),
          IsSimpleDAG C ∧ ProgramHasUniformDepths C.program ∧
          C.FanInAtMost 2 ∧ DecidesSlice C (L.slice n) ∧
          C.depth ≤ B ^ i - 1 ∧
          C.program.wireDepths (C.outputs 0) = B ^ i - 1 ∧
          C.size ≤ s n ∧
          (∀ w : Wire n C.size,
            (enc w).1 = seqDCode (by omega : 0 < n) c i (B ^ i - 1 - C.program.wireDepths w)) ∧
          (∀ j : Fin n, (enc (.input j)).2 (Fin.last k₀) = j) ∧
          (∀ (g : Fin C.size) (a : Fin (C.program.lines g).op.arity),
            C.program.wireDepths (.gate g) ≤ C.depth →
            strictLexHalfRel
              (fun k => tupleVal ((enc (.gate g)).1 k))
              (fun k => tupleVal ((enc ((C.program.lines g).wires a)).1 k))) := by
  obtain ⟨cd, s₀, hs₀, hC⟩ := exists_balanced_family_NC hL
  let c : ℕ := 2 * cd + 2
  have hc1 : 1 ≤ c := by omega
  let s : ℕ → ℕ := fun n => s₀ n + (c * (n + 1)) ^ i
  have hs : PolynomiallyBounded s := by
    dsimp only [s]
    fun_prop
  obtain ⟨k₀, _, hk₀⟩ := exists_pow_ge_add_of_poly hs
  refine ⟨c, k₀, s, hc1, hs, fun n hn => ?_⟩
  have hnPos : 0 < n := by omega
  have hlogPos : 1 ≤ Nat.log 2 n := by
    have h1 : Nat.log 2 2 ≤ Nat.log 2 n := Nat.log_mono_right hn
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  let B := c * Nat.log 2 n
  have hBge : 2 * (Nat.log 2 n) ≥ Nat.log 2 n + 1 := by omega
  have hDepthBound : cd * (Nat.log 2 n + 1) ^ i < B ^ i := by
    have h1 : (Nat.log 2 n + 1) ^ i ≤ (2 * Nat.log 2 n) ^ i := Nat.pow_le_pow_left hBge i
    have h2 : (cd + 1) * (2 * Nat.log 2 n) ^ i ≤ (c * Nat.log 2 n) ^ i := by
      have hcd : cd + 1 ≤ (cd + 1) ^ i := le_self_pow₀ (by omega) (by omega)
      calc (cd + 1) * (2 * Nat.log 2 n) ^ i
          ≤ (cd + 1) ^ i * (2 * Nat.log 2 n) ^ i := Nat.mul_le_mul_right _ hcd
        _ = ((cd + 1) * (2 * Nat.log 2 n)) ^ i := (mul_pow _ _ _).symm
        _ = ((2 * cd + 2) * Nat.log 2 n) ^ i := by ring_nf
        _ = (c * Nat.log 2 n) ^ i := rfl
    have hpowPos : 0 < (2 * Nat.log 2 n) ^ i := pow_pos (by omega) i
    calc cd * (Nat.log 2 n + 1) ^ i
        ≤ cd * (2 * Nat.log 2 n) ^ i := Nat.mul_le_mul_left cd h1
      _ < (cd + 1) * (2 * Nat.log 2 n) ^ i := by nlinarith
      _ ≤ B ^ i := h2
  obtain ⟨C₀, hsimp₀, -, hunif₀, hfan₀, hdec₀, hd₀, hsz₀⟩ := hC n
  have hd₀lt : C₀.depth < B ^ i := lt_of_le_of_lt hd₀ hDepthBound
  have houtLe : C₀.program.wireDepths (C₀.outputs 0) ≤ B ^ i - 1 := by
    rw [← circuit_depth_eq_outDepth]
    omega
  let pad := B ^ i - 1 - C₀.program.wireDepths (C₀.outputs 0)
  let C := padOutput C₀ pad
  have hCsimp : IsSimpleDAG C := padOutput_isSimpleDAG C₀ hsimp₀ pad
  have hCunif : ProgramHasUniformDepths C.program := padOutput_uniformDepths C₀ hunif₀ pad
  have hCfan : C.FanInAtMost 2 := padOutput_fanIn C₀ hfan₀ (by omega) pad
  have hCdec : DecidesSlice C (L.slice n) := by
    rw [decidesSlice_iff]
    intro x
    rw [padOutput_eval]
    exact decidesSlice_iff.mp hdec₀ x
  have hCout : C.program.wireDepths (C.outputs 0) = B ^ i - 1 := by
    rw [padOutput_outDepth]
    omega
  have hCd : C.depth ≤ B ^ i - 1 := by
    rw [circuit_depth_eq_outDepth, hCout]
  have hCsz : C.size ≤ s n := by
    rw [padOutput_size]
    have hlogLe : Nat.log 2 n ≤ n + 1 := (Nat.log_le_self 2 n).trans (Nat.le_succ n)
    have hBpow : B ^ i ≤ (c * (n + 1)) ^ i :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left c hlogLe) i
    dsimp only [s, pad]
    omega
  have hcardLe : Fintype.card (Wire n C.size) ≤ Fintype.card (Fin k₀ → Fin n) := by
    have hwireCard : Fintype.card (Wire n C.size) = n + C.size := by
      let e : Wire n C.size ≃ Fin n ⊕ Fin C.size :=
        { toFun := fun | .input j => .inl j | .gate m => .inr m
          invFun := fun | .inl j => .input j | .inr m => .gate m
          left_inv := fun w => by cases w <;> rfl
          right_inv := fun w => by cases w <;> rfl }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [hwireCard, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    exact (Nat.add_le_add_left hCsz n).trans (hk₀ n hn)
  obtain ⟨baseEnc⟩ := Function.Embedding.nonempty_of_card_le hcardLe
  let suffix : Wire n C.size → (Fin (k₀ + 1) → Fin n) := fun w =>
    match w with
    | .input j => Fin.snoc (baseEnc (.input j)) j
    | .gate g => Fin.snoc (baseEnc (.gate g)) ⟨0, hnPos⟩
  have hsuffixInj : Function.Injective suffix := by
    intro w₁ w₂ h
    have hinit : baseEnc w₁ = baseEnc w₂ := by
      funext r
      have hr := congrFun h r.castSucc
      cases w₁ <;> cases w₂ <;> simpa [suffix, Fin.snoc_castSucc] using hr
    exact baseEnc.injective hinit
  let enc : Wire n C.size ↪ (Fin i → Fin c → Fin n) × (Fin (k₀ + 1) → Fin n) :=
    ⟨fun w => (seqDCode hnPos c i (B ^ i - 1 - C.program.wireDepths w), suffix w),
      fun w₁ w₂ h => hsuffixInj (congrArg Prod.snd h)⟩
  refine ⟨C, enc, hCsimp, hCunif, hCfan, hCdec, hCd, hCout, hCsz, fun w => rfl, fun j => ?_,
    fun g a => ?_⟩
  · exact Fin.snoc_last (α := fun _ => Fin n) j (baseEnc (.input j))
  · intro hgDepth
    have hstepD : C.program.wireDepths ((C.program.lines g).wires a) + 1 =
        C.program.wireDepths (.gate g) :=
      programHasUniformDepths_iff.mp hCunif g a
    have hgLe : C.program.wireDepths (.gate g) ≤ B ^ i - 1 := hgDepth.trans hCd
    have hgPos : 1 ≤ C.program.wireDepths (.gate g) := by omega
    have hidx : B ^ i - 1 - C.program.wireDepths ((C.program.lines g).wires a) =
        (B ^ i - 1 - C.program.wireDepths (.gate g)) + 1 := by omega
    change strictLexHalfRel
      (fun k => tupleVal (seqDCode hnPos c i (B ^ i - 1 - C.program.wireDepths (.gate g)) k))
      (fun k => tupleVal (seqDCode hnPos c i
        (B ^ i - 1 - C.program.wireDepths ((C.program.lines g).wires a)) k))
    rw [hidx]
    exact seqDCode_step_strictLexHalfRel hnPos (by dsimp only [B] at *; omega)

end

end Papers.arxiv_2302_13764
