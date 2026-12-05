module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v8, https://arxiv.org/abs/2310.10361v8, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Positivity

/-!
# Combinatorial Bounds for Hypersurfaces Passing Through a Galois Orbit (`arXiv:2310.10361`, §4)

Formalization of Section 4 (`Combinatorial bounds`) of Shamil Asgarli, Dragos Ghioca, and
Zinovy Reichstein, *Linear system of hypersurfaces passing through a Galois orbit*
(`arXiv:2310.10361`, `hypersurfaces-v8.tex`).

## Main declarations

- `Papers.«arxiv-2310.10361».combN`, `Papers.«arxiv-2310.10361».combN_def`,
  `Papers.«arxiv-2310.10361».combN_symm`, `Papers.«arxiv-2310.10361».combN_nonneg`:
  codimension drop $N_i$ for reducible degree-$d$ hypersurfaces in $\mathbb{P}^n$
  (`\eqref{eq:N_i}`).
- `Papers.«arxiv-2310.10361».erratum_lem_1001_zero_counterexample`,
  `Papers.«arxiv-2310.10361».not_lem_1001_b_without_one_le`,
  `Papers.«arxiv-2310.10361».erratum_lem_1001_a_proof_step_counterexample`,
  `Papers.«arxiv-2310.10361».not_lem_1001_a_proof_step`: counterexamples for the unguarded
  $i = 0$ case of `\label{lem:1001}`(b) and the proof-text term-count step of `\label{lem:1001}`(a).
- `Papers.«arxiv-2310.10361».lem_1001_a`, `Papers.«arxiv-2310.10361».lem_1001_b`:
  differences $N_{i+1} - N_i$ and $N_{i+1} - N_1$ (`\label{lem:1001}`).
- `Papers.«arxiv-2310.10361».combU1`, `Papers.«arxiv-2310.10361».combU1_def`,
  `Papers.«arxiv-2310.10361».combU1_nonneg`, `Papers.«arxiv-2310.10361».lem_u1_a`,
  `Papers.«arxiv-2310.10361».lem_u1_b`:
  upper bounds for $u_1 = \sum_{i=1}^{\lfloor d/2 \rfloor} q^{-N_i}$ (`\label{lem.u1}`).
- `Papers.«arxiv-2310.10361».combM`, `Papers.«arxiv-2310.10361».combM_def`,
  `Papers.«arxiv-2310.10361».mul_choose_div_add_le_choose_add`,
  `Papers.«arxiv-2310.10361».combM_cast_int`, `Papers.«arxiv-2310.10361».combM_nonneg_int`,
  `Papers.«arxiv-2310.10361».lem_1002`, `Papers.«arxiv-2310.10361».lem_1002_int`,
  `Papers.«arxiv-2310.10361».lem_1003`:
  codimension drop $M_e$ for $\mathbb{F}_{q^e}$-reducible hypersurfaces (`\label{lem:1002}`,
  `\label{lem:1003}`).
- `Papers.«arxiv-2310.10361».combU2`, `Papers.«arxiv-2310.10361».combU2_def`,
  `Papers.«arxiv-2310.10361».combU2_nonneg`, `Papers.«arxiv-2310.10361».lem_u2`:
  upper bound for $u_2 = \sum_{e \mid d,\, e > 1} q^{-M_e}$ (`\label{lem.u2}`).
- `Papers.«arxiv-2310.10361».combV1`, `Papers.«arxiv-2310.10361».combV1_def`,
  `Papers.«arxiv-2310.10361».combV2`, `Papers.«arxiv-2310.10361».combV2_def`,
  `Papers.«arxiv-2310.10361».combU1_add_combU2_le_combV1`,
  `Papers.«arxiv-2310.10361».combU1_add_combU2_le_combV2`,
  `Papers.«arxiv-2310.10361».lem_1004`, `Papers.«arxiv-2310.10361».lem_1005`:
  combined bounds $(d - 1) q v_2 \le 2$ and $(d - 1) q v_1 \le 2$ (`\eqref{eq:upper-bound-on-t}`,
  `\eqref{eq:upper-bound-on-t 2}`, `\label{lem:1004}`, `\label{lem:1005}`).

## Source correspondence

`hypersurfaces-v8.tex` (Section 4, lines 333–583):
- `\eqref{eq:N_i}` (lines 337–343): `combN`.
- `\label{lem:1001}` (lines 345–376): `erratum_lem_1001_zero_counterexample`,
  `not_lem_1001_b_without_one_le`, `erratum_lem_1001_a_proof_step_counterexample`,
  `not_lem_1001_a_proof_step`, `lem_1001_a`, `lem_1001_b`.
- `\label{lem.u1}` (lines 384–427): `combU1`, `lem_u1_a`, `lem_u1_b`.
- `\label{lem:1002}` (lines 435–484): `combM`, `lem_1002`, `lem_1002_int`.
- `\label{lem:1003}` (lines 488–503): `lem_1003`.
- `\label{lem.u2}` (lines 511–529): `combU2`, `lem_u2`.
- `\eqref{eq:upper-bound-on-t}`, `\eqref{eq:upper-bound-on-t 2}`, `\label{lem:1004}`,
  `\label{lem:1005}` (lines 534–583): `combV1`, `combV2`, `lem_1004`, `lem_1005`.
-/

@[expose] public section

namespace Papers.arxiv_2310_10361

/-! ### 1. Codimension drop $N_i$ and differences $N_{i+1} - N_i$, $N_{i+1} - N_1$ -/

/-- The codimension difference
$N_i = \binom{n+d}{d} - \binom{n+i}{n} - \binom{n+d-i}{n}$ for $0 \le i \le d$. -/
def combN (n d i : ℕ) : ℤ :=
  ((n + d).choose d : ℤ) - ((n + i).choose n : ℤ) - ((n + d - i).choose n : ℤ)

/-- Defining formula for `combN`. -/
theorem combN_def (n d i : ℕ) :
    combN n d i = ((n + d).choose d : ℤ) - ((n + i).choose n : ℤ) -
      ((n + d - i).choose n : ℤ) := rfl

/-- Reflection symmetry $N_{d - i} = N_i$ for $i \le d$. -/
theorem combN_symm {n d i : ℕ} (hi : i ≤ d) : combN n d (d - i) = combN n d i := by
  simp only [combN_def]
  have h1 : n + (d - i) = n + d - i := by omega
  have h2 : n + d - (d - i) = n + i := by omega
  rw [h1, h2]
  ring

private theorem combN_succ_sub {n d i : ℕ} (hn : 1 ≤ n) (hid : i + 1 ≤ d) :
    combN n d (i + 1) - combN n d i =
      ((n + d - i - 1).choose (n - 1) : ℤ) - ((n + i).choose (n - 1) : ℤ) := by
  simp only [combN_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : m + 1 + d - i = (m + 1 + d - i - 1) + 1 := by omega
  have hsub2 : m + 1 + d - (i + 1) = m + 1 + d - i - 1 := by omega
  have h1 : (m + 1 + d - i).choose (m + 1) =
      (m + 1 + d - i - 1).choose m + (m + 1 + d - i - 1).choose (m + 1) := by
    rw [hsub]
    exact Nat.choose_succ_succ _ _
  have h2 : (m + 1 + (i + 1)).choose (m + 1) =
      (m + 1 + i).choose m + (m + 1 + i).choose (m + 1) := by
    rw [show m + 1 + (i + 1) = (m + 1 + i) + 1 by omega]
    exact Nat.choose_succ_succ _ _
  rw [hsub2, h1, h2]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

/-- Lower bound $N_{i+1} - N_i \ge d - 2i - 1$ whenever $n \ge 2$ and $2(i+1) \le d$. -/
theorem lem_1001_a {n d i : ℕ} (hn : 2 ≤ n) (hd : 2 * (i + 1) ≤ d) :
    (d : ℤ) - 2 * i - 1 ≤ combN n d (i + 1) - combN n d i := by
  have hid : i + 1 ≤ d := by omega
  rw [combN_succ_sub (by omega) hid]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  simp only [show k + 2 - 1 = k + 1 by omega]
  induction d, hd using Nat.le_induction with
  | base =>
    have hsub : k + 2 + 2 * (i + 1) - i - 1 = (k + 2 + i) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have hpos : 1 ≤ (k + 2 + i).choose k := Nat.choose_pos (by omega)
    push_cast
    linarith
  | succ d hd ih =>
    have hid' : i + 1 ≤ d := by omega
    specialize ih hid'
    have hsub : k + 2 + (d + 1) - i - 1 = (k + 2 + d - i - 1) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have hpos : 1 ≤ (k + 2 + d - i - 1).choose k := Nat.choose_pos (by omega)
    push_cast
    linarith

/-- Lower bound $N_{i+1} - N_1 \ge d - 3$ for $i \ge 1$, $n \ge 2$, and $2(i+1) \le d$. -/
theorem lem_1001_b {n d i : ℕ} (hi : 1 ≤ i) (hn : 2 ≤ n) (hd : 2 * (i + 1) ≤ d) :
    (d : ℤ) - 3 ≤ combN n d (i + 1) - combN n d 1 := by
  induction i, hi using Nat.le_induction with
  | base =>
    have h := lem_1001_a hn hd
    push_cast at h
    linarith
  | succ i hi ih =>
    have hd_prev : 2 * (i + 1) ≤ d := by omega
    have h_ih := ih hd_prev
    have h_step := lem_1001_a hn hd
    have h_step_nonneg : (0 : ℤ) ≤ (d : ℤ) - 2 * ↑(i + 1) - 1 := by omega
    linarith

/-- Counterexample at $(n, d, i) = (2, 4, 0)$ showing that $2(i+1) \le d$ alone does not force
$N_{i+1} - N_1 \ge d - 3$. -/
theorem erratum_lem_1001_zero_counterexample :
    (2 : ℕ) ≤ 2 ∧ (3 : ℕ) ≤ 4 ∧ 2 * (0 + 1) ≤ 4 ∧
      combN 2 4 (0 + 1) - combN 2 4 1 = 0 ∧
      combN 2 4 (0 + 1) - combN 2 4 1 < (4 : ℤ) - 3 := by
  refine ⟨le_rfl, by decide, by decide, by simp, ?_⟩
  norm_num

/-- Without the hypothesis $1 \le i$, the lower bound $N_{i+1} - N_1 \ge d - 3$ fails for some
$n \ge 2$, $d \ge 3$, and $i$ satisfying $2(i+1) \le d$. -/
theorem not_lem_1001_b_without_one_le :
    ¬ ∀ n d i : ℕ, 2 ≤ n → 3 ≤ d → 2 * (i + 1) ≤ d →
      (d : ℤ) - 3 ≤ combN n d (i + 1) - combN n d 1 := by
  intro h
  obtain ⟨hn, hd3, hd, _, hlt⟩ := erratum_lem_1001_zero_counterexample
  have hge := h 2 4 0 hn hd3 hd
  omega

/-- Counterexample at $(n, d, i) = (2, 4, 1)$ showing that the bound
$N_{i+1} - N_i \ge d - 2i + 1$ written in the proof text of `\label{lem:1001}`(a)
(`hypersurfaces-v8.tex`, lines 361–364) fails: the sum $\sum_{j=i+2}^{d-i} \binom{n-2+j}{n-2}$
has $(d - i) - (i + 2) + 1 = 1$ term and $N_2 - N_1 = 1 < 4 - 2 \cdot 1 + 1 = 3$. -/
theorem erratum_lem_1001_a_proof_step_counterexample :
    (2 : ℕ) ≤ 2 ∧ (3 : ℕ) ≤ 4 ∧ (1 : ℕ) ≤ 1 ∧ 2 * (1 + 1) ≤ 4 ∧
      combN 2 4 (1 + 1) - combN 2 4 1 = 1 ∧
      combN 2 4 (1 + 1) - combN 2 4 1 < (4 : ℤ) - 2 * 1 + 1 := by
  refine ⟨le_rfl, by decide, le_rfl, by decide, by decide, by decide⟩

/-- The bound $N_{i+1} - N_i \ge d - 2i + 1$ written in the proof text of `\label{lem:1001}`(a)
fails for some $n \ge 2$, $d \ge 3$, and $1 \le i$ with $2(i+1) \le d$ (the stated bound
`d - 2i - 1` in `lem_1001_a` is sharp). -/
theorem not_lem_1001_a_proof_step :
    ¬ ∀ n d i : ℕ, 2 ≤ n → 3 ≤ d → 1 ≤ i → 2 * (i + 1) ≤ d →
      (d : ℤ) - 2 * i + 1 ≤ combN n d (i + 1) - combN n d i := by
  intro h
  obtain ⟨hn, hd3, hi, hd, _, hlt⟩ := erratum_lem_1001_a_proof_step_counterexample
  have hge := h 2 4 1 hn hd3 hi hd
  omega

private theorem mul_le_two_mul_choose {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    n * (n + d - 1) ≤ 2 * (n + d - 1).choose d := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h1 : n + 2 - 1 = n + 1 := by omega
    rw [h1]
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two,
      Nat.add_sub_cancel] at hdesc
    nlinarith
  | succ d hd ih =>
    have hsub : n + (d + 1) - 1 = (n + d - 1) + 1 := by omega
    rw [hsub]
    have hrec : (n + d - 1 + 1).choose (d + 1) * (d + 1) =
        (n + d - 1 + 1) * (n + d - 1).choose d := by
      have hd_le : d ≤ n + d - 1 := by omega
      have h1 := Nat.choose_succ_right_eq (n + d - 1) d
      have hadd : d + 1 + (n + d - 1 - d) = n + d - 1 + 1 := by omega
      calc
        (n + d - 1 + 1).choose (d + 1) * (d + 1)
            = ((n + d - 1).choose d + (n + d - 1).choose (d + 1)) * (d + 1) := by
              rw [Nat.choose_succ_succ]
        _ = (n + d - 1).choose d * (d + 1) + (n + d - 1).choose (d + 1) * (d + 1) := by
              rw [Nat.add_mul]
        _ = (n + d - 1).choose d * (d + 1) + (n + d - 1).choose d * (n + d - 1 - d) := by
              rw [h1]
        _ = (n + d - 1).choose d * (d + 1 + (n + d - 1 - d)) := by rw [← Nat.mul_add]
        _ = (n + d - 1 + 1) * (n + d - 1).choose d := by rw [hadd, mul_comm]
    have hmul : (d + 1) * (n * (n + d - 1 + 1)) ≤
        (d + 1) * (2 * (n + d - 1 + 1).choose (d + 1)) := by
      have hcmp : d + 1 ≤ n + d - 1 := by omega
      calc
        (d + 1) * (n * (n + d - 1 + 1))
            ≤ (n + d - 1) * (n * (n + d - 1 + 1)) := Nat.mul_le_mul_right _ hcmp
        _ = (n + d - 1 + 1) * (n * (n + d - 1)) := by ring
        _ ≤ (n + d - 1 + 1) * (2 * (n + d - 1).choose d) := Nat.mul_le_mul_left _ ih
        _ = 2 * ((n + d - 1 + 1) * (n + d - 1).choose d) := by ring
        _ = 2 * ((n + d - 1 + 1).choose (d + 1) * (d + 1)) := by rw [← hrec]
        _ = (d + 1) * (2 * (n + d - 1 + 1).choose (d + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos d)

private theorem combN_one_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    combN n d 1 = ((n + d - 1).choose d : ℤ) - (n + 1 : ℤ) := by
  simp only [combN_def]
  have hsym0 : (n + d).choose d = (n + d).choose n := by
    have h := (Nat.choose_symm (by omega : d ≤ n + d)).symm
    rwa [show n + d - d = n by omega] at h
  rw [hsym0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hadd : m + 1 + d = (m + 1 + d - 1) + 1 := by omega
  have hpas : (m + 1 + d).choose (m + 1) =
      (m + 1 + d - 1).choose m + (m + 1 + d - 1).choose (m + 1) := by
    rw [hadd]
    exact Nat.choose_succ_succ _ _
  have hsym : (m + 1 + d - 1).choose m = (m + 1 + d - 1).choose d := by
    have h := (Nat.choose_symm (by omega : m ≤ m + 1 + d - 1)).symm
    rwa [show m + 1 + d - 1 - m = d by omega] at h
  have hch : (m + 1 + 1).choose (m + 1) = m + 1 + 1 := by
    have h := Nat.choose_symm (by omega : m + 1 ≤ m + 1 + 1)
    rw [show m + 1 + 1 - (m + 1) = 1 by omega, Nat.choose_one_right] at h
    exact h.symm
  push_cast [hpas, hsym, hch]
  ring

private theorem combN_one_nonneg {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    0 ≤ combN n d 1 := by
  rw [combN_one_eq (by omega) (by omega)]
  have hmul := mul_le_two_mul_choose hn hd
  have hsub : n + 1 ≤ n + d - 1 := by omega
  have hlin : 2 * (n + 1) ≤ n * (n + d - 1) := by nlinarith
  have hle : n + 1 ≤ (n + d - 1).choose d := by omega
  omega

/-- Nonnegativity $0 \le N_i$ for $n \ge 2$ and $1 \le i \le d - 1$. -/
theorem combN_nonneg {n d i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hid : i + 1 ≤ d) :
    0 ≤ combN n d i := by
  suffices h : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ d → 0 ≤ combN n d j by
    by_cases hij : 2 * i ≤ d
    · exact h i hi hij
    · rw [← combN_symm (by omega : i ≤ d)]
      exact h (d - i) (by omega) (by omega)
  intro j hj hj2
  by_cases hj1 : j = 1
  · subst hj1
    exact combN_one_nonneg hn (by omega)
  · have h2 : 1 ≤ j - 1 := by omega
    have h3 : 2 * (j - 1 + 1) ≤ d := by omega
    have hdiff := lem_1001_b h2 hn h3
    rw [show j - 1 + 1 = j by omega] at hdiff
    have hd4 : (0 : ℤ) ≤ (d : ℤ) - 3 := by omega
    have h1 := combN_one_nonneg (d := d) hn (by omega)
    linarith

/-! ### 2. Upper bounds for $u_1 = \sum_{i=1}^{\lfloor d/2 \rfloor} q^{-N_i}$ -/

/-- The finite sum $u_1 = \sum_{i=1}^{\lfloor d/2 \rfloor} q^{-N_i}$. -/
noncomputable def combU1 (q n d : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ (-combN n d i)

/-- Defining formula for `combU1`. -/
theorem combU1_def (q n d : ℕ) :
    combU1 q n d = ∑ i ∈ Finset.Icc 1 (d / 2), (q : ℝ) ^ (-combN n d i) := rfl

/-- Nonnegativity of `combU1`. -/
theorem combU1_nonneg (q n d : ℕ) : 0 ≤ combU1 q n d :=
  Finset.sum_nonneg fun _ _ ↦ zpow_nonneg (Nat.cast_nonneg q) _

private theorem combU1_le_mul_factor {q n d : ℕ} (hn : 2 ≤ n) (hq : 3 ≤ q) (hd : 3 ≤ d) :
    combU1 q n d ≤
      (q : ℝ) ^ (-combN n d 1) * (1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d)) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_ge_one : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hsplit : Finset.Icc 1 (d / 2) = insert 1 (Finset.Icc 2 (d / 2)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 (d / 2) := by
    simp only [Finset.mem_Icc]
    omega
  rw [combU1_def, hsplit, Finset.sum_insert h1_not_mem]
  have hterm_le : ∀ i ∈ Finset.Icc 2 (d / 2),
      (q : ℝ) ^ (-combN n d i) ≤ (q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i - 1 := by omega
    have hi2 : 2 * (i - 1 + 1) ≤ d := by omega
    have hdiff := lem_1001_b hi1 hn hi2
    rw [show i - 1 + 1 = i by omega] at hdiff
    have hexp : -combN n d i ≤ -combN n d 1 + ((3 : ℤ) - d) := by omega
    calc
      (q : ℝ) ^ (-combN n d i)
          ≤ (q : ℝ) ^ (-combN n d 1 + ((3 : ℤ) - d)) := zpow_le_zpow_right₀ hq_ge_one hexp
      _ = (q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d) := zpow_add₀ hq_ne _ _
  have hsum_le :
      ∑ i ∈ Finset.Icc 2 (d / 2), (q : ℝ) ^ (-combN n d i) ≤
        ((Finset.Icc 2 (d / 2)).card : ℝ) *
          ((q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d)) := by
    calc
      ∑ i ∈ Finset.Icc 2 (d / 2), (q : ℝ) ^ (-combN n d i)
          ≤ ∑ _i ∈ Finset.Icc 2 (d / 2),
              (q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d) := Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc 2 (d / 2)).card : ℝ) *
            ((q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc 2 (d / 2)).card : ℝ) ≤ (d : ℝ) / 2 - 1 := by
    rw [Nat.card_Icc]
    have hdiv : (d / 2 : ℕ) + 1 - 2 ≤ d / 2 := by omega
    have hnat : (2 * ((d / 2 : ℕ) + 1 - 2) : ℕ) ≤ d := by omega
    have hreal : (2 : ℝ) * (((d / 2 + 1 - 2 : ℕ) : ℕ) : ℝ) ≤ d := by exact_mod_cast hnat
    have h1 : (1 : ℕ) ≤ d / 2 := by omega
    have hsub : ((d / 2 + 1 - 2 : ℕ) : ℝ) = ((d / 2 : ℕ) : ℝ) - 1 := by
      have hcast : d / 2 + 1 - 2 = d / 2 - 1 := by omega
      rw [hcast, Nat.cast_sub h1, Nat.cast_one]
    have hdiv_real : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
      have h2 : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
      have h2r : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast h2
      linarith
    linarith
  have hpow_nonneg : 0 ≤ (q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d) := by positivity
  calc
    (q : ℝ) ^ (-combN n d 1) + ∑ i ∈ Finset.Icc 2 (d / 2), (q : ℝ) ^ (-combN n d i)
        ≤ (q : ℝ) ^ (-combN n d 1) +
            ((Finset.Icc 2 (d / 2)).card : ℝ) *
              ((q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d)) := by linarith
    _ ≤ (q : ℝ) ^ (-combN n d 1) +
          ((d : ℝ) / 2 - 1) * ((q : ℝ) ^ (-combN n d 1) * (q : ℝ) ^ ((3 : ℤ) - d)) := by
        gcongr
    _ = (q : ℝ) ^ (-combN n d 1) * (1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d)) := by
        ring

private theorem nat_sub_two_le_four_mul_pow_three {d : ℕ} (hd : 6 ≤ d) :
    d - 2 ≤ 4 * 3 ^ (d - 6) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hsub : d + 1 - 6 = (d - 6) + 1 := by omega
    have hpos : 1 ≤ 3 ^ (d - 6) := Nat.one_le_pow _ _ (by decide)
    rw [hsub, pow_succ]
    omega

private theorem nat_sub_two_le_pow_three {d : ℕ} (hd : 3 ≤ d) :
    d - 2 ≤ 3 ^ (d - 3) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hsub : d + 1 - 3 = (d - 3) + 1 := by omega
    have hpos : 1 ≤ 3 ^ (d - 3) := Nat.one_le_pow _ _ (by decide)
    rw [hsub, pow_succ]
    omega

private theorem zpow_neg_le_three_inv {q m : ℕ} (hq : 3 ≤ q) :
    (q : ℝ) ^ (-(m : ℤ)) ≤ ((3 : ℝ) ^ m)⁻¹ := by
  rw [zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq) m)

private theorem factor_le_29_div_27 {q d : ℕ} (hq : 3 ≤ q) (hd : 6 ≤ d) :
    1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d) ≤ 29 / 27 := by
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcast : ((3 : ℤ) - d) = -((d - 3 : ℕ) : ℤ) := by omega
  have hpow : (q : ℝ) ^ ((3 : ℤ) - d) ≤ ((3 : ℝ) ^ (d - 3))⁻¹ := by
    rw [hcast]
    exact zpow_neg_le_three_inv hq
  have hpow_nat : d - 3 = (d - 6) + 3 := by omega
  have hbound : (d : ℝ) / 2 - 1 ≤ (2 : ℝ) * (3 : ℝ) ^ (d - 6) := by
    have hnat : ((d - 2 : ℕ) : ℝ) ≤ (4 : ℝ) * (3 : ℝ) ^ (d - 6) := by
      exact_mod_cast nat_sub_two_le_four_mul_pow_three hd
    have hsub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_two]
    linarith
  calc
    1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d)
        ≤ 1 + ((d : ℝ) / 2 - 1) * ((3 : ℝ) ^ (d - 3))⁻¹ := by gcongr
    _ ≤ 1 + ((2 : ℝ) * (3 : ℝ) ^ (d - 6)) * ((3 : ℝ) ^ (d - 3))⁻¹ := by gcongr
    _ = 1 + (2 / 27 : ℝ) := by
        rw [hpow_nat, pow_add]
        have h3ne : (3 : ℝ) ^ (d - 6) ≠ 0 := by positivity
        field_simp [h3ne]
        norm_num
    _ = 29 / 27 := by norm_num

private theorem factor_le_three_halves {q d : ℕ} (hq : 3 ≤ q) (hd : 3 ≤ d) :
    1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d) ≤ 3 / 2 := by
  have hd2 : (0 : ℝ) ≤ (d : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcast : ((3 : ℤ) - d) = -((d - 3 : ℕ) : ℤ) := by omega
  have hpow : (q : ℝ) ^ ((3 : ℤ) - d) ≤ ((3 : ℝ) ^ (d - 3))⁻¹ := by
    rw [hcast]
    exact zpow_neg_le_three_inv hq
  have hbound : (d : ℝ) / 2 - 1 ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (d - 3) := by
    have hnat : ((d - 2 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (d - 3) := by
      exact_mod_cast nat_sub_two_le_pow_three hd
    have hsub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_two]
    linarith
  calc
    1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d)
        ≤ 1 + ((d : ℝ) / 2 - 1) * ((3 : ℝ) ^ (d - 3))⁻¹ := by gcongr
    _ ≤ 1 + ((1 / 2 : ℝ) * (3 : ℝ) ^ (d - 3)) * ((3 : ℝ) ^ (d - 3))⁻¹ := by gcongr
    _ = 3 / 2 := by
        have h3ne : (3 : ℝ) ^ (d - 3) ≠ 0 := by positivity
        field_simp [h3ne]
        norm_num

/-- For $n = 2$, $q \ge 3$, and $d \ge 6$, $u_1 \le \frac{29}{27} q^{2 - d}$. -/
theorem lem_u1_a {q d : ℕ} (hq : 3 ≤ q) (hd : 6 ≤ d) :
    combU1 q 2 d ≤ (29 / 27 : ℝ) * (q : ℝ) ^ ((2 : ℤ) - d) := by
  have hmain := combU1_le_mul_factor (n := 2) (d := d) le_rfl hq (by omega)
  have hfac := factor_le_29_div_27 hq hd
  have hN1 : combN 2 d 1 = (d : ℤ) - 2 := by
    rw [combN_one_eq (by omega) (by omega)]
    have hch : (2 + d - 1).choose d = d + 1 := by
      have hsym := Nat.choose_symm (by omega : d ≤ d + 1)
      rw [show d + 1 - d = 1 by omega, Nat.choose_one_right] at hsym
      rw [show 2 + d - 1 = d + 1 by omega]
      exact hsym.symm
    rw [hch]
    push_cast
    ring
  have hpow : (q : ℝ) ^ (-combN 2 d 1) = (q : ℝ) ^ ((2 : ℤ) - d) := by
    rw [hN1]
    congr 1
    ring
  calc
    combU1 q 2 d
        ≤ (q : ℝ) ^ (-combN 2 d 1) * (1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d)) :=
          hmain
    _ ≤ (q : ℝ) ^ (-combN 2 d 1) * (29 / 27 : ℝ) := by gcongr
    _ = (29 / 27 : ℝ) * (q : ℝ) ^ ((2 : ℤ) - d) := by rw [hpow, mul_comm]

/-- For $n \ge 3$, $q \ge 3$, and $d \ge 3$,
$u_1 \le \frac{3}{2} q^{-n(n + d - 1)/2 + n + 1}$. -/
theorem lem_u1_b {n q d : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q) (hd : 3 ≤ d) :
    combU1 q n d ≤ (3 / 2 : ℝ) * (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1) := by
  have hmain := combU1_le_mul_factor (n := n) (d := d) (by omega) hq hd
  have hfac := factor_le_three_halves hq hd
  have hN1 : (((n : ℝ) * (n + d - 1 : ℝ)) / 2) - (n + 1 : ℝ) ≤ (combN n d 1 : ℝ) := by
    rw [combN_one_eq (by omega) (by omega)]
    have hmul := mul_le_two_mul_choose (by omega : 2 ≤ n) (by omega : 2 ≤ d)
    have hmul_r : (n : ℝ) * ((n + d - 1 : ℕ) : ℝ) ≤ 2 * ((n + d - 1).choose d : ℝ) := by
      exact_mod_cast hmul
    have hcast_sub : ((n + d - 1 : ℕ) : ℝ) = (n : ℝ) + (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n + d), Nat.cast_add, Nat.cast_one]
    rw [hcast_sub] at hmul_r
    push_cast
    linarith
  have hq_ge_one : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpow :
      (q : ℝ) ^ (-combN n d 1) ≤
        (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1) := by
    rw [← Real.rpow_intCast (q : ℝ) (-combN n d 1), Int.cast_neg]
    refine Real.rpow_le_rpow_of_exponent_le hq_ge_one ?_
    linarith
  calc
    combU1 q n d
        ≤ (q : ℝ) ^ (-combN n d 1) * (1 + ((d : ℝ) / 2 - 1) * (q : ℝ) ^ ((3 : ℤ) - d)) :=
          hmain
    _ ≤ (q : ℝ) ^ (-combN n d 1) * (3 / 2 : ℝ) := by gcongr
    _ = (3 / 2 : ℝ) * (q : ℝ) ^ (-combN n d 1) := mul_comm _ _
    _ ≤ (3 / 2 : ℝ) * (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1) := by gcongr

/-! ### 3. Codimension drop $M_e$ for divisors $e > 1$ of $d$ -/

/-- The codimension difference $M_e = \binom{d+n}{n} - e \binom{d/e+n}{n}$. -/
def combM (n d e : ℕ) : ℕ :=
  (d + n).choose n - e * (d / e + n).choose n

/-- Defining formula for `combM`. -/
theorem combM_def (n d e : ℕ) :
    combM n d e = (d + n).choose n - e * (d / e + n).choose n := rfl

private theorem card_lt_pairs_fin (e : ℕ) :
    ((Finset.univ : Finset (Fin e × Fin e)).filter fun p ↦ p.1 < p.2).card = e.choose 2 := by
  let I : Finset (Fin e × Fin e) :=
    (Finset.univ : Finset (Fin e × Fin e)).filter fun p ↦ p.1 < p.2
  let J : Finset (Fin e × Fin e) :=
    (Finset.univ : Finset (Fin e × Fin e)).filter fun p ↦ p.2 < p.1
  let D : Finset (Fin e × Fin e) :=
    (Finset.univ : Finset (Fin e × Fin e)).filter fun p ↦ p.1 = p.2
  have hJI : J = I.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [I, J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨b, a, h, rfl, rfl⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩; exact hxy
  have hD : D = (Finset.univ : Finset (Fin e)).image fun x ↦ (x, x) := by
    ext ⟨a, b⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨x, rfl, rfl⟩; rfl
  have hJ_card : J.card = I.card := by
    rw [hJI, Finset.card_image_of_injective _ Prod.swap_injective]
  have hD_card : D.card = e := by
    rw [hD, Finset.card_image_of_injective _ (fun x y h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_fin]
  have hIJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hIJD : Disjoint (I ∪ J) D := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [I, J, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h <;> (rw [hp2] at h; exact lt_irrefl _ h)
  have hU : I ∪ J ∪ D = Finset.univ := by
    ext ⟨a, b⟩
    simp only [I, J, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcardU : I.card + I.card + e = e * e := by
    have h1 := Finset.card_union_of_disjoint hIJD
    have h2 := Finset.card_union_of_disjoint hIJ
    rw [hU] at h1
    have hUc : (Finset.univ : Finset (Fin e × Fin e)).card = e * e := by simp
    rw [hUc, h2, hJ_card, hD_card] at h1
    omega
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose e 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdesc
  have h2c : 2 * e.choose 2 + e = e * e := by
    by_cases he : e = 0
    · subst he; simp
    · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
      calc
        2 * e.choose 2 + e = e * (e - 1) + e := by rw [← hdesc, mul_comm]
        _ = e * (e - 1) + e * 1 := by rw [mul_one]
        _ = e * (e - 1 + 1) := by rw [← Nat.mul_add]
        _ = e * e := by rw [Nat.sub_add_cancel he1]
  rw [← h2c] at hcardU
  change I.card = e.choose 2
  omega

private theorem injOn_crossPair (e m n : ℕ) :
    Set.InjOn
      (fun x : (Fin e × Fin e) × Fin m × Fin m × Finset (Fin n) ↦
        (insert (Sum.inl (x.1.1, x.2.1))
          (insert (Sum.inl (x.1.2, x.2.2.1))
            (x.2.2.2.map ⟨Sum.inr, Sum.inr_injective⟩)) :
          Finset ((Fin e × Fin m) ⊕ Fin n)))
      ((((Finset.univ : Finset (Fin e × Fin e)).filter fun p ↦ p.1 < p.2) ×ˢ
        (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard (n - 2)) : Finset _)) := by
  let embR : Fin n ↪ (Fin e × Fin m) ⊕ Fin n := ⟨Sum.inr, Sum.inr_injective⟩
  let phi : (Fin e × Fin e) × Fin m × Fin m × Finset (Fin n) →
      Finset ((Fin e × Fin m) ⊕ Fin n) :=
    fun x ↦ insert (Sum.inl (x.1.1, x.2.1))
      (insert (Sum.inl (x.1.2, x.2.2.1)) (x.2.2.2.map embR))
  rintro ⟨⟨i₁, j₁⟩, a₁, b₁, E₁⟩ hx₁ ⟨⟨i₂, j₂⟩, a₂, b₂, E₂⟩ hx₂ hEq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx₁ hx₂
  have hij₁ : i₁ < j₁ := hx₁.1
  have hij₂ : i₂ < j₂ := hx₂.1
  change phi ((i₁, j₁), a₁, b₁, E₁) = phi ((i₂, j₂), a₂, b₂, E₂) at hEq
  have hE : E₁ = E₂ := by
    ext y
    have hy : Sum.inr y ∈ phi ((i₁, j₁), a₁, b₁, E₁) ↔
        Sum.inr y ∈ phi ((i₂, j₂), a₂, b₂, E₂) := by rw [hEq]
    simpa [phi, embR] using hy
  have hmem1 : Sum.inl (i₁, a₁) ∈ phi ((i₂, j₂), a₂, b₂, E₂) :=
    hEq ▸ Finset.mem_insert_self _ _
  have hmem2 : Sum.inl (j₁, b₁) ∈ phi ((i₂, j₂), a₂, b₂, E₂) :=
    hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmem3 : Sum.inl (i₂, a₂) ∈ phi ((i₁, j₁), a₁, b₁, E₁) :=
    hEq.symm ▸ Finset.mem_insert_self _ _
  have hmem4 : Sum.inl (j₂, b₂) ∈ phi ((i₁, j₁), a₁, b₁, E₁) :=
    hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  simp only [phi, Finset.mem_insert, Finset.mem_map, embR,
    Function.Embedding.coeFn_mk] at hmem1 hmem2 hmem3 hmem4
  have hpair : ({i₁, j₁} : Finset (Fin e)) = {i₂, j₂} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · rcases hmem1 with h | h | ⟨y, _, hy⟩
        · exact Or.inl (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · exact Or.inr (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · simp at hy
      · rcases hmem2 with h | h | ⟨y, _, hy⟩
        · exact Or.inl (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · exact Or.inr (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · simp at hy
    · rintro (rfl | rfl)
      · rcases hmem3 with h | h | ⟨y, _, hy⟩
        · exact Or.inl (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · exact Or.inr (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · simp at hy
      · rcases hmem4 with h | h | ⟨y, _, hy⟩
        · exact Or.inl (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · exact Or.inr (Prod.ext_iff.mp (Sum.inl.inj h)).1
        · simp at hy
  have hi_eq : i₁ = i₂ := by
    have h1 : i₁ ∈ ({i₂, j₂} : Finset (Fin e)) := hpair ▸ Finset.mem_insert_self _ _
    have h2 : i₂ ∈ ({i₁, j₁} : Finset (Fin e)) := hpair.symm ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h | h <;> rcases h2 with h' | h'
    · exact h
    · exact h
    · exact h'.symm
    · exact False.elim (lt_asymm (h ▸ hij₂) (h' ▸ hij₁))
  have hj_eq : j₁ = j₂ := by
    have h1 : j₁ ∈ ({i₂, j₂} : Finset (Fin e)) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h
    · exact False.elim (hij₁.ne (hi_eq.trans h.symm))
    · exact h
  have ha_eq : a₁ = a₂ := by
    rcases hmem1 with h | h | ⟨y, _, hy⟩
    · exact (Prod.ext_iff.mp (Sum.inl.inj h)).2
    · exact False.elim (hij₂.ne (hi_eq.symm.trans (Prod.ext_iff.mp (Sum.inl.inj h)).1))
    · simp at hy
  have hb_eq : b₁ = b₂ := by
    rcases hmem2 with h | h | ⟨y, _, hy⟩
    · exact False.elim (hij₂.ne ((Prod.ext_iff.mp (Sum.inl.inj h)).1.symm.trans hj_eq))
    · exact (Prod.ext_iff.mp (Sum.inl.inj h)).2
    · simp at hy
  exact Prod.ext (Prod.ext hi_eq hj_eq) (Prod.ext ha_eq (Prod.ext hb_eq hE))

private theorem lem_1002_aux {n d e : ℕ} (hn : 2 ≤ n) (hed : e ∣ d) :
    e * ((d / e + n).choose n - 1) + 1 + e.choose 2 * n.choose 2 * (d / e) ^ 2 ≤
      (d + n).choose n := by
  let S := (Fin e × Fin (d / e)) ⊕ Fin n
  have hcardS : Fintype.card S = d + n := by
    simp only [S, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_div_cancel' hed]
  let A : Finset (Finset S) := (Finset.univ : Finset S).powersetCard n
  have hcardA : A.card = (d + n).choose n := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcardS]
  let embR : Fin n ↪ S := ⟨Sum.inr, Sum.inr_injective⟩
  let F0 : Finset S := Finset.univ.map embR
  have hF0_card : F0.card = n := by simp [F0]
  have hF0_mem : F0 ∈ A := by simp [A, F0]
  let fK (k : Fin e) : Fin (d / e) ⊕ Fin n → S := fun z ↦
    match z with
    | Sum.inl j => Sum.inl (k, j)
    | Sum.inr y => Sum.inr y
  have hfK_inj (k : Fin e) : Function.Injective (fK k) := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Prod.ext_iff.mp (Sum.inl.inj h)).2
    · simp [fK] at h
    · simp [fK] at h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  let Sk (k : Fin e) : Finset S := Finset.univ.map ⟨fK k, hfK_inj k⟩
  have hSk_card (k : Fin e) : (Sk k).card = d / e + n := by simp [Sk]
  have hmem_Sk (k : Fin e) (s : S) : s ∈ Sk k ↔ ∃ z, fK k z = s := by simp [Sk]
  let Ak (k : Fin e) : Finset (Finset S) := (Sk k).powersetCard n
  have hAk_card (k : Fin e) : (Ak k).card = (d / e + n).choose n := by simp [Ak, hSk_card k]
  have hAk_sub (k : Fin e) : Ak k ⊆ A := Finset.powersetCard_mono (Finset.subset_univ _)
  have hF0_sub (k : Fin e) : F0 ⊆ Sk k := by
    intro s hs
    simp only [F0, Finset.mem_map, Finset.mem_univ, true_and, embR] at hs
    rcases hs with ⟨y, rfl⟩
    exact (hmem_Sk k (Sum.inr y)).mpr ⟨Sum.inr y, rfl⟩
  have hF0_mem_Ak (k : Fin e) : F0 ∈ Ak k :=
    Finset.mem_powersetCard.mpr ⟨hF0_sub k, hF0_card⟩
  let Bk (k : Fin e) : Finset (Finset S) := (Ak k).erase F0
  have hBk_card (k : Fin e) : (Bk k).card = (d / e + n).choose n - 1 := by
    rw [Finset.card_erase_of_mem (hF0_mem_Ak k), hAk_card k]
  have hBk_disj : Pairwise (fun k₁ k₂ : Fin e ↦ Disjoint (Bk k₁) (Bk k₂)) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    have hX1' := Finset.mem_erase.mp hX1
    have hX2' := Finset.mem_erase.mp hX2
    have hsub1 := (Finset.mem_powersetCard.mp hX1'.2).1
    have hsub2 := (Finset.mem_powersetCard.mp hX2'.2).1
    have hcardX := (Finset.mem_powersetCard.mp hX1'.2).2
    have hsubF : X ⊆ F0 := by
      intro s hs
      obtain ⟨z₁, h₁⟩ := (hmem_Sk k₁ s).mp (hsub1 hs)
      obtain ⟨z₂, h₂⟩ := (hmem_Sk k₂ s).mp (hsub2 hs)
      rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
      · simp only [fK] at h₁ h₂
        rw [← h₁] at h₂
        exact absurd (Prod.ext_iff.mp (Sum.inl.inj h₂)).1.symm hne
      · simp only [fK] at h₁ h₂; rw [← h₁] at h₂; simp at h₂
      · simp only [fK] at h₁ h₂; rw [← h₁] at h₂; simp at h₂
      · simp only [fK] at h₁; rw [← h₁]; simp [F0, embR]
    exact hX1'.1 (Finset.eq_of_subset_of_card_le hsubF (by omega))
  let Bunion : Finset (Finset S) := Finset.univ.biUnion Bk
  have hBunion_card : Bunion.card = e * ((d / e + n).choose n - 1) := by
    rw [Finset.card_biUnion (fun k₁ _ k₂ _ h ↦ hBk_disj h)]
    simp [hBk_card]
  let Aunion : Finset (Finset S) := insert F0 Bunion
  have hF0_not_mem_Bunion : F0 ∉ Bunion := by
    simp only [Bunion, Finset.mem_biUnion, Finset.mem_univ, true_and, Bk, Finset.mem_erase]
    rintro ⟨_, h, _⟩
    exact h rfl
  have hAunion_card : Aunion.card = e * ((d / e + n).choose n - 1) + 1 := by
    rw [Finset.card_insert_of_notMem hF0_not_mem_Bunion, hBunion_card]
  have hAunion_sub : Aunion ⊆ A := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact hF0_mem
    · simp only [Bunion, Finset.mem_biUnion, Finset.mem_univ, true_and, Bk] at hX
      rcases hX with ⟨k, hk⟩
      exact hAk_sub k (Finset.erase_subset _ _ hk)
  let I : Finset (Fin e × Fin e) :=
    (Finset.univ : Finset (Fin e × Fin e)).filter fun p ↦ p.1 < p.2
  let Q : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (n - 2)
  let D := I ×ˢ (Finset.univ : Finset (Fin (d / e))) ×ˢ
    (Finset.univ : Finset (Fin (d / e))) ×ˢ Q
  have hD_card : D.card = e.choose 2 * n.choose 2 * (d / e) ^ 2 := by
    have hI_card : I.card = e.choose 2 := card_lt_pairs_fin e
    have hQ_card : Q.card = n.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_symm (by omega : 2 ≤ n)
    simp only [D, Finset.card_product, hI_card, hQ_card, Finset.card_univ, Fintype.card_fin]
    ring
  let phi : (Fin e × Fin e) × Fin (d / e) × Fin (d / e) × Finset (Fin n) → Finset S :=
    fun x ↦ insert (Sum.inl (x.1.1, x.2.1))
      (insert (Sum.inl (x.1.2, x.2.2.1)) (x.2.2.2.map embR))
  let C : Finset (Finset S) := D.image phi
  have hC_sub : C ⊆ A := by
    intro X hX
    rcases Finset.mem_image.mp hX with ⟨⟨⟨i, j⟩, a, b, E⟩, hx, rfl⟩
    simp only [D, I, Q, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard] at hx
    have hij : i < j := hx.1
    have hE_card : E.card = n - 2 := hx.2.2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hnot1 : Sum.inl (i, a) ∉ insert (Sum.inl (j, b)) (E.map embR) := by
      simp only [Finset.mem_insert, Finset.mem_map, embR, Function.Embedding.coeFn_mk]
      rintro (h | ⟨y, _, hy⟩)
      · exact hij.ne (Prod.ext_iff.mp (Sum.inl.inj h)).1
      · simp at hy
    have hnot2 : Sum.inl (j, b) ∉ E.map embR := by
      simp only [Finset.mem_map, embR, Function.Embedding.coeFn_mk]
      rintro ⟨y, _, hy⟩; simp at hy
    simp only [phi, Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_map, hE_card]
    omega
  have hC_disj : Disjoint Aunion C := by
    rw [Finset.disjoint_left]
    intro X hXA hXC
    rcases Finset.mem_image.mp hXC with ⟨⟨⟨i, j⟩, a, b, E⟩, hx, rfl⟩
    simp only [D, I, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hij : i < j := hx.1
    rcases Finset.mem_insert.mp hXA with hF | hB
    · have hmem : Sum.inl (i, a) ∈ F0 := hF ▸ Finset.mem_insert_self _ _
      simp [F0, embR] at hmem
    · simp only [Bunion, Finset.mem_biUnion, Finset.mem_univ, true_and, Bk, Finset.mem_erase,
        Ak, Finset.mem_powersetCard] at hB
      rcases hB with ⟨k, _, hsub, _⟩
      obtain ⟨z₁, h₁⟩ := (hmem_Sk k (Sum.inl (i, a))).mp (hsub (Finset.mem_insert_self _ _))
      obtain ⟨z₂, h₂⟩ := (hmem_Sk k (Sum.inl (j, b))).mp
        (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
      · simp only [fK] at h₁ h₂
        have hik : k = i := (Prod.ext_iff.mp (Sum.inl.inj h₁)).1
        have hjk : k = j := (Prod.ext_iff.mp (Sum.inl.inj h₂)).1
        exact hij.ne (hik.symm.trans hjk)
      · simp [fK] at h₂
      · simp [fK] at h₁
      · simp [fK] at h₁
  have hC_card : C.card = e.choose 2 * n.choose 2 * (d / e) ^ 2 := by
    rw [Finset.card_image_of_injOn (injOn_crossPair e (d / e) n), hD_card]
  have hunion := Finset.card_le_card (Finset.union_subset hAunion_sub hC_sub)
  rw [Finset.card_union_of_disjoint hC_disj, hAunion_card, hC_card, hcardA] at hunion
  exact hunion

private theorem sub_one_le_choose_two_mul {n d e : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (he : 1 < e) (hed : e ∣ d) :
    e - 1 ≤ e.choose 2 * n.choose 2 * (d / e) ^ 2 := by
  have he2 : e - 1 ≤ e.choose 2 := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose e 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdesc
    have hmul : (e - 1) * 2 ≤ (e - 1) * e := Nat.mul_le_mul_left _ (by omega)
    omega
  have hn2 : 1 ≤ n.choose 2 := Nat.choose_pos hn
  have hde : 1 ≤ d / e := Nat.div_pos (Nat.le_of_dvd hd hed) (by omega)
  have hde2 : 1 ≤ (d / e) ^ 2 := Nat.one_le_pow _ _ hde
  calc
    e - 1 ≤ e.choose 2 := he2
    _ = e.choose 2 * 1 * 1 := by ring
    _ ≤ e.choose 2 * n.choose 2 * (d / e) ^ 2 := by gcongr

/-- For $n \ge 2$, $d > 0$, and a divisor $e > 1$ of $d$,
$e \binom{d/e + n}{n} \le \binom{d + n}{n}$. -/
theorem mul_choose_div_add_le_choose_add {n d e : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (he : 1 < e) (hed : e ∣ d) :
    e * (d / e + n).choose n ≤ (d + n).choose n := by
  have hpos : 1 ≤ (d / e + n).choose n := Nat.choose_pos (Nat.le_add_left n (d / e))
  have haux := lem_1002_aux hn hed
  have hsub := sub_one_le_choose_two_mul hn hd he hed
  have hmul : e * ((d / e + n).choose n - 1) + e = e * (d / e + n).choose n := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : e ≤ e * (d / e + n).choose n := Nat.le_mul_of_pos_right _ hpos
    omega
  omega

/-- Cast identity `(combM n d e : ℤ) = ((d + n).choose n : ℤ) - e * ((d / e + n).choose n : ℤ)`
under the non-truncation hypotheses $n \ge 2$, $d > 0$, $e > 1$, $e \mid d$. -/
theorem combM_cast_int {n d e : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (he : 1 < e) (hed : e ∣ d) :
    (combM n d e : ℤ) = ((d + n).choose n : ℤ) - (e : ℤ) * ((d / e + n).choose n : ℤ) := by
  rw [combM_def, Nat.cast_sub (mul_choose_div_add_le_choose_add hn hd he hed), Nat.cast_mul]

/-- Nonnegativity of the integer difference
$\binom{d+n}{n} - e \binom{d/e + n}{n}$ for $n \ge 2$, $d > 0$, and $e > 1$ dividing $d$. -/
theorem combM_nonneg_int {n d e : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (he : 1 < e) (hed : e ∣ d) :
    (0 : ℤ) ≤ ((d + n).choose n : ℤ) - (e : ℤ) * ((d / e + n).choose n : ℤ) := by
  rw [← combM_cast_int hn hd he hed]
  exact Int.natCast_nonneg _

/-- Lower bound $M_e \ge \binom{e}{2} \binom{n}{2} (d/e)^2 + 1 - e$ for $n \ge 2$, $d \ge 3$,
and a divisor $e > 1$ of $d$. -/
theorem lem_1002 {n d e : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) (he : 1 < e) (hed : e ∣ d) :
    e.choose 2 * n.choose 2 * (d / e) ^ 2 + 1 - e ≤ combM n d e := by
  have hpos : 1 ≤ (d / e + n).choose n := Nat.choose_pos (Nat.le_add_left n (d / e))
  have haux := lem_1002_aux hn hed
  have hmul : e * ((d / e + n).choose n - 1) + e = e * (d / e + n).choose n := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : e ≤ e * (d / e + n).choose n := Nat.le_mul_of_pos_right _ hpos
    omega
  have hsub : e ≤ e.choose 2 * n.choose 2 * (d / e) ^ 2 + 1 := by
    have := sub_one_le_choose_two_mul hn (by omega) he hed
    omega
  rw [combM_def]
  omega

/-- Integer version of `lem_1002`:
$\binom{e}{2}\binom{n}{2}(d/e)^2 - e + 1 \le M_e$. -/
theorem lem_1002_int {n d e : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) (he : 1 < e) (hed : e ∣ d) :
    (e.choose 2 : ℤ) * (n.choose 2 : ℤ) * ((d / e : ℕ) : ℤ) ^ 2 - (e : ℤ) + 1 ≤
      (combM n d e : ℤ) := by
  have hnat := lem_1002 hn hd he hed
  have hsub : e ≤ e.choose 2 * n.choose 2 * (d / e) ^ 2 + 1 := by
    have := sub_one_le_choose_two_mul hn (by omega) he hed
    omega
  have hadd : e.choose 2 * n.choose 2 * (d / e) ^ 2 + 1 ≤ combM n d e + e := by omega
  have hz : (e.choose 2 : ℤ) * (n.choose 2 : ℤ) * ((d / e : ℕ) : ℤ) ^ 2 + 1 ≤
      (combM n d e : ℤ) + (e : ℤ) := by
    exact_mod_cast hadd
  linarith

/-- Uniform lower bound $M_e \ge \frac{1}{4}\binom{n}{2} d^2 - d + 1$ for $n \ge 2$, $d \ge 3$,
and a divisor $e > 1$ of $d$. -/
theorem lem_1003 {n d e : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) (he : 1 < e) (hed : e ∣ d) :
    (1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2 - d + 1 ≤ combM n d e := by
  have h1002 :
      ((e.choose 2 : ℝ) * (n.choose 2 : ℝ) * ((d / e : ℕ) : ℝ) ^ 2 - e + 1) ≤ combM n d e := by
    exact_mod_cast lem_1002_int hn hd he hed
  have hed_le : e ≤ d := Nat.le_of_dvd (by omega) hed
  have hed_r : (e : ℝ) ≤ d := by exact_mod_cast hed_le
  have he_pos : (0 : ℝ) < e := by positivity
  have he_ge2 : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hdiv : ((d / e : ℕ) : ℝ) = (d : ℝ) / e := by
    rw [Nat.cast_div hed he_pos.ne']
  have hchoose_e : (e.choose 2 : ℝ) = (e : ℝ) * (e - 1) / 2 := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose e 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdesc
    have h1 : 2 * (e.choose 2 : ℝ) = ((e - 1 : ℕ) : ℝ) * (e : ℝ) := by exact_mod_cast hdesc.symm
    rw [Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_one] at h1
    linarith
  have hquad : (1 / 4 : ℝ) * (d : ℝ) ^ 2 ≤ (e.choose 2 : ℝ) * ((d / e : ℕ) : ℝ) ^ 2 := by
    rw [hdiv, hchoose_e]
    have h_id :
        (e : ℝ) * (e - 1) / 2 * ((d : ℝ) / e) ^ 2 - (1 / 4 : ℝ) * (d : ℝ) ^ 2 =
          (d : ℝ) ^ 2 * ((e : ℝ) - 2) / (4 * e) := by
      field_simp [he_pos.ne']
      ring
    have hnonneg : 0 ≤ (d : ℝ) ^ 2 * ((e : ℝ) - 2) / (4 * e) := by
      have : 0 ≤ (e : ℝ) - 2 := by linarith
      positivity
    linarith
  have hn_nonneg : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  calc
    (1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2 - d + 1
        = (n.choose 2 : ℝ) * ((1 / 4 : ℝ) * (d : ℝ) ^ 2) - d + 1 := by ring
    _ ≤ (n.choose 2 : ℝ) * ((e.choose 2 : ℝ) * ((d / e : ℕ) : ℝ) ^ 2) - e + 1 := by
        have hmul : (n.choose 2 : ℝ) * ((1 / 4 : ℝ) * (d : ℝ) ^ 2) ≤
            (n.choose 2 : ℝ) * ((e.choose 2 : ℝ) * ((d / e : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad hn_nonneg
        linarith
    _ = (e.choose 2 : ℝ) * (n.choose 2 : ℝ) * ((d / e : ℕ) : ℝ) ^ 2 - e + 1 := by ring
    _ ≤ combM n d e := h1002

/-! ### 4. Upper bound for $u_2 = \sum_{e \mid d,\, e > 1} q^{-M_e}$ -/

/-- The finite sum $u_2 = \sum_{e \mid d,\, e > 1} q^{-M_e}$. -/
noncomputable def combU2 (q n d : ℕ) : ℝ :=
  ∑ e ∈ (Nat.divisors d).filter (1 < ·), (q : ℝ) ^ (-(combM n d e : ℤ))

/-- Defining formula for `combU2`. -/
theorem combU2_def (q n d : ℕ) :
    combU2 q n d = ∑ e ∈ (Nat.divisors d).filter (1 < ·), (q : ℝ) ^ (-(combM n d e : ℤ)) := rfl

/-- Nonnegativity of `combU2`. -/
theorem combU2_nonneg (q n d : ℕ) : 0 ≤ combU2 q n d :=
  Finset.sum_nonneg fun _ _ ↦ zpow_nonneg (Nat.cast_nonneg q) _

/-- For $n \ge 2$, $q \ge 3$, and $d \ge 3$,
$u_2 \le (d - 1) q^{-\frac{1}{4}\binom{n}{2} d^2 + d - 1}$. -/
theorem lem_u2 {n q d : ℕ} (hn : 2 ≤ n) (hq : 3 ≤ q) (hd : 3 ≤ d) :
    combU2 q n d ≤
      (d - 1 : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) := by
  have hq_ge_one : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hterm : ∀ e ∈ (Nat.divisors d).filter (1 < ·),
      (q : ℝ) ^ (-(combM n d e : ℤ)) ≤
        (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) := by
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    have hMe := lem_1003 hn hd he.2 he.1.1
    rw [← Real.rpow_intCast (q : ℝ) (-(combM n d e : ℤ)), Int.cast_neg, Int.cast_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hq_ge_one ?_
    linarith
  have hsub : (Nat.divisors d).filter (1 < ·) ⊆ Finset.Icc 2 d := by
    intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Finset.mem_Icc]
    exact ⟨he.2, Nat.le_of_dvd (by omega) he.1.1⟩
  have hcard_nat : ((Nat.divisors d).filter (1 < ·)).card ≤ d - 1 := by
    calc
      ((Nat.divisors d).filter (1 < ·)).card
          ≤ (Finset.Icc 2 d).card := Finset.card_le_card hsub
      _ = d - 1 := by rw [Nat.card_Icc]; omega
  have hcard_real : (((Nat.divisors d).filter (1 < ·)).card : ℝ) ≤ d - 1 := by
    have h : ((((Nat.divisors d).filter (1 < ·)).card : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
  have hrpow_nonneg :
      0 ≤ (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg q) _
  calc
    combU2 q n d
        ≤ ∑ _e ∈ (Nat.divisors d).filter (1 < ·),
            (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) :=
          Finset.sum_le_sum hterm
    _ = (((Nat.divisors d).filter (1 < ·)).card : ℝ) *
          (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d - 1 : ℝ) *
          (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) := by
          gcongr

/-! ### 5. Combined upper bounds $v_1$, $v_2$ and $(d - 1) q v_i \le 2$ -/

/-- The combined upper-bound function
$v_1 = \frac{3}{2} q^{-(n + d - 1)n/2 + n + 1} + (d - 1) q^{-\frac{1}{4}\binom{n}{2}d^2 + d - 1}$
for $n \ge 3$, $q \ge 3$, $d \ge 3$. -/
noncomputable def combV1 (q n d : ℕ) : ℝ :=
  (3 / 2 : ℝ) * (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1) +
    (d - 1 : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1)

/-- Defining formula for `combV1`. -/
theorem combV1_def (q n d : ℕ) :
    combV1 q n d =
      (3 / 2 : ℝ) * (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1) +
        (d - 1 : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) :=
  rfl

/-- The combined upper-bound function
$v_2 = \frac{29}{27} q^{2 - d} + (d - 1) q^{-\frac{1}{4} d^2 + d - 1}$
for $n = 2$, $q \ge 3$, $d \ge 6$. -/
noncomputable def combV2 (q d : ℕ) : ℝ :=
  (29 / 27 : ℝ) * (q : ℝ) ^ ((2 : ℤ) - d) +
    (d - 1 : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d - 1)

/-- Defining formula for `combV2`. -/
theorem combV2_def (q d : ℕ) :
    combV2 q d =
      (29 / 27 : ℝ) * (q : ℝ) ^ ((2 : ℤ) - d) +
        (d - 1 : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d - 1) :=
  rfl

/-- Sum bound $u_1 + u_2 \le v_1$ for $n \ge 3$, $q \ge 3$, $d \ge 3$. -/
theorem combU1_add_combU2_le_combV1 {n q d : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q) (hd : 3 ≤ d) :
    combU1 q n d + combU2 q n d ≤ combV1 q n d :=
  add_le_add (lem_u1_b hn hq hd) (lem_u2 (by omega) hq hd)

/-- Sum bound $u_1 + u_2 \le v_2$ for $n = 2$, $q \ge 3$, $d \ge 6$. -/
theorem combU1_add_combU2_le_combV2 {q d : ℕ} (hq : 3 ≤ q) (hd : 6 ≤ d) :
    combU1 q 2 d + combU2 q 2 d ≤ combV2 q d := by
  have h1 := lem_u1_a hq hd
  have h2 := lem_u2 (n := 2) (d := d) le_rfl hq (by omega)
  have hch : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
  rw [hch, mul_one] at h2
  exact add_le_add h1 h2

private theorem sub_one_mul_add_one_le_two_mul_pow_three {d : ℕ} (hd : 3 ≤ d) :
    (d - 1) * (d + 1) ≤ 2 * 3 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hsub : d + 1 - 1 = (d - 1) + 1 := by omega
    have hstep : (d + 1 - 1) * (d + 1 + 1) = d * (d + 2) := by
      congr 1
    have h1 : d * (d + 2) ≤ 3 * ((d - 1) * (d + 1)) := by
      zify [show 1 ≤ d by omega]
      nlinarith
    calc
      (d + 1 - 1) * (d + 1 + 1) = d * (d + 2) := hstep
      _ ≤ 3 * ((d - 1) * (d + 1)) := h1
      _ ≤ 3 * (2 * 3 ^ (d - 1)) := Nat.mul_le_mul_left 3 ih
      _ = 2 * 3 ^ (d + 1 - 1) := by rw [hsub, pow_succ]; ring

private theorem sub_one_mul_add_one_le_two_mul_pow_three_sub_three {d : ℕ} (hd : 6 ≤ d) :
    (d - 1) * (d + 1) ≤ 2 * 3 ^ (d - 3) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hsub : d + 1 - 3 = (d - 3) + 1 := by omega
    have hstep : (d + 1 - 1) * (d + 1 + 1) = d * (d + 2) := by
      congr 1
    have h1 : d * (d + 2) ≤ 3 * ((d - 1) * (d + 1)) := by
      zify [show 1 ≤ d by omega]
      nlinarith
    calc
      (d + 1 - 1) * (d + 1 + 1) = d * (d + 2) := hstep
      _ ≤ 3 * ((d - 1) * (d + 1)) := h1
      _ ≤ 3 * (2 * 3 ^ (d - 3)) := Nat.mul_le_mul_left 3 ih
      _ = 2 * 3 ^ (d + 1 - 3) := by rw [hsub, pow_succ]; ring

/-- For $n = 2$, $q \ge 3$, and $d \ge 6$, $(d - 1) q v_2 \le 2$. -/
theorem lem_1004 {q d : ℕ} (hq : 3 ≤ q) (hd : 6 ≤ d) :
    (d - 1 : ℝ) * q * combV2 q d ≤ 2 := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_ge_one : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hd_real : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_nonneg : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have h1 : (q : ℝ) * (q : ℝ) ^ ((2 : ℤ) - d) = (q : ℝ) ^ ((3 : ℤ) - d) := by
    nth_rw 1 [← zpow_one (q : ℝ)]
    rw [← zpow_add₀ hq_pos.ne']
    congr 1
    ring
  have h2 : (q : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d - 1) =
      (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d) := by
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have h_pow1 : (q : ℝ) ^ ((3 : ℤ) - d) ≤ ((3 : ℝ) ^ (d - 3))⁻¹ := by
    rw [show (3 : ℤ) - d = -((d - 3 : ℕ) : ℤ) by omega]
    exact zpow_neg_le_three_inv hq
  have h_exp2 : -((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d ≤ (3 : ℝ) - d := by
    have hsq : 0 ≤ ((d : ℝ) - 2) * ((d : ℝ) - 6) := by nlinarith
    linarith
  have h_pow2 : (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d) ≤ ((3 : ℝ) ^ (d - 3))⁻¹ := by
    calc
      (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d)
          ≤ (q : ℝ) ^ ((3 : ℝ) - d) := Real.rpow_le_rpow_of_exponent_le hq_ge_one h_exp2
      _ = (q : ℝ) ^ ((3 : ℤ) - d) := by
          rw [← Real.rpow_intCast (q : ℝ) ((3 : ℤ) - d)]
          simp
      _ ≤ ((3 : ℝ) ^ (d - 3))⁻¹ := h_pow1
  have h_comb : ((d - 1 : ℝ) * ((29 / 27 : ℝ) + (d - 1 : ℝ))) ≤
      2 * (3 : ℝ) ^ (d - 3) := by
    have hnat : ((d - 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ≤ 2 * (3 : ℝ) ^ (d - 3) := by
      exact_mod_cast sub_one_mul_add_one_le_two_mul_pow_three_sub_three hd
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hnat
    have hcoef : (29 / 27 : ℝ) + ((d : ℝ) - 1) ≤ (d : ℝ) + 1 := by linarith
    nlinarith
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (d - 3) := by positivity
  calc
    (d - 1 : ℝ) * q * combV2 q d
        = (d - 1 : ℝ) * ((29 / 27 : ℝ) * ((q : ℝ) * (q : ℝ) ^ ((2 : ℤ) - d)) +
            (d - 1 : ℝ) * ((q : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d - 1))) := by
          rw [combV2_def]
          ring
    _ = (d - 1 : ℝ) * ((29 / 27 : ℝ) * (q : ℝ) ^ ((3 : ℤ) - d) +
            (d - 1 : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (d : ℝ) ^ 2) + d)) := by
          rw [h1, h2]
    _ ≤ (d - 1 : ℝ) * ((29 / 27 : ℝ) * ((3 : ℝ) ^ (d - 3))⁻¹ +
            (d - 1 : ℝ) * ((3 : ℝ) ^ (d - 3))⁻¹) := by gcongr
    _ = ((d - 1 : ℝ) * ((29 / 27 : ℝ) + (d - 1 : ℝ))) / (3 : ℝ) ^ (d - 3) := by
          rw [div_eq_mul_inv]
          ring
    _ ≤ (2 * (3 : ℝ) ^ (d - 3)) / (3 : ℝ) ^ (d - 3) := by gcongr
    _ = 2 := by field_simp [h3pow_pos.ne']

/-- For $n \ge 3$, $q \ge 3$, and $d \ge 3$, $(d - 1) q v_1 \le 2$. -/
theorem lem_1005 {n q d : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q) (hd : 3 ≤ d) :
    (d - 1 : ℝ) * q * combV1 q n d ≤ 2 := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_ge_one : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_nonneg : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have h1 : (q : ℝ) * (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1) =
      (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 2) := by
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have h2 : (q : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) =
      (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d) := by
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have h_exp1 : -(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 2 ≤ 1 - (d : ℝ) := by
    have hprod : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) + d) := by nlinarith
    linarith
  have h_choose : (3 : ℝ) ≤ n.choose 2 := by
    have hnat : 3 ≤ n.choose 2 := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hdesc
      zify [show 1 ≤ n by omega] at hdesc
      have h6 : (6 : ℤ) ≤ ((n : ℤ) - 1) * (n : ℤ) := by nlinarith
      omega
    exact_mod_cast hnat
  have h_exp2 : -((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d ≤ 1 - (d : ℝ) := by
    have hd2 : 0 ≤ (d : ℝ) ^ 2 := by positivity
    have hmul : (3 / 4 : ℝ) * (d : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2 := by
      nlinarith
    have hquad : 0 ≤ (3 * (d : ℝ) - 2) * ((d : ℝ) - 2) := by nlinarith
    linarith
  have h_base_bound : (q : ℝ) ^ (1 - (d : ℝ)) ≤ ((3 : ℝ) ^ (d - 1))⁻¹ := by
    have h_int : (q : ℝ) ^ (1 - (d : ℝ)) = (q : ℝ) ^ ((1 : ℤ) - d) := by
      rw [← Real.rpow_intCast (q : ℝ) ((1 : ℤ) - d)]
      simp
    rw [h_int, show (1 : ℤ) - d = -((d - 1 : ℕ) : ℤ) by omega]
    exact zpow_neg_le_three_inv hq
  have h_pow1 :
      (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 2) ≤ ((3 : ℝ) ^ (d - 1))⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hq_ge_one h_exp1).trans h_base_bound
  have h_pow2 :
      (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d) ≤
        ((3 : ℝ) ^ (d - 1))⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hq_ge_one h_exp2).trans h_base_bound
  have h_comb : ((d - 1 : ℝ) * ((3 / 2 : ℝ) + (d - 1 : ℝ))) ≤
      2 * (3 : ℝ) ^ (d - 1) := by
    have hnat : ((d - 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ≤ 2 * (3 : ℝ) ^ (d - 1) := by
      exact_mod_cast sub_one_mul_add_one_le_two_mul_pow_three hd
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_add, Nat.cast_one] at hnat
    have hcoef : (3 / 2 : ℝ) + ((d : ℝ) - 1) ≤ (d : ℝ) + 1 := by linarith
    nlinarith
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (d - 1) := by positivity
  calc
    (d - 1 : ℝ) * q * combV1 q n d
        = (d - 1 : ℝ) * ((3 / 2 : ℝ) *
              ((q : ℝ) * (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1)) +
            (d - 1 : ℝ) *
              ((q : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1))) := by
          rw [combV1_def]
          ring
    _ = (d - 1 : ℝ) * ((3 / 2 : ℝ) * (q : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 2) +
            (d - 1 : ℝ) * (q : ℝ) ^ (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d)) := by
          rw [h1, h2]
    _ ≤ (d - 1 : ℝ) * ((3 / 2 : ℝ) * ((3 : ℝ) ^ (d - 1))⁻¹ +
            (d - 1 : ℝ) * ((3 : ℝ) ^ (d - 1))⁻¹) := by gcongr
    _ = ((d - 1 : ℝ) * ((3 / 2 : ℝ) + (d - 1 : ℝ))) / (3 : ℝ) ^ (d - 1) := by
          rw [div_eq_mul_inv]
          ring
    _ ≤ (2 * (3 : ℝ) ^ (d - 1)) / (3 : ℝ) ^ (d - 1) := by gcongr
    _ = 2 := by field_simp [h3pow_pos.ne']

end Papers.arxiv_2310_10361
