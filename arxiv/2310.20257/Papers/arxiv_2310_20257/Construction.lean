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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Block Decomposition and Lacunary Sequence Construction

This module formalizes Section 2 (Steps 1–3) of Christoph Aistleitner, Lorenz Frühwirth, and
Joscha Prochno, *Diophantine conditions in the law of the iterated logarithm for lacunary systems*
(`arXiv:2310.20257`, `LiL_Lacunary.tex`), constructing the explicit
parameters
`chooseD` and `chooseR`, the geometric block partition `block` (`Δ_i`), its nearly uniform
sub-block refinement `subBlock` (`Δ_i^{(m)}`), and the Hadamard lacunary integer sequence `nSeq`
(`n_k = 2^{2^{i^4}} (2^k + m)`).

## Main declarations

* `Papers.arxiv_2310_20257.chooseD`, `Papers.arxiv_2310_20257.chooseR`: explicit degree
  parameter `d`
  and block base `R` satisfying `(chooseD ε K : ℝ) * √ε / 4 - 2 > K * √(chooseD ε K) / √2`,
  `8 < (chooseD ε K : ℝ) * √ε`, `9 ≤ chooseR ε`, and `8 / ε < chooseR ε`.
* `Papers.arxiv_2310_20257.blockEnd`, `Papers.arxiv_2310_20257.block`,
  `Papers.arxiv_2310_20257.blockIndex`: cumulative block endpoints `N(i) = ∑_{h=1}^i R^h`,
  disjoint
  blocks `Δ_i` of cardinality `R^i`, and the unique block index `i` containing `k ≥ 1`.
* `Papers.arxiv_2310_20257.subBlockCount`, `Papers.arxiv_2310_20257.subBlock`,
  `Papers.arxiv_2310_20257.subBlockMin`, `Papers.arxiv_2310_20257.subBlockMax`,
  `Papers.arxiv_2310_20257.subBlockIndex`: sub-block count `M(i) = ⌈i^{1-ε}⌉`, sub-block
  partition
  `Δ_i = ⋃_{m=1}^{M(i)} Δ_i^{(m)}` into nonempty closed intervals with cardinality within `1` of
  `R^i / M(i)`, and the unique sub-block index `m` containing `k`.
* `Papers.arxiv_2310_20257.superScale`, `Papers.arxiv_2310_20257.nSeq`,
  `Papers.arxiv_2310_20257.nSeq_eq_of_mem_subBlock`,
  `Papers.arxiv_2310_20257.strictMonoOn_nSeq`,
  `Papers.arxiv_2310_20257.three_halves_mul_nSeq_le_succ`: super-exponential scale `2^{2^{i^4}}`,
  constructed sequence `n_k`, strict monotonicity on `Set.Ici 1`, and global Hadamard lacunarity
  `(3 / 2) * n_k ≤ n_{k+1}` for all `k ≥ 1`.

## Source correspondence

* `LiL_Lacunary.tex`, Section 2 (`\label{sec_construction}`):
  - Step 1 (`\label{size_d}`, `\label{size_R}`, `\label{delta_def}`):
    `Papers.arxiv_2310_20257.chooseD`, `Papers.arxiv_2310_20257.chooseR`,
    `Papers.arxiv_2310_20257.blockEnd`, `Papers.arxiv_2310_20257.block`,
    `Papers.arxiv_2310_20257.blockIndex`.
  - Step 2 (`\label{mi_card}`): `Papers.arxiv_2310_20257.subBlockCount`,
    `Papers.arxiv_2310_20257.subBlock`, `Papers.arxiv_2310_20257.subBlockMin`,
    `Papers.arxiv_2310_20257.subBlockMax`, `Papers.arxiv_2310_20257.subBlockIndex`.
  - Step 3 (`\label{nk_def}`): `Papers.arxiv_2310_20257.superScale`,
    `Papers.arxiv_2310_20257.nSeq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_20257

/-! ### Step 1: Parameter selection (`chooseD` and `chooseR`) -/

/-- Explicit trigonometric polynomial degree `d` chosen large enough in terms of `ε` and `K`. -/
noncomputable def chooseD (ε K : ℝ) : ℕ :=
  Nat.floor (((4 * max K 0 / Real.sqrt 2 + 12) / Real.sqrt ε) ^ 2) + 1

/-- Unfolding equation for `chooseD`. -/
theorem chooseD_def (ε K : ℝ) :
    chooseD ε K = Nat.floor (((4 * max K 0 / Real.sqrt 2 + 12) / Real.sqrt ε) ^ 2) + 1 := by
  rfl

/-- Evaluation of `chooseD` at `ε = 0`. -/
@[simp, grind =]
theorem chooseD_zero_left (K : ℝ) : chooseD 0 K = 1 := by
  simp [chooseD]

/-- The parameter `chooseD ε K` is unconditionally at least `1`. -/
theorem one_le_chooseD (ε K : ℝ) : 1 ≤ chooseD ε K :=
  Nat.le_add_left 1 _

/-- Strict positivity of `chooseD ε K`. -/
theorem chooseD_pos (ε K : ℝ) : 0 < chooseD ε K :=
  Nat.succ_pos _

/-- For `0 < ε`, the parameter `d = chooseD ε K` satisfies `8 < d * √ε` (so `d * √ε / 2 > 4`). -/
theorem eight_lt_chooseD_mul_sqrt {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    8 < (chooseD ε K : ℝ) * Real.sqrt ε := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hnum_pos : 0 ≤ 4 * max K 0 / Real.sqrt 2 := by positivity
  set A : ℝ := (4 * max K 0 / Real.sqrt 2 + 12) / Real.sqrt ε
  have hA_pos : 0 < A := by positivity
  have hlt_sq : A ^ 2 < (chooseD ε K : ℝ) := by
    rw [chooseD_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (A ^ 2)
  have hA_lt_sqrt : A < Real.sqrt (chooseD ε K : ℝ) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg A) hlt_sq
    rwa [Real.sqrt_sq hA_pos.le] at h1
  have h12_lt : 12 < Real.sqrt (chooseD ε K : ℝ) * Real.sqrt ε := by
    have hmul : A * Real.sqrt ε < Real.sqrt (chooseD ε K : ℝ) * Real.sqrt ε :=
      mul_lt_mul_of_pos_right hA_lt_sqrt hsqrt_pos
    have hA_mul : A * Real.sqrt ε = 4 * max K 0 / Real.sqrt 2 + 12 :=
      div_mul_cancel₀ _ hsqrt_pos.ne'
    linarith
  have hd_ge_one : (1 : ℝ) ≤ (chooseD ε K : ℝ) := by exact_mod_cast one_le_chooseD ε K
  have hsqrt_le_self : Real.sqrt (chooseD ε K : ℝ) ≤ (chooseD ε K : ℝ) := by
    have hsq : Real.sqrt (chooseD ε K : ℝ) * Real.sqrt (chooseD ε K : ℝ) = (chooseD ε K : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hge1 : 1 ≤ Real.sqrt (chooseD ε K : ℝ) := by
      simpa using Real.sqrt_le_sqrt hd_ge_one
    nlinarith
  have hle : Real.sqrt (chooseD ε K : ℝ) * Real.sqrt ε ≤ (chooseD ε K : ℝ) * Real.sqrt ε :=
    mul_le_mul_of_nonneg_right hsqrt_le_self hsqrt_pos.le
  linarith

/-- Half-product form `4 < (chooseD ε K) * √ε / 2` for `0 < ε`. -/
theorem four_lt_chooseD_mul_sqrt_div_two {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    4 < (chooseD ε K : ℝ) * Real.sqrt ε / 2 := by
  have h8 := eight_lt_chooseD_mul_sqrt hε K
  linarith

/-- For `0 < ε`, the parameter `d = chooseD ε K` satisfies `(K * √d) / √2 < d * √ε / 4 - 2`. -/
theorem mul_sqrt_chooseD_div_sqrt_two_lt {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    K * Real.sqrt (chooseD ε K : ℝ) / Real.sqrt 2 <
      (chooseD ε K : ℝ) * Real.sqrt ε / 4 - 2 := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hnum_nonneg : 0 ≤ 4 * max K 0 / Real.sqrt 2 := by positivity
  have hd_ge_one : (1 : ℝ) ≤ (chooseD ε K : ℝ) := by exact_mod_cast one_le_chooseD ε K
  set d : ℝ := (chooseD ε K : ℝ)
  have hsqd_ge_one : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd_ge_one
  set A : ℝ := (4 * max K 0 / Real.sqrt 2 + 12) / Real.sqrt ε
  have hA_pos : 0 < A := by positivity
  have hlt_sq : A ^ 2 < d := by
    dsimp [d]
    rw [chooseD_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (A ^ 2)
  have hA_lt_sqd : A < Real.sqrt d := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg A) hlt_sq
    rwa [Real.sqrt_sq hA_pos.le] at h1
  have hmul1 : 4 * max K 0 / Real.sqrt 2 + 12 < Real.sqrt d * Real.sqrt ε := by
    have h := mul_lt_mul_of_pos_right hA_lt_sqd hsqrt_pos
    have hA_mul : A * Real.sqrt ε = 4 * max K 0 / Real.sqrt 2 + 12 :=
      div_mul_cancel₀ _ hsqrt_pos.ne'
    linarith
  have hmul2 : (4 * max K 0 / Real.sqrt 2 + 12) * Real.sqrt d < d * Real.sqrt ε := by
    have h := mul_lt_mul_of_pos_right hmul1 (by positivity : 0 < Real.sqrt d)
    have hdsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hK_le : K * Real.sqrt d / Real.sqrt 2 ≤ max K 0 * Real.sqrt d / Real.sqrt 2 := by
    have hKmax : K ≤ max K 0 := le_max_left K 0
    have hmulK : K * Real.sqrt d ≤ max K 0 * Real.sqrt d :=
      mul_le_mul_of_nonneg_right hKmax (by positivity)
    exact div_le_div_of_nonneg_right hmulK hsqrt2_pos.le
  have hring : (4 * max K 0 / Real.sqrt 2) * Real.sqrt d =
      4 * (max K 0 * Real.sqrt d / Real.sqrt 2) := by ring
  linarith

/-- Explicit decomposition base parameter `R(ε) = max 9 (⌊8 / ε⌋₊ + 1)`. -/
noncomputable def chooseR (ε : ℝ) : ℕ :=
  max 9 (Nat.floor (8 / ε) + 1)

/-- Unfolding equation for `chooseR`. -/
theorem chooseR_def (ε : ℝ) : chooseR ε = max 9 (Nat.floor (8 / ε) + 1) := by
  rfl

/-- Evaluation of `chooseR` at `ε = 0`. -/
@[simp, grind =]
theorem chooseR_zero : chooseR 0 = 9 := by
  simp [chooseR]

/-- The parameter `chooseR ε` is unconditionally at least `9`. -/
theorem nine_le_chooseR (ε : ℝ) : 9 ≤ chooseR ε :=
  le_max_left 9 _

/-- The parameter `chooseR ε` is unconditionally at least `2`. -/
theorem two_le_chooseR (ε : ℝ) : 2 ≤ chooseR ε :=
  le_trans (by decide : 2 ≤ 9) (nine_le_chooseR ε)

/-- Unconditionally, `8 / ε < chooseR ε` for every real `ε` (meaningful when `0 < ε`). -/
theorem eight_div_lt_chooseR (ε : ℝ) : 8 / ε < (chooseR ε : ℝ) := by
  have h1 : 8 / ε < ((Nat.floor (8 / ε) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (8 / ε)
  have h2 : ((Nat.floor (8 / ε) + 1 : ℕ) : ℝ) ≤ (chooseR ε : ℝ) :=
    Nat.cast_le.mpr (le_max_right 9 _)
  exact lt_of_lt_of_le h1 h2

/-- Division-free form `8 < ε * chooseR ε` for `0 < ε`. -/
theorem eight_lt_mul_chooseR {ε : ℝ} (hε : 0 < ε) : 8 < ε * (chooseR ε : ℝ) := by
  have h := mul_lt_mul_of_pos_left (eight_div_lt_chooseR ε) hε
  rwa [mul_div_cancel₀ 8 hε.ne'] at h

/-! ### Step 2a: Cumulative block endpoints `blockEnd` and blocks `block` -/

/-- Cumulative endpoint `N(i) = ∑_{h=1}^i R^h` of the first `i` geometric blocks. -/
def blockEnd (R i : ℕ) : ℕ :=
  ∑ h ∈ Finset.Icc 1 i, R ^ h

/-- Unfolding equation for `blockEnd`. -/
theorem blockEnd_def (R i : ℕ) : blockEnd R i = ∑ h ∈ Finset.Icc 1 i, R ^ h := by
  rfl

@[simp, grind =]
theorem blockEnd_zero (R : ℕ) : blockEnd R 0 = 0 := by
  simp [blockEnd]

@[simp, grind =]
theorem blockEnd_succ (R i : ℕ) : blockEnd R (i + 1) = blockEnd R i + R ^ (i + 1) := by
  rw [blockEnd_def, blockEnd_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 i)]

@[grind =]
theorem blockEnd_one (R : ℕ) : blockEnd R 1 = R := by
  simp

/-- For `1 ≤ R`, `blockEnd R` is strictly monotone in the block index `i`. -/
theorem strictMono_blockEnd {R : ℕ} (hR : 1 ≤ R) : StrictMono (blockEnd R) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [blockEnd_succ]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos hR)

/-- Monotonicity of `blockEnd R` in the block index `i`. -/
theorem monotone_blockEnd (R : ℕ) : Monotone (blockEnd R) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [blockEnd_succ]
  exact Nat.le_add_right _ _

/-- Positivity `0 < blockEnd R i` for `1 ≤ R` and `1 ≤ i`. -/
theorem blockEnd_pos {R i : ℕ} (hR : 1 ≤ R) (hi : 1 ≤ i) : 0 < blockEnd R i := by
  simpa using strictMono_blockEnd hR hi

/-- Closed-form geometric sum identity `(R - 1) * blockEnd R i = R ^ (i + 1) - R` for `1 ≤ R`. -/
theorem sub_one_mul_blockEnd {R : ℕ} (hR : 1 ≤ R) (i : ℕ) :
    (R - 1) * blockEnd R i = R ^ (i + 1) - R := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [blockEnd_succ, mul_add, ih]
    have hpow : R ≤ R ^ (j + 1) := by
      simpa using Nat.pow_le_pow_right hR (Nat.succ_le_succ (Nat.zero_le j))
    have hmul : (R - 1) * R ^ (j + 1) = R ^ (j + 2) - R ^ (j + 1) := by
      calc
        (R - 1) * R ^ (j + 1) = R * R ^ (j + 1) - 1 * R ^ (j + 1) := Nat.sub_mul R 1 _
        _ = R ^ (j + 2) - R ^ (j + 1) := by rw [← pow_succ', one_mul]
    rw [hmul]
    have hpow2 : R ^ (j + 1) ≤ R ^ (j + 2) :=
      Nat.pow_le_pow_right hR (Nat.le_succ (j + 1))
    change R ^ (j + 1) - R + (R ^ (j + 2) - R ^ (j + 1)) = R ^ (j + 2) - R
    omega

/-- Real closed-form identity `blockEnd R i = (R ^ (i + 1) - R) / (R - 1)` for `2 ≤ R`. -/
theorem cast_blockEnd_eq {R : ℕ} (hR : 2 ≤ R) (i : ℕ) :
    (blockEnd R i : ℝ) = ((R : ℝ) ^ (i + 1) - (R : ℝ)) / ((R : ℝ) - 1) := by
  have hR1 : 1 ≤ R := le_trans (by decide : 1 ≤ 2) hR
  have hpow : R ≤ R ^ (i + 1) := by
    cases i with
    | zero => simp
    | succ j =>
      simpa using Nat.pow_le_pow_right hR1 (Nat.succ_le_succ (Nat.zero_le (j + 1)))
  have hnat := sub_one_mul_blockEnd hR1 i
  have hcast : (((R - 1) * blockEnd R i : ℕ) : ℝ) = ((R ^ (i + 1) - R : ℕ) : ℝ) := by
    rw [hnat]
  rw [Nat.cast_mul, Nat.cast_sub hR1, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hcast
  have hRsub_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := Nat.ofNat_le_cast.mpr hR
    linarith
  exact eq_div_of_mul_eq hRsub_pos.ne' (by linarith)

/-- Lower bound `R ^ i ≤ blockEnd R i` for `1 ≤ i`. -/
theorem pow_le_blockEnd (R : ℕ) {i : ℕ} (hi : 1 ≤ i) : R ^ i ≤ blockEnd R i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [blockEnd_succ]
  exact Nat.le_add_left _ _

/-- Geometric tail dominance `(blockEnd R (i - 1) : ℝ) ≤ R ^ i / (R - 1)` for `2 ≤ R` and
`1 ≤ i`. -/
theorem cast_blockEnd_pred_le_div {R i : ℕ} (hR : 2 ≤ R) (hi : 1 ≤ i) :
    (blockEnd R (i - 1) : ℝ) ≤ (R : ℝ) ^ i / ((R : ℝ) - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Nat.add_sub_cancel]
  rw [cast_blockEnd_eq hR j]
  have hRsub_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := Nat.ofNat_le_cast.mpr hR
    linarith
  refine div_le_div_of_nonneg_right ?_ hRsub_pos.le
  have hR_nonneg : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  linarith

/-- Upper bound `blockEnd R i ≤ 2 * R ^ i` for `2 ≤ R`. -/
theorem blockEnd_le_two_mul_pow {R : ℕ} (hR : 2 ≤ R) (i : ℕ) :
    blockEnd R i ≤ 2 * R ^ i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [blockEnd_succ, pow_succ]
    have hmul : 2 * R ^ j ≤ R ^ j * R := by
      calc
        2 * R ^ j = R ^ j * 2 := mul_comm _ _
        _ ≤ R ^ j * R := Nat.mul_le_mul_left _ hR
    omega

/-- Unboundedness of `blockEnd R`: for `2 ≤ R` and any `m`, there exists `i` with
`m < blockEnd R i`. -/
theorem exists_lt_blockEnd {R : ℕ} (hR : 2 ≤ R) (m : ℕ) : ∃ i, m < blockEnd R i := by
  refine ⟨m + 1, ?_⟩
  have hlt : m + 1 < R ^ (m + 1) := Nat.lt_pow_self (Nat.lt_of_lt_of_le Nat.one_lt_two hR)
  exact lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self m) hlt)
    (pow_le_blockEnd R (Nat.le_add_left 1 m))

/-- The `i`-th geometric block `Δ_i = (blockEnd R (i - 1), blockEnd R i]` (`∅` at `i = 0`). -/
def block (R i : ℕ) : Finset ℕ :=
  if i = 0 then ∅ else Finset.Ioc (blockEnd R (i - 1)) (blockEnd R i)

/-- Unfolding equation for `block`. -/
theorem block_def (R i : ℕ) :
    block R i = if i = 0 then ∅ else Finset.Ioc (blockEnd R (i - 1)) (blockEnd R i) := by
  rfl

@[simp, grind =]
theorem block_zero (R : ℕ) : block R 0 = ∅ := by
  simp [block]

@[simp, grind =]
theorem block_succ (R i : ℕ) :
    block R (i + 1) = Finset.Ioc (blockEnd R i) (blockEnd R (i + 1)) := by
  simp [block]

theorem block_eq_Ioc {R i : ℕ} (hi : 1 ≤ i) :
    block R i = Finset.Ioc (blockEnd R (i - 1)) (blockEnd R i) := by
  have hi0 : i ≠ 0 := Nat.ne_of_gt hi
  simp [block, hi0]

/-- Membership characterization for `block R i`. -/
@[simp, grind =]
theorem mem_block_iff {R i k : ℕ} :
    k ∈ block R i ↔ 1 ≤ i ∧ blockEnd R (i - 1) < k ∧ k ≤ blockEnd R i := by
  cases i with
  | zero => simp
  | succ j =>
    simp [Finset.mem_Ioc]

/-- Every element of `block R i` is at least `1`. -/
theorem one_le_of_mem_block {R i k : ℕ} (hk : k ∈ block R i) : 1 ≤ k := by
  rw [mem_block_iff] at hk
  omega

/-- Exact cardinality `#(block R i) = R ^ i` for `1 ≤ i`. -/
@[simp, grind =]
theorem card_block (R : ℕ) {i : ℕ} (hi : 1 ≤ i) : (block R i).card = R ^ i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [block_succ, Nat.card_Ioc, blockEnd_succ, Nat.add_sub_cancel_left]

/-- Nonemptiness of `block R i` for `1 ≤ R` and `1 ≤ i`. -/
theorem block_nonempty {R i : ℕ} (hR : 1 ≤ R) (hi : 1 ≤ i) : (block R i).Nonempty := by
  rw [← Finset.card_pos, card_block R hi]
  exact Nat.pow_pos hR

/-- Ordered separation between distinct positive blocks: if `i₁ < i₂`, every element of
`block R i₁` is strictly less than every element of `block R i₂`. -/
theorem lt_of_mem_block_of_lt {R i₁ i₂ k₁ k₂ : ℕ} (h : i₁ < i₂)
    (hk₁ : k₁ ∈ block R i₁) (hk₂ : k₂ ∈ block R i₂) : k₁ < k₂ := by
  rw [mem_block_iff] at hk₁ hk₂
  have hle : blockEnd R i₁ ≤ blockEnd R (i₂ - 1) :=
    monotone_blockEnd R (Nat.le_sub_one_of_lt h)
  exact lt_of_le_of_lt (le_trans hk₁.2.2 hle) hk₂.2.1

/-- Distinct blocks `block R i` and `block R j` are disjoint. -/
theorem disjoint_block {R i j : ℕ} (hij : i ≠ j) : Disjoint (block R i) (block R j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (lt_irrefl k) (lt_of_mem_block_of_lt hlt hki hkj)
  · exact hij rfl
  · exact (lt_irrefl k) (lt_of_mem_block_of_lt hgt hkj hki)

/-- Pairwise disjointness of the family `block R` on `Set.univ`. -/
theorem pairwiseDisjoint_block (R : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (block R) := by
  intro i _ j _ hij
  exact disjoint_block hij

/-- Partition of `{1, ..., blockEnd R i}` into the blocks `Δ_1, ..., Δ_i`. -/
theorem biUnion_Icc_block (R i : ℕ) :
    (Finset.Icc 1 i).biUnion (block R) = Finset.Icc 1 (blockEnd R i) := by
  induction i with
  | zero => simp
  | succ j ih =>
    have hins : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.biUnion_insert, ih]
    have hle : blockEnd R j ≤ blockEnd R (j + 1) := monotone_blockEnd R (Nat.le_succ j)
    ext k
    simp only [Finset.mem_union, block_succ, Finset.mem_Ioc, Finset.mem_Icc]
    omega

/-- The unique block index `i ≥ 1` containing `k ≥ 1` (`0` when `k = 0` or `R < 2`). -/
def blockIndex (R k : ℕ) : ℕ :=
  if h : 2 ≤ R ∧ 1 ≤ k then Nat.find (exists_lt_blockEnd h.1 (k - 1)) else 0

/-- Unfolding equation for `blockIndex`. -/
theorem blockIndex_def (R k : ℕ) :
    blockIndex R k =
      if h : 2 ≤ R ∧ 1 ≤ k then Nat.find (exists_lt_blockEnd h.1 (k - 1)) else 0 := by
  rfl

@[simp, grind =]
theorem blockIndex_zero (R : ℕ) : blockIndex R 0 = 0 := by
  simp [blockIndex]

/-- Membership of `k` in its assigned block `block R (blockIndex R k)` for `2 ≤ R` and `1 ≤ k`. -/
theorem mem_block_blockIndex {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    k ∈ block R (blockIndex R k) := by
  have hcond : 2 ≤ R ∧ 1 ≤ k := ⟨hR, hk⟩
  have heq : blockIndex R k = Nat.find (exists_lt_blockEnd hR (k - 1)) := by
    simp [blockIndex, hcond]
  set i := Nat.find (exists_lt_blockEnd hR (k - 1))
  have hspec : k - 1 < blockEnd R i := Nat.find_spec (exists_lt_blockEnd hR (k - 1))
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hzero : i = 0 := by omega
    rw [hzero, blockEnd_zero] at hspec
    omega
  have hmin : blockEnd R (i - 1) ≤ k - 1 := by
    by_contra hlt
    push Not at hlt
    have hj_lt : i - 1 < i := by omega
    exact Nat.find_min (exists_lt_blockEnd hR (k - 1)) hj_lt hlt
  rw [heq, mem_block_iff]
  refine ⟨hi_pos, ?_, ?_⟩ <;> omega

/-- Positivity `1 ≤ blockIndex R k` for `2 ≤ R` and `1 ≤ k`. -/
theorem one_le_blockIndex {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) : 1 ≤ blockIndex R k :=
  (mem_block_iff.mp (mem_block_blockIndex hR hk)).1

/-- Uniqueness of the block containing `k`: if `k ∈ block R i` and `2 ≤ R`, then
`blockIndex R k = i`. -/
theorem blockIndex_eq_of_mem_block {R i k : ℕ} (hR : 2 ≤ R) (hk : k ∈ block R i) :
    blockIndex R k = i := by
  have hk1 : 1 ≤ k := one_le_of_mem_block hk
  have hk_idx : k ∈ block R (blockIndex R k) := mem_block_blockIndex hR hk1
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_block hne) hk_idx hk

/-- Equivalence `k ∈ block R i ↔ blockIndex R k = i` for `2 ≤ R` and `1 ≤ k`. -/
theorem mem_block_iff_blockIndex_eq {R i k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    k ∈ block R i ↔ blockIndex R k = i := by
  constructor
  · exact blockIndex_eq_of_mem_block hR
  · rintro rfl
    exact mem_block_blockIndex hR hk

/-- Monotonicity of `blockIndex R` for `2 ≤ R`. -/
theorem monotone_blockIndex {R : ℕ} (hR : 2 ≤ R) : Monotone (blockIndex R) := by
  intro k₁ k₂ hle
  by_cases hk₁ : k₁ = 0
  · subst hk₁
    simp
  · have hk₁' : 1 ≤ k₁ := Nat.pos_of_ne_zero hk₁
    have hk₂' : 1 ≤ k₂ := le_trans hk₁' hle
    have hm₁ := mem_block_blockIndex hR hk₁'
    have hm₂ := mem_block_blockIndex hR hk₂'
    by_contra hgt
    push Not at hgt
    have hlt := lt_of_mem_block_of_lt hgt hm₂ hm₁
    omega

/-- Lower bound `R ^ (blockIndex R k - 1) ≤ k` for `2 ≤ R` and `1 ≤ k` (attained at `k = 1`). -/
theorem pow_blockIndex_sub_one_le {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    R ^ (blockIndex R k - 1) ≤ k := by
  have hm := mem_block_iff.mp (mem_block_blockIndex hR hk)
  rcases eq_or_lt_of_le hm.1 with hi1 | hi2
  · rw [← hi1]
    simpa using hk
  · exact le_of_lt (lt_of_le_of_lt (pow_le_blockEnd R (by omega)) hm.2.1)

/-- Strict lower bound `(R : ℝ) ^ (blockIndex R k - 1) < k` for `2 ≤ R` and `2 ≤ k`. -/
theorem pow_blockIndex_sub_one_lt {R k : ℕ} (hR : 2 ≤ R) (hk : 2 ≤ k) :
    (R : ℝ) ^ (blockIndex R k - 1) < (k : ℝ) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  have hm := mem_block_iff.mp (mem_block_blockIndex hR hk1)
  rcases eq_or_lt_of_le hm.1 with hi1 | hi2
  · rw [← hi1]
    simp only [Nat.sub_self, pow_zero]
    exact_mod_cast hk
  · have hpow : R ^ (blockIndex R k - 1) ≤ blockEnd R (blockIndex R k - 1) :=
      pow_le_blockEnd R (by omega)
    have hlt_nat : R ^ (blockIndex R k - 1) < k := lt_of_le_of_lt hpow hm.2.1
    exact_mod_cast hlt_nat

/-- Strict lower bound `R ^ (i - 1) < k` for every `k ∈ block R i` when `2 ≤ i`. -/
theorem pow_sub_one_lt_of_mem_block {R i k : ℕ} (hi : 2 ≤ i) (hk : k ∈ block R i) :
    R ^ (i - 1) < k := by
  rw [mem_block_iff] at hk
  exact lt_of_le_of_lt (pow_le_blockEnd R (by omega)) hk.2.1

/-- Upper bound `k ≤ 2 * R ^ (blockIndex R k)` for `2 ≤ R` and `1 ≤ k`. -/
theorem le_two_mul_pow_blockIndex {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    k ≤ 2 * R ^ blockIndex R k := by
  have hm := mem_block_iff.mp (mem_block_blockIndex hR hk)
  exact le_trans hm.2.2 (blockEnd_le_two_mul_pow hR (blockIndex R k))

/-! ### Step 2b: Sub-block count `subBlockCount` and sub-blocks `subBlock` -/

/-- Sub-block count `M(i) = ⌈i^{1 - ε}⌉₊` inside the `i`-th geometric block. -/
noncomputable def subBlockCount (ε : ℝ) (i : ℕ) : ℕ :=
  Nat.ceil ((i : ℝ) ^ (1 - ε))

/-- Unfolding equation for `subBlockCount`. -/
theorem subBlockCount_def (ε : ℝ) (i : ℕ) :
    subBlockCount ε i = Nat.ceil ((i : ℝ) ^ (1 - ε)) := by
  rfl

@[simp, grind =]
theorem subBlockCount_one (ε : ℝ) : subBlockCount ε 1 = 1 := by
  simp [subBlockCount]

/-- Positivity `1 ≤ subBlockCount ε i` for `1 ≤ i`. -/
theorem one_le_subBlockCount (ε : ℝ) {i : ℕ} (hi : 1 ≤ i) : 1 ≤ subBlockCount ε i := by
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hpow : (0 : ℝ) < (i : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos (by linarith) _
  rw [subBlockCount_def]
  exact Nat.ceil_pos.mpr hpow

/-- Lower bound `(i : ℝ) ^ (1 - ε) ≤ subBlockCount ε i`. -/
theorem rpow_le_subBlockCount (ε : ℝ) (i : ℕ) :
    (i : ℝ) ^ (1 - ε) ≤ (subBlockCount ε i : ℝ) := by
  rw [subBlockCount_def]
  exact Nat.le_ceil _

/-- Strict upper bound `(subBlockCount ε i : ℝ) < (i : ℝ) ^ (1 - ε) + 1` for all `i`. -/
theorem subBlockCount_lt_rpow_add_one (ε : ℝ) (i : ℕ) :
    (subBlockCount ε i : ℝ) < (i : ℝ) ^ (1 - ε) + 1 := by
  have hi_real : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hnn : (0 : ℝ) ≤ (i : ℝ) ^ (1 - ε) := Real.rpow_nonneg hi_real _
  rw [subBlockCount_def]
  exact Nat.ceil_lt_add_one hnn

/-- Upper bound `subBlockCount ε i ≤ i` for `1 ≤ i` and `0 ≤ ε`. -/
theorem subBlockCount_le_self {ε : ℝ} (hε0 : 0 ≤ ε) {i : ℕ} (hi : 1 ≤ i) :
    subBlockCount ε i ≤ i := by
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hle : (i : ℝ) ^ (1 - ε) ≤ (i : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hi_real (by linarith : 1 - ε ≤ 1)
    simpa using hpow
  rw [subBlockCount_def]
  exact Nat.ceil_le.mpr hle

/-- Strict upper bound `subBlockCount ε i < R ^ i` for `2 ≤ R`, `1 ≤ i`, and `0 ≤ ε`. -/
theorem subBlockCount_lt_pow {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {i : ℕ} (hi : 1 ≤ i) : subBlockCount ε i < R ^ i := by
  have h1 : subBlockCount ε i ≤ i := subBlockCount_le_self hε0 hi
  have h2 : i < 2 ^ i := Nat.lt_two_pow_self
  have h3 : 2 ^ i ≤ R ^ i := Nat.pow_le_pow_left hR i
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- The `m`-th sub-block `Δ_i^{(m)}` inside `block R i`, defined for `1 ≤ i` and
`1 ≤ m ≤ subBlockCount ε i` as
`(blockEnd R (i - 1) + ((m - 1) * R ^ i) / M(i), blockEnd R (i - 1) + (m * R ^ i) / M(i)]`
(and `∅` otherwise). -/
noncomputable def subBlock (R : ℕ) (ε : ℝ) (i m : ℕ) : Finset ℕ :=
  if 1 ≤ i ∧ 1 ≤ m ∧ m ≤ subBlockCount ε i then
    Finset.Ioc
      (blockEnd R (i - 1) + ((m - 1) * R ^ i) / subBlockCount ε i)
      (blockEnd R (i - 1) + (m * R ^ i) / subBlockCount ε i)
  else ∅

/-- Unfolding equation for `subBlock`. -/
theorem subBlock_def (R : ℕ) (ε : ℝ) (i m : ℕ) :
    subBlock R ε i m =
      if 1 ≤ i ∧ 1 ≤ m ∧ m ≤ subBlockCount ε i then
        Finset.Ioc
          (blockEnd R (i - 1) + ((m - 1) * R ^ i) / subBlockCount ε i)
          (blockEnd R (i - 1) + (m * R ^ i) / subBlockCount ε i)
      else ∅ := by
  rfl

@[simp, grind =]
theorem subBlock_zero_left (R : ℕ) (ε : ℝ) (m : ℕ) : subBlock R ε 0 m = ∅ := by
  simp [subBlock]

@[simp, grind =]
theorem subBlock_zero_right (R : ℕ) (ε : ℝ) (i : ℕ) : subBlock R ε i 0 = ∅ := by
  simp [subBlock]

/-- Equation for `subBlock` on valid indices `1 ≤ i` and `1 ≤ m ≤ subBlockCount ε i`. -/
theorem subBlock_eq_Ioc {R i m : ℕ} {ε : ℝ} (hi : 1 ≤ i) (hm1 : 1 ≤ m)
    (hm2 : m ≤ subBlockCount ε i) :
    subBlock R ε i m =
      Finset.Ioc
        (blockEnd R (i - 1) + ((m - 1) * R ^ i) / subBlockCount ε i)
        (blockEnd R (i - 1) + (m * R ^ i) / subBlockCount ε i) := by
  have hcond : 1 ≤ i ∧ 1 ≤ m ∧ m ≤ subBlockCount ε i := ⟨hi, hm1, hm2⟩
  simp [subBlock, hcond]

/-- Membership characterization for `subBlock R ε i m`. -/
@[simp, grind =]
theorem mem_subBlock_iff {R i m k : ℕ} {ε : ℝ} :
    k ∈ subBlock R ε i m ↔
      1 ≤ i ∧ 1 ≤ m ∧ m ≤ subBlockCount ε i ∧
        blockEnd R (i - 1) + ((m - 1) * R ^ i) / subBlockCount ε i < k ∧
        k ≤ blockEnd R (i - 1) + (m * R ^ i) / subBlockCount ε i := by
  by_cases h : 1 ≤ i ∧ 1 ≤ m ∧ m ≤ subBlockCount ε i
  · simp [subBlock, h, Finset.mem_Ioc]
  · simp [subBlock, h]
    tauto

/-- Every sub-block `subBlock R ε i m` is a subset of `block R i`. -/
theorem subBlock_subset_block (R : ℕ) (ε : ℝ) (i m : ℕ) :
    subBlock R ε i m ⊆ block R i := by
  intro k hk
  rw [mem_subBlock_iff] at hk
  rcases hk with ⟨hi, _, hm2, hlt, hle⟩
  rw [mem_block_iff]
  refine ⟨hi, ?_, ?_⟩
  · exact lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  · have hmul : m * R ^ i ≤ subBlockCount ε i * R ^ i := Nat.mul_le_mul_right _ hm2
    have hdiv : (m * R ^ i) / subBlockCount ε i ≤ R ^ i :=
      Nat.div_le_of_le_mul hmul
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
    rw [hsub] at hle
    rw [blockEnd_succ]
    omega

/-- Ordered separation between sub-blocks of the same block: if `m₁ < m₂`, every element of
`subBlock R ε i m₁` is strictly less than every element of `subBlock R ε i m₂`. -/
theorem lt_of_mem_subBlock_of_lt {R i m₁ m₂ k₁ k₂ : ℕ} {ε : ℝ} (h : m₁ < m₂)
    (hk₁ : k₁ ∈ subBlock R ε i m₁) (hk₂ : k₂ ∈ subBlock R ε i m₂) : k₁ < k₂ := by
  rw [mem_subBlock_iff] at hk₁ hk₂
  have hle_num : m₁ * R ^ i ≤ (m₂ - 1) * R ^ i :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h)
  have hle_div : (m₁ * R ^ i) / subBlockCount ε i ≤ ((m₂ - 1) * R ^ i) / subBlockCount ε i :=
    Nat.div_le_div_right hle_num
  omega

/-- Distinct sub-blocks `subBlock R ε i m₁` and `subBlock R ε i m₂` are disjoint. -/
theorem disjoint_subBlock {R i m₁ m₂ : ℕ} {ε : ℝ} (hm : m₁ ≠ m₂) :
    Disjoint (subBlock R ε i m₁) (subBlock R ε i m₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact (lt_irrefl k) (lt_of_mem_subBlock_of_lt hlt hk₁ hk₂)
  · exact hm rfl
  · exact (lt_irrefl k) (lt_of_mem_subBlock_of_lt hgt hk₂ hk₁)

/-- Pairwise disjointness of `subBlock R ε i` on `Set.univ`. -/
theorem pairwiseDisjoint_subBlock (R : ℕ) (ε : ℝ) (i : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (subBlock R ε i) := by
  intro m₁ _ m₂ _ hm
  exact disjoint_subBlock hm

/-- Union partition `(Finset.Icc 1 (subBlockCount ε i)).biUnion (subBlock R ε i) = block R i`
for `1 ≤ i`. -/
theorem biUnion_Icc_subBlock (R : ℕ) (ε : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    (Finset.Icc 1 (subBlockCount ε i)).biUnion (subBlock R ε i) = block R i := by
  apply Finset.Subset.antisymm
  · rw [Finset.biUnion_subset]
    intro m _
    exact subBlock_subset_block R ε i m
  · intro k hk
    have hmem := mem_block_iff.mp hk
    set M := subBlockCount ε i
    have hM : 1 ≤ M := one_le_subBlockCount ε hi
    set r := k - blockEnd R (i - 1)
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ R ^ i := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
      rw [hsub, blockEnd_succ] at hmem
      have hr_eq : r = k - blockEnd R j := by simp only [r, hsub]
      omega
    have hk_eq : k = blockEnd R (i - 1) + r := by omega
    have hex : ∃ m, 1 ≤ m ∧ r ≤ (m * R ^ i) / M := by
      refine ⟨M, hM, ?_⟩
      rwa [Nat.mul_div_cancel_left _ hM]
    set m := Nat.find hex
    have hm_spec : 1 ≤ m ∧ r ≤ (m * R ^ i) / M := Nat.find_spec hex
    have hm_le : m ≤ M := by
      by_contra hgt
      push Not at hgt
      have hm_lt : M < m := hgt
      have hbad : 1 ≤ M ∧ r ≤ (M * R ^ i) / M := ⟨hM, by rwa [Nat.mul_div_cancel_left _ hM]⟩
      exact Nat.find_min hex hm_lt hbad
    have hm_prev : ((m - 1) * R ^ i) / M < r := by
      rcases eq_or_lt_of_le hm_spec.1 with hm1 | hm2
      · rw [← hm1]
        simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hr1
      · by_contra hle
        push Not at hle
        have hlt_m : m - 1 < m := by omega
        exact Nat.find_min hex hlt_m ⟨by omega, hle⟩
    have hm_prev' : ((m - 1) * R ^ i) / subBlockCount ε i < r := hm_prev
    have hm_spec' : r ≤ (m * R ^ i) / subBlockCount ε i := hm_spec.2
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm_spec.1, hm_le⟩, ?_⟩
    rw [mem_subBlock_iff]
    refine ⟨hi, hm_spec.1, hm_le, ?_, ?_⟩ <;> omega

/-- Minimum element of the closed-interval representation of `subBlock R ε i m`. -/
noncomputable def subBlockMin (R : ℕ) (ε : ℝ) (i m : ℕ) : ℕ :=
  blockEnd R (i - 1) + ((m - 1) * R ^ i) / subBlockCount ε i + 1

/-- Unfolding equation for `subBlockMin`. -/
theorem subBlockMin_def (R : ℕ) (ε : ℝ) (i m : ℕ) :
    subBlockMin R ε i m = blockEnd R (i - 1) + ((m - 1) * R ^ i) / subBlockCount ε i + 1 := by
  rfl

/-- Maximum element of the closed-interval representation of `subBlock R ε i m`. -/
noncomputable def subBlockMax (R : ℕ) (ε : ℝ) (i m : ℕ) : ℕ :=
  blockEnd R (i - 1) + (m * R ^ i) / subBlockCount ε i

/-- Unfolding equation for `subBlockMax`. -/
theorem subBlockMax_def (R : ℕ) (ε : ℝ) (i m : ℕ) :
    subBlockMax R ε i m = blockEnd R (i - 1) + (m * R ^ i) / subBlockCount ε i := by
  rfl

/-- Closed-interval form `subBlock R ε i m = Finset.Icc (subBlockMin R ε i m) (subBlockMax R ε i
m)`
for valid indices `1 ≤ i` and `1 ≤ m ≤ subBlockCount ε i`. -/
theorem subBlock_eq_Icc {R i m : ℕ} {ε : ℝ} (hi : 1 ≤ i) (hm1 : 1 ≤ m)
    (hm2 : m ≤ subBlockCount ε i) :
    subBlock R ε i m = Finset.Icc (subBlockMin R ε i m) (subBlockMax R ε i m) := by
  rw [subBlock_eq_Ioc hi hm1 hm2, subBlockMin_def, subBlockMax_def]
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Strict endpoint ordering `subBlockMin R ε i m ≤ subBlockMax R ε i m` whenever
`2 ≤ R`, `1 ≤ i`, `0 ≤ ε`, and `1 ≤ m ≤ subBlockCount ε i`. -/
theorem subBlockMin_le_subBlockMax {R i m : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hi : 1 ≤ i) (hm1 : 1 ≤ m) (_hm2 : m ≤ subBlockCount ε i) :
    subBlockMin R ε i m ≤ subBlockMax R ε i m := by
  have hM_lt : subBlockCount ε i < R ^ i := subBlockCount_lt_pow hR hε0 hi
  have hM_pos : 0 < subBlockCount ε i := one_le_subBlockCount ε hi
  set M := subBlockCount ε i
  have hm_eq : m * R ^ i = (m - 1) * R ^ i + R ^ i := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hlt_num : ((m - 1) * R ^ i) / M + 1 ≤ (m * R ^ i) / M := by
    rw [hm_eq, Nat.add_div hM_pos]
    split_ifs
    · have : 1 ≤ R ^ i / M := Nat.div_pos (le_of_lt hM_lt) hM_pos
      omega
    · have : 1 ≤ R ^ i / M := Nat.div_pos (le_of_lt hM_lt) hM_pos
      omega
  have hlt_num' : ((m - 1) * R ^ i) / subBlockCount ε i + 1 ≤
      (m * R ^ i) / subBlockCount ε i := hlt_num
  rw [subBlockMin_def, subBlockMax_def]
  omega

/-- Nonemptiness of `subBlock R ε i m` for `2 ≤ R`, `1 ≤ i`, `0 ≤ ε`, and
`1 ≤ m ≤ subBlockCount ε i`. -/
theorem subBlock_nonempty {R i m : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hi : 1 ≤ i) (hm1 : 1 ≤ m) (hm2 : m ≤ subBlockCount ε i) :
    (subBlock R ε i m).Nonempty := by
  rw [subBlock_eq_Icc hi hm1 hm2, Finset.nonempty_Icc]
  exact subBlockMin_le_subBlockMax hR hε0 hi hm1 hm2

/-- Exact cardinality of `subBlock R ε i m` as a natural difference of floor divisions. -/
theorem card_subBlock {R i m : ℕ} {ε : ℝ} (hi : 1 ≤ i) (hm1 : 1 ≤ m)
    (hm2 : m ≤ subBlockCount ε i) :
    (subBlock R ε i m).card =
      (m * R ^ i) / subBlockCount ε i - ((m - 1) * R ^ i) / subBlockCount ε i := by
  rw [subBlock_eq_Ioc hi hm1 hm2, Nat.card_Ioc]
  omega

/-- Key cardinality estimate `|#(subBlock R ε i m) - R^i / M(i)| ≤ 1` (`mi_card` in
`LiL_Lacunary.tex`), holding for all `R`, `1 ≤ i`, and `1 ≤ m ≤ subBlockCount ε i`. -/
theorem abs_card_subBlock_sub_div_le_one (R : ℕ) {ε : ℝ} {i m : ℕ} (hi : 1 ≤ i)
    (hm1 : 1 ≤ m) (hm2 : m ≤ subBlockCount ε i) :
    |((subBlock R ε i m).card : ℝ) - (R : ℝ) ^ i / (subBlockCount ε i : ℝ)| ≤ 1 := by
  set M : ℕ := subBlockCount ε i
  have hM_pos_nat : 0 < M := one_le_subBlockCount ε hi
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  set a : ℕ := (m * R ^ i) / M
  set b : ℕ := ((m - 1) * R ^ i) / M
  have hb_le_a : b ≤ a := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_right _ (Nat.sub_le m 1)
  have hcard : ((subBlock R ε i m).card : ℝ) = (a : ℝ) - (b : ℝ) := by
    rw [card_subBlock hi hm1 hm2, Nat.cast_sub hb_le_a]
  have ha_lo : (m : ℝ) * (R : ℝ) ^ i / (M : ℝ) - 1 < (a : ℝ) := by
    have hlt : m * R ^ i < (a + 1) * M := by
      have hdiv := Nat.lt_div_mul_add hM_pos_nat (a := m * R ^ i)
      dsimp [a]
      linarith
    have hltR : ((m * R ^ i : ℕ) : ℝ) < (((a + 1) * M : ℕ) : ℝ) := by
      exact_mod_cast hlt
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hltR
    have hdiv : (m : ℝ) * (R : ℝ) ^ i / (M : ℝ) < (a : ℝ) + 1 := (div_lt_iff₀ hM_pos).mpr hltR
    linarith
  have ha_hi : (a : ℝ) ≤ (m : ℝ) * (R : ℝ) ^ i / (M : ℝ) := by
    have hle : a * M ≤ m * R ^ i := Nat.div_mul_le_self (m * R ^ i) M
    have hleR : (a : ℝ) * (M : ℝ) ≤ (m : ℝ) * (R : ℝ) ^ i := by
      exact_mod_cast hle
    exact (le_div_iff₀ hM_pos).mpr hleR
  have hb_lo : ((m - 1 : ℕ) : ℝ) * (R : ℝ) ^ i / (M : ℝ) - 1 < (b : ℝ) := by
    have hlt : (m - 1) * R ^ i < (b + 1) * M := by
      have hdiv := Nat.lt_div_mul_add hM_pos_nat (a := (m - 1) * R ^ i)
      dsimp [b]
      linarith
    have hltR : (((m - 1) * R ^ i : ℕ) : ℝ) < (((b + 1) * M : ℕ) : ℝ) := by
      exact_mod_cast hlt
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hltR
    have hdiv : ((m - 1 : ℕ) : ℝ) * (R : ℝ) ^ i / (M : ℝ) < (b : ℝ) + 1 :=
      (div_lt_iff₀ hM_pos).mpr hltR
    linarith
  have hb_hi : (b : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (R : ℝ) ^ i / (M : ℝ) := by
    have hle : b * M ≤ (m - 1) * R ^ i := Nat.div_mul_le_self ((m - 1) * R ^ i) M
    have hleR : (b : ℝ) * (M : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (R : ℝ) ^ i := by
      exact_mod_cast hle
    exact (le_div_iff₀ hM_pos).mpr hleR
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_sub] at hb_lo hb_hi
  have hdiff : (m : ℝ) * (R : ℝ) ^ i / (M : ℝ) - ((m : ℝ) - 1) * (R : ℝ) ^ i / (M : ℝ) =
      (R : ℝ) ^ i / (M : ℝ) := by
    ring
  rw [hcard, abs_le]
  constructor <;> linarith

/-- The unique sub-block index `m` (`1 ≤ m ≤ subBlockCount ε (blockIndex R k)`) such that
`k ∈ subBlock R ε (blockIndex R k) m` (`0` when `k = 0` or `R < 2`). -/
noncomputable def subBlockIndex (R : ℕ) (ε : ℝ) (k : ℕ) : ℕ :=
  if h : 2 ≤ R ∧ 1 ≤ k then
    Nat.find (by
      have hk := mem_block_blockIndex h.1 h.2
      rw [← biUnion_Icc_subBlock R ε (one_le_blockIndex h.1 h.2), Finset.mem_biUnion] at hk
      obtain ⟨m, _, hkm⟩ := hk
      exact ⟨m, hkm⟩ : ∃ m, k ∈ subBlock R ε (blockIndex R k) m)
  else 0

/-- Unfolding equation for `subBlockIndex`. -/
theorem subBlockIndex_def (R : ℕ) (ε : ℝ) (k : ℕ) :
    subBlockIndex R ε k =
      if h : 2 ≤ R ∧ 1 ≤ k then
        Nat.find (by
          have hk := mem_block_blockIndex h.1 h.2
          rw [← biUnion_Icc_subBlock R ε (one_le_blockIndex h.1 h.2), Finset.mem_biUnion] at hk
          obtain ⟨m, _, hkm⟩ := hk
          exact ⟨m, hkm⟩ : ∃ m, k ∈ subBlock R ε (blockIndex R k) m)
      else 0 := by
  rfl

@[simp, grind =]
theorem subBlockIndex_zero (R : ℕ) (ε : ℝ) : subBlockIndex R ε 0 = 0 := by
  simp [subBlockIndex]

/-- Membership `k ∈ subBlock R ε (blockIndex R k) (subBlockIndex R ε k)` for `2 ≤ R` and
`1 ≤ k`. -/
theorem mem_subBlock_subBlockIndex {R k : ℕ} (hR : 2 ≤ R) (ε : ℝ) (hk : 1 ≤ k) :
    k ∈ subBlock R ε (blockIndex R k) (subBlockIndex R ε k) := by
  have hcond : 2 ≤ R ∧ 1 ≤ k := ⟨hR, hk⟩
  let hex : ∃ m, k ∈ subBlock R ε (blockIndex R k) m := by
    have hk_blk := mem_block_blockIndex hR hk
    rw [← biUnion_Icc_subBlock R ε (one_le_blockIndex hR hk), Finset.mem_biUnion] at hk_blk
    obtain ⟨m, _, hkm⟩ := hk_blk
    exact ⟨m, hkm⟩
  have heq : subBlockIndex R ε k = Nat.find hex := by
    simp [subBlockIndex, hcond]
  rw [heq]
  exact Nat.find_spec hex

/-- Index bounds `1 ≤ subBlockIndex R ε k ≤ subBlockCount ε (blockIndex R k)` for `2 ≤ R` and
`1 ≤ k`. -/
theorem subBlockIndex_bounds {R k : ℕ} (hR : 2 ≤ R) (ε : ℝ) (hk : 1 ≤ k) :
    1 ≤ subBlockIndex R ε k ∧ subBlockIndex R ε k ≤ subBlockCount ε (blockIndex R k) := by
  have hm := mem_subBlock_iff.mp (mem_subBlock_subBlockIndex hR ε hk)
  exact ⟨hm.2.1, hm.2.2.1⟩

/-- Uniqueness of the sub-block index: if `k ∈ subBlock R ε i m` and `2 ≤ R`, then
`blockIndex R k = i` and `subBlockIndex R ε k = m`. -/
theorem subBlockIndex_eq_of_mem_subBlock {R i m k : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hk : k ∈ subBlock R ε i m) :
    blockIndex R k = i ∧ subBlockIndex R ε k = m := by
  have hk_block : k ∈ block R i := subBlock_subset_block R ε i m hk
  have hi : blockIndex R k = i := blockIndex_eq_of_mem_block hR hk_block
  have hk1 : 1 ≤ k := one_le_of_mem_block hk_block
  have hmem := mem_subBlock_subBlockIndex hR ε hk1
  rw [hi] at hmem
  refine ⟨hi, ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_subBlock hne) hmem hk

/-- Equivalence `k ∈ subBlock R ε i m ↔ blockIndex R k = i ∧ subBlockIndex R ε k = m`
for `2 ≤ R` and `1 ≤ k`. -/
theorem mem_subBlock_iff_index_eq {R i m k : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hk : 1 ≤ k) :
    k ∈ subBlock R ε i m ↔ blockIndex R k = i ∧ subBlockIndex R ε k = m := by
  constructor
  · exact subBlockIndex_eq_of_mem_subBlock hR
  · rintro ⟨rfl, rfl⟩
    exact mem_subBlock_subBlockIndex hR ε hk

/-- Monotonicity of `subBlockIndex R ε` within any fixed block `block R i`: if
`k₁, k₂ ∈ block R i` with `k₁ ≤ k₂`, then `subBlockIndex R ε k₁ ≤ subBlockIndex R ε k₂`. -/
theorem subBlockIndex_le_of_mem_block {R i k₁ k₂ : ℕ} (hR : 2 ≤ R) (ε : ℝ)
    (hk₁ : k₁ ∈ block R i) (hk₂ : k₂ ∈ block R i) (hle : k₁ ≤ k₂) :
    subBlockIndex R ε k₁ ≤ subBlockIndex R ε k₂ := by
  have hk₁1 : 1 ≤ k₁ := one_le_of_mem_block hk₁
  have hk₂1 : 1 ≤ k₂ := one_le_of_mem_block hk₂
  have hi₁ : blockIndex R k₁ = i := blockIndex_eq_of_mem_block hR hk₁
  have hi₂ : blockIndex R k₂ = i := blockIndex_eq_of_mem_block hR hk₂
  have hm₁ := mem_subBlock_subBlockIndex hR ε hk₁1
  have hm₂ := mem_subBlock_subBlockIndex hR ε hk₂1
  rw [hi₁] at hm₁
  rw [hi₂] at hm₂
  by_contra hgt
  push Not at hgt
  have hlt := lt_of_mem_subBlock_of_lt hgt hm₂ hm₁
  omega

/-- Upper bound `subBlockIndex R ε k ≤ blockIndex R k` for `2 ≤ R`, `0 ≤ ε`, and `1 ≤ k`. -/
theorem subBlockIndex_le_blockIndex {R k : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hk : 1 ≤ k) : subBlockIndex R ε k ≤ blockIndex R k := by
  have hb := subBlockIndex_bounds hR ε hk
  exact le_trans hb.2 (subBlockCount_le_self hε0 (one_le_blockIndex hR hk))

/-- Upper bound `subBlockIndex R ε k < 2 ^ k` for `2 ≤ R`, `0 ≤ ε`, and `1 ≤ k`. -/
theorem subBlockIndex_lt_two_pow {R k : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hk : 1 ≤ k) : subBlockIndex R ε k < 2 ^ k := by
  have h1 : subBlockIndex R ε k ≤ blockIndex R k := subBlockIndex_le_blockIndex hR hε0 hk
  have hi : 1 ≤ blockIndex R k := one_le_blockIndex hR hk
  have hle_k : blockIndex R k ≤ k := by
    have hpow_le : blockIndex R k ≤ R ^ (blockIndex R k - 1) := by
      rcases eq_or_lt_of_le hi with h1' | h2'
      · rw [← h1']
        simp
      · have hpow2 : 2 ^ (blockIndex R k - 1) ≤ R ^ (blockIndex R k - 1) :=
          Nat.pow_le_pow_left hR _
        have hsucc : blockIndex R k ≤ 2 ^ (blockIndex R k - 1) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt h2')
          have hsub : blockIndex R k - 1 = m + 1 := by omega
          rw [hsub]
          have hle_m : m + 1 + 1 ≤ 2 ^ (m + 1) := by
            have := Nat.lt_two_pow_self (n := m)
            rw [pow_succ']
            omega
          omega
        exact le_trans hsucc hpow2
    exact le_trans hpow_le (pow_blockIndex_sub_one_le hR hk)
  exact lt_of_le_of_lt (le_trans h1 hle_k) Nat.lt_two_pow_self

/-! ### Step 3: Super-exponential scale `superScale` and sequence `nSeq` -/

/-- Super-exponential block prefactor `2 ^ (2 ^ (i ^ 4))` (`2^{2^{i^4}}`). -/
def superScale (i : ℕ) : ℕ :=
  2 ^ (2 ^ (i ^ 4))

/-- Unfolding equation for `superScale`. -/
theorem superScale_def (i : ℕ) : superScale i = 2 ^ (2 ^ (i ^ 4)) := by
  rfl

@[simp, grind =]
theorem superScale_zero : superScale 0 = 2 := by
  simp [superScale]

@[simp, grind =]
theorem superScale_one : superScale 1 = 4 := by
  simp [superScale]

/-- Positivity of `superScale i`. -/
theorem superScale_pos (i : ℕ) : 0 < superScale i := by
  rw [superScale_def]
  positivity

/-- Strict monotonicity of `superScale`. -/
theorem strictMono_superScale : StrictMono superScale := by
  intro i j hij
  rw [superScale_def, superScale_def]
  refine Nat.pow_lt_pow_right Nat.one_lt_two ?_
  refine Nat.pow_lt_pow_right Nat.one_lt_two ?_
  exact Nat.pow_lt_pow_left hij (by decide : 4 ≠ 0)

/-- Constructed lacunary sequence `n_k = 2^{2^{i^4}} (2^k + m)` for `k ∈ Δ_i^{(m)}` (`0` at
`k = 0`). -/
noncomputable def nSeq (R : ℕ) (ε : ℝ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else superScale (blockIndex R k) * (2 ^ k + subBlockIndex R ε k)

/-- Unfolding equation for `nSeq`. -/
theorem nSeq_def (R : ℕ) (ε : ℝ) (k : ℕ) :
    nSeq R ε k =
      if k = 0 then 0 else superScale (blockIndex R k) * (2 ^ k + subBlockIndex R ε k) := by
  rfl

@[simp, grind =]
theorem nSeq_zero (R : ℕ) (ε : ℝ) : nSeq R ε 0 = 0 := by
  simp [nSeq]

/-- Closed-form evaluation `nSeq R ε k = 2^{2^{i^4}} (2^k + m)` whenever `k ∈ subBlock R ε i m`
and `2 ≤ R`. -/
theorem nSeq_eq_of_mem_subBlock {R i m k : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hk : k ∈ subBlock R ε i m) :
    nSeq R ε k = 2 ^ (2 ^ (i ^ 4)) * (2 ^ k + m) := by
  have hk_block : k ∈ block R i := subBlock_subset_block R ε i m hk
  have hk1 : 1 ≤ k := one_le_of_mem_block hk_block
  have hidx := subBlockIndex_eq_of_mem_subBlock hR hk
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
  simp only [nSeq, hk0, ↓reduceIte, hidx.1, hidx.2, superScale_def]

/-- Positivity `0 < nSeq R ε k` for `1 ≤ k`. -/
theorem nSeq_pos (R : ℕ) (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) : 0 < nSeq R ε k := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp only [nSeq, hk0, ↓reduceIte]
  exact Nat.mul_pos (superScale_pos _) (by positivity)

/-- Key Hadamard lacunarity inequality: for all `2 ≤ R`, `0 ≤ ε`, and `1 ≤ k`,
`(3 / 2 : ℝ) * nSeq R ε k ≤ nSeq R ε (k + 1)`. -/
theorem three_halves_mul_nSeq_le_succ {R k : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hk : 1 ≤ k) :
    (3 / 2 : ℝ) * (nSeq R ε k : ℝ) ≤ (nSeq R ε (k + 1) : ℝ) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hk1_0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  set i₁ := blockIndex R k
  set i₂ := blockIndex R (k + 1)
  set m₁ := subBlockIndex R ε k
  set m₂ := subBlockIndex R ε (k + 1)
  have hi_le : i₁ ≤ i₂ := monotone_blockIndex hR (Nat.le_succ k)
  have hm₁_lt : m₁ < 2 ^ k := subBlockIndex_lt_two_pow hR hε0 hk
  have h2k_ge : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have hnat : 3 * nSeq R ε k ≤ 2 * nSeq R ε (k + 1) := by
    simp only [nSeq, hk0, hk1_0, ↓reduceIte]
    rcases eq_or_lt_of_le hi_le with hieq | hilt
    · have hk_mem : k ∈ block R i₁ := mem_block_blockIndex hR hk
      have hk1_mem : k + 1 ∈ block R i₁ := by
        have h' : blockIndex R (k + 1) = i₁ := hieq.symm
        rw [← h']
        exact mem_block_blockIndex hR hk1
      have hm_le : m₁ ≤ m₂ :=
        subBlockIndex_le_of_mem_block hR ε hk_mem hk1_mem (Nat.le_succ k)
      change 3 * (superScale i₁ * (2 ^ k + m₁)) ≤ 2 * (superScale i₂ * (2 ^ (k + 1) + m₂))
      rw [← hieq]
      have hcore : 3 * (2 ^ k + m₁) ≤ 2 * (2 ^ (k + 1) + m₂) := by
        rw [pow_succ']
        omega
      calc
        3 * (superScale i₁ * (2 ^ k + m₁))
            = superScale i₁ * (3 * (2 ^ k + m₁)) := by ring
        _ ≤ superScale i₁ * (2 * (2 ^ (k + 1) + m₂)) := Nat.mul_le_mul_left _ hcore
        _ = 2 * (superScale i₁ * (2 ^ (k + 1) + m₂)) := by ring
    · have hs_le : 2 * superScale i₁ ≤ superScale i₂ := by
        have hpow_le : 2 ^ (i₁ ^ 4) + 1 ≤ 2 ^ (i₂ ^ 4) := by
          exact Nat.pow_lt_pow_right Nat.one_lt_two
            (Nat.pow_lt_pow_left hilt (by decide : 4 ≠ 0))
        rw [superScale_def, superScale_def]
        calc
          2 * 2 ^ (2 ^ (i₁ ^ 4)) = 2 ^ (2 ^ (i₁ ^ 4) + 1) := by rw [← pow_succ']
          _ ≤ 2 ^ (2 ^ (i₂ ^ 4)) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpow_le
      have hcore : 3 * (2 ^ k + m₁) ≤ 4 * (2 ^ (k + 1) + m₂) := by
        rw [pow_succ']
        omega
      calc
        3 * (superScale i₁ * (2 ^ k + m₁))
            = superScale i₁ * (3 * (2 ^ k + m₁)) := by ring
        _ ≤ superScale i₁ * (4 * (2 ^ (k + 1) + m₂)) := Nat.mul_le_mul_left _ hcore
        _ = 2 * ((2 * superScale i₁) * (2 ^ (k + 1) + m₂)) := by ring
        _ ≤ 2 * (superScale i₂ * (2 ^ (k + 1) + m₂)) := by
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hs_le)
  have hreal : (3 : ℝ) * (nSeq R ε k : ℝ) ≤ (2 : ℝ) * (nSeq R ε (k + 1) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Strict monotonicity of `nSeq R ε` on `Set.Ici 1` for `2 ≤ R` and `0 ≤ ε`. -/
theorem strictMonoOn_nSeq {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε) :
    StrictMonoOn (nSeq R ε) (Set.Ici 1) := by
  have hstep : ∀ k, 1 ≤ k → nSeq R ε k < nSeq R ε (k + 1) := by
    intro k hk
    have hpos : (0 : ℝ) < (nSeq R ε k : ℝ) := Nat.cast_pos.mpr (nSeq_pos R ε hk)
    have h32 := three_halves_mul_nSeq_le_succ hR hε0 hk
    have hltR : (nSeq R ε k : ℝ) < (nSeq R ε (k + 1) : ℝ) := by linarith
    exact_mod_cast hltR
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  clear ha hb
  induction hab with
  | refl => exact hstep a ha1
  | step hlt ih => exact lt_trans ih (hstep _ (le_trans ha1 (le_of_lt hlt)))

/-! ### Active concrete witness (`R = 9`, `ε = 1 / 2`) -/

/-- Concrete active witness verifying Step 1–3 parameter selection, block membership, sub-block
cardinality bound, and Hadamard lacunarity at `R = 9`, `ε = 1 / 2`, `K = 1`. -/
theorem exists_construction_witness_half :
    let ε : ℝ := 1 / 2
    let R : ℕ := chooseR ε
    let d : ℕ := chooseD ε 1
    9 ≤ R ∧
      8 / ε < (R : ℝ) ∧
      1 ≤ d ∧
      1 * Real.sqrt (d : ℝ) / Real.sqrt 2 < (d : ℝ) * Real.sqrt ε / 4 - 2 ∧
      8 < (d : ℝ) * Real.sqrt ε ∧
      (Finset.Icc 1 (subBlockCount ε 2)).biUnion (subBlock R ε 2) = block R 2 ∧
      (∀ m ∈ Finset.Icc 1 (subBlockCount ε 2),
        (subBlock R ε 2 m).Nonempty ∧
        |((subBlock R ε 2 m).card : ℝ) - (R : ℝ) ^ 2 / (subBlockCount ε 2 : ℝ)| ≤ 1) ∧
      nSeq R ε 1 < nSeq R ε 2 ∧
      (3 / 2 : ℝ) * (nSeq R ε 1 : ℝ) ≤ (nSeq R ε 2 : ℝ) := by
  intro ε R d
  have hε : 0 < ε := by norm_num [ε]
  have hε0 : 0 ≤ ε := hε.le
  have hR9 : 9 ≤ R := nine_le_chooseR ε
  have hR2 : 2 ≤ R := two_le_chooseR ε
  refine ⟨hR9, eight_div_lt_chooseR ε, one_le_chooseD ε 1,
    mul_sqrt_chooseD_div_sqrt_two_lt hε 1, eight_lt_chooseD_mul_sqrt hε 1,
    biUnion_Icc_subBlock R ε (by decide : 1 ≤ 2), ?_,
    strictMonoOn_nSeq hR2 hε0 (by simp) (by simp) (by decide : 1 < 2),
    three_halves_mul_nSeq_le_succ hR2 hε0 (le_refl 1)⟩
  intro m hm
  rw [Finset.mem_Icc] at hm
  exact ⟨subBlock_nonempty hR2 hε0 (by decide : 1 ≤ 2) hm.1 hm.2,
    abs_card_subBlock_sub_div_le_one R (by decide : 1 ≤ 2) hm.1 hm.2⟩

end Papers.arxiv_2310_20257
