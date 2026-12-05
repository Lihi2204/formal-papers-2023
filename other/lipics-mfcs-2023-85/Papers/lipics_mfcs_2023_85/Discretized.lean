module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.lipics_mfcs_2023_85.DiscretizedSim
import Papers.lipics_mfcs_2023_85.LowerBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank Lower Bounds for Discretized Circuits (Theorem 3 & Theorem 15)

Formalizes Theorem 3 (Section 1), the silent-range examples of Section 2.1.2, and Theorem 15
(Section 5) of Kei Uchizawa and Haruki Abe, "Exponential Lower Bounds for Threshold Circuits of
Sub-Linear Depth and Energy" (LIPIcs MFCS 2023, `doi:10.4230/LIPIcs.MFCS.2023.85`):

* **Theorem 15** (`theorem15_discretized_rank_bound`): for any `b`-bit discretized
  `(δ ∘ φ)`-circuit `C` (`1 ≤ n, b`) whose activation `δ ∘ φ` has a silent range `I`,
  `log₂(rk_{F_2}(M_C)) ≤ K * e * d * (log₂ s + log₂ w + log₂ n) ^ 3`, where `w = 2 ^ (2 * b)` and
  `K = 300`.
* `linearPartitionDiscretizer`: `b`-bit uniform linear-partition discretizer on `[-1, 1]` with
  step `1 / 2 ^ b`. Together with `sigmoid`, it satisfies
  `HasSilentRange (linearPartitionDiscretizer b ∘ sigmoid) (Set.Iic (Real.log (1 / (2 ^ b - 1))))`
  (Section 2.1.2).
* `reluDiscretizer`: `b`-bit fixed-point discretizer on `[-1, 1]` with step `1 / 2 ^ b` that maps
  only `0` to `0`, so `reluDiscretizer b ∘ relu` has exact silent range `(-∞, 0]`.
* **Theorem 3** (`theorem3_discretized_sigmoid_rank_bound`): rank-energy-depth bound for
  discretized sigmoid circuits (and `cor_discretized_relu_rank_bound` for discretized ReLU
  circuits).
* `discretized_sigmoid_nonvacuity_witness`: explicit non-degenerate 2-bit discretized sigmoid
  circuit on `n = 1` witnessing joint satisfiability of Theorems 3 and 15.
-/

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication

public section

/-! ### Theorem 15: Rank-Energy-Depth Bound for Discretized Circuits -/

/-- **Theorem 15**: there is an explicit universal constant `K > 0` (`K = 300`) such that every
`b`-bit discretized `(δ ∘ φ)`-circuit `C` on `2n` variables (`1 ≤ n`, `1 ≤ b`) whose activation
`δ ∘ φ` has a silent range `I` satisfies
`log₂(rk_{F_2}(M_C)) ≤ K * e * d * (log₂ s + log₂ w + log₂ n) ^ 3`, where `s = C.size`,
`d = C.depth`, `e = C.energy (δ ∘ φ)`, and `w = 2 ^ (2 * b)`. -/
theorem theorem15_discretized_rank_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n b : ℕ} (C : DiscretizedCircuit n) (δ φ : ℝ → ℝ) (I : Set ℝ),
        1 ≤ n → 1 ≤ b →
        IsBitwidthDiscretizer δ b →
        C.IsDiscretizedBy δ →
        HasSilentRange (δ ∘ φ) I →
        Real.logb 2 ((C.commMatrix (ZMod 2) (δ ∘ φ)).rank : ℝ) ≤
          K * (C.energy (δ ∘ φ) : ℝ) * (C.depth : ℝ) *
            (Real.logb 2 (C.size : ℝ) + Real.logb 2 ((2 ^ (2 * b) : ℕ) : ℝ) +
              Real.logb 2 (n : ℝ)) ^ 3 := by
  refine ⟨300, by norm_num, ?_⟩
  intro n b C δ φ I hn hb hdisc hC hsil
  set s := C.size
  set d := C.depth
  set e := C.energy (δ ∘ φ)
  set w := 2 ^ (2 * b)
  set M := Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)
  have hs1 : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le _)
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hw4 : 4 ≤ w := by
    have : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb
    dsimp only [w]; rw [two_mul, pow_add]; nlinarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hlog_s_nn : 0 ≤ Real.logb 2 (s : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hs1)
  have hlog_n_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hlog_w : Real.logb 2 (w : ℝ) = ((2 * b : ℕ) : ℝ) := by
    dsimp only [w]; rw [Nat.cast_pow, Nat.cast_ofNat]; exact Real.logb_two_pow (2 * b)
  have hM_ge2 : (2 : ℝ) ≤ M := by
    dsimp only [M]; rw [hlog_w]
    have hb2 : (2 : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * b)
    linarith
  rcases Nat.eq_zero_or_pos e with he0 | he_pos
  · -- Edge case `e = 0`: `C.eval` is identically `false`, so `M_C = 0` and `rank = 0`.
    have hzero_eval : ∀ x y : BitString n, C.eval (δ ∘ φ) x y = false := by
      intro x y
      have hle := (DiscretizedCircuit.energy_le_iff.mp (le_of_eq he0)) x y
      cases hv : C.eval (δ ∘ φ) x y
      · rfl
      · simp [hv] at hle
    have hmat_zero : C.commMatrix (ZMod 2) (δ ∘ φ) = 0 := by
      ext x y
      simp [DiscretizedCircuit.commMatrix_apply, hzero_eval x y]
    rw [hmat_zero, Matrix.rank_zero, Nat.cast_zero, Real.logb_zero, he0, Nat.cast_zero]
    simp
  · -- Main case `1 ≤ e`: apply the threshold-circuit simulation and Theorem 1.
    obtain ⟨c, hc_sz, hc_dep, hc_en, hc_wt, hc_comp⟩ :=
      exists_thresholdCircuit_simulating_discretized C δ φ I hn hb hdisc hC hsil
    set B := (2 * n + C.internalSize + 1) * w
    set L := Nat.clog 2 (2 * B + 2)
    have hB_eq : B = (2 * n + s) * w := by
      dsimp only [B, s]; rw [DiscretizedCircuit.size_eq_succ]; ring
    have hB_ge : 12 ≤ B := by
      rw [hB_eq]; have : 3 ≤ 2 * n + s := by omega
      nlinarith
    have hB_le : B ≤ 3 * n * s * w := by
      rw [hB_eq]
      have hns : 2 * n + s ≤ 3 * n * s := by nlinarith
      exact Nat.mul_le_mul_right w hns
    have h2B2_le : 2 * B + 2 ≤ 8 * n * s * w := by
      have : 1 ≤ n * s * w := by nlinarith
      nlinarith
    have hL_ge5 : 5 ≤ L := by
      by_contra hlt
      have hle4 : L ≤ 4 := by omega
      have h1 : 2 * B + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (2 * B + 2)
      have h2 : 2 ^ L ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hle4
      omega
    have hpow_Lpred_lt : 2 ^ (L - 1) < 2 * B + 2 := by
      by_contra hge
      have hle : 2 * B + 2 ≤ 2 ^ (L - 1) := not_lt.mp hge
      have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    have hL_log : (L : ℝ) ≤ 4 + M := by
      have hreal : ((2 : ℝ) ^ (L - 1 : ℕ)) ≤ ((8 * n * s * w : ℕ) : ℝ) := by
        exact_mod_cast (le_of_lt (lt_of_lt_of_le hpow_Lpred_lt h2B2_le))
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L - 1 : ℕ)) hreal
      rw [Real.logb_two_pow] at hlog
      have h8 : ((8 * n * s * w : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (n : ℝ) * (s : ℝ) * (w : ℝ) := by
        push_cast; norm_num
      rw [h8, Real.logb_mul (by positivity) hw_pos.ne',
        Real.logb_mul (by positivity) hs_pos.ne',
        Real.logb_mul (by positivity) hn_pos.ne', Real.logb_two_pow] at hlog
      have hL_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      rw [hL_cast] at hlog
      dsimp only [M]
      push_cast at hlog
      linarith
    have hL_le_3M : (L : ℝ) ≤ 3 * M := by linarith
    have hL2_le_4M : ((L + 2 : ℕ) : ℝ) ≤ 4 * M := by push_cast; linarith
    -- Bound `s' = max c.size 2 ≤ 32 * n * s^2 * w`.
    have hL_le_pow : L ≤ 2 ^ (L - 1) := by
      have : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      have h := this (L - 1)
      omega
    have hns_pos : 1 ≤ n * s := Nat.mul_pos hn hs1
    have hnsw_pos : 1 ≤ n * s * w := Nat.mul_pos hns_pos (by omega)
    have hns2w_pos : 1 ≤ n * s ^ 2 * w := by
      have : 1 ≤ n * s ^ 2 := Nat.mul_pos hn (Nat.pow_pos hs1)
      exact Nat.mul_pos this (by omega)
    have hc_sz_le : c.size ≤ 32 * n * s ^ 2 * w := by
      have h1 : 2 + L + (2 * B + 1) ≤ 4 * B + 4 := by omega
      have h2 : C.internalSize ≤ s := by
        dsimp only [s]; rw [DiscretizedCircuit.size_eq_succ]; omega
      have h3 : C.internalSize * (2 + L + (2 * B + 1)) ≤ s * (4 * B + 4) :=
        Nat.mul_le_mul h2 h1
      have h4 : 4 * B + 4 ≤ 16 * n * s * w := by nlinarith only [h2B2_le]
      have h5 : s * (4 * B + 4) ≤ s * (16 * n * s * w) := Nat.mul_le_mul_left s h4
      have h5' : s * (16 * n * s * w) = 16 * n * s ^ 2 * w := by ring
      have h32 : 16 * n * s ^ 2 * w + 16 * n * s ^ 2 * w = 32 * n * s ^ 2 * w := by ring
      rw [hc_sz]
      have h6 : 1 ≤ 16 * n * s ^ 2 * w := by nlinarith only [hns2w_pos]
      omega
    set s' := max c.size 2
    set d' := max c.depth 2
    set e' := max (e * (L + 2)) 10
    set w' := 2 ^ L
    have hs'_le : s' ≤ 32 * n * s ^ 2 * w :=
      max_le hc_sz_le (by nlinarith only [hns2w_pos])
    have hlog_s'_le : Real.logb 2 (s' : ℝ) ≤ 5 * M := by
      have hs'_pos : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast (by omega : 0 < s')
      have hreal : (s' : ℝ) ≤ ((32 * n * s ^ 2 * w : ℕ) : ℝ) := by exact_mod_cast hs'_le
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hs'_pos hreal
      have h32 : ((32 * n * s ^ 2 * w : ℕ) : ℝ) =
          (2 : ℝ) ^ (5 : ℕ) * (n : ℝ) * ((s : ℝ) ^ (2 : ℕ)) * (w : ℝ) := by
        push_cast; norm_num
      rw [h32, Real.logb_mul (by positivity) hw_pos.ne',
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) hn_pos.ne',
        Real.logb_two_pow, Real.logb_pow] at hlog
      dsimp only [M]
      push_cast at hlog
      linarith
    have hd'_le : (d' : ℝ) ≤ (d : ℝ) * (4 * M) := by
      have h2_le : 2 ≤ d * (L + 2) :=
        (by omega : 2 ≤ 1 * (L + 2)).trans (Nat.mul_le_mul_right _ hd1)
      have hnat : d' ≤ d * (L + 2) := max_le hc_dep h2_le
      have hreal : (d' : ℝ) ≤ (d : ℝ) * ((L + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      exact hreal.trans (mul_le_mul_of_nonneg_left hL2_le_4M (Nat.cast_nonneg d))
    have he'_le : (e' : ℝ) ≤ 8 * (e : ℝ) * M := by
      have h7 : 7 ≤ e * (L + 2) :=
        (by omega : 7 ≤ 1 * (L + 2)).trans (Nat.mul_le_mul_right _ he_pos)
      have hnat : e' ≤ 2 * e * (L + 2) := by rw [mul_assoc]; exact max_le (by omega) (by omega)
      have hreal : (e' : ℝ) ≤ 2 * (e : ℝ) * ((L + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_left hL2_le_4M (by positivity : (0 : ℝ) ≤ 2 * (e : ℝ))
      linarith
    have hlog_w'_le : Real.logb 2 (w' : ℝ) ≤ 3 * M := by
      dsimp only [w']; push_cast; rw [Real.logb_two_pow]; exact hL_le_3M
    have hlog_n_le : Real.logb 2 (n : ℝ) ≤ M := by dsimp only [M]; linarith
    have hcomm_eq : C.commMatrix (ZMod 2) (δ ∘ φ) = circuitCommMatrix (ZMod 2) c := by
      rw [circuitCommMatrix_eq_of_computes hc_comp]; rfl
    have hthm1 := theorem1_rank_log_bound c hn (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (Nat.one_le_pow L 2 (by decide))
      (le_max_left _ _) (le_max_left _ _)
      (hc_en.trans (le_max_left _ _)) hc_wt
    rw [hcomm_eq]
    have hsum_log : Real.logb 2 (s' : ℝ) + Real.logb 2 (w' : ℝ) + Real.logb 2 (n : ℝ) ≤ 9 * M := by
      linarith
    have hsum_log_nn : 0 ≤ Real.logb 2 (s' : ℝ) + Real.logb 2 (w' : ℝ) + Real.logb 2 (n : ℝ) := by
      have h1 : 0 ≤ Real.logb 2 (s' : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s'))
      have h2 : 0 ≤ Real.logb 2 (w' : ℝ) :=
        Real.logb_nonneg (by norm_num)
          (by exact_mod_cast (Nat.one_le_pow L 2 (by decide) : 1 ≤ w'))
      linarith
    have he'd'_le : (e' : ℝ) * (d' : ℝ) ≤ 32 * (e : ℝ) * (d : ℝ) * M ^ 2 := by
      have he'_nn : (0 : ℝ) ≤ (e' : ℝ) := Nat.cast_nonneg e'
      have hd'_nn : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
      have h1 := mul_le_mul he'_le hd'_le hd'_nn (by positivity)
      linarith
    have hprod_le :
        (e' : ℝ) * (d' : ℝ) *
          (Real.logb 2 (s' : ℝ) + Real.logb 2 (w' : ℝ) + Real.logb 2 (n : ℝ)) ≤
        288 * (e : ℝ) * (d : ℝ) * M ^ 3 := by
      have h1 := mul_le_mul he'd'_le hsum_log hsum_log_nn (by positivity)
      linarith
    have h300 : 288 * (e : ℝ) * (d : ℝ) * M ^ 3 ≤ 300 * (e : ℝ) * (d : ℝ) * M ^ 3 := by
      have : (0 : ℝ) ≤ (e : ℝ) * (d : ℝ) * M ^ 3 := by positivity
      linarith
    linarith

/-! ### Discretizers and Silent Ranges for Sigmoid and ReLU (Section 2.1.2 & Theorem 3) -/

/-- The `b`-bit uniform linear-partition discretizer on `[-1, 1]` with resolution `1 / 2 ^ b`:
maps `[0, 1 / 2 ^ b]` to `0`, `(k / 2 ^ b, (k + 1) / 2 ^ b]` (`1 ≤ k < 2 ^ b`) to `k / 2 ^ b`,
`(1, ∞)` to `1`, and symmetrically rounds negative values onto `{-1, ..., -1 / 2 ^ b}`. -/
noncomputable def linearPartitionDiscretizer (b : ℕ) (y : ℝ) : ℝ :=
  if 0 ≤ y then
    if y ≤ 1 / ((2 : ℝ) ^ b) then 0
    else ((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * y) - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ b)
  else
    -((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * (-y))) : ℕ) : ℝ) / ((2 : ℝ) ^ b)

/-- `linearPartitionDiscretizer b` is a `b`-bit discretizer (with denominator `q = 2 ^ b`). -/
theorem isBitwidthDiscretizer_linearPartitionDiscretizer (b : ℕ) :
    IsBitwidthDiscretizer (linearPartitionDiscretizer b) b := by
  rw [isBitwidthDiscretizer_iff]
  refine ⟨2 ^ b, Nat.one_le_pow b 2 (by decide), le_rfl, fun r ↦ ?_⟩
  unfold linearPartitionDiscretizer
  split_ifs
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · refine ⟨(min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * r) - 1) : ℕ), ?_, by push_cast; rfl⟩
    rw [Int.natAbs_natCast]
    exact min_le_left _ _
  · refine ⟨-((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * (-r))) : ℕ) : ℤ), ?_, by push_cast; rfl⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact min_le_left _ _

/-- `0` lies in the range of `linearPartitionDiscretizer b`. -/
theorem zero_mem_range_linearPartitionDiscretizer (b : ℕ) :
    (0 : ℝ) ∈ Set.range (linearPartitionDiscretizer b) := by
  refine ⟨0, ?_⟩
  unfold linearPartitionDiscretizer
  simp

/-- `1` lies in the range of `linearPartitionDiscretizer b`. -/
theorem one_mem_range_linearPartitionDiscretizer (b : ℕ) :
    (1 : ℝ) ∈ Set.range (linearPartitionDiscretizer b) := by
  refine ⟨2, ?_⟩
  unfold linearPartitionDiscretizer
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h2b_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hnotle : ¬ ((2 : ℝ) ≤ 1 / ((2 : ℝ) ^ b)) := by
    rw [le_div_iff₀ h2b_pos]; linarith
  simp only [show (0 : ℝ) ≤ 2 by norm_num, ↓reduceIte, hnotle]
  have hceil : 2 ^ b + 1 ≤ Nat.ceil (((2 : ℝ) ^ b) * 2) := by
    by_contra hlt
    have hle : Nat.ceil (((2 : ℝ) ^ b) * 2) ≤ 2 ^ b := by omega
    have h1 : ((2 : ℝ) ^ b) * 2 ≤ ((2 ^ b : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hle)
    push_cast at h1; linarith
  have hmin : min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * 2) - 1) = 2 ^ b :=
    min_eq_left (by omega)
  rw [hmin]
  push_cast
  exact div_self h2b_pos.ne'

/-- **Section 2.1.2 (sigmoid silent range)**: for every bitwidth `b ≥ 1`, the linearly discretized
sigmoid `linearPartitionDiscretizer b ∘ sigmoid` has exact silent range
`(-∞, ln (1 / (2 ^ b - 1))]`. -/
theorem hasSilentRange_linearPartitionDiscretizer_sigmoid {b : ℕ} (hb : 1 ≤ b) :
    HasSilentRange (linearPartitionDiscretizer b ∘ sigmoid)
      (Set.Iic (Real.log (1 / ((2 : ℝ) ^ b - 1)))) := by
  rw [hasSilentRange_iff]
  refine ⟨Set.ordConnected_Iic, fun x ↦ ?_⟩
  have h2b_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
    have : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb
    exact_mod_cast this
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by linarith
  have h2bm1_pos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := by linarith
  have hexp_pos : (0 : ℝ) < Real.exp (-x) := Real.exp_pos (-x)
  have hsig_pos : (0 : ℝ) < sigmoid x := by
    rw [sigmoid_eq]; positivity
  simp only [Function.comp_apply, Set.mem_Iic]
  unfold linearPartitionDiscretizer
  simp only [hsig_pos.le, ↓reduceIte]
  have hzero_iff :
      (if sigmoid x ≤ 1 / ((2 : ℝ) ^ b) then (0 : ℝ)
        else ((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * sigmoid x) - 1) : ℕ) : ℝ) /
          ((2 : ℝ) ^ b)) = 0 ↔ sigmoid x ≤ 1 / ((2 : ℝ) ^ b) := by
    split_ifs with hle
    · simp only [true_iff]; exact hle
    · simp only [hle, iff_false]
      push Not at hle
      have hgt1 : (1 : ℝ) < ((2 : ℝ) ^ b) * sigmoid x := by
        rwa [div_lt_iff₀ h2b_pos, mul_comm] at hle
      have hceil_ge2 : 2 ≤ Nat.ceil (((2 : ℝ) ^ b) * sigmoid x) := by
        by_contra hlt
        have hle1 : Nat.ceil (((2 : ℝ) ^ b) * sigmoid x) ≤ 1 := by omega
        have h1 : ((2 : ℝ) ^ b) * sigmoid x ≤ (1 : ℕ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hle1)
        push_cast at h1; linarith
      have hmin_pos : 1 ≤ min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * sigmoid x) - 1) := by
        have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
        exact le_min this (by omega)
      have hnum_pos :
          (0 : ℝ) < ((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * sigmoid x) - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * sigmoid x) - 1))
      exact (div_pos hnum_pos h2b_pos).ne'
  rw [hzero_iff, sigmoid_eq, one_div, inv_le_inv₀ (by linarith) h2b_pos]
  constructor
  · intro h
    have hexp_ge : (2 : ℝ) ^ b - 1 ≤ Real.exp (-x) := by linarith
    have hlog := Real.log_le_log h2bm1_pos hexp_ge
    rw [Real.log_exp] at hlog
    rw [one_div, Real.log_inv]
    linarith
  · intro h
    rw [one_div, Real.log_inv] at h
    have hneg : Real.log ((2 : ℝ) ^ b - 1) ≤ -x := by linarith
    have hexp := Real.exp_le_exp.mpr hneg
    rw [Real.exp_log h2bm1_pos] at hexp
    linarith

/-- **Theorem 3**: there exists an explicit universal constant `K > 0` (`K = 300`) such that every
`b`-bit linearly discretized sigmoid circuit `C` on `2n` variables (`1 ≤ n`, `1 ≤ b`) satisfies
`log₂(rk_{F_2}(M_C)) ≤ K * e * d * (log₂ s + log₂ w + log₂ n) ^ 3`, where `w = 2 ^ (2 * b)`. -/
theorem theorem3_discretized_sigmoid_rank_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n b : ℕ} (C : DiscretizedCircuit n),
        1 ≤ n → 1 ≤ b →
        C.IsDiscretizedBy (linearPartitionDiscretizer b) →
        Real.logb 2
          ((C.commMatrix (ZMod 2) (linearPartitionDiscretizer b ∘ sigmoid)).rank : ℝ) ≤
          K * (C.energy (linearPartitionDiscretizer b ∘ sigmoid) : ℝ) * (C.depth : ℝ) *
            (Real.logb 2 (C.size : ℝ) + Real.logb 2 ((2 ^ (2 * b) : ℕ) : ℝ) +
              Real.logb 2 (n : ℝ)) ^ 3 := by
  obtain ⟨K, hK, hthm15⟩ := theorem15_discretized_rank_bound
  exact ⟨K, hK, fun {_ b} C hn hb hC ↦
    hthm15 C (linearPartitionDiscretizer b) sigmoid _ hn hb
      (isBitwidthDiscretizer_linearPartitionDiscretizer b) hC
      (hasSilentRange_linearPartitionDiscretizer_sigmoid hb)⟩

/-- A `b`-bit fixed-point discretizer on `[-1, 1]` with step `1 / 2 ^ b` that rounds nonzero values
away from `0` (so `reluDiscretizer b y = 0 ↔ y = 0`), giving `reluDiscretizer b ∘ relu` the exact
silent range `(-∞, 0]`. -/
noncomputable def reluDiscretizer (b : ℕ) (y : ℝ) : ℝ :=
  if y = 0 then 0
  else if 0 < y then ((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * y)) : ℕ) : ℝ) / ((2 : ℝ) ^ b)
  else -((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * (-y))) : ℕ) : ℝ) / ((2 : ℝ) ^ b)

/-- `reluDiscretizer b` is a `b`-bit discretizer (with denominator `q = 2 ^ b`). -/
theorem isBitwidthDiscretizer_reluDiscretizer (b : ℕ) :
    IsBitwidthDiscretizer (reluDiscretizer b) b := by
  rw [isBitwidthDiscretizer_iff]
  refine ⟨2 ^ b, Nat.one_le_pow b 2 (by decide), le_rfl, fun r ↦ ?_⟩
  unfold reluDiscretizer
  split_ifs
  · exact ⟨0, Nat.zero_le _, by simp⟩
  · refine ⟨(min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * r)) : ℕ), ?_, by push_cast; rfl⟩
    rw [Int.natAbs_natCast]; exact min_le_left _ _
  · refine ⟨-((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * (-r))) : ℕ) : ℤ), ?_, by push_cast; rfl⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast]; exact min_le_left _ _

/-- **Section 2.1.2 (ReLU silent range)**: for every bitwidth `b`, `reluDiscretizer b ∘ relu` has
exact silent range `(-∞, 0]`. -/
theorem hasSilentRange_reluDiscretizer_relu (b : ℕ) :
    HasSilentRange (reluDiscretizer b ∘ relu) (Set.Iic 0) := by
  rw [hasSilentRange_iff]
  refine ⟨Set.ordConnected_Iic, fun x ↦ ?_⟩
  simp only [Function.comp_apply, Set.mem_Iic, relu_eq]
  unfold reluDiscretizer
  by_cases hx : x ≤ 0
  · rw [max_eq_left hx]; simp only [↓reduceIte, true_iff]; exact hx
  · push Not at hx
    rw [max_eq_right hx.le]
    simp only [hx.ne', hx, ↓reduceIte]
    refine ⟨fun h ↦ ?_, fun h ↦ (not_le_of_gt hx h).elim⟩
    exfalso
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hceil_pos : 1 ≤ Nat.ceil (((2 : ℝ) ^ b) * x) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos h2b_pos hx)).ne'
    have hmin_pos : 0 < min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * x)) :=
      lt_min (Nat.two_pow_pos b) hceil_pos
    have hpos : (0 : ℝ) < ((min (2 ^ b) (Nat.ceil (((2 : ℝ) ^ b) * x)) : ℕ) : ℝ) /
        ((2 : ℝ) ^ b) := div_pos (by exact_mod_cast hmin_pos) h2b_pos
    exact hpos.ne' h

/-- **Discretized ReLU rank bound (corollary of Theorem 15)**: every `b`-bit discretized ReLU
circuit `C` (`1 ≤ n`, `1 ≤ b`) satisfies
`log₂(rk_{F_2}(M_C)) ≤ K * e * d * (log₂ s + log₂ w + log₂ n) ^ 3`, where `w = 2 ^ (2 * b)`. -/
theorem cor_discretized_relu_rank_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n b : ℕ} (C : DiscretizedCircuit n),
        1 ≤ n → 1 ≤ b →
        C.IsDiscretizedBy (reluDiscretizer b) →
        Real.logb 2 ((C.commMatrix (ZMod 2) (reluDiscretizer b ∘ relu)).rank : ℝ) ≤
          K * (C.energy (reluDiscretizer b ∘ relu) : ℝ) * (C.depth : ℝ) *
            (Real.logb 2 (C.size : ℝ) + Real.logb 2 ((2 ^ (2 * b) : ℕ) : ℝ) +
              Real.logb 2 (n : ℝ)) ^ 3 := by
  obtain ⟨K, hK, hthm15⟩ := theorem15_discretized_rank_bound
  exact ⟨K, hK, fun {_ b} C hn hb hC ↦
    hthm15 C (reluDiscretizer b) relu _ hn hb
      (isBitwidthDiscretizer_reluDiscretizer b) hC
      (hasSilentRange_reluDiscretizer_relu b)⟩

/-! ### Non-Vacuity Witness for Theorems 3 and 15 -/

/-- **Non-vacuity witness for Theorems 3 and 15**: there exists a concrete non-degenerate 2-bit
linearly discretized sigmoid circuit `C` on `2 * 1 = 2` inputs with `C.size = 2`, `C.depth = 2`,
`1 ≤ C.energy`, and `1 ≤ rk_{F_2}(M_C)` satisfying
`C.IsDiscretizedBy (linearPartitionDiscretizer 2)` (jointly satisfying all hypotheses of Theorems 3
and 15 on a nontrivial circuit). -/
theorem discretized_sigmoid_nonvacuity_witness :
    ∃ C : DiscretizedCircuit 1,
      C.size = 2 ∧
      C.depth = 2 ∧
      C.IsDiscretizedBy (linearPartitionDiscretizer 2) ∧
      1 ≤ C.energy (linearPartitionDiscretizer 2 ∘ sigmoid) ∧
      1 ≤ (C.commMatrix (ZMod 2) (linearPartitionDiscretizer 2 ∘ sigmoid)).rank := by
  let line0 : Line discretizedSignature 2 0 :=
    { op := { arity := 1, weight := fun _ ↦ 1, threshold := 0 }
      wires := fun _ ↦ .input 0 }
  let prog : Program discretizedSignature 2 1 := Program.empty.gate line0
  let C : DiscretizedCircuit 1 :=
    { internalSize := 1
      internal := prog
      clfInputWeight := fun _ ↦ 0
      clfGateWeight := fun _ ↦ 1
      clfThreshold := 1 / 2 }
  have hC_size : C.size = 2 := rfl
  have hline0 : prog.lines 0 = line0.mapWires Wire.Renaming.castSucc :=
    Program.lines_gate_last Program.empty line0
  have hin0 : discretizedInputWeight prog 0 0 = 1 := by
    rw [discretizedInputWeight_eq, hline0]
    change ∑ _a ∈ (Finset.univ : Finset (Fin 1)).filter
      (fun _ ↦ (Wire.input 0 : Wire 2 1) = Wire.input 0), (1 : ℝ) = 1
    simp
  have hin1 : discretizedInputWeight prog 0 1 = 0 := by
    rw [discretizedInputWeight_eq, hline0]
    simp [line0, Line.mapWires, Wire.Renaming.castSucc]
  have hC_depth : C.depth = 2 := by
    rw [DiscretizedCircuit.depth_eq_succ]
    dsimp only [C, prog, Program.depth]
    have h0 : (Program.empty.gate line0).depths 0 = 1 := by
      change (Program.empty.gate line0).depths (Fin.last 0) = 1
      rw [Program.depths_gate_last]
      simp [line0, Line.depth, Program.wireDepths, Fin.foldl_succ_last, Fin.foldl_zero]
    simp [Fin.foldl_succ_last, Fin.foldl_zero, h0]
  have h0_mem := zero_mem_range_linearPartitionDiscretizer 2
  have h1_mem := one_mem_range_linearPartitionDiscretizer 2
  have hC_disc : C.IsDiscretizedBy (linearPartitionDiscretizer 2) := by
    rw [DiscretizedCircuit.isDiscretizedBy_iff]
    refine ⟨fun g ↦ ?_, fun _ ↦ h0_mem, fun _ ↦ h1_mem⟩
    have hg : g = 0 := Subsingleton.elim g 0
    subst hg
    refine ⟨fun i ↦ ?_, fun h ↦ ?_, ?_⟩
    · fin_cases i
      · exact hin0 ▸ h1_mem
      · exact hin1 ▸ h0_mem
    · rw [discretizedGateWeight_eq_zero_of_le prog 0 h (Fin.zero_le h)]
      exact h0_mem
    · change (prog.lines 0).op.threshold ∈ _
      rw [hline0]; exact h0_mem
  let a1 : BitString 1 := fun _ ↦ true
  let b0 : BitString 1 := fun _ ↦ false
  have hval_a1 : (1 / 2 : ℝ) ≤ C.evalInternal (linearPartitionDiscretizer 2 ∘ sigmoid) a1 b0 0 := by
    rw [DiscretizedCircuit.evalInternal_eq, eval_discretizedGate_eq]
    have hthr0 : (prog.lines 0).op.threshold = 0 := by rw [hline0]; rfl
    have hgate0 : discretizedGateWeight prog 0 0 = 0 :=
      discretizedGateWeight_eq_zero_of_le prog 0 0 le_rfl
    have harg :
        ((∑ i : Fin 2, discretizedInputWeight prog 0 i * ((combineInputs a1 b0 i).toNat : ℝ)) +
          ∑ j : Fin 1, discretizedGateWeight prog 0 j *
            prog.eval (discretizedInterpretation (linearPartitionDiscretizer 2 ∘ sigmoid))
              (fun i ↦ ((combineInputs a1 b0 i).toNat : ℝ)) j) -
          (prog.lines 0).op.threshold = 1 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_one, hin0, hin1, hthr0, hgate0]
      have hidx0 : (inputSplit 1).symm (.inl 0) = 0 := rfl
      have hcb0 : combineInputs a1 b0 0 = true := by rw [← hidx0, combineInputs_inl]
      simp [hcb0]
    rw [harg]
    simp only [Function.comp_apply]
    have hsig_gt : (1 / 2 : ℝ) < sigmoid 1 := by
      rw [sigmoid_eq]
      have hexp_lt : Real.exp (-1 : ℝ) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      have hpos : (0 : ℝ) < 1 + Real.exp (-1 : ℝ) := by positivity
      rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
      linarith
    unfold linearPartitionDiscretizer
    have hnn : (0 : ℝ) ≤ sigmoid 1 := by linarith
    have hnotle : ¬ (sigmoid 1 ≤ 1 / ((2 : ℝ) ^ 2)) := by norm_num; linarith
    simp only [hnn, hnotle, ↓reduceIte]
    have hceil_ge3 : 3 ≤ Nat.ceil (((2 : ℝ) ^ 2) * sigmoid 1) := by
      by_contra hlt
      have hle2 : Nat.ceil (((2 : ℝ) ^ 2) * sigmoid 1) ≤ 2 := by omega
      have h1 : ((2 : ℝ) ^ 2) * sigmoid 1 ≤ ((2 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle2)
      norm_num at h1; linarith
    have hmin_ge2 : 2 ≤ min (2 ^ 2) (Nat.ceil (((2 : ℝ) ^ 2) * sigmoid 1) - 1) :=
      le_min (by decide) (by omega)
    have hminR : (2 : ℝ) ≤ ((min (2 ^ 2) (Nat.ceil (((2 : ℝ) ^ 2) * sigmoid 1) - 1) : ℕ) : ℝ) := by
      exact_mod_cast hmin_ge2
    have h4 : (0 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
    rw [le_div_iff₀ h4]
    norm_num at hminR ⊢
    linarith
  have heval_a1 : C.eval (linearPartitionDiscretizer 2 ∘ sigmoid) a1 b0 = true := by
    rw [DiscretizedCircuit.eval_eq, decide_eq_true_iff]
    dsimp only [C]
    simp only [zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_one, one_mul]
    exact hval_a1
  have hen_pos : 1 ≤ C.energy (linearPartitionDiscretizer 2 ∘ sigmoid) := by
    have hle :=
      (DiscretizedCircuit.energy_le_iff (C := C) (act := linearPartitionDiscretizer 2 ∘ sigmoid)).mp
        le_rfl a1 b0
    rw [heval_a1] at hle
    simp at hle
    omega
  have hrank_pos : 1 ≤ (C.commMatrix (ZMod 2) (linearPartitionDiscretizer 2 ∘ sigmoid)).rank := by
    by_contra h0
    have hr0 : (C.commMatrix (ZMod 2) (linearPartitionDiscretizer 2 ∘ sigmoid)).rank = 0 := by omega
    have hm0 : C.commMatrix (ZMod 2) (linearPartitionDiscretizer 2 ∘ sigmoid) = 0 :=
      Matrix.rank_eq_zero_iff.mp hr0
    have hentry := congrFun (congrFun hm0 a1) b0
    simp [DiscretizedCircuit.commMatrix_apply, heval_a1] at hentry
  exact ⟨C, hC_size, hC_depth, hC_disc, hen_pos, hrank_pos⟩

end

end Papers.lipics_mfcs_2023_85
