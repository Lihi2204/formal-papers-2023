module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2307_03529.MatrixRIP
public import Papers.arxiv_2307_03529.WhiteBoxSIS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix SIS Parameter Schedule and Bernoulli Oracle Encoding (Section 4)

Defines the strictly monotone matrix SIS parameter schedule (`matSketchRows`, `matRIPRows`,
`matBernMod`, `matInvDim`, `matInvRank`, `matInvBeta`, `matSISParams`), the joint `(H, ω)` random
oracle (`MatOracle`, `encodeBernoulliBits`, `decodeBernoulliBits`, `encMatOracle`), and the
low-rank SIS collision predicate (`HasLowRankCollision`) used across Section 4 of
`arXiv:2307.03529`.
-/

open Filter Topology
open scoped NNReal ENNReal BigOperators Matrix
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2307_03529

public section

section MatrixParams

/-- Number of SIS sketch rows `r(n) = (k(n) + 1) * (n + 1) * ⌈log₂(n + 2)⌉² ∈ Õ(n (k(n) + 1))`. -/
@[expose] def matSketchRows (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  (k n + 1) * (n + 1) * (Nat.clog 2 (n + 2)) ^ 2

theorem matSketchRows_eq_mul (k : ℕ → ℕ) (n : ℕ) :
    matSketchRows k n = (k n + 1) * (n + 1) * (Nat.clog 2 (n + 2)) ^ 2 := rfl

/-- Number of symmetric Bernoulli RIP measurements
`α(n) = bernoulliRIPConst * (min (5 k(n)) n * (2 n + 1) + n + 1) = O(n (k(n) + 1))`. -/
@[expose] def matRIPRows (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  bernoulliRIPConst * (min (5 * k n) n * (2 * n + 1) + n + 1)

theorem matRIPRows_eq_mul (k : ℕ → ℕ) (n : ℕ) :
    matRIPRows k n = bernoulliRIPConst * (min (5 * k n) n * (2 * n + 1) + n + 1) := rfl

theorem matRIPRows_pos (k : ℕ → ℕ) (n : ℕ) : 0 < matRIPRows k n :=
  Nat.mul_pos bernoulliRIPConst_pos (Nat.succ_pos _)

/-- Exact modulus `2 n² β_in(n) + 1` storing the unscaled integer Bernoulli sketch without wrap. -/
@[expose] def matBernMod (β_in : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n * n * β_in n + 1

instance instNeZeroMatBernMod (β_in : ℕ → ℕ) (n : ℕ) : NeZero (matBernMod β_in n) :=
  ⟨Nat.succ_ne_zero _⟩

private theorem one_le_clog_two_add_two (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) :=
  Nat.clog_pos one_lt_two (by omega)

theorem matSketchRows_strictMono {k : ℕ → ℕ} (hk : Monotone k) :
    StrictMono (matSketchRows k) := by
  intro a b hab
  dsimp only [matSketchRows]
  have h1 : k a + 1 ≤ k b + 1 := Nat.add_le_add_right (hk hab.le) 1
  have h2 : a + 1 < b + 1 := Nat.add_lt_add_right hab 1
  have h3 : (Nat.clog 2 (a + 2)) ^ 2 ≤ (Nat.clog 2 (b + 2)) ^ 2 :=
    Nat.pow_le_pow_left (Nat.clog_mono_right 2 (by omega)) 2
  have hc_pos : 0 < (Nat.clog 2 (b + 2)) ^ 2 := by
    have := one_le_clog_two_add_two b; positivity
  have hprod : (k a + 1) * (a + 1) < (k b + 1) * (b + 1) := by nlinarith
  exact lt_of_le_of_lt (Nat.mul_le_mul_left ((k a + 1) * (a + 1)) h3)
    (Nat.mul_lt_mul_of_pos_right hprod hc_pos)

theorem le_matSketchRows (k : ℕ → ℕ) (n : ℕ) : n ≤ matSketchRows k n := by
  dsimp only [matSketchRows]
  have hc : 1 ≤ (Nat.clog 2 (n + 2)) ^ 2 := by
    have := one_le_clog_two_add_two n; nlinarith
  have hk1 : 1 ≤ k n + 1 := Nat.succ_pos _
  calc n ≤ 1 * (n + 1) * 1 := by omega
    _ ≤ (k n + 1) * (n + 1) * (Nat.clog 2 (n + 2)) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul hk1 le_rfl) hc

/-- Deterministic inverse dimension `d(κ)` returning the unique `n ≤ κ` with
`matSketchRows k n = κ`, or `0` if none exists. -/
@[expose] def matInvDim (k : ℕ → ℕ) (κ : ℕ) : ℕ :=
  ((List.range (κ + 1)).find? fun n ↦ decide (matSketchRows k n = κ)).getD 0

/-- Inverse rank schedule `k_inv(κ) = k(d(κ))` when `κ` lies in the range of `matSketchRows k`,
and `0` otherwise. -/
@[expose] def matInvRank (k : ℕ → ℕ) (κ : ℕ) : ℕ :=
  if matSketchRows k (matInvDim k κ) = κ then k (matInvDim k κ) else 0

/-- Inverse entry-bound schedule `β_inv(κ) = β_in(d(κ))` on the range of `matSketchRows k`,
and `0` otherwise. -/
@[expose] def matInvBeta (k β_in : ℕ → ℕ) (κ : ℕ) : ℕ :=
  if matSketchRows k (matInvDim k κ) = κ then β_in (matInvDim k κ) else 0

theorem matInvBeta_of_hit {k β_in : ℕ → ℕ} {κ : ℕ} (h : matSketchRows k (matInvDim k κ) = κ) :
    matInvBeta k β_in κ = β_in (matInvDim k κ) := by
  simp [matInvBeta, h]

theorem matInvBeta_of_miss {k β_in : ℕ → ℕ} {κ : ℕ} (h : matSketchRows k (matInvDim k κ) ≠ κ) :
    matInvBeta k β_in κ = 0 := by
  simp [matInvBeta, h]

theorem matInvDim_le (k : ℕ → ℕ) (κ : ℕ) : matInvDim k κ ≤ κ := by
  unfold matInvDim
  cases h : (List.range (κ + 1)).find? fun n ↦ decide (matSketchRows k n = κ) with
  | none => exact Nat.zero_le κ
  | some n =>
    have hlt := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]; omega

theorem matInvDim_matSketchRows {k : ℕ → ℕ} (hk : Monotone k) (n : ℕ) :
    matInvDim k (matSketchRows k n) = n := by
  unfold matInvDim
  cases h : (List.range (matSketchRows k n + 1)).find?
      (fun m ↦ decide (matSketchRows k m = matSketchRows k n)) with
  | none =>
    have hnone := List.find?_eq_none.mp h n
      (List.mem_range.mpr (Nat.lt_succ_of_le (le_matSketchRows k n)))
    simp at hnone
  | some m =>
    exact (matSketchRows_strictMono hk).injective (by simpa using List.find?_some h)

theorem matInvRank_matSketchRows {k : ℕ → ℕ} (hk : Monotone k) (n : ℕ) :
    matInvRank k (matSketchRows k n) = k n := by simp [matInvRank, matInvDim_matSketchRows hk n]

theorem matInvBeta_matSketchRows {k : ℕ → ℕ} (hk : Monotone k) (β_in : ℕ → ℕ) (n : ℕ) :
    matInvBeta k β_in (matSketchRows k n) = β_in n := by
  simp [matInvBeta, matInvDim_matSketchRows hk n]

/-- SIS parameter family for low-rank matrix recovery indexed by row count `κ`:
`P.n κ = κ`, `P.m κ = d(κ)²`, `P.β κ = 2 (d(κ)² + 1)(β_inv(κ) + 1)`, and
`P.q κ = (κ + 1) P.β κ + 1`. -/
@[expose] def matSISParams (k β_in : ℕ → ℕ) : SISParams where
  n κ := κ
  m κ := matInvDim k κ * matInvDim k κ
  β κ := 2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1)
  q κ := (κ + 1) * (2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1)) + 1
  hq _ := ⟨Nat.succ_ne_zero _⟩

theorem matSISParams_n (k β_in : ℕ → ℕ) (κ : ℕ) : (matSISParams k β_in).n κ = κ := rfl

theorem matSISParams_m (k β_in : ℕ → ℕ) (κ : ℕ) :
    (matSISParams k β_in).m κ = matInvDim k κ * matInvDim k κ := rfl

theorem matSISParams_β (k β_in : ℕ → ℕ) (κ : ℕ) :
    (matSISParams k β_in).β κ =
      2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1) := rfl

theorem matSISParams_q (k β_in : ℕ → ℕ) (κ : ℕ) :
    (matSISParams k β_in).q κ =
      (κ + 1) * (2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1)) + 1 := rfl

theorem polynomiallyBounded_matInvBeta {k β_in : ℕ → ℕ} (hβ : PolynomiallyBounded β_in) :
    PolynomiallyBounded (matInvBeta k β_in) := by
  obtain ⟨C, e, hC⟩ := polynomiallyBounded_iff_le.mp hβ
  refine polynomiallyBounded_iff_le.mpr ⟨C, e, fun κ ↦ ?_⟩
  dsimp only [matInvBeta]
  split_ifs
  · exact (hC (matInvDim k κ)).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by have := matInvDim_le k κ; omega) e))
  · exact Nat.zero_le _

theorem isPolySISParams_matSISParams {k β_in : ℕ → ℕ} (hβ : PolynomiallyBounded β_in) :
    IsPolySISParams (matSISParams k β_in) := by
  have hm : PolynomiallyBounded (fun κ ↦ matInvDim k κ * matInvDim k κ) :=
    polynomiallyBounded_of_le (PolynomiallyBounded.id.pow 2) fun κ ↦ by
      rw [sq]; exact Nat.mul_le_mul (matInvDim_le k κ) (matInvDim_le k κ)
  have hβp : PolynomiallyBounded
      (fun κ ↦ 2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1)) :=
    ((PolynomiallyBounded.const 2).mul (hm.add (.const 1))).mul
      ((polynomiallyBounded_matInvBeta hβ).add (.const 1))
  exact
    { n_eq := fun _ ↦ rfl
      m_poly := hm
      β_poly := hβp
      q_poly := ((PolynomiallyBounded.id.add (.const 1)).mul hβp).add (.const 1)
      q_ge := fun κ ↦ by dsimp only [matSISParams]; nlinarith }

theorem matSISParams_norm_le (k β_in : ℕ → ℕ) (κ : ℕ) :
    4 * (matSISParams k β_in).m κ * (matInvBeta k β_in κ) ^ 2 ≤
      ((matSISParams k β_in).β κ) ^ 2 := by
  dsimp only [matSISParams]
  have h1 : matInvDim k κ * matInvDim k κ ≤ (matInvDim k κ * matInvDim k κ + 1) ^ 2 := by nlinarith
  have h2 : (matInvBeta k β_in κ) ^ 2 ≤ (matInvBeta k β_in κ + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_succ _) 2
  calc 4 * (matInvDim k κ * matInvDim k κ) * (matInvBeta k β_in κ) ^ 2
      ≤ 4 * (matInvDim k κ * matInvDim k κ + 1) ^ 2 * (matInvBeta k β_in κ + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2
    _ = (2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1)) ^ 2 := by ring

theorem two_mul_lt_matSISParams_q (k β_in : ℕ → ℕ) (κ : ℕ) :
    2 * matInvBeta k β_in κ < (matSISParams k β_in).q κ := by
  dsimp only [matSISParams]
  have h1 : 2 * (matInvBeta k β_in κ + 1) ≤
      2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1) := by nlinarith
  have h2 : 2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1) ≤
      (κ + 1) * (2 * (matInvDim k κ * matInvDim k κ + 1) * (matInvBeta k β_in κ + 1)) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

theorem matInvRank_mul_dim_log_o {k : ℕ → ℕ} (hk_le : ∀ n, k n ≤ n) :
    ∀ c : ℝ, 0 < c → ∀ᶠ κ : ℕ in atTop,
      ((matInvRank k κ * matInvDim k κ : ℕ) : ℝ) * Real.log κ ≤ c * (κ : ℝ) := by
  intro c hc
  let L₀ : ℕ := Nat.ceil (4 * Real.log 2 / c) + 1
  filter_upwards [eventually_ge_atTop (2 ^ (4 * L₀) + 1)] with κ hκ
  have hκ1 : 1 ≤ κ := le_trans (Nat.le_add_left 1 _) hκ
  by_cases hhit : matSketchRows k (matInvDim k κ) = κ
  · let n := matInvDim k κ
    have hrank : matInvRank k κ = k n := by simp [matInvRank, n, hhit]
    rw [hrank]
    change ((k n * n : ℕ) : ℝ) * Real.log κ ≤ c * (κ : ℝ)
    by_cases hn0 : n = 0
    · simp only [hn0, mul_zero, Nat.cast_zero, zero_mul]; positivity
    · let L : ℕ := Nat.clog 2 (n + 2)
      have hκ_eq : κ = (k n + 1) * (n + 1) * L ^ 2 := hhit.symm
      have hn2_le : n + 2 ≤ 2 ^ L := Nat.le_pow_clog one_lt_two (n + 2)
      have hL_le : L ≤ n + 2 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
      have hκ_le : κ ≤ (n + 2) ^ 4 := by
        have hkn : k n + 1 ≤ n + 2 := by have := hk_le n; omega
        have hn1 : n + 1 ≤ n + 2 := Nat.le_succ _
        calc κ = (k n + 1) * (n + 1) * L ^ 2 := hκ_eq
          _ ≤ (n + 2) * (n + 2) * (n + 2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hkn hn1) (Nat.pow_le_pow_left hL_le 2)
          _ = (n + 2) ^ 4 := by ring
      have hκ_pow : κ ≤ 2 ^ (4 * L) := by
        calc κ ≤ (n + 2) ^ 4 := hκ_le
          _ ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_left hn2_le 4
          _ = 2 ^ (4 * L) := by rw [← pow_mul, Nat.mul_comm]
      have hL_ge : L₀ ≤ L := by
        by_contra hlt; push Not at hlt
        have hpow : 2 ^ (4 * L) ≤ 2 ^ (4 * L₀) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      have hlog_κ : Real.log (κ : ℝ) ≤ (4 * (L : ℝ)) * Real.log 2 := by
        have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ1
        have hcast : (κ : ℝ) ≤ ((2 : ℝ) ^ (4 * L)) := by exact_mod_cast hκ_pow
        have h1 := Real.log_le_log hκ_pos hcast
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith
      have hL_real : 4 * Real.log 2 ≤ c * (L : ℝ) := by
        have h1 : 4 * Real.log 2 / c ≤ (L₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have h2 : (L₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at h3
      have hprod_le : ((k n * n : ℕ) : ℝ) ≤ ((k n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have h4L : (4 * (L : ℝ)) * Real.log 2 ≤ c * ((L : ℝ) ^ 2) := by nlinarith
      have hκ_real : (κ : ℝ) = ((k n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2) := by
        rw [hκ_eq]; push_cast; ring
      have hlog_nn : (0 : ℝ) ≤ Real.log (κ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hκ1)
      calc ((k n * n : ℕ) : ℝ) * Real.log (κ : ℝ)
          ≤ (((k n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * ((4 * (L : ℝ)) * Real.log 2) :=
            mul_le_mul hprod_le hlog_κ hlog_nn (by positivity)
        _ ≤ (((k n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * (c * ((L : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left h4L (by positivity)
        _ = c * (κ : ℝ) := by rw [hκ_real]; ring
  · have hrank : matInvRank k κ = 0 := by simp [matInvRank, hhit]
    rw [hrank, zero_mul, Nat.cast_zero, zero_mul]
    positivity

theorem computableInPolyTime_matSketchRows {k : ℕ → ℕ}
    (hk_comp : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (matSketchRows k) encUnary encUnary := by
  have hid := ComputableInPolyTime.id' (encIn := encUnary)
  have hclog := ComputableInPolyTime.binary_clog_two.comp (ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' hid (ComputableInPolyTime.const 2)))
  exact (ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hk_comp
      (ComputableInPolyTime.const 1)) (ComputableInPolyTime.unary_add' hid
      (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.unary_mul' hclog hclog)).of_enc_eq fun n ↦ by
      congr 1; simp [matSketchRows, sq]

theorem computableInPolyTime_matInvDim {k : ℕ → ℕ}
    (hk_comp : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (matInvDim k) encUnary encUnary := by
  have hr := computableInPolyTime_matSketchRows hk_comp
  have hcands := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const 1))
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (matSketchRows k p.2 = p.1))
      (encPair encUnary encUnary) encBool :=
    (ComputableInPolyTime.unary_eq'
      (hr.comp (ComputableInPolyTime.snd encUnary encUnary))
      (ComputableInPolyTime.fst encUnary encUnary)).of_enc_eq fun _ ↦ rfl
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun κ n ↦ decide (matSketchRows k n = κ)) hcands htest
  refine (ComputableInPolyTime.optionElimWithInput (body := fun (_ : ℕ) (n : ℕ) ↦ n) hfind
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.snd encUnary encUnary)).of_enc_eq
    fun κ ↦ ?_
  dsimp only [matInvDim, Function.comp_apply]
  cases ((List.range (κ + 1)).find? fun n ↦ decide (matSketchRows k n = κ)) <;> rfl

theorem computableInPolyTime_matInvRank {k : ℕ → ℕ}
    (hk_comp : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (matInvRank k) encUnary encUnary :=
  ((ComputableInPolyTime.unary_eq'
    ((computableInPolyTime_matSketchRows hk_comp).comp (computableInPolyTime_matInvDim hk_comp))
    (ComputableInPolyTime.id' (encIn := encUnary))).ite_decide
    (hk_comp.comp (computableInPolyTime_matInvDim hk_comp))
    (ComputableInPolyTime.const 0)).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_matInvBeta {k β_in : ℕ → ℕ}
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hβ_comp : ComputableInPolyTime β_in encUnary encUnary) :
    ComputableInPolyTime (matInvBeta k β_in) encUnary encUnary :=
  ((ComputableInPolyTime.unary_eq'
    ((computableInPolyTime_matSketchRows hk_comp).comp (computableInPolyTime_matInvDim hk_comp))
    (ComputableInPolyTime.id' (encIn := encUnary))).ite_decide
    (hβ_comp.comp (computableInPolyTime_matInvDim hk_comp))
    (ComputableInPolyTime.const 0)).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_matRIPRows {k : ℕ → ℕ}
    (hk_comp : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (matRIPRows k) encUnary encUnary := by
  have hid := ComputableInPolyTime.id' (encIn := encUnary)
  have hmin := ComputableInPolyTime.unary_min.comp
    ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hk_comp).prod hid)
  have h2n1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hid)
    (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const bernoulliRIPConst)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hmin h2n1) hid)
      (ComputableInPolyTime.const 1))).of_enc_eq fun _ ↦ rfl

/-- Joint random oracle for Section 4 algorithms: the uniformly random SIS matrix
`H ∈ ℤ_{q(n)}^{r(n) × n²}` paired with `α(n)` independent `n × n` Bernoulli sign tables. -/
abbrev MatOracle (k β_in : ℕ → ℕ) (n : ℕ) : Type :=
  Matrix (Fin (matSketchRows k n)) (Fin (n * n))
      (ZMod ((matSISParams k β_in).q (matSketchRows k n))) ×
    (Fin (matRIPRows k n) → (Fin n × Fin n) → Bool)

/-- Row-major flattening of `α` independent `n × n` Boolean tables into a list of `α * n²` bits. -/
@[expose] def encodeBernoulliBits {α n : ℕ} (ω : Fin α → (Fin n × Fin n) → Bool) : List Bool :=
  List.ofFn fun idx : Fin (α * (n * n)) ↦
    let q := finProdFinEquiv.symm idx
    ω q.1 (finProdFinEquiv.symm q.2)

/-- Exact inverse of `encodeBernoulliBits` on bit lists of length `α * n²`. -/
@[expose] def decodeBernoulliBits (α n : ℕ) (w : List Bool) :
    Fin α → (Fin n × Fin n) → Bool :=
  fun t p ↦ w.getD (finProdFinEquiv (t, finProdFinEquiv p)).val false

private theorem finProdFinEquiv_double_cancel {α n : ℕ} (idx : Fin (α * (n * n))) :
    finProdFinEquiv
      ((finProdFinEquiv.symm idx).1,
        finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2)) = idx := by
  have h1 : finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2) =
      (finProdFinEquiv.symm idx).2 := finProdFinEquiv.apply_symm_apply _
  rw [h1, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

theorem decodeBernoulliBits_encodeBernoulliBits {α n : ℕ}
    (ω : Fin α → (Fin n × Fin n) → Bool) :
    decodeBernoulliBits α n (encodeBernoulliBits ω) = ω := by
  funext t p
  dsimp only [decodeBernoulliBits, encodeBernoulliBits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have hlt : (finProdFinEquiv (t, finProdFinEquiv p)).val < α * (n * n) :=
    (finProdFinEquiv (t, finProdFinEquiv p)).isLt
  rw [dite_eq_left hlt, Option.getD_some]
  simp only [Fin.eta, finProdFinEquiv.symm_apply_apply]

theorem encodeBernoulliBits_decodeBernoulliBits {α n : ℕ} {w : List Bool}
    (hw : w.length = α * (n * n)) :
    encodeBernoulliBits (decodeBernoulliBits α n w) = w := by
  apply List.ext_getElem (by simp [encodeBernoulliBits, hw])
  intro i hi₁ hi₂
  simp only [encodeBernoulliBits, List.getElem_ofFn, decodeBernoulliBits]
  rw [finProdFinEquiv_double_cancel ⟨i, by simpa [encodeBernoulliBits] using hi₁⟩,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]

theorem encodeBernoulliBits_injective {α n : ℕ} :
    Function.Injective (encodeBernoulliBits (α := α) (n := n)) :=
  Function.LeftInverse.injective (decodeBernoulliBits_encodeBernoulliBits (α := α) (n := n))

/-- Sampling `α * n²` fair bits via `BitString.sampleList` and decoding via `decodeBernoulliBits`
induces the exact uniform distribution on `Fin α → (Fin n × Fin n) → Bool`. -/
theorem eval_decodeBernoulliBits_sampleList (α n : ℕ) :
    (ProbComp.eval (BitString.sampleList (α * (n * n)))).map (decodeBernoulliBits α n) =
      PMF.uniformOfFintype (Fin α → (Fin n × Fin n) → Bool) := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  let e : (Fin (α * (n * n)) → Bool) ≃ (Fin α → (Fin n × Fin n) → Bool) :=
    { toFun := fun f t p ↦ f (finProdFinEquiv (t, finProdFinEquiv p))
      invFun := fun ω idx ↦
        let q := finProdFinEquiv.symm idx
        ω q.1 (finProdFinEquiv.symm q.2)
      left_inv := fun f ↦ funext fun idx ↦ by
        dsimp only
        rw [finProdFinEquiv_double_cancel idx]
      right_inv := fun ω ↦ funext fun t ↦ funext fun p ↦ by
        simp [finProdFinEquiv.symm_apply_apply] }
  have hcomp : (decodeBernoulliBits α n ∘ List.ofFn) = e := by
    funext f t p
    dsimp only [Function.comp_apply, decodeBernoulliBits, e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    have hlt := (finProdFinEquiv (t, finProdFinEquiv p)).isLt
    rw [dite_eq_left hlt, Option.getD_some]
    rfl
  rw [hcomp]
  exact PMF.uniformOfFintype_map_equiv e

theorem encMatOracle_inj_aux {k β_in : ℕ → ℕ} :
    Function.Injective fun p : Σ n : ℕ, MatOracle k β_in n ↦
      encPair encUnary (encPair encBits encBits)
        (p.1, (SIS.encodeMatrix p.2.1, encodeBernoulliBits p.2.2)) := by
  rintro ⟨n₁, H₁, ω₁⟩ ⟨n₂, H₂, ω₂⟩ h
  have hp := (encPair encUnary (encPair encBits encBits)).injective h
  have hn : n₁ = n₂ := congrArg Prod.fst hp
  subst hn
  have h2 := congrArg Prod.snd hp
  have hH : H₁ = H₂ := SIS.encodeMatrix_injective (congrArg Prod.fst h2)
  have hω : ω₁ = ω₂ := encodeBernoulliBits_injective (congrArg Prod.snd h2)
  subst hH; subst hω; rfl

theorem encodeBernoulliBits_length {α n : ℕ} (ω : Fin α → (Fin n × Fin n) → Bool) :
    (encodeBernoulliBits ω).length = α * (n * n) := by
  simp [encodeBernoulliBits]

/-- Encoding of the joint matrix random oracle `(n, (H, ω))`. -/
@[expose] def encMatOracle (k β_in : ℕ → ℕ) : (Σ n : ℕ, MatOracle k β_in n) ↪ List Bool :=
  ⟨fun p ↦ encPair encUnary (encPair encBits encBits)
    (p.1, (SIS.encodeMatrix p.2.1, encodeBernoulliBits p.2.2)), encMatOracle_inj_aux⟩

theorem encMatOracle_apply (k β_in : ℕ → ℕ) (p : Σ n : ℕ, MatOracle k β_in n) :
    encMatOracle k β_in p =
      encPair encUnary (encPair encBits encBits)
        (p.1, (SIS.encodeMatrix p.2.1, encodeBernoulliBits p.2.2)) := rfl

/-- Bad low-rank SIS collision event at `n × n` integer matrix `X`: existence of a distinct
`β`-bounded matrix `Y` of rank at most `k` with the same Ajtai hash `H vec(Y) = H vec(X)`. -/
@[expose] def HasLowRankCollision {r n q : ℕ} (H : Matrix (Fin r) (Fin (n * n)) (ZMod q))
    (β k : ℕ) (X : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ Y : Matrix (Fin n) (Fin n) ℤ,
    MatInEntryBound β Y ∧ matRank Y ≤ k ∧ Y ≠ X ∧
      ajtaiHash H (matToVec X) = ajtaiHash H (matToVec Y)

end MatrixParams

end

end Papers.arxiv_2307_03529
