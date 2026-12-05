module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.QuantumGHZBlock
public import Papers.arxiv_2301_00995.ClassicalGHZAsymptotic
public import Papers.arxiv_2301_00995.QuantumPoorManOdd
public import Papers.arxiv_2301_00995.ClassicalTreeAsymptotic
public import Papers.arxiv_2301_00995.UnlimitedInputBound
public import Papers.arxiv_2301_00995.BiasedNoiseAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1: Main Separation Results (Theorems 1.3, 1.5 and Corollary 1.4)

This module assembles the quantum upper bounds and classical lower bounds into the headline
introduction theorems of `arXiv:2301.00995` (*"Unconditional Quantum Advantage for Sampling with
Shallow Circuits"* by Adam Bene Watts and Natalie Parham):

* `thm_sep_with_GHZ_introduction` (Theorem 1.5): Unconditional constant-depth quantum vs.
  `Ω(log log n)` classical depth sampling separation with `|GHZ⟩` advice on
  `(X, majmod_p(X) ⊕ parity(X))`.
* `thm_main_introduction` (Theorem 1.3): Unconditional constant-depth (`≤ 6`) quantum (from
  `|0⟩^{⊗(N+1)}`, zero advice) vs. `Ω(log log N)` fan-in-2 classical depth sampling separation on
  `D_N = (Z, pmmajmodAny p(N) N Z)` for every `N ∈ ℕ`.
* `cor_quantum_classical_TVD` (Corollary 1.4): Direct quantum-to-classical TVD separation
  `≥ 1 / π - C / log N` between the output distribution of the constant-depth quantum circuit
  family and any fan-in-2 classical circuit of depth `o(log log N)` with `≤ N + N ^ δ` random bits.
-/

namespace Papers.arxiv_2301_00995

public section

open Cslib.Probability.PMF (uniformOfFintype)
open scoped Cslib.Probability.PMF

/-! ### Elementary analytic and prime-selection helpers -/

private theorem eventually_rpow_ge_main {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, B ≤ (n : ℝ) ^ a := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop B))

private theorem pow_div_le_exp {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x / (k : ℝ)) ^ k ≤ Real.exp x := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (k : ℝ))]
  have h2 := pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul] at h2
  have hmul : (k : ℝ) * (x / (k : ℝ)) = x := mul_div_cancel₀ x (ne_of_gt hk0)
  rwa [hmul] at h2

/-- Elementary stretched-exponential decay: for any `b > 0`, `c₀ > 0`, `A > 0`, and exponents
`a, d`, `A * n ^ a * exp (-c₀ * n ^ b) ≤ n ^ (-d)` for all sufficiently large `n`. -/
private theorem eventually_rpow_mul_exp_neg_rpow_le (a d b c₀ A : ℝ)
    (hb : 0 < b) (hc₀ : 0 < c₀) (hA : 0 < A) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, A * (n : ℝ) ^ a * Real.exp (-c₀ * (n : ℝ) ^ b) ≤ (n : ℝ) ^ (-d) := by
  let k : ℕ := max 1 (Nat.ceil ((a + d + 1) / b))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkb : a + d + 1 ≤ (k : ℝ) * b := by
    have hceil : (a + d + 1) / b ≤ (Nat.ceil ((a + d + 1) / b) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil ((a + d + 1) / b) : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 _
    have h1 := mul_le_mul_of_nonneg_right (hceil.trans hle) hb.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hb)] at h1
  let M : ℝ := A * ((k : ℝ) / c₀) ^ k
  refine ⟨max 1 (Nat.ceil M), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_geM : M ≤ (n : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hx_pos : 0 < c₀ * (n : ℝ) ^ b := by positivity
  have hexp_ge : (c₀ * (n : ℝ) ^ b / (k : ℝ)) ^ k ≤ Real.exp (c₀ * (n : ℝ) ^ b) :=
    pow_div_le_exp hx_pos.le hk1
  have hexp_le : Real.exp (-c₀ * (n : ℝ) ^ b) ≤ ((k : ℝ) / c₀) ^ k * (n : ℝ) ^ (-(k : ℝ) * b) := by
    have hneg : -c₀ * (n : ℝ) ^ b = -(c₀ * (n : ℝ) ^ b) := by ring
    rw [hneg, Real.exp_neg]
    have hinv : (Real.exp (c₀ * (n : ℝ) ^ b))⁻¹ ≤ ((c₀ * (n : ℝ) ^ b / (k : ℝ)) ^ k)⁻¹ :=
      inv_anti₀ (by positivity) hexp_ge
    refine hinv.trans_eq ?_
    rw [← inv_pow, inv_div, show (k : ℝ) / (c₀ * (n : ℝ) ^ b) =
        ((k : ℝ) / c₀) * ((n : ℝ) ^ b)⁻¹ by field_simp, mul_pow, inv_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ b) k, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
    congr 2; ring
  have hprod : A * (n : ℝ) ^ a * Real.exp (-c₀ * (n : ℝ) ^ b) ≤
      M * (n : ℝ) ^ (a - (k : ℝ) * b) := by
    calc A * (n : ℝ) ^ a * Real.exp (-c₀ * (n : ℝ) ^ b)
        ≤ A * (n : ℝ) ^ a * (((k : ℝ) / c₀) ^ k * (n : ℝ) ^ (-(k : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = M * ((n : ℝ) ^ a * (n : ℝ) ^ (-(k : ℝ) * b)) := by simp only [M]; ring
      _ = M * (n : ℝ) ^ (a - (k : ℝ) * b) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hrpow_le : (n : ℝ) ^ (a - (k : ℝ) * b) ≤ (n : ℝ) ^ (-d - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hM_nn : 0 ≤ M := by positivity
  calc A * (n : ℝ) ^ a * Real.exp (-c₀ * (n : ℝ) ^ b)
      ≤ M * (n : ℝ) ^ (a - (k : ℝ) * b) := hprod
    _ ≤ M * (n : ℝ) ^ (-d - 1) := mul_le_mul_of_nonneg_left hrpow_le hM_nn
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-d - 1) :=
        mul_le_mul_of_nonneg_right hn_geM (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-d - 1) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-d) := by rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- Bertrand-postulate prime family: for any `α > 0`, there is a function `p : ℕ → ℕ` and threshold
`N₁` such that for all `n ≥ N₁`, `p n` is an odd prime `≥ 4` in `[n ^ α, 4 * n ^ α]`. -/
private theorem exists_prime_between (α : ℝ) (hα : 0 < α) :
    ∃ p : ℕ → ℕ, ∃ N₁ : ℕ, ∀ n ≥ N₁,
      Nat.Prime (p n) ∧ p n % 2 = 1 ∧ 4 ≤ p n ∧
      (n : ℝ) ^ α ≤ (p n : ℝ) ∧ (p n : ℝ) ≤ 4 * (n : ℝ) ^ α := by
  let K : ℕ → ℕ := fun n => max 3 (Nat.ceil ((n : ℝ) ^ α))
  let p : ℕ → ℕ := fun n =>
    (Nat.exists_prime_lt_and_le_two_mul (K n) (by simp only [K]; omega)).choose
  obtain ⟨N₁, hN₁⟩ := eventually_rpow_ge_main hα 3
  refine ⟨p, max 1 N₁, fun n hn => ?_⟩
  have hspec := (Nat.exists_prime_lt_and_le_two_mul (K n) (by simp only [K]; omega)).choose_spec
  have hprime : Nat.Prime (p n) := hspec.1
  have hgtK : K n < p n := hspec.2.1
  have hle2K : p n ≤ 2 * K n := hspec.2.2
  have hK3 : 3 ≤ K n := le_max_left _ _
  have hp4 : 4 ≤ p n := by omega
  have hodd : p n % 2 = 1 := by
    rcases hprime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hr3 : (3 : ℝ) ≤ (n : ℝ) ^ α := hN₁ n (le_trans (le_max_right _ _) hn)
  have hceil_ge3 : 3 ≤ Nat.ceil ((n : ℝ) ^ α) := by
    have h1 : (3 : ℝ) ≤ (Nat.ceil ((n : ℝ) ^ α) : ℝ) := hr3.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hK_eq : K n = Nat.ceil ((n : ℝ) ^ α) := max_eq_right hceil_ge3
  have hlb : (n : ℝ) ^ α ≤ (p n : ℝ) := by
    have h1 : (n : ℝ) ^ α ≤ (Nat.ceil ((n : ℝ) ^ α) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((n : ℝ) ^ α) : ℝ) ≤ (p n : ℝ) := by
      rw [← hK_eq]; exact_mod_cast hgtK.le
    exact h1.trans h2
  have hub : (p n : ℝ) ≤ 4 * (n : ℝ) ^ α := by
    have h1 : (p n : ℝ) ≤ 2 * (K n : ℝ) := by exact_mod_cast hle2K
    have h2 : (Nat.ceil ((n : ℝ) ^ α) : ℝ) < (n : ℝ) ^ α + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    rw [hK_eq] at h1
    linarith
  exact ⟨hprime, hodd, hp4, hlb, hub⟩

private def castLayeredCircuit {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : LayeredQuantumCircuit n₁) :
    LayeredQuantumCircuit n₂ :=
  h ▸ C

private theorem castLayeredCircuit_depth {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : LayeredQuantumCircuit n₁) : (castLayeredCircuit h C).depth = C.depth := by
  subst h; rfl

private theorem castLayeredCircuit_arityAtMost {n₁ n₂ k : ℕ} (h : n₁ = n₂)
    (C : LayeredQuantumCircuit n₁) (hC : C.ArityAtMost k) :
    (castLayeredCircuit h C).ArityAtMost k := by
  subst h; exact hC

private theorem castLayeredCircuit_measureState_tvd {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (C : LayeredQuantumCircuit (n₁ + 1))
    (f₁ : (Fin n₁ → Bool) → Bool) (f₂ : (Fin n₂ → Bool) → Bool)
    (hf : ∀ x : Fin n₁ → Bool, f₁ x = f₂ (fun i => x ⟨i.1, by omega⟩)) :
    tvd ((castLayeredCircuit (congrArg (· + 1) h) C).measureState
          (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
        (targetDist f₂) =
      tvd (C.measureState
            (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
          (targetDist f₁) := by
  subst h
  have hfeq : f₁ = f₂ := funext fun x => hf x
  subst hfeq
  rfl

private theorem abs_sin_pi_div_lt_one {p : ℕ} (hp4 : 4 ≤ p) :
    |Real.sin (Real.pi / (p : ℝ))| < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpos : 0 < Real.pi / (p : ℝ) := div_pos Real.pi_pos hp_pos
  have hlt : Real.pi / (p : ℝ) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 2 < p by omega))
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith)),
    ← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hlt

/-! ### Theorem 1.5: Separation with GHZ advice -/

/-- Theorem 1.5 (`thm:sep_with_GHZ_introduction`): For any `δ < 1`, there exist a family of odd
primes `p : ℕ → ℕ`, a constant gate arity `m ≥ 1`, and exponents/constants `c ∈ (0, 1)`,
`C_q, ε, C_c > 0` such that for all sufficiently large `n`:
1. There is a depth-2 quantum circuit of gate arity `≤ m` on `|GHZ_{n + 1}⟩` whose output
   distribution has TVD at most `1/2 - 1/π + C_q * n ^ (-c)` from
   `(X, majmod_{p n}(X) ⊕ parity(X))`.
2. Every fan-in-2 classical circuit taking `ℓ ≤ n + n ^ δ` uniform random bits and having depth
   `D` with `2 ^ D ≤ ε * log n` (i.e. `O(log log n)`) has TVD at least `1/2 - C_c / log n` from
   `(X, majmod_{p n}(X) ⊕ parity(X))`.

(Note: the exact leading constant is `1 / 2 - 1 / π ≈ 0.1817`, matching Theorem 5.12; see
`half_sub_inv_pi_gt_one_sixth` for the `1 / 6` rounding remark in the introduction.) -/
theorem thm_sep_with_GHZ_introduction {δ : ℝ} (hδ : δ < 1) :
    ∃ (p : ℕ → ℕ) (m : ℕ) (_ : 0 < m) (c C_q ε C_c : ℝ) (N₀ : ℕ),
      0 < c ∧ c < 1 ∧ 0 < C_q ∧ 0 < ε ∧ 0 < C_c ∧
      ∀ n ≥ N₀, Nat.Prime (p n) ∧ p n % 2 = 1 ∧
        (∃ Q : LayeredQuantumCircuit (n + 1),
          Q.depth = 2 ∧ Q.ArityAtMost m ∧
          tvd (Q.measureState (ghzState (n + 1)) (norm_ghzState (Nat.succ_pos n)))
            (targetDist (majmodParity (p n) (n := n))) ≤
            1 / 2 - 1 / Real.pi + C_q * (n : ℝ) ^ (-c)) ∧
        (∀ ℓ : ℕ, (ℓ : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ δ →
          ∀ (σ : Cslib.Circuits.Signature) (C : Cslib.Circuits.Circuit σ ℓ (n + 1))
            (I : Cslib.Circuits.Interpretation σ Bool),
            C.FanInAtMost 2 → ((2 ^ C.depth : ℕ) : ℝ) ≤ ε * Real.log (n : ℝ) →
            (1 / 2 : ℝ) - C_c / Real.log (n : ℝ) ≤
              tvd ((uniformOfFintype (Fin ℓ → Bool)).map (C.eval I))
                (targetDist (majmodParity (p n) (n := n)))) := by
  let α : ℝ := (max 0 (δ / 3) + 1 / 3) / 2
  have hα0 : 0 < α := by
    have : (0 : ℝ) ≤ max 0 (δ / 3) := le_max_left _ _
    simp only [α]; linarith
  have hδα : δ / 3 < α := by
    have h1 : δ / 3 ≤ max 0 (δ / 3) := le_max_right _ _
    have h2 : max 0 (δ / 3) < 1 / 3 := max_lt (by norm_num) (by linarith)
    simp only [α]; linarith
  have hα1 : α < 1 / 3 := by
    have h2 : max 0 (δ / 3) < 1 / 3 := max_lt (by norm_num) (by linarith)
    simp only [α]; linarith
  let m : ℕ := max 1 (Nat.ceil (2 / α))
  have hm : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmα : (2 : ℝ) ≤ (m : ℝ) * α := by
    have h1 : 2 / α ≤ (Nat.ceil (2 / α) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / α) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hα0.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hα0)] at h3
  obtain ⟨p, N₁, hp_spec⟩ := exists_prime_between α hα0
  obtain ⟨ε, hε, C_c, hCc, N₂, hclass⟩ :=
    cor_classical_circuit_LB_with_GHZ (δ := δ) (α := α) (c₁ := 1) (c₂ := 4)
      hδ hα0 hδα hα1 (by norm_num) (by norm_num)
  let Bblk : ℝ := Real.sqrt ((2 : ℝ) ^ m) * Real.pi ^ m
  have hBblk_pos : 0 < Bblk := by positivity
  obtain ⟨N₃, hN₃⟩ := eventually_rpow_mul_exp_neg_rpow_le (α / 2) α (1 - 2 * α) (1 / 16) 4
    (by linarith) (by norm_num) (by norm_num)
  let C_q : ℝ := 1 / 2 + (m : ℝ) * Real.pi + 4 * Bblk + 1
  have hCq_pos : 0 < C_q := by positivity
  let N₀ : ℕ := max (max N₁ N₂) (max N₃ (max 1 (Nat.ceil Bblk)))
  refine ⟨p, m, hm, α, C_q, ε, C_c, N₀, hα0, by linarith, hCq_pos, hε, hCc, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hn
  have hn_Bblk : Bblk ≤ (n : ℝ) :=
    (Nat.le_ceil Bblk).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos1
  obtain ⟨hp, hodd, hp4, hplb, hpub⟩ := hp_spec n hn1
  have hp_pos : (0 : ℝ) < (p n : ℝ) := Nat.cast_pos.mpr hp.pos
  -- Bound the block error term: (n / m) * √(2^m) * (π / p n)^m ≤ Bblk * n^(-1)
  have hblk_le : ((n / m : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p n : ℝ)) ^ m) ≤
      Bblk * (n : ℝ) ^ (-(1 : ℝ)) := by
    have hdiv_le : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n m
    have hpow_le : (Real.pi / (p n : ℝ)) ^ m ≤ Real.pi ^ m * (n : ℝ) ^ (-(m : ℝ) * α) := by
      rw [div_pow]
      have hp_pow : (n : ℝ) ^ ((m : ℝ) * α) ≤ (p n : ℝ) ^ m := by
        rw [mul_comm (m : ℝ) α, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hplb m
      have hinv : ((p n : ℝ) ^ m)⁻¹ ≤ ((n : ℝ) ^ ((m : ℝ) * α))⁻¹ :=
        inv_anti₀ (by positivity) hp_pow
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
      rw [← Real.rpow_neg hn_pos.le, neg_mul]
    have hexp_le : (n : ℝ) ^ (1 - (m : ℝ) * α) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    calc ((n / m : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p n : ℝ)) ^ m)
        ≤ (n : ℝ) * (Real.sqrt ((2 : ℝ) ^ m) * (Real.pi ^ m * (n : ℝ) ^ (-(m : ℝ) * α))) :=
          mul_le_mul hdiv_le (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (by positivity) hn_pos.le
      _ = Bblk * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(m : ℝ) * α)) := by
          simp only [Bblk, Real.rpow_one]; ring
      _ = Bblk * (n : ℝ) ^ (1 - (m : ℝ) * α) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ Bblk * (n : ℝ) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hBblk_pos.le
  have hsmall : ((n / m : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p n : ℝ)) ^ m) ≤ 1 := by
    refine hblk_le.trans ?_
    rw [Real.rpow_neg_one]
    exact (mul_inv_le_iff₀ hn_pos).mpr (by linarith)
  have hblk_na : ((n / m : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p n : ℝ)) ^ m ≤
      Bblk * (n : ℝ) ^ (-α) := by
    have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    calc ((n / m : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p n : ℝ)) ^ m
        = ((n / m : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p n : ℝ)) ^ m) := by ring
      _ ≤ Bblk * (n : ℝ) ^ (-(1 : ℝ)) := hblk_le
      _ ≤ Bblk * (n : ℝ) ^ (-α) := mul_le_mul_of_nonneg_left h1 hBblk_pos.le
  have hinv_p : (p n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-α) := by
    rw [Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (by positivity) hplb
  have hexp_term : 2 * Real.sqrt (p n : ℝ) * Real.exp (-(n : ℝ) / (p n : ℝ) ^ 2) ≤
      (n : ℝ) ^ (-α) := by
    have hsqrt_le : Real.sqrt (p n : ℝ) ≤ 2 * (n : ℝ) ^ (α / 2) := by
      have h1 : Real.sqrt (p n : ℝ) ≤ Real.sqrt (4 * (n : ℝ) ^ α) := Real.sqrt_le_sqrt hpub
      have h2 : Real.sqrt (4 * (n : ℝ) ^ α) = 2 * (n : ℝ) ^ (α / 2) := by
        have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
        congr 2; ring
      linarith
    have harg_le : -(n : ℝ) / (p n : ℝ) ^ 2 ≤ -(1 / 16 : ℝ) * (n : ℝ) ^ (1 - 2 * α) := by
      have hp2 : (p n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ (2 * α) := by
        have h1 := pow_le_pow_left₀ hp_pos.le hpub 2
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le] at h1
        have h2 : α * ((2 : ℕ) : ℝ) = 2 * α := by push_cast; ring
        rw [h2] at h1; linarith
      have hdiv : (1 / 16 : ℝ) * (n : ℝ) ^ (1 - 2 * α) ≤ (n : ℝ) / (p n : ℝ) ^ 2 := by
        rw [show (1 / 16 : ℝ) * (n : ℝ) ^ (1 - 2 * α) =
            (n : ℝ) / (16 * (n : ℝ) ^ (2 * α)) by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]; ring]
        exact div_le_div_of_nonneg_left hn_pos.le (by positivity) hp2
      rw [neg_div]; linarith
    calc 2 * Real.sqrt (p n : ℝ) * Real.exp (-(n : ℝ) / (p n : ℝ) ^ 2)
        ≤ 2 * (2 * (n : ℝ) ^ (α / 2)) * Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (1 - 2 * α)) :=
          mul_le_mul (by linarith) (Real.exp_le_exp.mpr harg_le) (Real.exp_pos _).le (by positivity)
      _ = 4 * (n : ℝ) ^ (α / 2) * Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (1 - 2 * α)) := by ring
      _ ≤ (n : ℝ) ^ (-α) := hN₃ n hn3
  refine ⟨hp, hodd, ?_, ?_⟩
  · have hθ : |Real.sin (Real.pi / (p n : ℝ))| < 1 := abs_sin_pi_div_lt_one hp4
    refine ⟨ghzSamplingCircuit n m hm (Real.pi / (p n : ℝ)) hθ,
      ghzSamplingCircuit_depth n m hm _ hθ,
      ghzSamplingCircuit_arityAtMost n m hm _ hθ, ?_⟩
    have hq := thm_Urot_majmod_sampling_explicit (k := n) (m := m) hp hodd hm hsmall
    have h1p : 1 / (2 * (p n : ℝ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
      rw [show (1 : ℝ) / (2 * (p n : ℝ)) = (1 / 2) * (p n : ℝ)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left hinv_p (by norm_num)
    have hmp : (m : ℝ) * Real.pi / (p n : ℝ) ≤ (m : ℝ) * Real.pi * (n : ℝ) ^ (-α) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv_p (by positivity)
    have hCq_eq : C_q * (n : ℝ) ^ (-α) =
        (1 / 2 : ℝ) * (n : ℝ) ^ (-α) + (m : ℝ) * Real.pi * (n : ℝ) ^ (-α) +
        4 * (Bblk * (n : ℝ) ^ (-α)) + (n : ℝ) ^ (-α) := by simp only [C_q]; ring
    linarith [hq, h1p, hmp, hblk_na, hexp_term, hCq_eq]
  · intro ℓ hℓ σ C I hfan hdepth
    exact hclass n hn2 (p n) hp (by simpa using hplb) hpub ℓ hℓ σ C I hfan hdepth

/-! ### Theorem 1.3: Main unconditional separation without advice -/

/-- Theorem 1.3 (`thm:main_introduction`): For each `δ < 1`, there exist:
* a family of explicit Boolean functions `f : (N : ℕ) → (Fin N → Bool) → Bool` (defining the target
  distributions `D N = targetDist (f N)` of the form `(X, f N X)` on `N + 1` bits),
* a family of constant-depth (`≤ 6`), constant-arity (`≤ max 2 m'`) unitary quantum circuits
  `Q : (N : ℕ) → LayeredQuantumCircuit (N + 1)`, and
* constants `c ∈ (0, 1)`, `C_q, ε, C_c > 0`, `N₀ : ℕ`,
such that for all `N ≥ N₀`:
1. Measuring `(Q N)` on `|0^{N + 1}⟩` has TVD at most `1/2 - 1/π + C_q * N ^ (-c)` from `D N`.
2. Every fan-in-2 classical circuit taking `ℓ ≤ N + N ^ δ` uniform random bits and having depth
   `d` with `(2 ^ d) ^ 2 ≤ ε * log N` (i.e. `O(log log N)`) has TVD at least `1/2 - C_c / log N`
   from `D N`. -/
theorem thm_main_introduction {δ : ℝ} (hδ : δ < 1) :
    ∃ (f : (N : ℕ) → (Fin N → Bool) → Bool)
      (Q : (N : ℕ) → LayeredQuantumCircuit (N + 1))
      (m' : ℕ) (c C_q ε C_c : ℝ) (N₀ : ℕ),
      0 < c ∧ c < 1 ∧ 0 < C_q ∧ 0 < ε ∧ 0 < C_c ∧
      (∀ N : ℕ, (Q N).depth ≤ 6 ∧ (Q N).ArityAtMost (max 2 m')) ∧
      ∀ N ≥ N₀,
        tvd ((Q N).measureState (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
            (targetDist (f N)) ≤
          1 / 2 - 1 / Real.pi + C_q * (N : ℝ) ^ (-c) ∧
        (∀ ℓ : ℕ, (ℓ : ℝ) ≤ (N : ℝ) + (N : ℝ) ^ δ →
          ∀ (σ : Cslib.Circuits.Signature) (C : Cslib.Circuits.Circuit σ ℓ (N + 1))
            (I : Cslib.Circuits.Interpretation σ Bool),
            C.FanInAtMost 2 → (((2 ^ C.depth : ℕ) : ℝ) ^ 2 ≤ ε * Real.log (N : ℝ)) →
            (1 / 2 : ℝ) - C_c / Real.log (N : ℝ) ≤
              tvd ((uniformOfFintype (Fin ℓ → Bool)).map (C.eval I))
                (targetDist (f N))) := by
  let α : ℝ := (max 0 (δ / 3) + 1 / 3) / 2
  have hα0 : 0 < α := by
    have : (0 : ℝ) ≤ max 0 (δ / 3) := le_max_left _ _
    simp only [α]; linarith
  have hδα : δ / 3 < α := by
    have h1 : δ / 3 ≤ max 0 (δ / 3) := le_max_right _ _
    have h2 : max 0 (δ / 3) < 1 / 3 := max_lt (by norm_num) (by linarith)
    simp only [α]; linarith
  have hα1 : α < 1 / 3 := by
    have h2 : max 0 (δ / 3) < 1 / 3 := max_lt (by norm_num) (by linarith)
    simp only [α]; linarith
  let m' : ℕ := max 1 (Nat.ceil (2 / α))
  have hm' : 0 < m' := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm'α : (2 : ℝ) ≤ (m' : ℝ) * α := by
    have h1 : 2 / α ≤ (Nat.ceil (2 / α) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / α) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast le_max_right 1 _
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hα0.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hα0)] at h3
  obtain ⟨p, N₁, hp_spec⟩ := exists_prime_between α hα0
  obtain ⟨ε, hε, C_c, hCc, N₂, hclass⟩ :=
    cor_classical_circuit_LB_tree (δ := δ) (α := α) (c₁ := 1) (c₂ := 4)
      hδ hα0 hδα hα1 (by norm_num) (by norm_num)
  let Bblk : ℝ := Real.sqrt ((2 : ℝ) ^ m') * Real.pi ^ m'
  have hBblk_pos : 0 < Bblk := by positivity
  obtain ⟨N₃, hN₃⟩ := eventually_rpow_mul_exp_neg_rpow_le 0 α 1 (1 / 32) 3
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₄, hN₄⟩ := eventually_rpow_mul_exp_neg_rpow_le (α / 2) α (1 - 2 * α) (1 / 256) 6
    (by linarith) (by norm_num) (by norm_num)
  let f : (N : ℕ) → (Fin N → Bool) → Bool := fun N => pmmajmodAny (p N) N
  let Q : (N : ℕ) → LayeredQuantumCircuit (N + 1) := fun N =>
    if hN : N₁ ≤ N then
      have hp4 : 4 ≤ p N := (hp_spec N hN).2.2.1
      have hθ : |Real.sin (Real.pi / (p N : ℝ))| < 1 := abs_sin_pi_div_lt_one hp4
      if hev : N % 2 = 0 then
        castLayeredCircuit (by omega : 2 * (N / 2) + 1 = N + 1)
          (pmSamplingCircuit (N / 2) m' hm' (Real.pi / (p N : ℝ)) hθ)
      else
        castLayeredCircuit (by omega : 2 * (N / 2) + 2 = N + 1)
          (pmOddSamplingCircuit (N / 2) m' hm' (Real.pi / (p N : ℝ)) hθ)
    else
      ⟨[], by simp⟩
  have hQ_props : ∀ N : ℕ, (Q N).depth ≤ 6 ∧ (Q N).ArityAtMost (max 2 m') := by
    intro N
    simp only [Q]
    split_ifs with hN hev
    · refine ⟨?_, castLayeredCircuit_arityAtMost _ _ (pmSamplingCircuit_arityAtMost _ _ _ _ _)⟩
      rw [castLayeredCircuit_depth, pmSamplingCircuit_depth]; omega
    · refine ⟨?_, castLayeredCircuit_arityAtMost _ _ (pmOddSamplingCircuit_arityAtMost _ _ _ _ _)⟩
      rw [castLayeredCircuit_depth, pmOddSamplingCircuit_depth]
    · exact ⟨by simp [LayeredQuantumCircuit.depth_eq], fun L hL => by simp at hL⟩
  let C_q : ℝ := 5 / 2 + (m' : ℝ) * Real.pi + 4 * Bblk + 2
  have hCq_pos : 0 < C_q := by positivity
  let N₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) (max 4 (Nat.ceil Bblk)))
  refine ⟨f, Q, m', α, C_q, ε, C_c, N₀, hα0, by linarith, hCq_pos, hε, hCc, hQ_props,
    fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hN
  have hN4_val : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN
  have hN_Bblk : Bblk ≤ (N : ℝ) :=
    (Nat.le_ceil Bblk).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hp, hodd, hp4, hplb, hpub⟩ := hp_spec N hN1
  have hp_pos : (0 : ℝ) < (p N : ℝ) := Nat.cast_pos.mpr hp.pos
  set m : ℕ := N / 2
  have hm_ge : (N : ℝ) / 4 ≤ (m : ℝ) := by
    have hnat : N ≤ 4 * m := by omega
    have hR : (N : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
  -- Common error bounds for m = N / 2
  have hblk_le : ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p N : ℝ)) ^ m') ≤
      Bblk * (N : ℝ) ^ (-(1 : ℝ)) := by
    have hdiv_le : ((m / m' : ℕ) : ℝ) ≤ (N : ℝ) :=
      (by exact_mod_cast Nat.div_le_self m m' : ((m / m' : ℕ) : ℝ) ≤ (m : ℝ)).trans hm_le
    have hpow_le : (Real.pi / (p N : ℝ)) ^ m' ≤ Real.pi ^ m' * (N : ℝ) ^ (-(m' : ℝ) * α) := by
      rw [div_pow]
      have hp_pow : (N : ℝ) ^ ((m' : ℝ) * α) ≤ (p N : ℝ) ^ m' := by
        rw [mul_comm (m' : ℝ) α, Real.rpow_mul hN_pos.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hplb m'
      have hinv : ((p N : ℝ) ^ m')⁻¹ ≤ ((N : ℝ) ^ ((m' : ℝ) * α))⁻¹ :=
        inv_anti₀ (by positivity) hp_pow
      rw [div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
      rw [← Real.rpow_neg hN_pos.le, neg_mul]
    have hexp_le : (N : ℝ) ^ (1 - (m' : ℝ) * α) ≤ (N : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p N : ℝ)) ^ m')
        ≤ (N : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi ^ m' * (N : ℝ) ^ (-(m' : ℝ) * α))) :=
          mul_le_mul hdiv_le (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (by positivity) hN_pos.le
      _ = Bblk * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(m' : ℝ) * α)) := by
          simp only [Bblk, Real.rpow_one]; ring
      _ = Bblk * (N : ℝ) ^ (1 - (m' : ℝ) * α) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ Bblk * (N : ℝ) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hBblk_pos.le
  have hsmall :
      ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p N : ℝ)) ^ m') ≤ 1 := by
    refine hblk_le.trans ?_
    rw [Real.rpow_neg_one]
    exact (mul_inv_le_iff₀ hN_pos).mpr (by linarith)
  have hblk_na : ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p N : ℝ)) ^ m') ≤
      Bblk * (N : ℝ) ^ (-α) :=
    hblk_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) hBblk_pos.le)
  have hinv_p : (p N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-α) := by
    rw [Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (by positivity) hplb
  have h5p : 5 / (2 * (p N : ℝ)) ≤ (5 / 2 : ℝ) * (N : ℝ) ^ (-α) := by
    rw [show (5 : ℝ) / (2 * (p N : ℝ)) = (5 / 2) * (p N : ℝ)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left hinv_p (by norm_num)
  have hmp : (m' : ℝ) * Real.pi / (p N : ℝ) ≤ (m' : ℝ) * Real.pi * (N : ℝ) ^ (-α) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_p (by positivity)
  have hexp1 : 3 * Real.exp (-(m : ℝ) / 8) ≤ (N : ℝ) ^ (-α) := by
    have h1 := hN₃ N hN3
    rw [Real.rpow_zero, mul_one, Real.rpow_one] at h1
    have harg : -(m : ℝ) / 8 ≤ -(1 / 32 : ℝ) * (N : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)).trans h1
  have hexp2 : 3 * Real.sqrt (p N : ℝ) * Real.exp (-(m : ℝ) / (4 * (p N : ℝ) ^ 2)) ≤
      (N : ℝ) ^ (-α) := by
    have hsqrt_le : Real.sqrt (p N : ℝ) ≤ 2 * (N : ℝ) ^ (α / 2) := by
      have h1 : Real.sqrt (p N : ℝ) ≤ Real.sqrt (4 * (N : ℝ) ^ α) := Real.sqrt_le_sqrt hpub
      have h2 : Real.sqrt (4 * (N : ℝ) ^ α) = 2 * (N : ℝ) ^ (α / 2) := by
        have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
        congr 2; ring
      linarith
    have harg_le : -(m : ℝ) / (4 * (p N : ℝ) ^ 2) ≤ -(1 / 256 : ℝ) * (N : ℝ) ^ (1 - 2 * α) := by
      have hp2 : (p N : ℝ) ^ 2 ≤ 16 * (N : ℝ) ^ (2 * α) := by
        have h1 := pow_le_pow_left₀ hp_pos.le hpub 2
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hN_pos.le] at h1
        have h2 : α * ((2 : ℕ) : ℝ) = 2 * α := by push_cast; ring
        rw [h2] at h1; linarith
      have hdiv : (1 / 256 : ℝ) * (N : ℝ) ^ (1 - 2 * α) ≤ (m : ℝ) / (4 * (p N : ℝ) ^ 2) := by
        calc (1 / 256 : ℝ) * (N : ℝ) ^ (1 - 2 * α)
            = ((N : ℝ) / 4) / (4 * (16 * (N : ℝ) ^ (2 * α))) := by
              rw [Real.rpow_sub hN_pos, Real.rpow_one]; ring
          _ ≤ (m : ℝ) / (4 * (p N : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) hm_ge (by positivity) (by linarith)
      rw [neg_div]; linarith
    calc 3 * Real.sqrt (p N : ℝ) * Real.exp (-(m : ℝ) / (4 * (p N : ℝ) ^ 2))
        ≤ 3 * (2 * (N : ℝ) ^ (α / 2)) * Real.exp (-(1 / 256 : ℝ) * (N : ℝ) ^ (1 - 2 * α)) :=
          mul_le_mul (by linarith) (Real.exp_le_exp.mpr harg_le) (Real.exp_pos _).le (by positivity)
      _ = 6 * (N : ℝ) ^ (α / 2) * Real.exp (-(1 / 256 : ℝ) * (N : ℝ) ^ (1 - 2 * α)) := by ring
      _ ≤ (N : ℝ) ^ (-α) := hN₄ N hN4
  have hCq_eq : C_q * (N : ℝ) ^ (-α) =
      (5 / 2 : ℝ) * (N : ℝ) ^ (-α) + (m' : ℝ) * Real.pi * (N : ℝ) ^ (-α) +
      4 * (Bblk * (N : ℝ) ^ (-α)) + (N : ℝ) ^ (-α) + (N : ℝ) ^ (-α) := by
    simp only [C_q]; ring
  constructor
  · -- Quantum upper bound (even and odd cases)
    by_cases hev : N % 2 = 0
    · have h2m : 2 * m = N := by omega
      have hQ_eq : Q N = castLayeredCircuit (congrArg (· + 1) h2m)
          (pmSamplingCircuit m m' hm' (Real.pi / (p N : ℝ)) (abs_sin_pi_div_lt_one hp4)) := by
        simp only [Q, hN1, hev, ↓reduceDIte, m]
      rw [hQ_eq, castLayeredCircuit_measureState_tvd h2m _ (pmmajmod (p N) (m := m)) (f N)
        (fun x => by
          symm
          have hstep : pmmajmodAny (p N) N (fun i => x ⟨i.1, by omega⟩) =
              if h : N % 2 = 0 then
                pmmajmod (p N) (m := N / 2) (fun i => x ⟨i.1, by omega⟩)
              else
                pmmajmodOdd (p N) (m := N / 2) (fun i => x ⟨i.1, by omega⟩) := by
            cases N with
            | zero => omega
            | succ k' => rfl
          change pmmajmodAny (p N) N (fun i => x ⟨i.1, by omega⟩) = pmmajmod (p N) x
          rw [hstep]; simp only [hev, ↓reduceDIte]; rfl)]
      have hq := (thm_Urot_pmmajmod_sampling (m := m) hm' hp hodd hp4 hsmall).2.2
      have h15 : 1 / (2 * (p N : ℝ)) ≤ 5 / (2 * (p N : ℝ)) := by
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have he1 : 2 * Real.exp (-(m : ℝ) / 8) ≤ 3 * Real.exp (-(m : ℝ) / 8) := by
        linarith [Real.exp_pos (-(m : ℝ) / 8)]
      have he2 : 2 * Real.sqrt (p N : ℝ) * Real.exp (-(m : ℝ) / (4 * (p N : ℝ) ^ 2)) ≤
          3 * Real.sqrt (p N : ℝ) * Real.exp (-(m : ℝ) / (4 * (p N : ℝ) ^ 2)) := by
        have : 0 ≤ Real.sqrt (p N : ℝ) * Real.exp (-(m : ℝ) / (4 * (p N : ℝ) ^ 2)) := by positivity
        linarith
      linarith [hq, h15, h5p, hmp, hblk_na, he1, hexp1, he2, hexp2, hCq_eq]
    · have h2m1 : 2 * m + 1 = N := by omega
      have hQ_eq : Q N = castLayeredCircuit (congrArg (· + 1) h2m1)
          (pmOddSamplingCircuit m m' hm' (Real.pi / (p N : ℝ)) (abs_sin_pi_div_lt_one hp4)) := by
        simp only [Q, hN1, hev, ↓reduceDIte, m]
      rw [hQ_eq, castLayeredCircuit_measureState_tvd h2m1 _ (pmmajmodOdd (p N) (m := m)) (f N)
        (fun x => by
          symm
          have hstep : pmmajmodAny (p N) N (fun i => x ⟨i.1, by omega⟩) =
              if h : N % 2 = 0 then
                pmmajmod (p N) (m := N / 2) (fun i => x ⟨i.1, by omega⟩)
              else
                pmmajmodOdd (p N) (m := N / 2) (fun i => x ⟨i.1, by omega⟩) := by
            cases N with
            | zero => omega
            | succ k' => rfl
          change pmmajmodAny (p N) N (fun i => x ⟨i.1, by omega⟩) = pmmajmodOdd (p N) x
          rw [hstep]; simp only [hev, ↓reduceDIte]; rfl)]
      have hq := (thm_Urot_pmmajmodOdd_sampling (m := m) hm' hp hodd hp4 hsmall).2.2
      linarith [hq, h5p, hmp, hblk_na, hexp1, hexp2, hCq_eq]
  · -- Classical lower bound from Corollary of Theorem 8.1
    intro ℓ hℓ σ C I hfan hdepth
    exact hclass N hN2 (p N) hp (by simpa using hplb) hpub ℓ hℓ σ C I hfan hdepth

/-! ### Corollary 1.4: Direct quantum-to-classical TVD separation -/

/-- Corollary 1.4 (`cor:quantum_classical_TVD`): For each `δ < 1`, there exist a family of
constant-depth (`≤ 6`), constant-arity (`≤ K`) unitary quantum circuits
`Q : (N : ℕ) → LayeredQuantumCircuit (N + 1)` and constants `ε, C > 0`, `N₀ : ℕ` such that for all
`N ≥ N₀`, every `ℓ ≤ N + N ^ δ`, and every fan-in-2 classical circuit `C` of depth `d` with
`(2 ^ d) ^ 2 ≤ ε * log N`, the output distributions of `Q N` on `|0^{N+1}⟩` and `C` on `ℓ` uniform
random bits have TVD at least `1 / π - C / log N`. -/
theorem cor_quantum_classical_TVD {δ : ℝ} (hδ : δ < 1) :
    ∃ (Q : (N : ℕ) → LayeredQuantumCircuit (N + 1)) (K : ℕ) (ε C : ℝ) (N₀ : ℕ),
      0 < ε ∧ 0 < C ∧
      (∀ N : ℕ, (Q N).depth ≤ 6 ∧ (Q N).ArityAtMost K) ∧
      ∀ N ≥ N₀, ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (N : ℝ) + (N : ℝ) ^ δ →
        ∀ (σ : Cslib.Circuits.Signature) (c : Cslib.Circuits.Circuit σ ℓ (N + 1))
          (I : Cslib.Circuits.Interpretation σ Bool),
          c.FanInAtMost 2 → (((2 ^ c.depth : ℕ) : ℝ) ^ 2 ≤ ε * Real.log (N : ℝ)) →
          1 / Real.pi - C / Real.log (N : ℝ) ≤
            tvd ((Q N).measureState (Cslib.Quantum.ket (fun _ => false))
                  (Cslib.Quantum.norm_ket _))
              ((uniformOfFintype (Fin ℓ → Bool)).map (c.eval I)) := by
  obtain ⟨f, Q, m', c, C_q, ε, C_c, N₀, hc0, _, hCq, hε, hCc, hQ_props, hmain⟩ :=
    thm_main_introduction hδ
  let C : ℝ := C_c + C_q / c
  have hC : 0 < C := by positivity
  refine ⟨Q, max 2 m', ε, C, max 2 N₀, hε, hC, hQ_props, fun N hN ℓ hℓ σ circ I hfan hdepth => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨hq, hcl⟩ := hmain N hN0
  have hcl' := hcl ℓ hℓ σ circ I hfan hdepth
  -- Bound C_q * N ^ (-c) ≤ (C_q / c) / log N using log N ≤ N ^ c / c
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ c / c := real_log_le_rpow_div hNpos hc0
  have hq_err : C_q * (N : ℝ) ^ (-c) ≤ (C_q / c) / Real.log (N : ℝ) := by
    rw [Real.rpow_neg hNpos.le, div_div, le_div_iff₀ (by positivity : 0 < c * Real.log (N : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hlog_le hc0.le
    rw [mul_div_cancel₀ _ (ne_of_gt hc0)] at hmul
    have hinv : ((N : ℝ) ^ c)⁻¹ * (c * Real.log (N : ℝ)) ≤ 1 := by
      calc ((N : ℝ) ^ c)⁻¹ * (c * Real.log (N : ℝ))
          ≤ ((N : ℝ) ^ c)⁻¹ * (N : ℝ) ^ c :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hNpos c))
    calc C_q * ((N : ℝ) ^ c)⁻¹ * (c * Real.log (N : ℝ))
        = C_q * (((N : ℝ) ^ c)⁻¹ * (c * Real.log (N : ℝ))) := by ring
      _ ≤ C_q * 1 := mul_le_mul_of_nonneg_left hinv hCq.le
      _ = C_q := mul_one _
  -- Triangle inequality: tvd(class, target) ≤ tvd(class, Q) + tvd(Q, target)
  have htri := dist_triangle
    ((uniformOfFintype (Fin ℓ → Bool)).map (circ.eval I))
    ((Q N).measureState (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
    (targetDist (f N))
  have hsym : tvd ((uniformOfFintype (Fin ℓ → Bool)).map (circ.eval I))
        ((Q N).measureState (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _)) =
      tvd ((Q N).measureState (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
        ((uniformOfFintype (Fin ℓ → Bool)).map (circ.eval I)) :=
    dist_comm _ _
  have hC_split : C / Real.log (N : ℝ) = C_c / Real.log (N : ℝ) + (C_q / c) / Real.log (N : ℝ) := by
    simp only [C]; ring
  linarith [htri, hsym, hq, hcl', hq_err, hC_split]

end

end Papers.arxiv_2301_00995
