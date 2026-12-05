module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adamoudis, K. A. Draziotis, D. Poulakis,
   "Attacking (EC)DSA scheme with ephemeral keys sharing specific bits", arXiv:2307.03979,
   https://arxiv.org/abs/2307.03979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_03979.LatticeBallBound
public import Papers.arxiv_2307_03979.SignatureSchemes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Attack Lattice Construction, Ball Bounds, and LLL Gram–Schmidt Analysis

This module formalizes Section 3 (*Proof of Theorem 1.1*, `main.tex:310-406`) of Adamoudis,
Draziotis, and Poulakis (`arXiv:2307.03979`):

* Binary expansion of `ℓ`-bit ephemeral keys, the repaired Hypothesis (1) (`SharesEdgeBits`),
  and a concrete disproof of the off-by-one literal index range in `main.tex:208-209`
  (`hypothesis_1_literal_counterexample`).
* The attack lattice matrices `J_i` (`attackBasis`), lattices `L_i` (`attackLattice`), target
  vectors `v_i` (`targetVector`), covolume `covolume_attackLattice`, and the forced parameter
  inequality `δ * n ≤ ℓ` (`mul_le_of_shortestVector_hyp`) implied by Hypothesis (2).
* The secret lattice vector `u ∈ L_{i₀}` satisfying inequalities (3.2) and (3.3)
  (`exists_secret_lattice_vector`), and the candidate count upper bounds from Lemma 2.1
  (`attackLattice_ball_ncard_lt`, `attackLattice_ball_ncard_lt_simplified`).
* The true `3/4`-LLL Gram–Schmidt lower bound (`lll_gramSchmidt_sq_lower_bound`,
  `lll_attackBasis_gso_lower_bound`) via `Cslib.Algorithms.LatticeReduction.lll` (the concrete
  7-dimensional counterexample to `main.tex:376` and Equation (3.4) lives in `LLLCounterexample`).
-/

public section

namespace Papers.arxiv_2307_03979

open Cslib.Algorithms.LatticeReduction InnerProductSpace Metric
open scoped Matrix

/-! ## Binary Expansion and Shared Edge Bits -/

/-- The `t`-th binary digit of an `ℓ`-bit natural number `k` in big-endian order
(`t = 0` is the most significant bit `2 ^ (ℓ - 1)`, `t = ℓ - 1` is the least significant bit
`2 ^ 0`), matching `k = ∑_{i=1}^ℓ k_i 2^{ℓ-i}` (`main.tex:201`). -/
@[expose] def bitAt (ℓ k : ℕ) (t : Fin ℓ) : ℕ :=
  (k / 2 ^ (ℓ - 1 - t.val)) % 2

theorem bitAt_le_one (ℓ k : ℕ) (t : Fin ℓ) : bitAt ℓ k t ≤ 1 := by
  unfold bitAt
  omega

/-- Big-endian binary expansion (`main.tex:201`): every `k < 2 ^ ℓ` equals
`∑ t : Fin ℓ, bitAt ℓ k t * 2 ^ (ℓ - 1 - t.val)`. -/
theorem eq_sum_bitAt : ∀ {ℓ k : ℕ}, k < 2 ^ ℓ →
    k = ∑ t : Fin ℓ, bitAt ℓ k t * 2 ^ (ℓ - 1 - t.val)
  | 0, k, hk => by
    simp only [pow_zero, Nat.lt_one_iff] at hk
    simp [hk]
  | ℓ + 1, k, hk => by
    rw [Fin.sum_univ_castSucc]
    have hk2 : k / 2 < 2 ^ ℓ := by
      rw [pow_succ'] at hk
      omega
    have ih := eq_sum_bitAt hk2
    have hcast :
        ∑ t : Fin ℓ, bitAt (ℓ + 1) k t.castSucc * 2 ^ (ℓ + 1 - 1 - t.castSucc.val) =
          2 * ∑ t : Fin ℓ, bitAt ℓ (k / 2) t * 2 ^ (ℓ - 1 - t.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsub : ℓ + 1 - 1 - t.val = (ℓ - 1 - t.val) + 1 := by omega
      simp only [bitAt, Fin.val_castSucc, hsub, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    have hlast :
        bitAt (ℓ + 1) k (Fin.last ℓ) * 2 ^ (ℓ + 1 - 1 - (Fin.last ℓ).val) = k % 2 := by
      simp [bitAt]
    rw [hcast, ← ih, hlast]
    omega

/-- Repaired Hypothesis (1) of Theorem 1.1 (`main.tex:208-209`, correcting the off-by-one MSB
index): all `n + 1` ephemeral keys `k_0, …, k_n` share their `δ - δL` most significant bits
(`t < δ - δL`) and their `δL` least significant bits (`ℓ - δL ≤ t`). -/
@[expose] def SharesEdgeBits {n : ℕ} (ℓ δ δL : ℕ) (k : Fin (n + 1) → ℕ) : Prop :=
  ∀ j₁ j₂ : Fin (n + 1), ∀ t : Fin ℓ,
    (t.val < δ - δL ∨ ℓ - δL ≤ t.val) → bitAt ℓ (k j₁) t = bitAt ℓ (k j₂) t

/-- Constructor characterization for `SharesEdgeBits`. -/
theorem sharesEdgeBits_of_forall {n ℓ δ δL : ℕ} {k : Fin (n + 1) → ℕ}
    (h : ∀ j₁ j₂ : Fin (n + 1), ∀ t : Fin ℓ,
      (t.val < δ - δL ∨ ℓ - δL ≤ t.val) → bitAt ℓ (k j₁) t = bitAt ℓ (k j₂) t) :
    SharesEdgeBits ℓ δ δL k :=
  h

/-- Literal indexing of Hypothesis (1) as printed in `main.tex:208-209` (`k_{0,i+1} = ⋯ = k_{n,i+1}`
for `i = 1, …, δ - δL, ℓ - δL, …, ℓ - 1`), which omits the most significant bit `t = 0`. -/
@[expose] def LiteralSharedBits {n : ℕ} (ℓ δ δL : ℕ) (k : Fin (n + 1) → ℕ) : Prop :=
  ∀ j₁ j₂ : Fin (n + 1), ∀ t : Fin ℓ,
    ((1 ≤ t.val ∧ t.val ≤ δ - δL) ∨ ℓ - δL ≤ t.val) → bitAt ℓ (k j₁) t = bitAt ℓ (k j₂) t

/-- Counterexample showing that the literal Hypothesis (1) index range in `main.tex:208-209` skips
the MSB (`t = 0`) and fails to force `k_1 - k_0 < 2 ^ (ℓ - δ)` (`main.tex:320`): for
`ℓ = 5, δ = 2, δL = 0, q = 29, k = ![1, 18]`, bits `t = 1, 2` agree yet `18 - 1 = 17 ≥ 2 ^ 3`. -/
theorem hypothesis_1_literal_counterexample :
    Nat.Prime 29 ∧ 2 ^ 4 ≤ 29 ∧ 29 < 2 ^ 5 ∧
      (∀ j : Fin 2, 0 < (![1, 18] : Fin 2 → ℕ) j ∧ (![1, 18] : Fin 2 → ℕ) j < 29) ∧
      LiteralSharedBits 5 2 0 ![1, 18] ∧
      ¬ SharesEdgeBits 5 2 0 ![1, 18] ∧
      2 ^ (5 - 2) ≤ (![1, 18] : Fin 2 → ℕ) 1 - (![1, 18] : Fin 2 → ℕ) 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · intro j
    fin_cases j <;> decide
  · intro j₁ j₂ t ht
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases t <;> simp_all [bitAt]
  · intro h
    have h0 := h 0 1 ⟨0, by omega⟩ (Or.inl (by decide))
    norm_num [bitAt] at h0

private theorem mod_pow_eq_of_low_bits_eq {ℓ a b : ℕ} :
    ∀ {d : ℕ}, d ≤ ℓ →
      (∀ t : Fin ℓ, ℓ - d ≤ t.val → bitAt ℓ a t = bitAt ℓ b t) →
      a % 2 ^ d = b % 2 ^ d
  | 0, _, _ => by simp only [pow_zero, Nat.mod_one]
  | d + 1, hd, hbits => by
    have hprev : a % 2 ^ d = b % 2 ^ d :=
      mod_pow_eq_of_low_bits_eq (by omega) fun t ht => hbits t (by omega)
    have hbit : (a / 2 ^ d) % 2 = (b / 2 ^ d) % 2 := by
      have h := hbits ⟨ℓ - (d + 1), by omega⟩ (by dsimp; omega)
      have heq : ℓ - 1 - (ℓ - (d + 1)) = d := by omega
      simpa only [bitAt, heq] using h
    have hdecomp : ∀ x : ℕ, x % 2 ^ (d + 1) = x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2) := by
      intro x
      have h1 : x = 2 ^ d * (x / 2 ^ d) + x % 2 ^ d := (Nat.div_add_mod x (2 ^ d)).symm
      have h2 : x / 2 ^ d = 2 * ((x / 2 ^ d) / 2) + (x / 2 ^ d) % 2 :=
        (Nat.div_add_mod (x / 2 ^ d) 2).symm
      have hlt : x % 2 ^ d < 2 ^ d := Nat.mod_lt x (by positivity)
      have hbit_le : (x / 2 ^ d) % 2 ≤ 1 := by omega
      have hmul_le : 2 ^ d * ((x / 2 ^ d) % 2) ≤ 2 ^ d := by
        simpa using Nat.mul_le_mul_left (2 ^ d) hbit_le
      have hsum_lt : x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2) < 2 ^ (d + 1) := by
        rw [pow_succ]
        omega
      have hmul : x = 2 ^ (d + 1) * ((x / 2 ^ d) / 2) +
          (x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2)) := by
        calc x = 2 ^ d * (2 * ((x / 2 ^ d) / 2) + (x / 2 ^ d) % 2) + x % 2 ^ d := by
              rw [← h2, ← h1]
          _ = 2 ^ (d + 1) * ((x / 2 ^ d) / 2) + (x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2)) := by
              rw [pow_succ]
              ring
      conv_lhs => rw [hmul]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
    rw [hdecomp a, hdecomp b, hprev, hbit]

private theorem div_pow_eq_of_high_bits_eq {ℓ m a b : ℕ} (hm : m ≤ ℓ)
    (ha : a < 2 ^ ℓ) (hb : b < 2 ^ ℓ)
    (hbits : ∀ t : Fin ℓ, t.val < ℓ - m → bitAt ℓ a t = bitAt ℓ b t) :
    a / 2 ^ m = b / 2 ^ m := by
  have ha' : a / 2 ^ m < 2 ^ (ℓ - m) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hm]
    exact ha
  have hb' : b / 2 ^ m < 2 ^ (ℓ - m) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hm]
    exact hb
  rw [eq_sum_bitAt ha', eq_sum_bitAt hb']
  refine Finset.sum_congr rfl fun t _ => ?_
  have hbit : bitAt (ℓ - m) (a / 2 ^ m) t = bitAt (ℓ - m) (b / 2 ^ m) t := by
    have h := hbits ⟨t.val, by omega⟩ t.isLt
    have hexp : m + (ℓ - m - 1 - t.val) = ℓ - 1 - t.val := by omega
    simp only [bitAt, Nat.div_div_eq_div_mul, ← pow_add, hexp]
    exact h
  rw [hbit]

/-- Shared-bit difference factorization (`main.tex:317-321`): if `k_0, …, k_n < 2 ^ ℓ` satisfy
`SharesEdgeBits ℓ δ δL k` with `δL ≤ δ ≤ ℓ`, and `k i₀ ≤ k j`, then
`k j - k i₀ = 2 ^ δL * z'` for some `z' < 2 ^ (ℓ - δ)`. -/
theorem sub_min_ephemeral_factor {n ℓ δ δL : ℕ} {k : Fin (n + 1) → ℕ}
    (hδL : δL ≤ δ) (hδ : δ ≤ ℓ) (hk : ∀ j, k j < 2 ^ ℓ)
    (hbits : SharesEdgeBits ℓ δ δL k) {i₀ j : Fin (n + 1)} (hmin : k i₀ ≤ k j) :
    ∃ z' : ℕ, k j - k i₀ = 2 ^ δL * z' ∧ z' < 2 ^ (ℓ - δ) := by
  have hmod : k j % 2 ^ δL = k i₀ % 2 ^ δL :=
    mod_pow_eq_of_low_bits_eq (by omega) fun t ht => hbits j i₀ t (Or.inr ht)
  have hdvd : 2 ^ δL ∣ k j - k i₀ := by
    have h1 : k j = 2 ^ δL * (k j / 2 ^ δL) + k j % 2 ^ δL := (Nat.div_add_mod _ _).symm
    have h2 : k i₀ = 2 ^ δL * (k i₀ / 2 ^ δL) + k i₀ % 2 ^ δL := (Nat.div_add_mod _ _).symm
    refine ⟨k j / 2 ^ δL - k i₀ / 2 ^ δL, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨z', hz'⟩ := hdvd
  refine ⟨z', hz', ?_⟩
  set M := ℓ - (δ - δL)
  have hM_le : M ≤ ℓ := Nat.sub_le _ _
  have hdiv : k j / 2 ^ M = k i₀ / 2 ^ M :=
    div_pow_eq_of_high_bits_eq hM_le (hk j) (hk i₀) fun t ht => by
      refine hbits j i₀ t (Or.inl ?_)
      omega
  have hdiff_lt : k j - k i₀ < 2 ^ M := by
    have h1 : k j = 2 ^ M * (k j / 2 ^ M) + k j % 2 ^ M := (Nat.div_add_mod _ _).symm
    have h2 : k i₀ = 2 ^ M * (k i₀ / 2 ^ M) + k i₀ % 2 ^ M := (Nat.div_add_mod _ _).symm
    rw [hdiv] at h1
    have hlt : k j % 2 ^ M < 2 ^ M := Nat.mod_lt _ (by positivity)
    omega
  have hM_eq : M = δL + (ℓ - δ) := by omega
  rw [hz', hM_eq, pow_add] at hdiff_lt
  exact lt_of_mul_lt_mul_left hdiff_lt (Nat.zero_le _)

/-! ## Attack Lattice, Covolume, and Forced Parameter Bound -/

/-- The shifted difference coefficient `C_{i,j} = (A_{i.succAbove j} - A_i) * 2^{-δL}` in `ZMod q`
(`main.tex:210-213, 429-432`). Using `Fin.succAbove` matches `A_{j-1} - A_i` for `j ≤ i` and
`A_j - A_i` for `j > i` in 1-based indexing. -/
@[expose] def diffCoeffC {n q : ℕ} (A : Fin (n + 1) → ZMod q) (δL : ℕ)
    (i : Fin (n + 1)) (j : Fin n) : ZMod q :=
  (A (i.succAbove j) - A i) * ((2 : ZMod q) ^ δL)⁻¹

/-- The shifted difference coefficient `D_{i,j} = (B_{i.succAbove j} - B_i) * 2^{-δL}` in `ZMod q`
(`main.tex:324, 429-432`). -/
@[expose] def diffCoeffD {n q : ℕ} (B : Fin (n + 1) → ZMod q) (δL : ℕ)
    (i : Fin (n + 1)) (j : Fin n) : ZMod q :=
  (B (i.succAbove j) - B i) * ((2 : ZMod q) ^ δL)⁻¹

/-- The `(n + 1) × (n + 1)` integer basis matrix `J_i` of the attack lattice `L_i`
(`main.tex:214-217, 343-351, 436-444`), represented as a row vector compatible with
`Cslib.Algorithms.LatticeReduction.lll`. -/
def attackBasis {n : ℕ} (q δ : ℕ) (C : Fin n → ℕ) :
    Vector (Vector ℤ (n + 1)) (n + 1) :=
  Vector.ofFn fun r =>
    if r.val < n then
      Vector.ofFn fun c =>
        if c = r then ((2 ^ (δ + 1) * q : ℕ) : ℤ) else 0
    else
      Vector.ofFn fun c =>
        if hc : c.val < n then
          ((2 ^ (δ + 1) * C ⟨c.val, hc⟩ : ℕ) : ℤ)
        else
          1

theorem rows_attackBasis_castSucc {n : ℕ} (q δ : ℕ) (C : Fin n → ℕ)
    (r : Fin n) (c : Fin (n + 1)) :
    rows (attackBasis q δ C) r.castSucc c =
      if c = r.castSucc then ((2 ^ (δ + 1) * q : ℕ) : ℤ) else 0 := by
  simp [rows_apply, attackBasis, r.isLt]
  rfl

theorem rows_attackBasis_last {n : ℕ} (q δ : ℕ) (C : Fin n → ℕ) (c : Fin (n + 1)) :
    rows (attackBasis q δ C) (Fin.last n) c =
      if hc : c.val < n then ((2 ^ (δ + 1) * C ⟨c.val, hc⟩ : ℕ) : ℤ) else 1 := by
  simp [rows_apply, attackBasis]

/-- The attack lattice `L_i` in `EuclideanSpace ℝ (Fin (n + 1))` spanned over `ℤ` by the rows of
`attackBasis q δ C` (`main.tex:214-217, 341-354`). -/
noncomputable def attackLattice {n : ℕ} (q δ : ℕ) (C : Fin n → ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))) :=
  Submodule.span ℤ (Set.range (realRows (attackBasis q δ C)))

theorem attackLattice_eq_span_realRows {n : ℕ} (q δ : ℕ) (C : Fin n → ℕ) :
    attackLattice q δ C = Submodule.span ℤ (Set.range (realRows (attackBasis q δ C))) := by
  rfl

/-- Integer coordinate vector of the target `v_i = (2^{δ+1} D_1 + 2^ℓ, …, 2^{δ+1} D_n + 2^ℓ, 0)`
(`main.tex:360, 450`). -/
def targetVectorInt {n : ℕ} (ℓ δ : ℕ) (D : Fin n → ℕ) : Vector ℤ (n + 1) :=
  Vector.ofFn fun c =>
    if hc : c.val < n then
      ((2 ^ (δ + 1) * D ⟨c.val, hc⟩ + 2 ^ ℓ : ℕ) : ℤ)
    else
      0

/-- The target vector `v_i` in `EuclideanSpace ℝ (Fin (n + 1))` (`main.tex:360, 450`). -/
noncomputable def targetVector {n : ℕ} (ℓ δ : ℕ) (D : Fin n → ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  intToEuclidean fun c => (targetVectorInt ℓ δ D)[c]

theorem targetVector_eq_ratToEuclidean {n : ℕ} (ℓ δ : ℕ) (D : Fin n → ℕ) :
    targetVector ℓ δ D =
      ratToEuclidean fun c : Fin (n + 1) => ((targetVectorInt ℓ δ D)[c] : ℚ) := by
  rw [targetVector, intToEuclidean_eq_ratToEuclidean]

theorem targetVector_apply_castSucc {n : ℕ} (ℓ δ : ℕ) (D : Fin n → ℕ) (j : Fin n) :
    (targetVector ℓ δ D).ofLp j.castSucc =
      ((2 ^ (δ + 1) * D j + 2 ^ ℓ : ℕ) : ℝ) := by
  simp [targetVector, targetVectorInt, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply,
    j.isLt]

theorem targetVector_apply_last {n : ℕ} (ℓ δ : ℕ) (D : Fin n → ℕ) :
    (targetVector ℓ δ D).ofLp (Fin.last n) = 0 := by
  simp [targetVector, targetVectorInt, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply]

theorem realRows_attackBasis_apply {n : ℕ} (q δ : ℕ) (C : Fin n → ℕ)
    (r c : Fin (n + 1)) :
    (realRows (attackBasis q δ C) r).ofLp c = (rows (attackBasis q δ C) r c : ℝ) := by
  rw [realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean]
  rw [ratToEuclidean_apply]
  norm_cast

/-- Whenever `0 < q`, the rows of `attackBasis q δ C` are `ℝ`-linearly independent. -/
theorem linearIndependent_realRows_attackBasis {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ) :
    LinearIndependent ℝ (realRows (attackBasis q δ C)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlast : g (Fin.last n) = 0 := by
    have hc := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x.ofLp) hg)
      (Fin.last n)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at hc
    rw [Fin.sum_univ_castSucc] at hc
    have hsum0 : ∑ i : Fin n,
        g i.castSucc * (realRows (attackBasis q δ C) i.castSucc).ofLp (Fin.last n) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [realRows_attackBasis_apply, rows_attackBasis_castSucc]
      have hne : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      simp [hne]
    rw [hsum0, zero_add, realRows_attackBasis_apply, rows_attackBasis_last] at hc
    simpa using hc
  intro r
  refine Fin.lastCases hlast (fun j => ?_) r
  have hc := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x.ofLp) hg) j.castSucc
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_zero, Pi.zero_apply] at hc
  rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at hc
  have hsingle :
      ∑ i : Fin n, g i.castSucc * (realRows (attackBasis q δ C) i.castSucc).ofLp j.castSucc =
        g j.castSucc * ((2 ^ (δ + 1) * q : ℕ) : ℝ) := by
    rw [Finset.sum_eq_single j]
    · rw [realRows_attackBasis_apply, rows_attackBasis_castSucc]
      simp
    · intro i _ hij
      rw [realRows_attackBasis_apply, rows_attackBasis_castSucc]
      have hne : j.castSucc ≠ i.castSucc := by
        intro h
        exact hij (Fin.castSucc_injective n h).symm
      simp [hne]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hsingle] at hc
  have hpos : ((2 ^ (δ + 1) * q : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hc).resolve_right hpos

private noncomputable def attackBasisReal {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_realRows_attackBasis (δ := δ) hq C)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

private theorem attackBasisReal_coe {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ) :
    ⇑(attackBasisReal (δ := δ) hq C) = realRows (attackBasis q δ C) := by
  ext r c
  simp [attackBasisReal]

/-- The attack lattice `L_i` is discrete in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem discreteTopology_attackLattice {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ) :
    DiscreteTopology (attackLattice q δ C) := by
  have heq : attackLattice q δ C =
      Submodule.span ℤ (Set.range (attackBasisReal (δ := δ) hq C)) := by
    rw [attackLattice, attackBasisReal_coe]
  rw [heq]
  infer_instance

/-- The attack lattice `L_i` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isZLattice_attackLattice {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ) :
    have : DiscreteTopology (attackLattice q δ C) := discreteTopology_attackLattice (δ := δ) hq C
    IsZLattice ℝ (attackLattice q δ C) := by
  have : DiscreteTopology (attackLattice q δ C) := discreteTopology_attackLattice (δ := δ) hq C
  have heq : attackLattice q δ C =
      Submodule.span ℤ (Set.range (attackBasisReal (δ := δ) hq C)) := by
    rw [attackLattice, attackBasisReal_coe]
  exact ⟨by rw [heq]; exact ZSpan.span_top (attackBasisReal (δ := δ) hq C)⟩

/-- Explicit characterization of elements of `attackLattice q δ C` (`main.tex:353-354`). -/
theorem mem_attackLattice_iff {n q δ : ℕ} (C : Fin n → ℕ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    u ∈ attackLattice q δ C ↔
      ∃ (x : Fin n → ℤ) (y : ℤ),
        (∀ j : Fin n,
          u.ofLp j.castSucc =
            ((2 ^ (δ + 1) : ℕ) : ℝ) * ((q : ℝ) * (x j : ℝ) + (y : ℝ) * (C j : ℝ))) ∧
        u.ofLp (Fin.last n) = (y : ℝ) := by
  constructor
  · intro hu
    rw [attackLattice, span_realRows, Submodule.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    refine ⟨fun j => c j.castSucc, c (Fin.last n), fun j => ?_, ?_⟩
    · rw [intToEuclidean_eq_ratToEuclidean]
      change (ratToEuclidean fun k => ((∑ i, c i • rows (attackBasis q δ C) i) k : ℚ))
        j.castSucc = _
      rw [ratToEuclidean_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc]
      have hsingle :
          ∑ i : Fin n, c i.castSucc * rows (attackBasis q δ C) i.castSucc j.castSucc =
            c j.castSucc * ((2 ^ (δ + 1) * q : ℕ) : ℤ) := by
        rw [Finset.sum_eq_single j]
        · rw [rows_attackBasis_castSucc]
          simp
        · intro i _ hij
          rw [rows_attackBasis_castSucc]
          have hne : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective n h).symm
          simp [hne]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hsingle, rows_attackBasis_last]
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
      push_cast
      ring
    · rw [intToEuclidean_eq_ratToEuclidean]
      change (ratToEuclidean fun k => ((∑ i, c i • rows (attackBasis q δ C) i) k : ℚ))
        (Fin.last n) = _
      rw [ratToEuclidean_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc]
      have h0 : ∑ i : Fin n,
          c i.castSucc * rows (attackBasis q δ C) i.castSucc (Fin.last n) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [rows_attackBasis_castSucc]
        have hne : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
        simp [hne]
      rw [h0, zero_add, rows_attackBasis_last]
      simp
  · rintro ⟨x, y, hx, hy⟩
    let c : Fin (n + 1) → ℤ := Fin.snoc x y
    have hv : u = intToEuclidean (∑ i, c i • rows (attackBasis q δ C) i) := by
      ext k
      rw [intToEuclidean_eq_ratToEuclidean]
      change u.ofLp k =
        (ratToEuclidean fun m => ((∑ i, c i • rows (attackBasis q δ C) i) m : ℚ)) k
      rw [ratToEuclidean_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, c,
        Fin.snoc_castSucc, Fin.snoc_last]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have h0 : ∑ i : Fin n,
            x i * rows (attackBasis q δ C) i.castSucc (Fin.last n) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [rows_attackBasis_castSucc]
          have hne : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
          simp [hne]
        rw [h0, zero_add, rows_attackBasis_last, hy]
        simp
      · have hsingle :
            ∑ i : Fin n, x i * rows (attackBasis q δ C) i.castSucc j.castSucc =
              x j * ((2 ^ (δ + 1) * q : ℕ) : ℤ) := by
          rw [Finset.sum_eq_single j]
          · rw [rows_attackBasis_castSucc]
            simp
          · intro i _ hij
            rw [rows_attackBasis_castSucc]
            have hne : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective n h).symm
            simp [hne]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim
        rw [hsingle, rows_attackBasis_last, hx j]
        simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
        push_cast
        ring
    rw [hv]
    exact mem_span_realRows_of_eq_sum rfl

/-- The covolume (determinant) of `attackLattice q δ C` is `(2 ^ (δ + 1) * q) ^ n`. -/
theorem covolume_attackLattice {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ) :
    have : DiscreteTopology (attackLattice q δ C) := discreteTopology_attackLattice (δ := δ) hq C
    ZLattice.covolume (attackLattice q δ C) = ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
  have : DiscreteTopology (attackLattice q δ C) := discreteTopology_attackLattice (δ := δ) hq C
  let b := attackBasisReal (δ := δ) hq C
  have hb_span : attackLattice q δ C = Submodule.span ℤ (Set.range b) := by
    rw [attackLattice, attackBasisReal_coe]
  have hsq : ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 =
      (Matrix.gram ℝ b).det := ZLattice.covolume_span_sq_eq_det_gram b
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => (b i).ofLp j
  have hgram : Matrix.gram ℝ b = M * Mᵀ := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
  have hlow : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    change (b i).ofLp j = 0
    have hbi : b i = realRows (attackBasis q δ C) i := congrFun (attackBasisReal_coe hq C) i
    rw [hbi, realRows_attackBasis_apply]
    have hi : i.val < n := by
      have := j.isLt
      have : i.val < j.val := hij'
      omega
    have hcast : i = (⟨i.val, hi⟩ : Fin n).castSucc := by ext; rfl
    rw [hcast, rows_attackBasis_castSucc]
    have hne : j ≠ (⟨i.val, hi⟩ : Fin n).castSucc := by
      rw [← hcast]
      exact hij'.ne'
    simp only [hne, ↓reduceIte, Int.cast_zero]
  have hdetM : M.det = ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
    rw [Matrix.det_of_isLowerTriangular M hlow, Fin.prod_univ_castSucc]
    have hprod : ∏ i : Fin n, M i.castSucc i.castSucc = ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
      have hterm : ∀ i : Fin n, M i.castSucc i.castSucc = ((2 ^ (δ + 1) * q : ℕ) : ℝ) := by
        intro i
        change (b i.castSucc).ofLp i.castSucc = _
        have hbi : b i.castSucc = realRows (attackBasis q δ C) i.castSucc :=
          congrFun (attackBasisReal_coe hq C) i.castSucc
        rw [hbi, realRows_attackBasis_apply, rows_attackBasis_castSucc]
        simp
      simp [hterm]
    have hlast : M (Fin.last n) (Fin.last n) = 1 := by
      change (b (Fin.last n)).ofLp (Fin.last n) = 1
      have hbi : b (Fin.last n) = realRows (attackBasis q δ C) (Fin.last n) :=
        congrFun (attackBasisReal_coe hq C) (Fin.last n)
      rw [hbi, realRows_attackBasis_apply, rows_attackBasis_last]
      simp
    rw [hprod, hlast, mul_one]
  have hcov_sq : ZLattice.covolume (attackLattice q δ C) ^ 2 =
      (((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n) ^ 2 := by
    have hdet_eq : (Matrix.gram ℝ b).det = (((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n) ^ 2 := by
      rw [hgram, Matrix.det_mul, Matrix.det_transpose, hdetM, sq]
    simpa only [hb_span] using hsq.trans hdet_eq
  have hcov_pos : 0 < ZLattice.covolume (attackLattice q δ C) := by
    have : IsZLattice ℝ (attackLattice q δ C) := isZLattice_attackLattice (δ := δ) hq C
    exact ZLattice.covolume_pos (attackLattice q δ C) MeasureTheory.volume
  have hrhs_nonneg : 0 ≤ ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by positivity
  change ZLattice.covolume (attackLattice q δ C) = ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n
  nlinarith

/-- The vector `(0, …, 0, q)` always lies in `attackLattice q δ C`. -/
theorem mem_attackLattice_q_last {n q δ : ℕ} (C : Fin n → ℕ) :
    ((q : ℝ) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) ∈ attackLattice q δ C := by
  rw [mem_attackLattice_iff]
  refine ⟨fun j => -(C j : ℤ), (q : ℤ), fun j => ?_, ?_⟩
  · have hne : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, hne, ↓reduceIte, mul_zero, Int.cast_neg, Int.cast_natCast]
    ring
  · simp

/-- The shortest nonzero vector of `attackLattice q δ C` has length at most `q`. -/
theorem minimum_attackLattice_le_q {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ) :
    ZLattice.minimum (attackLattice q δ C) ≤ (q : ℝ) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := (q : ℝ) • EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have hv_mem : v ∈ attackLattice q δ C := mem_attackLattice_q_last C
  have hv_ne : v ≠ 0 := by
    intro h0
    have hc := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x.ofLp) h0)
      (Fin.last n)
    simp [v] at hc
    omega
  have hle := ZLattice.minimum_le_norm hv_mem hv_ne
  have hnorm : ‖v‖ = (q : ℝ) := by
    simp [v, norm_smul]
  rwa [hnorm] at hle

/-- Structural consequence of Hypothesis (2) (`main.tex:214-219`): since `(0, …, 0, q) ∈ L_i` gives
`s(L_i) ≤ q < 2 ^ ℓ`, the shortest-vector hypothesis `(1/2)(2^{δ+1} q)^{n/(n+1)} < s(L_i)`
forces `δ * n ≤ ℓ`. In particular, the polynomial-in-`ℓ` regime `ℓ ≤ δ * n` of Remarks 1.2 and 4.2
occurs only on the boundary `δ * n = ℓ`. -/
theorem mul_le_of_shortestVector_hyp {n ℓ δ q : ℕ} (hq : 0 < q) (hq_lt : q < 2 ^ ℓ)
    (C : Fin n → ℕ)
    (hmin : (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
      ZLattice.minimum (attackLattice q δ C)) :
    δ * n ≤ ℓ := by
  have hlt_q : (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) < (q : ℝ) :=
    lt_of_lt_of_le hmin (minimum_attackLattice_le_q hq C)
  have h2q : ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) < 2 * (q : ℝ) := by linarith
  have hbase_pos : (0 : ℝ) < ((2 ^ (δ + 1) * q : ℕ) : ℝ) := by positivity
  have hpow : (((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))) ^ (n + 1) <
      (2 * (q : ℝ)) ^ (n + 1) :=
    pow_lt_pow_left₀ h2q (by positivity) (Nat.succ_ne_zero n)
  have hlhs : (((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))) ^ (n + 1) =
      ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : (n : ℝ) / (n + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
  rw [hlhs] at hpow
  have hnat_real : ((2 ^ (δ * n) * (2 ^ n * q ^ n) : ℕ) : ℝ) <
      ((2 * q * (2 ^ n * q ^ n) : ℕ) : ℝ) := by
    have h1 : ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n =
        ((2 ^ (δ * n) * (2 ^ n * q ^ n) : ℕ) : ℝ) := by
      push_cast
      rw [pow_add, pow_one, mul_pow, mul_pow, ← pow_mul]
      ring
    have h2 : (2 * (q : ℝ)) ^ (n + 1) = ((2 * q * (2 ^ n * q ^ n) : ℕ) : ℝ) := by
      push_cast
      rw [mul_pow, pow_succ', pow_succ']
      ring
    linarith
  have hnat : 2 ^ (δ * n) * (2 ^ n * q ^ n) < 2 * q * (2 ^ n * q ^ n) := by
    exact_mod_cast hnat_real
  have h2dn_lt : 2 ^ (δ * n) < 2 * q := lt_of_mul_lt_mul_right hnat (Nat.zero_le _)
  have hlt_pow : 2 ^ (δ * n) < 2 ^ (ℓ + 1) := by
    rw [pow_succ']
    omega
  have hlt_exp : δ * n < ℓ + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
  omega

/-- Hypothesis (2) with `1 ≤ n` automatically rules out `q = 2` whenever `C` comes from (EC)DSA
signatures, because in `ZMod 2` every nonzero signature has `A_j = 1`, forcing `C_{i,j} = 0` and
`s(L_i) ≤ 1 < (1/2) * (2^{δ+1} * 2)^{n/(n+1)}`. -/
theorem q_ne_two_of_shortestVector_hyp {n δ δL q : ℕ} (hn : 1 ≤ n)
    (sigs : Fin (n + 1) → Signature q) (i : Fin (n + 1))
    (hmin : (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
      ZLattice.minimum
        (attackLattice q δ fun j =>
          (diffCoeffC (fun m => sigCoeffA (sigs m)) δL i j).val)) :
    q ≠ 2 := by
  intro hq2
  subst hq2
  have hC0 : ∀ j : Fin n,
      (diffCoeffC (fun m => sigCoeffA (sigs m)) δL i j).val = 0 := by
    intro j
    have hA1 : ∀ m : Fin (n + 1), sigCoeffA (sigs m) = (1 : ZMod 2) := fun m =>
      sigCoeffA_eq_one_of_zmod2 (sigs m)
    simp [diffCoeffC, hA1]
  let C : Fin n → ℕ := fun j => (diffCoeffC (fun m => sigCoeffA (sigs m)) δL i j).val
  have he_mem : EuclideanSpace.single (Fin.last n) (1 : ℝ) ∈ attackLattice 2 δ C := by
    rw [mem_attackLattice_iff]
    refine ⟨fun _ => 0, 1, fun j => ?_, ?_⟩
    · have hne : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      simp [hne, C, hC0 j]
    · simp
  have he_ne : EuclideanSpace.single (Fin.last n) (1 : ℝ) ≠ 0 := by
    intro h0
    have hc := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x.ofLp) h0)
      (Fin.last n)
    simp at hc
  have hle1 : ZLattice.minimum (attackLattice 2 δ C) ≤ 1 := by
    have h := ZLattice.minimum_le_norm he_mem he_ne
    simpa using h
  have hlt1 : (1 / 2 : ℝ) * ((2 ^ (δ + 1) * 2 : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) < 1 :=
    lt_of_lt_of_le hmin hle1
  have h2 : ((2 ^ (δ + 1) * 2 : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) < 2 := by linarith
  have hbase_pos : (0 : ℝ) < ((2 ^ (δ + 1) * 2 : ℕ) : ℝ) := by positivity
  have hpow := pow_lt_pow_left₀ h2 (by positivity) (Nat.succ_ne_zero n)
  have hlhs : (((2 ^ (δ + 1) * 2 : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))) ^ (n + 1) =
      ((2 ^ ((δ + 2) * n) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : (n : ℝ) / (n + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
    push_cast
    rw [← pow_succ, pow_mul]
  rw [hlhs] at hpow
  have hnat : 2 ^ ((δ + 2) * n) < 2 ^ (n + 1) := by exact_mod_cast hpow
  have hexp : (δ + 2) * n < n + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hnat
  nlinarith

/-! ## Secret Lattice Vector and Ball Inclusion (Equations 3.2 and 3.3) -/

/-- Existence of the secret lattice vector `u ∈ L_{i₀}` (`main.tex:316-367`, Equations 3.2 and 3.3):
when `k i₀ = min {k_0, …, k_n}` and the ephemeral keys satisfy `SharesEdgeBits ℓ δ δL k`, the
lattice `L_{i₀}` contains an integer vector `uInt` with last coordinate `-a` satisfying
`|u_j - v_j| ≤ 2 ^ ℓ` (strictly `< 2 ^ ℓ` whenever `k i₀ < k (i₀.succAbove j)`) and
`‖intToEuclidean uInt - targetVector ℓ δ D‖ < 2 ^ ℓ * √(n + 1)`. -/
theorem exists_secret_lattice_vector {n ℓ δ δL q a : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hq_lt : q < 2 ^ ℓ)
    (hδL : δL ≤ δ) (hδ : δ ≤ ℓ) (ha_lt : a < q)
    {k : Fin (n + 1) → ℕ} (hk_lt : ∀ j, k j < q)
    (hbits : SharesEdgeBits ℓ δ δL k)
    {A B : Fin (n + 1) → ZMod q}
    (hcong : ∀ j, (k j : ZMod q) + A j * (a : ZMod q) + B j = 0)
    {i₀ : Fin (n + 1)} (hmin : ∀ j, k i₀ ≤ k j) :
    let C : Fin n → ℕ := fun j => (diffCoeffC A δL i₀ j).val
    let D : Fin n → ℕ := fun j => (diffCoeffD B δL i₀ j).val
    ∃ uInt : Fin (n + 1) → ℤ,
      uInt ∈ Submodule.span ℤ (Set.range (rows (attackBasis q δ C))) ∧
      uInt (Fin.last n) = -(a : ℤ) ∧
      (∀ j : Fin n,
        |(intToEuclidean uInt).ofLp j.castSucc - (targetVector ℓ δ D).ofLp j.castSucc| ≤
          (2 : ℝ) ^ ℓ) ∧
      ‖intToEuclidean uInt - targetVector ℓ δ D‖ < (2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ q := hq.two_le
    omega
  have h2pow_ne : ((2 : ZMod q) ^ δL) ≠ 0 := pow_ne_zero δL h2_ne
  intro C D
  have hfactor : ∀ j : Fin n,
      ∃ z' : ℕ, k (i₀.succAbove j) - k i₀ = 2 ^ δL * z' ∧ z' < 2 ^ (ℓ - δ) := fun j =>
    sub_min_ephemeral_factor hδL hδ (fun m => lt_trans (hk_lt m) hq_lt) hbits (hmin _)
  choose z' hz'_eq hz'_lt using hfactor
  have hz'_cong : ∀ j : Fin n,
      (z' j : ZMod q) + diffCoeffC A δL i₀ j * (a : ZMod q) + diffCoeffD B δL i₀ j = 0 := by
    intro j
    have hdiff :
        ((k (i₀.succAbove j) : ZMod q) - (k i₀ : ZMod q)) +
          (A (i₀.succAbove j) - A i₀) * (a : ZMod q) +
          (B (i₀.succAbove j) - B i₀) = 0 := by
      have h1 := hcong (i₀.succAbove j)
      have h0 := hcong i₀
      linear_combination h1 - h0
    have hcast_sub : (k (i₀.succAbove j) : ZMod q) - (k i₀ : ZMod q) =
        ((2 : ZMod q) ^ δL) * (z' j : ZMod q) := by
      rw [← Nat.cast_sub (hmin (i₀.succAbove j)), hz'_eq j]
      push_cast
      rfl
    rw [hcast_sub] at hdiff
    have hmul := congrArg (· * ((2 : ZMod q) ^ δL)⁻¹) hdiff
    simp only [zero_mul, add_mul] at hmul
    have hcancel :
        ((2 : ZMod q) ^ δL) * (z' j : ZMod q) * ((2 : ZMod q) ^ δL)⁻¹ = (z' j : ZMod q) := by
      rw [mul_comm ((2 : ZMod q) ^ δL), mul_assoc, mul_inv_cancel₀ h2pow_ne, mul_one]
    rw [hcancel] at hmul
    have hC : (A (i₀.succAbove j) - A i₀) * (a : ZMod q) * ((2 : ZMod q) ^ δL)⁻¹ =
        diffCoeffC A δL i₀ j * (a : ZMod q) := by
      simp only [diffCoeffC]
      ring
    rw [hC] at hmul
    simpa only [diffCoeffD] using hmul
  have hc_exists : ∀ j : Fin n, ∃ c : ℕ, c * q = z' j + C j * a + D j := by
    intro j
    have hzero : ((z' j + C j * a + D j : ℕ) : ZMod q) = 0 := by
      push_cast
      simp only [C, D, ZMod.natCast_zmod_val]
      exact hz'_cong j
    have hdvd : q ∣ z' j + C j * a + D j := (ZMod.natCast_eq_zero_iff _ q).mp hzero
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c, by linarith⟩
  choose c hc_eq using hc_exists
  let coeffs : Fin (n + 1) → ℤ := Fin.snoc (fun j => (c j : ℤ)) (-(a : ℤ))
  let uInt : Fin (n + 1) → ℤ := ∑ i, coeffs i • rows (attackBasis q δ C) i
  have hu_mem : uInt ∈ Submodule.span ℤ (Set.range (rows (attackBasis q δ C))) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨coeffs, rfl⟩
  have hu_last : uInt (Fin.last n) = -(a : ℤ) := by
    simp only [uInt, Fin.sum_univ_castSucc, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, coeffs, Fin.snoc_castSucc, Fin.snoc_last]
    have h0 : ∑ j : Fin n,
        (c j : ℤ) * rows (attackBasis q δ C) j.castSucc (Fin.last n) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [rows_attackBasis_castSucc]
      have hne : Fin.last n ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp [hne]
    rw [h0, zero_add, rows_attackBasis_last]
    simp
  have hu_castSucc : ∀ j : Fin n,
      uInt j.castSucc = ((2 ^ (δ + 1) : ℕ) : ℤ) * ((z' j : ℤ) + (D j : ℤ)) := by
    intro j
    simp only [uInt, Fin.sum_univ_castSucc, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, coeffs, Fin.snoc_castSucc, Fin.snoc_last]
    have hsingle :
        ∑ i : Fin n, (c i : ℤ) * rows (attackBasis q δ C) i.castSucc j.castSucc =
          (c j : ℤ) * ((2 ^ (δ + 1) * q : ℕ) : ℤ) := by
      rw [Finset.sum_eq_single j]
      · rw [rows_attackBasis_castSucc]
        simp
      · intro i _ hij
        rw [rows_attackBasis_castSucc]
        have hne : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective n h).symm
        simp [hne]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    rw [hsingle, rows_attackBasis_last]
    simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
    have hcz : (c j : ℤ) * (q : ℤ) - (C j : ℤ) * (a : ℤ) = (z' j : ℤ) + (D j : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (hc_eq j)
      push_cast at h
      linarith
    push_cast
    linear_combination ((2 : ℤ) ^ (δ + 1)) * hcz
  have hcoord_le : ∀ j : Fin n,
      |(intToEuclidean uInt).ofLp j.castSucc - (targetVector ℓ δ D).ofLp j.castSucc| ≤
        (2 : ℝ) ^ ℓ := by
    intro j
    have hu_j : (intToEuclidean uInt).ofLp j.castSucc =
        ((2 ^ (δ + 1) : ℕ) : ℝ) * ((z' j : ℝ) + (D j : ℝ)) := by
      rw [intToEuclidean_eq_ratToEuclidean]
      change (ratToEuclidean fun m => (uInt m : ℚ)) j.castSucc = _
      rw [ratToEuclidean_apply, hu_castSucc j]
      push_cast
      ring
    rw [hu_j, targetVector_apply_castSucc]
    have hdiff : ((2 ^ (δ + 1) : ℕ) : ℝ) * ((z' j : ℝ) + (D j : ℝ)) -
        ((2 ^ (δ + 1) * D j + 2 ^ ℓ : ℕ) : ℝ) =
        (2 : ℝ) ^ (δ + 1) * (z' j : ℝ) - (2 : ℝ) ^ ℓ := by
      push_cast
      ring
    rw [hdiff, abs_le]
    have hz_nonneg : (0 : ℝ) ≤ (z' j : ℝ) := Nat.cast_nonneg _
    have hz_le : (z' j : ℝ) ≤ (2 : ℝ) ^ (ℓ - δ) - 1 := by
      have hnat : z' j + 1 ≤ 2 ^ (ℓ - δ) := hz'_lt j
      have hreal : (z' j : ℝ) + 1 ≤ (2 : ℝ) ^ (ℓ - δ) := by exact_mod_cast hnat
      linarith
    have hpow_mul : (2 : ℝ) ^ (δ + 1) * (2 : ℝ) ^ (ℓ - δ) = 2 * (2 : ℝ) ^ ℓ := by
      rw [← pow_add]
      have hexp : δ + 1 + (ℓ - δ) = ℓ + 1 := by omega
      rw [hexp, pow_succ']
    constructor
    · nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (δ + 1)]
    · have hmul : (2 : ℝ) ^ (δ + 1) * (z' j : ℝ) ≤ (2 : ℝ) ^ (δ + 1) * ((2 : ℝ) ^ (ℓ - δ) - 1) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (δ + 1)]
  have hnorm_lt :
      ‖intToEuclidean uInt - targetVector ℓ δ D‖ < (2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ) := by
    have hsq_lt :
        ‖intToEuclidean uInt - targetVector ℓ δ D‖ ^ 2 <
          ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hsum_le :
          ∑ j : Fin n,
              ‖(intToEuclidean uInt - targetVector ℓ δ D).ofLp j.castSucc‖ ^ 2 ≤
            (n : ℝ) * ((2 : ℝ) ^ ℓ) ^ 2 := by
        calc ∑ j : Fin n,
                ‖(intToEuclidean uInt - targetVector ℓ δ D).ofLp j.castSucc‖ ^ 2
            ≤ ∑ _j : Fin n, ((2 : ℝ) ^ ℓ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply]
              nlinarith [abs_le.mp (hcoord_le j)]
          _ = (n : ℝ) * ((2 : ℝ) ^ ℓ) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hlast_lt :
          ‖(intToEuclidean uInt - targetVector ℓ δ D).ofLp (Fin.last n)‖ ^ 2 <
            ((2 : ℝ) ^ ℓ) ^ 2 := by
        have hlast_val :
            (intToEuclidean uInt - targetVector ℓ δ D).ofLp (Fin.last n) = -(a : ℝ) := by
          rw [WithLp.ofLp_sub, Pi.sub_apply, targetVector_apply_last, sub_zero,
            intToEuclidean_eq_ratToEuclidean]
          change (ratToEuclidean fun m => (uInt m : ℚ)) (Fin.last n) = -(a : ℝ)
          rw [ratToEuclidean_apply, hu_last]
          norm_cast
        rw [hlast_val, norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg a)]
        have ha_real : (a : ℝ) < (2 : ℝ) ^ ℓ := by
          exact_mod_cast lt_trans ha_lt hq_lt
        exact pow_lt_pow_left₀ ha_real (Nat.cast_nonneg a) (by norm_num)
      have hrhs_sq : ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)) ^ 2 =
          (n : ℝ) * ((2 : ℝ) ^ ℓ) ^ 2 + ((2 : ℝ) ^ ℓ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      linarith
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ) := by positivity
    nlinarith [norm_nonneg (intToEuclidean uInt - targetVector ℓ δ D)]
  exact ⟨uInt, hu_mem, hu_last, hcoord_le, hnorm_lt⟩

/-! ## Candidate Count Bounds (Section 3, `main.tex:396-399`) -/

/-- Candidate count bound for `B_v(2^ℓ √(n+1)) ∩ L_i` from Lemma 2.1 (`main.tex:396-399`). -/
theorem attackLattice_ball_ncard_lt {n ℓ δ q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (C : Fin n → ℕ)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hmin : (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
      ZLattice.minimum (attackLattice q δ C)) :
    ((closedBall v ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)) ∩
        (attackLattice q δ C : Set (EuclideanSpace ℝ (Fin (n + 1))))).ncard : ℝ) <
      ((2 : ℝ) ^ (ℓ + 2) * Real.sqrt (n + 1 : ℝ) /
        ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) + 1) ^ (n + 1) := by
  have : DiscreteTopology (attackLattice q δ C) := discreteTopology_attackLattice (δ := δ) hq C
  have : IsZLattice ℝ (attackLattice q δ C) := isZLattice_attackLattice (δ := δ) hq C
  have hL : attackLattice q δ C ≠ ⊥ := lattice_ne_bot_of_isZLattice _
  set R : ℝ := (2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)
  have hR : 0 < R := by positivity
  have h1 := lemma_2_1 hn (attackLattice q δ C) hL v hR
  have hdenom_pos :
      (0 : ℝ) < (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) := by
    positivity
  have hdiv : 2 * R / ZLattice.minimum (attackLattice q δ C) <
      2 * R / ((1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))) :=
    div_lt_div_of_pos_left (by positivity) hdenom_pos hmin
  have hsimp :
      2 * R / ((1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))) =
        (2 : ℝ) ^ (ℓ + 2) * Real.sqrt (n + 1 : ℝ) /
          ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) := by
    simp only [R, pow_add]
    ring
  rw [hsimp] at hdiv
  have hpow : (2 * R / ZLattice.minimum (attackLattice q δ C) + 1) ^ (n + 1) <
      ((2 : ℝ) ^ (ℓ + 2) * Real.sqrt (n + 1 : ℝ) /
        ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) + 1) ^ (n + 1) := by
    refine pow_lt_pow_left₀ (by linarith) ?_ (Nat.succ_ne_zero n)
    have hmin_pos : 0 < ZLattice.minimum (attackLattice q δ C) := ZLattice.minimum_pos hL
    positivity
  exact lt_trans h1 hpow

/-- Simplified candidate count bound matching the second term of Theorem 1.1 (`main.tex:222-223`):
under `2 ^ (ℓ - 1) ≤ q < 2 ^ ℓ` and Hypothesis (2),
`|B_v(2^ℓ √(n+1)) ∩ L_i| < 8 * 2^{ℓ - δn + 3n} * (n + 1)^{(n+1)/2}`. -/
theorem attackLattice_ball_ncard_lt_simplified {n ℓ δ q : ℕ} (hn : 1 ≤ n)
    (hq_ge : 2 ^ (ℓ - 1) ≤ q) (hq_lt : q < 2 ^ ℓ) (C : Fin n → ℕ)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hmin : (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
      ZLattice.minimum (attackLattice q δ C)) :
    ((closedBall v ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)) ∩
        (attackLattice q δ C : Set (EuclideanSpace ℝ (Fin (n + 1))))).ncard : ℝ) <
      8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
  have hℓ : 1 ≤ ℓ := by
    by_contra h
    have h0 : ℓ = 0 := by omega
    subst h0
    simp at hq_ge hq_lt
    omega
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have hδn_le : δ * n ≤ ℓ := mul_le_of_shortestVector_hyp hq_pos hq_lt C hmin
  have hbase := attackLattice_ball_ncard_lt (ℓ := ℓ) hn hq_pos C v hmin
  set X : ℝ := (2 : ℝ) ^ (ℓ + 2) * Real.sqrt (n + 1 : ℝ) /
    ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))
  have hX_pos : 0 < X := by positivity
  have hdenom_pow :
      (((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))) ^ (n + 1) =
        ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : (n : ℝ) / (n + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
  have hsqrt_pow : Real.sqrt (n + 1 : ℝ) ^ (n + 1) =
      (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hX_pow : X ^ (n + 1) =
      (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
        ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
    simp only [X, div_pow, mul_pow, ← pow_mul, hdenom_pow, hsqrt_pow]
  have hX_gt_one : 1 < X := by
    by_contra hle
    push Not at hle
    have hpow_le : X ^ (n + 1) ≤ 1 := pow_le_one₀ hX_pos.le hle
    have hq_real : (q : ℝ) < (2 : ℝ) ^ ℓ := by exact_mod_cast hq_lt
    have h1 : ((2 ^ (δ + 1) * q : ℕ) : ℝ) < (2 : ℝ) ^ (δ + 1 + ℓ) := by
      push_cast
      rw [pow_add (2 : ℝ) (δ + 1) ℓ]
      exact mul_lt_mul_of_pos_left hq_real (pow_pos (by norm_num : (0 : ℝ) < 2) (δ + 1))
    have hden_lt : ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n < (2 : ℝ) ^ ((δ + 1 + ℓ) * n) := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ h1 (by positivity) (by omega)
    have hnum_ge : (2 : ℝ) ^ ((δ + 1 + ℓ) * n) ≤
        (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      have hexp : (δ + 1 + ℓ) * n ≤ (ℓ + 2) * (n + 1) := by nlinarith
      have h1' : (2 : ℝ) ^ ((δ + 1 + ℓ) * n) ≤ (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) :=
        pow_le_pow_right₀ (by norm_num) hexp
      have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ((ℓ + 2) * (n + 1))]
    have hgt1 : 1 < X ^ (n + 1) := by
      rw [hX_pow, one_lt_div (by positivity)]
      exact lt_of_lt_of_le hden_lt hnum_ge
    linarith
  have hadd_le : (X + 1) ^ (n + 1) ≤ (2 * X) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (n + 1)
  have hq_ge_real : (2 : ℝ) ^ (ℓ - 1) ≤ (q : ℝ) := by exact_mod_cast hq_ge
  have hden_ge : (2 : ℝ) ^ ((δ + ℓ) * n) ≤ ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ (δ + ℓ) ≤ ((2 ^ (δ + 1) * q : ℕ) : ℝ) := by
      push_cast
      have hsplit : (2 : ℝ) ^ (δ + ℓ) = (2 : ℝ) ^ (δ + 1) * (2 : ℝ) ^ (ℓ - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hq_ge_real (by positivity)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 n
  have h2X_le : (2 * X) ^ (n + 1) ≤
      8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    rw [mul_pow, hX_pow]
    have hnum_eq :
        (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ ((ℓ + 2) * (n + 1)) *
          (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n) =
        8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) *
          (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
      have hexp : n + 1 + (ℓ + 2) * (n + 1) = 3 + (ℓ - δ * n + 3 * n) + (δ + ℓ) * n := by
        have hsub : (ℓ - δ * n) + δ * n = ℓ := Nat.sub_add_cancel hδn_le
        linarith [Nat.mul_add ℓ n 1, Nat.add_mul δ ℓ n]
      have hpow : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) =
          8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) := by
        rw [← pow_add, hexp, pow_add, pow_add]
        norm_num
      calc (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ ((ℓ + 2) * (n + 1)) *
              (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n)
          = ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((ℓ + 2) * (n + 1))) *
              (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
            ring
        _ = 8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) *
              (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
            rw [hpow]
    rw [hnum_eq, div_le_iff₀ (by positivity)]
    have hcoeff_nonneg :
        0 ≤ 8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      positivity
    calc 8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) *
            (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
        = (8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            (2 : ℝ) ^ ((δ + ℓ) * n) := by ring
      _ ≤ (8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hden_ge hcoeff_nonneg
  exact lt_of_lt_of_le hbase (le_trans hadd_le h2X_le)

/-! ## True `3/4`-LLL Gram–Schmidt Lower Bound and Refutation of Line 376 / Eq. (3.4) -/

/-- True Gram–Schmidt lower bound for any `3/4`-LLL-reduced basis (`main.tex:374-381`, repairing
the missing `2^j` exponential decay): `s(L)^2 ≤ 2^j * ‖b_j*‖^2`. -/
theorem lll_gramSchmidt_sq_lower_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin d → E} (hb : IsReduced (3 / 4) b)
    (hli : LinearIndependent ℝ b) (j : Fin d) :
    ZLattice.minimum (Submodule.span ℤ (Set.range b)) ^ 2 ≤
      (2 : ℝ) ^ (j : ℕ) * ‖gramSchmidt ℝ b j‖ ^ 2 := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  let i0 : Fin d := ⟨0, hd⟩
  have hb0_mem : b i0 ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.subset_span (Set.mem_range_self i0)
  have hb0_ne : b i0 ≠ 0 := hli.ne_zero i0
  have hmin_le : ZLattice.minimum (Submodule.span ℤ (Set.range b)) ≤ ‖b i0‖ :=
    ZLattice.minimum_le_norm hb0_mem hb0_ne
  have hgs0 : gramSchmidt ℝ b i0 = b i0 := by
    rw [gramSchmidt_def]
    have hempty : Finset.Iio i0 = ∅ := by
      ext x
      simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
      exact Nat.zero_le x.val
    simp [hempty]
  have hchain := hb.norm_sq_gramSchmidt_chain (by norm_num : (1 / 4 : ℝ) < 3 / 4) i0 j.val
    (by simp [i0, j.isLt])
  have hratio : (4 : ℝ) / (4 * (3 / 4) - 1) = 2 := by norm_num
  have hfin : (⟨(i0 : ℕ) + j.val, by simp [i0, j.isLt]⟩ : Fin d) = j := by
    ext
    simp [i0]
  rw [hratio, hfin, hgs0] at hchain
  have hmin_nonneg : 0 ≤ ZLattice.minimum (Submodule.span ℤ (Set.range b)) :=
    ZLattice.minimum_nonneg _
  calc ZLattice.minimum (Submodule.span ℤ (Set.range b)) ^ 2
      ≤ ‖b i0‖ ^ 2 := pow_le_pow_left₀ hmin_nonneg hmin_le 2
    _ ≤ (2 : ℝ) ^ (j : ℕ) * ‖gramSchmidt ℝ b j‖ ^ 2 := hchain

/-- Unconditional Gram–Schmidt lower bound for the `3/4`-LLL-reduced basis of `attackBasis q δ C`
under Hypothesis (2). -/
theorem lll_attackBasis_gso_lower_bound {n q δ : ℕ} (hq : 0 < q) (C : Fin n → ℕ)
    (hmin : (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
      ZLattice.minimum (attackLattice q δ C))
    (j : Fin (n + 1)) :
    (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) /
        Real.sqrt ((2 : ℝ) ^ (j : ℕ)) <
      ‖gramSchmidt ℝ (realRows (lll (attackBasis q δ C))) j‖ := by
  have hli0 := linearIndependent_realRows_attackBasis (δ := δ) hq C
  have ⟨hred, hli⟩ := isReduced_lll (attackBasis q δ C) hli0
  have hspan : Submodule.span ℤ (Set.range (realRows (lll (attackBasis q δ C)))) =
      attackLattice q δ C := by
    rw [attackLattice, span_realRows, span_realRows, span_lll]
  have hsq := lll_gramSchmidt_sq_lower_bound hred hli j
  rw [hspan] at hsq
  have hgs_nonneg : 0 ≤ ‖gramSchmidt ℝ (realRows (lll (attackBasis q δ C))) j‖ := norm_nonneg _
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := by positivity
  rw [div_lt_iff₀ hsqrt_pos]
  have h1 : ZLattice.minimum (attackLattice q δ C) ≤
      Real.sqrt ((2 : ℝ) ^ (j : ℕ)) * ‖gramSchmidt ℝ (realRows (lll (attackBasis q δ C))) j‖ := by
    have hsq' : ZLattice.minimum (attackLattice q δ C) ^ 2 ≤
        (Real.sqrt ((2 : ℝ) ^ (j : ℕ)) *
          ‖gramSchmidt ℝ (realRows (lll (attackBasis q δ C))) j‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq
    nlinarith [mul_nonneg hsqrt_pos.le hgs_nonneg]
  linarith

end Papers.arxiv_2307_03979
