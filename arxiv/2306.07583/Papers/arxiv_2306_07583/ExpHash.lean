module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Fleischhacker, Kasper Green Larsen,
   Maciej Obremski, Mark Simkin, "Invertible Bloom Lookup Tables with Less Memory and
   Randomness", arXiv:2306.07583, https://arxiv.org/abs/2306.07583, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2024.54. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Density
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Hash Collision Bound (Section 4.2, Lemma 4)

This module formalizes the exponential hash function `g_a(x) = a ^ x mod q` and Lemma 4
(`lem:helpful`, `main.tex:513-536`) of Fleischhacker, Larsen, Obremski, and Simkin
(`arXiv:2306.07583`), including compiling counterexamples to the two omitted side conditions in
the literal statement of Lemma 4 and the repaired theorem.

## Main definitions

* `Papers.arxiv_2306_07583.expHash`: exponential hash function `g_a(x) = a ^ x mod q` on `ℤ`.

## Main results

* `Papers.arxiv_2306_07583.lemma_helpful_counterexample_single` and
  `lemma_helpful_counterexample_repeated`: counterexamples showing why the literal statement of
  Lemma 4 (`lem:helpful`, `main.tex:513-519`) requires both pairwise distinct keys and excluding
  the single positive-key case `ℓ = 1, σ = ![1]`.
* `Papers.arxiv_2306_07583.prob_expHash_sum_eq_le`: repaired Lemma 4 (`lem:helpful`), bounding
  the collision probability by `(2 * ℓ * p + 1) / q`.
-/

public section

namespace Papers.arxiv_2306_07583

open Finset Polynomial
open scoped BigOperators

/-- The exponential hash function `g_a(x) = a ^ x mod q` for `a ∈ (ZMod q)ˣ` and `x ∈ ℤ`
(`main.tex:473, 529-531`). -/
def expHash (q : ℕ) (a : (ZMod q)ˣ) (x : ℤ) : ZMod q :=
  ((a ^ x : (ZMod q)ˣ) : ZMod q)

private lemma expHash_add (q : ℕ) (a : (ZMod q)ˣ) (x y : ℤ) :
    expHash q a (x + y) = expHash q a x * expHash q a y := by
  simp [expHash, zpow_add]

private lemma expHash_natCast (q : ℕ) (a : (ZMod q)ˣ) (n : ℕ) :
    expHash q a (n : ℤ) = (a : ZMod q) ^ n := by
  simp [expHash]

/-- **Counterexample 1 to the literal statement of Lemma 4 (`lem:helpful`, `main.tex:513-519`)**:
for `ℓ = 1`, `k = ![0]`, `σ = ![1]` (with `p = 2, q = 7`), the identity
`g_a(∑ σ_i k_i) = ∑ σ_i g_a(k_i)` holds for every `a ∈ (ZMod q)ˣ` (probability `1`),
strictly exceeding `(2 * ℓ * p + 1) / q = 5 / 7`. -/
theorem lemma_helpful_counterexample_single :
    ∃ (p q ℓ : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime) (k : Fin ℓ → ZMod p)
      (σ : Fin ℓ → ℤ),
      p < q ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (2 * (ℓ : ℝ) * (p : ℝ) + 1) / (q : ℝ) <
        (Finset.dens {a : (ZMod q)ˣ |
          expHash q a (∑ i : Fin ℓ, σ i * ((k i).val : ℤ)) =
            ∑ i : Fin ℓ, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)} : ℝ) := by
  classical
  have hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hq : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨2, 7, 1, hp, hq, fun _ => 0, fun _ => 1, by omega, fun _ => Or.inl rfl, ?_⟩
  have hall :
      (Finset.univ.filter fun a : (ZMod 7)ˣ =>
        expHash 7 a (∑ _i : Fin 1, (1 : ℤ) * (((0 : ZMod 2).val : ℤ))) =
          ∑ _i : Fin 1, ((1 : ℤ) : ZMod 7) * expHash 7 a (((0 : ZMod 2).val : ℤ))) =
        Finset.univ := by
    ext a
    simp
  rw [hall, Finset.dens_univ]
  norm_num

/-- **Counterexample 2 to the literal statement of Lemma 4 (`lem:helpful`, `main.tex:513-519`)**:
even for `ℓ = 3 ≥ 2`, allowing repeated keys (`k = ![0, 0, 1]`, `σ = ![1, -1, 1]`, `p = 2, q = 17`)
causes `k_0` and `k_1` to cancel, making the identity hold for every `a ∈ (ZMod q)ˣ`
(probability `1 > 13 / 17`). -/
theorem lemma_helpful_counterexample_repeated :
    ∃ (p q ℓ : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime) (k : Fin ℓ → ZMod p)
      (σ : Fin ℓ → ℤ),
      2 ≤ ℓ ∧ p < q ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (2 * (ℓ : ℝ) * (p : ℝ) + 1) / (q : ℝ) <
        (Finset.dens {a : (ZMod q)ˣ |
          expHash q a (∑ i : Fin ℓ, σ i * ((k i).val : ℤ)) =
            ∑ i : Fin ℓ, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)} : ℝ) := by
  classical
  have hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hq : Fact (Nat.Prime 17) := ⟨by decide⟩
  let k : Fin 3 → ZMod 2 := ![0, 0, 1]
  let σ : Fin 3 → ℤ := ![1, -1, 1]
  refine ⟨2, 17, 3, hp, hq, k, σ, by omega, by omega,
    fun i => by fin_cases i <;> simp [σ], ?_⟩
  have hall :
      (Finset.univ.filter fun a : (ZMod 17)ˣ =>
        expHash 17 a (∑ i : Fin 3, σ i * ((k i).val : ℤ)) =
          ∑ i : Fin 3, (σ i : ZMod 17) * expHash 17 a ((k i).val : ℤ)) =
        Finset.univ := by
    ext a
    simp [Fin.sum_univ_three, k, σ]
  rw [hall, Finset.dens_univ]
  norm_num

/-- **Repaired Lemma 4 (`lem:helpful`, `main.tex:513-536`)**:
for primes `p < q`, pairwise distinct keys `k : Fin ℓ → ZMod p`, and signs `σ i ∈ {1, -1}`
excluding the tautological single positive-key case `ℓ = 1 ∧ σ = fun _ => 1`, the probability
over uniform `a ∈ (ZMod q)ˣ` that `g_a(∑ σ_i k_i) = ∑ σ_i g_a(k_i)` is at most
`(2 * ℓ * p + 1) / q`. -/
theorem prob_expHash_sum_eq_le {p q ℓ : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p < q)
    {k : Fin ℓ → ZMod p} (hk : Function.Injective k)
    {σ : Fin ℓ → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hne1 : ℓ ≠ 1 ∨ ∃ i : Fin ℓ, σ i ≠ 1) :
    (Finset.dens {a : (ZMod q)ˣ |
      expHash q a (∑ i : Fin ℓ, σ i * ((k i).val : ℤ)) =
        ∑ i : Fin ℓ, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)} : ℝ) ≤
      (2 * (ℓ : ℝ) * (p : ℝ) + 1) / (q : ℝ) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq3 : 3 ≤ q := by omega
  -- Case 0: `ℓ = 0`, where LHS is `a^0 = 1 ≠ 0 = RHS`.
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · have hempty :
        (Finset.univ.filter fun a : (ZMod q)ˣ =>
          expHash q a (∑ i : Fin 0, σ i * ((k i).val : ℤ)) =
            ∑ i : Fin 0, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)) = ∅ := by
      ext a
      simp [expHash]
    rw [hempty, Finset.dens_empty, NNRat.cast_zero]
    positivity
  -- Case `ℓ ≥ 1`: clear negative powers by `a ^ (ℓ * p)`, then factor out `X ^ M`.
  set S : ℤ := ∑ i : Fin ℓ, σ i * ((k i).val : ℤ)
  have hS_bounds :
      -((ℓ * (p - 1) : ℕ) : ℤ) ≤ S ∧ S ≤ ((ℓ * (p - 1) : ℕ) : ℤ) := by
    have hterm_lo (i : Fin ℓ) : -((p - 1 : ℕ) : ℤ) ≤ σ i * ((k i).val : ℤ) := by
      have hlt : (k i).val < p := ZMod.val_lt (k i)
      rcases hσ i with h | h <;> rw [h] <;> omega
    have hterm_hi (i : Fin ℓ) : σ i * ((k i).val : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by
      have hlt : (k i).val < p := ZMod.val_lt (k i)
      rcases hσ i with h | h <;> rw [h] <;> omega
    constructor
    · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_lo i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast
      linarith
    · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_hi i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast
      linarith
  have hL_ge : (ℓ : ℤ) ≤ ((ℓ * p : ℕ) : ℤ) + S := by
    have hp1 : ((ℓ * p : ℕ) : ℤ) - ((ℓ * (p - 1) : ℕ) : ℤ) = (ℓ : ℤ) := by
      have : ℓ * p = ℓ * (p - 1) + ℓ := by
        calc ℓ * p = ℓ * ((p - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = ℓ * (p - 1) + ℓ := by ring
      omega
    linarith [hS_bounds.1]
  set L : ℕ := Int.toNat (((ℓ * p : ℕ) : ℤ) + S)
  have hL_cast : (L : ℤ) = ((ℓ * p : ℕ) : ℤ) + S := Int.toNat_of_nonneg (by omega)
  have hL_lo : ℓ ≤ L := by omega
  have hL_hi : L ≤ ℓ * p + ℓ * (p - 1) := by omega
  set M : ℕ := min L (ℓ * p)
  have hM_le_L : M ≤ L := min_le_left _ _
  have hM_le_lp : M ≤ ℓ * p := min_le_right _ _
  have hM_ge : ℓ ≤ M := by
    refine le_min hL_lo ?_
    exact Nat.le_mul_of_pos_right ℓ (by omega)
  let P : (ZMod q)[X] :=
    X ^ L - ∑ i : Fin ℓ, C (σ i : ZMod q) * X ^ (ℓ * p + (k i).val)
  let Q : (ZMod q)[X] :=
    X ^ (L - M) - ∑ i : Fin ℓ, C (σ i : ZMod q) * X ^ (ℓ * p + (k i).val - M)
  have hXM_Q : X ^ M * Q = P := by
    dsimp only [P, Q]
    rw [mul_sub, ← pow_add, Nat.add_sub_of_le hM_le_L, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (hM_le_lp.trans (Nat.le_add_right _ _))]
  -- Show `P ≠ 0`, hence `Q ≠ 0`.
  have hP_ne : P ≠ 0 := by
    have hcoeff_finset (s : Finset (Fin ℓ)) (d : ℕ) :
        (∑ i ∈ s, C (σ i : ZMod q) * (X : (ZMod q)[X]) ^ (ℓ * p + (k i).val)).coeff d =
        ∑ i ∈ s, if d = ℓ * p + (k i).val then (σ i : ZMod q) else 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow, ih]
    have hcoeff_sum (d : ℕ) := hcoeff_finset Finset.univ d
    have hinj_exp : Function.Injective (fun i : Fin ℓ => ℓ * p + (k i).val) := by
      intro i₁ i₂ hEq
      dsimp only at hEq
      have hval : (k i₁).val = (k i₂).val := by omega
      exact hk (ZMod.val_injective p hval)
    by_cases hℓ1 : ℓ = 1
    · rcases hne1 with hne | ⟨i₀, hi₀⟩
      · exact absurd hℓ1 hne
      · have hσ0 : σ i₀ = -1 := by
          rcases hσ i₀ with h | h <;> [exact absurd h hi₀; exact h]
        have hsing : (Finset.univ : Finset (Fin ℓ)) = {i₀} := by
          ext i; simp only [mem_univ, mem_singleton, true_iff]; exact Fin.ext (by omega)
        have hS_eq : S = -((k i₀).val : ℤ) := by
          simp only [S, hsing, Finset.sum_singleton, hσ0, neg_one_mul]
        have hL_eq : L = p - (k i₀).val := by
          have h1 : ℓ * p = p := by rw [hℓ1, one_mul]
          have hlt : (k i₀).val < p := ZMod.val_lt (k i₀)
          omega
        intro hP0
        have hc := congrArg (fun f : (ZMod q)[X] => f.coeff (ℓ * p + (k i₀).val)) hP0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_zero, hsing,
          Finset.sum_singleton, Polynomial.coeff_C_mul_X_pow, ↓reduceIte, hσ0, Int.cast_neg,
          Int.cast_one, sub_neg_eq_add] at hc
        by_cases hk0 : (k i₀).val = 0
        · have heqL : ℓ * p + (k i₀).val = L := by rw [hL_eq, hℓ1, one_mul, hk0]; omega
          simp only [heqL, ↓reduceIte] at hc
          have h2zero : ((2 : ℕ) : ZMod q) = 0 := by simpa [one_add_one_eq_two] using hc
          have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
          have hle2 : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
          omega
        · have hneL : ℓ * p + (k i₀).val ≠ L := by rw [hL_eq, hℓ1, one_mul]; omega
          simp only [hneL, ↓reduceIte, zero_add] at hc
          exact one_ne_zero hc
    · have hℓ2 : 2 ≤ ℓ := by omega
      let i0 : Fin ℓ := ⟨0, by omega⟩
      let i1 : Fin ℓ := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1]
      obtain ⟨j, hj⟩ : ∃ j : Fin ℓ, ℓ * p + (k j).val ≠ L := by
        by_cases h0 : ℓ * p + (k i0).val = L
        · refine ⟨i1, fun h1 => hi01 (hinj_exp (h0.trans h1.symm))⟩
        · exact ⟨i0, h0⟩
      intro hP0
      have hc := congrArg (fun f : (ZMod q)[X] => f.coeff (ℓ * p + (k j).val)) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hj, ↓reduceIte, hcoeff_sum,
        Polynomial.coeff_zero, zero_sub, neg_eq_zero] at hc
      have hsum_j :
          (∑ i : Fin ℓ,
            if ℓ * p + (k j).val = ℓ * p + (k i).val then (σ i : ZMod q) else 0) =
          (σ j : ZMod q) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne_val : (k j).val ≠ (k i).val :=
            fun h => hij (hk (ZMod.val_injective p h.symm))
          simp [hne_val]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum_j] at hc
      rcases hσ j with h | h
      · rw [h, Int.cast_one] at hc; exact one_ne_zero hc
      · rw [h, Int.cast_neg, Int.cast_one, neg_eq_zero] at hc; exact one_ne_zero hc
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero] at hXM_Q
    exact hP_ne hXM_Q.symm
  -- Degree bound: `Q.natDegree ≤ 2 * ℓ * (p - 1)`.
  have hQ_deg : Q.natDegree ≤ 2 * ℓ * (p - 1) := by
    have hdeg1 : (X ^ (L - M) : (ZMod q)[X]).natDegree ≤ 2 * ℓ * (p - 1) := by
      rw [Polynomial.natDegree_X_pow]
      by_cases hle : L ≤ ℓ * p
      · have : M = L := min_eq_left hle
        omega
      · have : M = ℓ * p := min_eq_right (le_of_not_ge hle)
        have hle2 : ℓ * (p - 1) ≤ 2 * ℓ * (p - 1) := by nlinarith
        omega
    have hdeg2 :
        (∑ i : Fin ℓ, C (σ i : ZMod q) *
          (X : (ZMod q)[X]) ^ (ℓ * p + (k i).val - M)).natDegree ≤
        2 * ℓ * (p - 1) := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have hki : (k i).val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt (k i))
      have hlp_sub : ℓ * p - ℓ = ℓ * (p - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hstep : ℓ * p + (k i).val - M ≤ ℓ * (p - 1) + (p - 1) := by omega
      have hle2 : ℓ * (p - 1) + (p - 1) ≤ 2 * ℓ * (p - 1) := by nlinarith
      exact hstep.trans hle2
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
  -- Every colliding `a ∈ (ZMod q)ˣ` is a root of `Q`.
  have hroot : ∀ a : (ZMod q)ˣ,
      expHash q a S = ∑ i : Fin ℓ, (σ i : ZMod q) * expHash q a ((k i).val : ℤ) →
      (a : ZMod q) ∈ Q.roots := by
    intro a ha
    have hmul := congrArg (fun z : ZMod q => expHash q a ((ℓ * p : ℕ) : ℤ) * z) ha
    rw [← expHash_add, ← hL_cast, expHash_natCast, Finset.mul_sum] at hmul
    have hrhs_eq :
        (∑ i : Fin ℓ, expHash q a ((ℓ * p : ℕ) : ℤ) *
          ((σ i : ZMod q) * expHash q a ((k i).val : ℤ))) =
        ∑ i : Fin ℓ, (σ i : ZMod q) * (a : ZMod q) ^ (ℓ * p + (k i).val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← expHash_add, ← Nat.cast_add, expHash_natCast]
    rw [hrhs_eq] at hmul
    have heval_finset (s : Finset (Fin ℓ)) :
        (∑ i ∈ s, C (σ i : ZMod q) *
          (X : (ZMod q)[X]) ^ (ℓ * p + (k i).val)).eval (a : ZMod q) =
        ∑ i ∈ s, (σ i : ZMod q) * (a : ZMod q) ^ (ℓ * p + (k i).val) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.eval_add, ih]
        simp
    have hPeval : P.eval (a : ZMod q) = 0 := by
      dsimp only [P]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, heval_finset Finset.univ,
        hmul, sub_self]
    rw [← hXM_Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hPeval
    have hQeval : Q.eval (a : ZMod q) = 0 :=
      (mul_eq_zero.mp hPeval).resolve_left (pow_ne_zero M (Units.ne_zero a))
    exact (Polynomial.mem_roots hQ_ne).mpr hQeval
  -- Count bad units via injection into `Q.roots.toFinset`.
  have hcard_bad :
      (Finset.univ.filter fun a : (ZMod q)ˣ =>
        expHash q a S = ∑ i : Fin ℓ, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)).card ≤
      2 * ℓ * (p - 1) := by
    have hle1 :
        (Finset.univ.filter fun a : (ZMod q)ˣ =>
          expHash q a S = ∑ i : Fin ℓ, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)).card ≤
        Q.roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun a : (ZMod q)ˣ => (a : ZMod q)) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at ha
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (hroot a ha))
      · intro a₁ _ a₂ _ hEq
        exact Units.ext hEq
    exact hle1.trans ((Multiset.toFinset_card_le Q.roots).trans
      ((Polynomial.card_roots' Q).trans hQ_deg))
  -- Convert cardinality bound to density: `(2 * ℓ * (p - 1)) / (q - 1) ≤ (2 * ℓ * p + 1) / q`.
  rw [Finset.nnratCast_dens, ZMod.card_units q]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  set badSet := Finset.univ.filter fun a : (ZMod q)ˣ =>
    expHash q a S = ∑ i : Fin ℓ, (σ i : ZMod q) * expHash q a ((k i).val : ℤ)
  have hcard_r : (badSet.card : ℝ) ≤ (2 * ℓ * (p - 1) : ℕ) := by exact_mod_cast hcard_bad
  calc (badSet.card : ℝ) / ((q - 1 : ℕ) : ℝ)
      ≤ ((2 * ℓ * (p - 1) : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcard_r hqm1_pos.le
    _ ≤ (2 * (ℓ : ℝ) * (p : ℝ) + 1) / (q : ℝ) := by
        rw [div_le_div_iff₀ hqm1_pos hq_pos, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_mul,
          Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_ofNat, Nat.cast_one]
        have hpq_r : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : p + 1 ≤ q)
        have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓpos
        nlinarith

end Papers.arxiv_2306_07583
