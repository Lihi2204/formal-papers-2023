module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirpa Garg, Sartaj Ul Hasan, Pantelimon
   Stanica, "The differential properties of certain permutation polynomials over finite fields",
   arXiv:2310.20205 (v2), https://arxiv.org/abs/2310.20205, DOI:
   https://doi.org/10.1142/S012905412550008X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20205.HalfSubfieldPowerOne

import Papers.arxiv_2310_20205.WalshLemmas
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Half-Subfield Exponent-$1$ Binary Permutations over $\mathbb{F}_{2^{2m}}$ (General $\delta$)

Formalizes the general case $\delta \notin \mathbb{F}_{2^m}$ of Theorem 3.1(2)
and Lemma 2.2 from Garg, Hasan, and Stănică (`arXiv:2310.20205`), under standard
Lean axioms:

* `Papers.arxiv_2310_20205.isPcN_permPolyT1_not_mem`,
  `cDifferentialUniformity_le_four_permPolyT1_not_mem`: Theorem 3.1(2) for $\delta \in K
  \setminus \mathbb{F}_{2^m}$ with
  $\mathrm{Tr}_1^{2m}(\delta) = \mathrm{Tr}_1^m(1)$ and $p_m((\delta + \delta^{2^m})^{-1}) \neq 0$.
* `Papers.arxiv_2310_20205.isPermutation_permPolyT1`: Lemma 2.2 (all $m \ge 1$).

## Source correspondence & formalization notes
* Lemma 2.2 (`main.tex`, lines 162–171) and Theorem 3.1(2) (`main.tex`, lines 307–357,
  464–600) (Example 3.2 over $\mathbb{F}_{2^6}$ is
  in `Papers.arxiv_2310_20205.HalfSubfieldPowerOneExample`).
* When $c \notin \mathbb{F}_{2^m}$ (`main.tex`, lines 556–569), dividing by $B'$ omits $B' = 0$; we
  close this gap via Williams's cubic criterion on $\mathrm{Tr}_m^{2m}(\delta^{2^{m-2}})^{-1}$, and
  prove $S_1 = 0$ uniformly for all $m \ge 2$ via `quadTraceForm` on $\mathbb{F}_{2^m}$.
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

/-! ### 1. Field-Trace Helpers and General Weil-Sum Reduction -/

private lemma charP_two_of_algebra (K : Type*) [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp (ZMod.charP 2)

private lemma finrank_zmod_two_eq {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k : ℕ} (hcard : Nat.card K = 2 ^ k) : Module.finrank (ZMod 2) K = k :=
  Nat.pow_right_injective (by norm_num : 1 < 2) <| by
    have h := (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)).symm.trans hcard
    rwa [Nat.card_zmod] at h

private lemma natCard_frobeniusPow_two_mul {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) :
    Nat.card (IntermediateField.frobeniusPow (ZMod 2) K m) = 2 ^ m := by
  rw [IntermediateField.natCard_frobeniusPow_of_dvd
    ⟨2, by rw [finrank_zmod_two_eq hcard, mul_comm]⟩, Nat.card_zmod]

private lemma pow_two_pow_card {K : Type*} [Field K] [Finite K] {k : ℕ}
    (hcard : Nat.card K = 2 ^ k) (y : K) : y ^ (2 ^ k) = y := by
  let _ := Fintype.ofFinite K; rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card y

private lemma trace_zmod_two_pow_two_pow {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (x : K) (r : ℕ) :
    Algebra.trace (ZMod 2) K (x ^ (2 ^ r)) = Algebra.trace (ZMod 2) K x := by
  let _ : CharP K 2 := charP_two_of_algebra K
  apply FaithfulSMul.algebraMap_injective (ZMod 2) K
  set k := Module.finrank (ZMod 2) K
  rw [← relTrace_one_eq_algebraMap_trace 2 rfl, ← relTrace_one_eq_algebraMap_trace 2 rfl,
    ← relTrace_pow_char_pow 2 1 k r x, relTrace_one_eq_algebraMap_trace 2 rfl, ← map_pow,
    show ∀ t : ZMod 2, t ^ (2 ^ r) = t from fun t ↦ by
      fin_cases t <;> [exact zero_pow (pow_ne_zero r two_ne_zero); exact one_pow _]]

private lemma relTrace_sq {K : Type*} [CommSemiring K] [CharP K 2] (m n : ℕ) (x : K) :
    relTrace 2 m n (x ^ 2) = (relTrace 2 m n x) ^ 2 := by
  simpa using (relTrace_pow_char_pow (R := K) 2 m n 1 x).symm

private lemma relTrace_of_pow_eq {K : Type*} [CommRing K] [CharP K 2] {m : ℕ} (hm : 0 < m)
    {x : K} (hx : x ^ (2 ^ m) = x) : relTrace 2 m (2 * m) x = 0 := by
  rw [relTrace_two_mul 2 hm, hx, CharTwo.add_self_eq_zero]

private lemma relTrace_two_mul_pow_eq {K : Type*} [Field K] [Finite K] [CharP K 2] {m : ℕ}
    (hm : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) (y : K) :
    (relTrace 2 m (2 * m) y) ^ (2 ^ m) = relTrace 2 m (2 * m) y := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [relTrace_two_mul 2 hm, add_pow_expChar_pow, ← pow_mul, ← pow_add,
    show m + m = 2 * m by omega, pow_two_pow_card hcard, add_comm]

private lemma add_pow_two_pow_sub_eq_relTrace {K : Type*} [CommRing K] {m r : ℕ} (hm : 0 < m)
    (hr : r ≤ m) (x : K) :
    x ^ (2 ^ (m - r)) + x ^ (2 ^ (2 * m - r)) = relTrace 2 m (2 * m) (x ^ (2 ^ (m - r))) := by
  rw [relTrace_two_mul 2 hm, ← pow_mul, ← pow_add, show m - r + m = 2 * m - r by omega]

private lemma relTrace_pow_sub_eq {K : Type*} [Field K] [Finite K] [CharP K 2] {m r : ℕ}
    (hr : r ≤ m) (hm : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) (x : K) :
    (relTrace 2 m (2 * m) (x ^ (2 ^ (m - r)))) ^ (2 ^ r) = relTrace 2 m (2 * m) x := by
  rw [relTrace_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hr, relTrace_two_mul 2 hm,
    relTrace_two_mul 2 hm, ← pow_mul, ← pow_add, show m + m = 2 * m by omega,
    pow_two_pow_card hcard, add_comm]

private lemma trace_mul_relTrace_two_mul {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) (x y : K) :
    Algebra.trace (ZMod 2) K (x * relTrace 2 m (2 * m) y) =
      Algebra.trace (ZMod 2) K (relTrace 2 m (2 * m) x * y) := by
  rw [relTrace_two_mul 2 hm, relTrace_two_mul 2 hm, mul_add, add_mul, map_add, map_add]; congr 1
  rw [← trace_zmod_two_pow_two_pow (x ^ (2 ^ m) * y) m, mul_pow, ← pow_mul, ← pow_add,
    show m + m = 2 * m by omega, pow_two_pow_card hcard]

private lemma add_pow_two_pow_add_one {K : Type*} [CommRing K] [CharP K 2] (r : ℕ) (x a : K) :
    (x + a) ^ (2 ^ r + 1) + x ^ (2 ^ r + 1) =
      a ^ (2 ^ r) * x + a * x ^ (2 ^ r) + a ^ (2 ^ r + 1) := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_expChar_pow]
  linear_combination (x ^ (2 ^ r) * x) * (CharTwo.two_eq_zero : (2 : K) = 0)

private lemma delta_exp_sum_pow_two_pow {K : Type*} [Field K] [Finite K] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Nat.card K = 2 ^ (2 * m)) (δ : K) :
    (δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2))) ^ (2 ^ m) = δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) := by
  rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_add 2 (m - 2) m,
    ← pow_add 2 (2 * m - 2) m, show m - 2 + m = 2 * m - 2 by omega,
    show 2 * m - 2 + m = 2 * m + (m - 2) by omega, pow_add 2 (2 * m) (m - 2),
    mul_comm (2 ^ (2 * m)), pow_mul, pow_two_pow_card hcard, mul_comm]

private noncomputable def t1QuadCoeff {K : Type*} [CommSemiring K] (m : ℕ) (δ c β : K) :
    ℕ → K :=
  let u₁ := relTrace 2 m (2 * m) ((1 + c) * β)
  fun i ↦
    (if i = m - 1 then u₁ else 0) + (if i = 1 then u₁ ^ 2 else 0) +
      (if i = m - 2 then relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2))) * u₁ else 0) +
      (if i = 2 then relTrace 2 m (2 * m) δ * u₁ ^ 4 else 0)

private noncomputable def t1GenShiftRest {K : Type*} [CommSemiring K] (m : ℕ) (δ c a β : K) :
    K :=
  let γ := (1 + c) * β
  relTrace 2 m (2 * m) (δ ^ 2 * γ ^ 2) +
    δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) * relTrace 2 m (2 * m) γ +
    relTrace 2 m (2 * m) ((δ ^ (2 ^ (m - 2) + 1) + δ ^ (2 ^ (2 * m - 2) + 1)) ^ 4 * γ ^ 4) +
    relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1))) * relTrace 2 m (2 * m) β +
    relTrace 2 m (2 * m) (a ^ 2) * relTrace 2 m (2 * m) (β ^ 2) +
    relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2))) * relTrace 2 m (2 * m) (a ^ (2 ^ (m - 2))) *
      relTrace 2 m (2 * m) β +
    relTrace 2 m (2 * m) δ * relTrace 2 m (2 * m) (a ^ 4) * (relTrace 2 m (2 * m) β) ^ 4

private noncomputable def t1GenLinearShift {K : Type*} [CommSemiring K] (m : ℕ) (δ c a β : K) :
    K :=
  (1 + c) * β + t1GenShiftRest m δ c a β

private def t1GenS0Pred {K : Type*} [CommSemiring K] (m : ℕ) (δ c a β : K) : Prop :=
  relTrace 2 m (2 * m) ((1 + c) * β) = 0 ∧ t1GenLinearShift m δ c a β = 0

private lemma walshTransform_quadTrace_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (m : ℕ) (w : K) :
    walshTransform (quadTraceForm (p := 2) m (0 : ℕ → K)) w =
      if w = 0 then (Fintype.card K : ℂ) else 0 := by
  have hq : quadTraceForm (p := 2) m (0 : ℕ → K) = goldBinomTraceForm 0 0 (0 : K) :=
    funext fun x ↦ by simp [quadTraceForm_def, goldBinomTraceForm_apply]
  rw [hq]; exact walshTransform_goldBinom_zero 0 0 w

private lemma trace_gamma_mul_quad {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {s s_r : K} (hs : s ^ (2 ^ m) = s) (hsr : s ^ (2 ^ r) = s_r) (γ x : K) :
    Algebra.trace (ZMod 2) K (γ * (s * relTrace 2 m (2 * m)
        (x ^ (2 ^ (m - r) + 1) + x ^ (2 ^ (2 * m - r) + 1)))) =
      Algebra.trace (ZMod 2) K (s * relTrace 2 m (2 * m) γ * x ^ (2 ^ (m - r) + 1) +
        s_r * (relTrace 2 m (2 * m) γ) ^ (2 ^ r) * x ^ (2 ^ r + 1)) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  calc Algebra.trace (ZMod 2) K (γ * (s * relTrace 2 m (2 * m)
        (x ^ (2 ^ (m - r) + 1) + x ^ (2 ^ (2 * m - r) + 1))))
      = Algebra.trace (ZMod 2) K
          (relTrace 2 m (2 * m) (γ * s) * (x ^ (2 ^ (m - r) + 1) + x ^ (2 ^ (2 * m - r) + 1))) := by
        rw [← mul_assoc, trace_mul_relTrace_two_mul hm hcard]
    _ = Algebra.trace (ZMod 2) K
          (s * relTrace 2 m (2 * m) γ * x ^ (2 ^ (m - r) + 1)) +
        Algebra.trace (ZMod 2) K
          (s * relTrace 2 m (2 * m) γ * x ^ (2 ^ (2 * m - r) + 1)) := by
        rw [mul_comm γ s, relTrace_mul_of_pow_eq 2 m (2 * m) hs, mul_add, map_add]
    _ = Algebra.trace (ZMod 2) K (s * relTrace 2 m (2 * m) γ * x ^ (2 ^ (m - r) + 1) +
          s_r * (relTrace 2 m (2 * m) γ) ^ (2 ^ r) * x ^ (2 ^ r + 1)) := by
        rw [map_add]; congr 1
        rw [← trace_zmod_two_pow_two_pow _ r, mul_pow, mul_pow, hsr, ← pow_mul x, add_mul,
          one_mul, ← pow_add 2 (2 * m - r) r, show 2 * m - r + r = 2 * m by omega, pow_add x,
          pow_two_pow_card hcard,
          show x * x ^ (2 ^ r) = x ^ (2 ^ r + 1) by rw [pow_succ', mul_comm],
          mul_right_comm s_r]

private lemma trace_gamma_mul_delta_pow {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (γ d x : K) :
    Algebra.trace (ZMod 2) K (γ * (d * relTrace 2 m (2 * m) (x ^ (2 ^ (m - r))))) =
      Algebra.trace (ZMod 2) K
        (relTrace 2 m (2 * m) (d ^ (2 ^ r) * γ ^ (2 ^ r)) * x) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  rw [← mul_assoc, trace_mul_relTrace_two_mul hm hcard, ← trace_zmod_two_pow_two_pow _ (m + r),
    mul_pow, ← pow_mul x, ← pow_add 2 (m - r) (m + r), show m - r + (m + r) = 2 * m by omega,
    pow_two_pow_card hcard, pow_add 2 m r, pow_mul, relTrace_two_mul_pow_eq hm hcard,
    relTrace_pow_char_pow, mul_pow, mul_comm (γ ^ (2 ^ r))]

private lemma trace_beta_mul_a_odd {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {s : K} (hs : s ^ (2 ^ m) = s) (β a x : K) :
    Algebra.trace (ZMod 2) K
      (β * (s * relTrace 2 m (2 * m) ((a ^ (2 ^ (m - r)) + a ^ (2 ^ (2 * m - r))) * x))) =
    Algebra.trace (ZMod 2) K
      (s * relTrace 2 m (2 * m) (a ^ (2 ^ (m - r))) * relTrace 2 m (2 * m) β * x) := by
  rw [← mul_assoc, trace_mul_relTrace_two_mul hm hcard, mul_comm β s,
    relTrace_mul_of_pow_eq 2 m (2 * m) hs, add_pow_two_pow_sub_eq_relTrace hm hr]
  congr 1; ring

private lemma trace_beta_mul_a_even {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {s s2 : K} (hs : s ^ (2 ^ m) = s) (hs2 : s ^ (2 ^ r) = s2) (β a x : K) :
    Algebra.trace (ZMod 2) K
      (β * (s * relTrace 2 m (2 * m) (a * (x ^ (2 ^ (m - r)) + x ^ (2 ^ (2 * m - r)))))) =
    Algebra.trace (ZMod 2) K
      (s2 * relTrace 2 m (2 * m) (a ^ (2 ^ r)) * (relTrace 2 m (2 * m) β) ^ (2 ^ r) * x) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hx_tr : (x ^ (2 ^ (m - r)) + x ^ (2 ^ (2 * m - r))) ^ (2 ^ r) = relTrace 2 m (2 * m) x := by
    rw [add_pow_expChar_pow, ← pow_mul x, ← pow_mul x, ← pow_add 2 (m - r) r,
      ← pow_add 2 (2 * m - r) r, Nat.sub_add_cancel hr, show 2 * m - r + r = 2 * m by omega,
      pow_two_pow_card hcard, relTrace_two_mul 2 hm, add_comm]
  have hβr : (relTrace 2 m (2 * m) (β ^ (2 ^ r))) ^ (2 ^ m) =
      relTrace 2 m (2 * m) (β ^ (2 ^ r)) := relTrace_two_mul_pow_eq hm hcard _
  calc Algebra.trace (ZMod 2) K
        (β * (s * relTrace 2 m (2 * m) (a * (x ^ (2 ^ (m - r)) + x ^ (2 ^ (2 * m - r))))))
      = Algebra.trace (ZMod 2) K (s * relTrace 2 m (2 * m) β *
          (a * (x ^ (2 ^ (m - r)) + x ^ (2 ^ (2 * m - r))))) := by
        rw [← mul_assoc, trace_mul_relTrace_two_mul hm hcard, mul_comm β s,
          relTrace_mul_of_pow_eq 2 m (2 * m) hs]
    _ = Algebra.trace (ZMod 2) K ((s * relTrace 2 m (2 * m) β) ^ (2 ^ r) *
          (a * (x ^ (2 ^ (m - r)) + x ^ (2 ^ (2 * m - r)))) ^ (2 ^ r)) := by
        rw [← trace_zmod_two_pow_two_pow _ r, mul_pow]
    _ = Algebra.trace (ZMod 2) K
          (relTrace 2 m (2 * m) (β ^ (2 ^ r)) * (s2 * a ^ (2 ^ r)) * relTrace 2 m (2 * m) x) := by
        rw [mul_pow, hs2, relTrace_pow_char_pow, mul_pow, hx_tr]; congr 1; ring
    _ = Algebra.trace (ZMod 2) K
          (relTrace 2 m (2 * m) (relTrace 2 m (2 * m) (β ^ (2 ^ r)) * (s2 * a ^ (2 ^ r))) * x) := by
        rw [trace_mul_relTrace_two_mul hm hcard]
    _ = Algebra.trace (ZMod 2) K
          (s2 * relTrace 2 m (2 * m) (a ^ (2 ^ r)) * (relTrace 2 m (2 * m) β) ^ (2 ^ r) * x) := by
        have hs2m : s2 ^ (2 ^ m) = s2 := by rw [← hs2, pow_right_comm, hs]
        rw [relTrace_mul_of_pow_eq 2 m (2 * m) hβr, relTrace_mul_of_pow_eq 2 m (2 * m) hs2m,
          relTrace_pow_char_pow]; congr 1; ring

private lemma permPolyT1_diff_expand {K : Type*} [Field K] [Finite K] [CharP K 2] {m : ℕ}
    (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ x a : K) :
    let tr := relTrace 2 m (2 * m) (R := K)
    (permPolyT1 m δ).eval (x + a) + (permPolyT1 m δ).eval x =
      tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x) +
        tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1)))) +
        tr (δ ^ (2 ^ (m - 2))) * tr ((a ^ (2 ^ (m - 2)) + a ^ (2 ^ (2 * m - 2))) * x) +
        tr (δ ^ (2 ^ (m - 2))) * tr (a * (x ^ (2 ^ (m - 2)) + x ^ (2 ^ (2 * m - 2)))) +
        ((permPolyT1 m δ).eval a + δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)) := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  intro tr
  rw [eval_permPolyT1_eq hm hcard δ (x + a), eval_permPolyT1_eq hm hcard δ x,
    eval_permPolyT1_eq hm hcard δ a]
  have hq : ∀ r ≤ m, tr ((x + a) ^ (2 ^ (m - r) + 1) + (x + a) ^ (2 ^ (2 * m - r) + 1)) +
      tr (x ^ (2 ^ (m - r) + 1) + x ^ (2 ^ (2 * m - r) + 1)) =
      tr ((a ^ (2 ^ (m - r)) + a ^ (2 ^ (2 * m - r))) * x) +
        tr (a * (x ^ (2 ^ (m - r)) + x ^ (2 ^ (2 * m - r)))) +
        tr (a ^ (2 ^ (m - r) + 1) + a ^ (2 ^ (2 * m - r) + 1)) := fun r _ ↦ by
    dsimp only [tr]; simp only [← relTrace_add 2 m (2 * m)]; congr 1
    linear_combination add_pow_two_pow_add_one (m - r) x a +
      add_pow_two_pow_add_one (2 * m - r) x a
  rw [add_pow_expChar_pow, add_pow_expChar_pow, relTrace_add 2 m (2 * m) (x ^ _),
    relTrace_add 2 m (2 * m) (x ^ _), relTrace_add 2 m (2 * m) x a]
  have hq1 := hq 1 (by omega)
  have hq2 := hq 2 hm
  dsimp only [tr] at hq1 hq2 ⊢
  linear_combination hq1 + relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2))) * hq2 +
    (δ * relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1))) +
      (δ ^ (2 ^ (m - 2) + 1) + δ ^ (2 ^ (2 * m - 2) + 1)) *
        relTrace 2 m (2 * m) (x ^ (2 ^ (m - 2))) +
      δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) * relTrace 2 m (2 * m) x + x) * h2K

private lemma t1QuadTrace_eq {K : Type*} [Field K] [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m)
    (δ c β x : K) :
    let u₁ := relTrace 2 m (2 * m) ((1 + c) * β)
    let t := relTrace 2 m (2 * m) δ
    let t4 := relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2)))
    quadTraceForm (p := 2) m (t1QuadCoeff m δ c β) x =
      Algebra.trace (ZMod 2) K (u₁ * x ^ (2 ^ (m - 1) + 1) + u₁ ^ 2 * x ^ 3 +
        (t4 * u₁ * x ^ (2 ^ (m - 2) + 1) + t * u₁ ^ 4 * x ^ 5)) := by
  intro u₁ t t4
  have hsplit : ∀ k ≤ m, ∀ v : K,
      ∑ i ∈ Finset.range (m + 1), (if i = k then v else 0) * x ^ (2 ^ i + 1) =
        v * x ^ (2 ^ k + 1) := fun k hk v ↦ by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    simp
  rw [quadTraceForm_def]; congr 1
  have hrew : ∀ i : ℕ, t1QuadCoeff m δ c β i * x ^ (2 ^ i + 1) =
      (if i = m - 1 then u₁ else 0) * x ^ (2 ^ i + 1) +
      (if i = 1 then u₁ ^ 2 else 0) * x ^ (2 ^ i + 1) +
      (if i = m - 2 then t4 * u₁ else 0) * x ^ (2 ^ i + 1) +
      (if i = 2 then t * u₁ ^ 4 else 0) * x ^ (2 ^ i + 1) := fun i ↦ by
    dsimp only [t1QuadCoeff, u₁, t, t4]; ring
  simp_rw [hrew, Finset.sum_add_distrib]
  rw [hsplit (m - 1) (by omega), hsplit 1 (by omega), hsplit (m - 2) (by omega),
    hsplit 2 (by omega)]
  norm_num [add_assoc]

private lemma cDDTEntry_permPolyT1_gen_weilSum_point_aux {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    (δ c a β x : K) :
    let tr := relTrace 2 m (2 * m) (R := K)
    let γ := (1 + c) * β
    Algebra.trace (ZMod 2) K (γ * ((permPolyT1 m δ).eval x) +
        β * (tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x) +
          tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1)))) +
          tr (δ ^ (2 ^ (m - 2))) * tr ((a ^ (2 ^ (m - 2)) + a ^ (2 ^ (2 * m - 2))) * x) +
          tr (δ ^ (2 ^ (m - 2))) * tr (a * (x ^ (2 ^ (m - 2)) + x ^ (2 ^ (2 * m - 2)))))) =
      Algebra.trace (ZMod 2) K (γ * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)) +
        (quadTraceForm (p := 2) m (t1QuadCoeff m δ c β) x +
          Algebra.trace (ZMod 2) K (t1GenLinearShift m δ c a β * x)) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm_pos : 0 < m := by omega
  intro tr γ
  let t := tr δ; let t4 := tr (δ ^ (2 ^ (m - 2))); set u₁ := tr γ
  have ht4_pow : t4 ^ (2 ^ 2) = t := relTrace_pow_sub_eq (by omega) hm_pos hcard δ
  have ht4_fix := relTrace_two_mul_pow_eq hm_pos hcard (δ ^ (2 ^ (m - 2)))
  have hT_d3 : Algebra.trace (ZMod 2) K (γ * (δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) * tr x)) =
      Algebra.trace (ZMod 2) K (δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) * u₁ * x) := by
    rw [← mul_assoc, trace_mul_relTrace_two_mul hm_pos hcard, mul_comm γ,
      relTrace_mul_of_pow_eq 2 m (2 * m) (delta_exp_sum_pow_two_pow hm hcard δ)]
  rw [show (permPolyT1 m δ).eval x = _ from eval_permPolyT1_eq hm hcard δ x]
  simp only [mul_add, map_add]
  rw [show γ * tr (x ^ (2 ^ (m - 1) + 1) + x ^ (2 ^ (2 * m - 1) + 1)) =
      γ * (1 * tr (x ^ (2 ^ (m - 1) + 1) + x ^ (2 ^ (2 * m - 1) + 1))) by rw [one_mul],
    show γ * (tr (δ ^ (2 ^ (m - 2))) * tr (x ^ (2 ^ (m - 2) + 1) + x ^ (2 ^ (2 * m - 2) + 1))) =
      γ * (t4 * tr (x ^ (2 ^ (m - 2) + 1) + x ^ (2 ^ (2 * m - 2) + 1))) by rfl,
    show β * tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x) =
      β * (1 * tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x)) by rw [one_mul],
    show β * tr (a * x ^ (2 ^ (m - 1)) + a * x ^ (2 ^ (2 * m - 1))) =
      β * (1 * tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1))))) by rw [← mul_add, one_mul],
    show β * (tr (δ ^ (2 ^ (m - 2))) * tr ((a ^ (2 ^ (m - 2)) + a ^ (2 ^ (2 * m - 2))) * x)) =
      β * (t4 * tr ((a ^ (2 ^ (m - 2)) + a ^ (2 ^ (2 * m - 2))) * x)) by rfl,
    show β * (tr (δ ^ (2 ^ (m - 2))) * tr (a * x ^ (2 ^ (m - 2)) + a * x ^ (2 ^ (2 * m - 2)))) =
      β * (t4 * tr (a * (x ^ (2 ^ (m - 2)) + x ^ (2 ^ (2 * m - 2))))) by rw [← mul_add]]
  rw [trace_gamma_mul_quad hm_pos (by omega) hcard (one_pow _) (one_pow _) γ x,
    trace_gamma_mul_quad hm_pos hm hcard ht4_fix ht4_pow γ x,
    trace_gamma_mul_delta_pow hm_pos (by omega) hcard γ δ x,
    trace_gamma_mul_delta_pow hm_pos hm hcard γ _ x, hT_d3,
    trace_beta_mul_a_odd hm_pos (by omega) hcard (one_pow _) β a x,
    trace_beta_mul_a_even hm_pos (by omega) hcard (one_pow _) (one_pow _) β a x,
    trace_beta_mul_a_odd hm_pos hm hcard ht4_fix β a x,
    trace_beta_mul_a_even hm_pos hm hcard ht4_fix ht4_pow β a x,
    t1QuadTrace_eq hm δ c β x]
  simp only [← map_add]; congr 1
  dsimp only [t1GenLinearShift, t1GenShiftRest, u₁, t, t4, tr, γ]
  simp only [one_mul, pow_one, ← relTrace_sq, show (2 ^ 2 : ℕ) = 4 by norm_num,
    show (2 : ℕ) + 1 = 3 by norm_num, show (4 : ℕ) + 1 = 5 by norm_num]
  ring

private lemma cDDTEntry_permPolyT1_gen_weilSum_point {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    (δ c a b β x : K) :
    Algebra.trace (ZMod 2) K (β * (cDerivative (fun y : K ↦ (permPolyT1 m δ).eval y) c a x - b)) =
      Algebra.trace (ZMod 2) K
          (β * ((permPolyT1 m δ).eval a + b +
            c * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1))) +
        (quadTraceForm (p := 2) m (t1QuadCoeff m δ c β) x +
          Algebra.trace (ZMod 2) K (t1GenLinearShift m δ c a β * x)) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  let F : K → K := fun y ↦ (permPolyT1 m δ).eval y
  let tr := relTrace 2 m (2 * m) (R := K); set γ := (1 + c) * β
  have hF_diff := permPolyT1_diff_expand hm hcard δ x a
  have hT_const : Algebra.trace (ZMod 2) K (γ * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)) +
      Algebra.trace (ZMod 2) K (β * (F a + δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1) + b)) =
      Algebra.trace (ZMod 2) K
        (β * (F a + b + c * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1))) := by
    rw [← map_add]; congr 1; dsimp only [γ]
    linear_combination (β * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)) * h2K
  have hsplit : Algebra.trace (ZMod 2) K (β * (cDerivative F c a x - b)) =
      Algebra.trace (ZMod 2) K (γ * F x +
        β * (tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x) +
          tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1)))) +
          tr (δ ^ (2 ^ (m - 2))) * tr ((a ^ (2 ^ (m - 2)) + a ^ (2 ^ (2 * m - 2))) * x) +
          tr (δ ^ (2 ^ (m - 2))) * tr (a * (x ^ (2 ^ (m - 2)) + x ^ (2 ^ (2 * m - 2)))))) +
      Algebra.trace (ZMod 2) K (β * (F a + δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1) + b)) := by
    rw [← map_add]; congr 1; rw [cDerivative_charTwo, CharTwo.sub_eq_add]; dsimp only [γ]
    linear_combination β * hF_diff - (β * F x) * h2K
  rw [hsplit, cDDTEntry_permPolyT1_gen_weilSum_point_aux hm hcard δ c a β x, add_right_comm,
    hT_const]

private lemma cDDTEntry_permPolyT1_gen_weilSum {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    (δ c a b : K) :
    (2 : ℂ) ^ (2 * m) * (cDDTEntry (fun x : K ↦ (permPolyT1 m δ).eval x) c a b : ℂ) =
      ∑ β : K, ZMod.stdAddChar (Algebra.trace (ZMod 2) K
          (β * ((permPolyT1 m δ).eval a + b +
            c * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)))) *
        walshTransform (quadTraceForm (p := 2) m (t1QuadCoeff m δ c β))
          (t1GenLinearShift m δ c a β) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  rw [two_pow_mul_cDDTEntry_eq_sum_zmod hcard]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [walshTransform_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← AddChar.map_add_eq_mul,
    show quadTraceForm (p := 2) m (t1QuadCoeff m δ c β) x -
        Algebra.trace (ZMod 2) K (t1GenLinearShift m δ c a β * x) =
      quadTraceForm (p := 2) m (t1QuadCoeff m δ c β) x +
        Algebra.trace (ZMod 2) K (t1GenLinearShift m δ c a β * x) from CharTwo.sub_eq_add _ _,
    cDDTEntry_permPolyT1_gen_weilSum_point hm hcard δ c a b β x]

/-! ### 2. Vanishing of $S_1$ and Solution Counting for $S_0$ (Theorem 3.1(2)) -/

private lemma frobeniusPow_subset_ker_t1Quad {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ c β : K) :
    ∀ z ∈ IntermediateField.frobeniusPow (ZMod 2) K m,
      z ∈ LinearMap.ker (quadLinearizedLinearMap 2 m (t1QuadCoeff m δ c β)) := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm_pos : 0 < m := by omega
  intro z hz; have hz_pow : z ^ (2 ^ m) = z := (mem_frobeniusPow_zmod_iff (p := 2)).mp hz
  rw [LinearMap.mem_ker, quadLinearizedLinearMap_apply, quadLinearized_def]
  set u₁ := relTrace 2 m (2 * m) ((1 + c) * β)
  set t := relTrace 2 m (2 * m) δ; set t4 := relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2)))
  have hu₁_pow : u₁ ^ (2 ^ m) = u₁ := relTrace_two_mul_pow_eq hm_pos hcard _
  have ht_pow : t ^ (2 ^ m) = t := relTrace_two_mul_pow_eq hm_pos hcard _
  have ht4_pow : t4 ^ (2 ^ m) = t4 := relTrace_two_mul_pow_eq hm_pos hcard _
  have ht4_4 : t4 ^ 4 = t := by simpa using relTrace_pow_sub_eq (r := 2) hm hm_pos hcard δ
  have hpow_sub : ∀ (y : K) {k : ℕ}, k ≤ m → y ^ (2 ^ m) = y →
      y ^ (2 ^ (2 * m - k)) = y ^ (2 ^ (m - k)) := fun y {k} hk hy ↦ by
    rw [show 2 * m - k = m + (m - k) by omega, pow_add, pow_mul, hy]
  have hs1 : ∀ k ≤ m, ∀ v : K,
      ∑ i ∈ Finset.range (m + 1), (if i = k then v else 0) * z ^ (2 ^ i) = v * z ^ (2 ^ k) :=
    fun k hk v ↦ by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  have hs2 : ∀ k ≤ m, ∀ v : K,
      ∑ i ∈ Finset.range (m + 1), ((if i = k then v else 0) * z) ^ (2 ^ (2 * m - i)) =
        (v * z) ^ (2 ^ (2 * m - k)) := fun k hk v ↦ by
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by
      simp [hi, zero_pow (pow_ne_zero _ two_ne_zero)])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  have hrew : ∀ i : ℕ, t1QuadCoeff m δ c β i * z ^ (2 ^ i) +
      (t1QuadCoeff m δ c β i * z) ^ (2 ^ (2 * m - i)) =
      ((if i = m - 1 then u₁ else 0) * z ^ (2 ^ i) +
        (if i = 1 then u₁ ^ 2 else 0) * z ^ (2 ^ i) +
        (if i = m - 2 then t4 * u₁ else 0) * z ^ (2 ^ i) +
        (if i = 2 then t * u₁ ^ 4 else 0) * z ^ (2 ^ i)) +
      (((if i = m - 1 then u₁ else 0) * z) ^ (2 ^ (2 * m - i)) +
        ((if i = 1 then u₁ ^ 2 else 0) * z) ^ (2 ^ (2 * m - i)) +
        ((if i = m - 2 then t4 * u₁ else 0) * z) ^ (2 ^ (2 * m - i)) +
        ((if i = 2 then t * u₁ ^ 4 else 0) * z) ^ (2 ^ (2 * m - i))) := fun i ↦ by
    dsimp only [t1QuadCoeff, u₁, t, t4]; simp only [add_mul, add_pow_expChar_pow]
  simp_rw [hrew, Finset.sum_add_distrib]
  rw [hs1 (m - 1) (by omega), hs1 1 (by omega), hs1 (m - 2) (by omega), hs1 2 (by omega),
    hs2 (m - 1) (by omega), hs2 1 (by omega), hs2 (m - 2) (by omega), hs2 2 (by omega)]
  have h1 : (u₁ * z) ^ (2 ^ (2 * m - (m - 1))) = u₁ ^ 2 * z ^ (2 ^ 1) := by
    rw [show 2 * m - (m - 1) = m + 1 by omega, pow_add, pow_one, pow_mul, mul_pow, hu₁_pow,
      hz_pow, mul_pow]
  have h2 : (u₁ ^ 2 * z) ^ (2 ^ (2 * m - 1)) = u₁ * z ^ (2 ^ (m - 1)) := by
    rw [mul_pow, hpow_sub (u₁ ^ 2) (by omega) (by rw [pow_right_comm, hu₁_pow]),
      hpow_sub z (by omega) hz_pow, ← pow_mul, ← pow_succ', show m - 1 + 1 = m by omega, hu₁_pow]
  have h3 : (t4 * u₁ * z) ^ (2 ^ (2 * m - (m - 2))) = t * u₁ ^ 4 * z ^ (2 ^ 2) := by
    rw [show 2 * m - (m - 2) = m + 2 by omega, pow_add, pow_mul, mul_pow, mul_pow, mul_pow t4,
      ht4_pow, hu₁_pow, hz_pow, show (2 ^ 2 : ℕ) = 4 by norm_num, mul_pow, ht4_4]
  have h4 : (t * u₁ ^ 4 * z) ^ (2 ^ (2 * m - 2)) = t4 * u₁ * z ^ (2 ^ (m - 2)) := by
    have hsub : (t * u₁ ^ 4) ^ (2 ^ (m - 2)) = t4 * u₁ := by
      rw [← ht4_4, ← mul_pow, ← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add,
        show 2 + (m - 2) = m by omega, mul_pow, ht4_pow, hu₁_pow]
    rw [mul_pow, hpow_sub (t * u₁ ^ 4) hm (by rw [mul_pow, ht_pow, pow_right_comm, hu₁_pow]),
      hpow_sub z hm hz_pow, hsub]
  rw [h1, h2, h3, h4]
  linear_combination (u₁ * z ^ (2 ^ (m - 1)) + u₁ ^ 2 * z ^ (2 ^ 1) +
    t4 * u₁ * z ^ (2 ^ (m - 2)) + t * u₁ ^ 4 * z ^ (2 ^ 2)) *
    (CharTwo.two_eq_zero : (2 : K) = 0)

private lemma exists_trace_zmod_two_mul_ne_zero {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {u : E} (hu : u ≠ 0) :
    ∃ y : E, Algebra.trace (ZMod 2) E (u * y) ≠ 0 := by
  have hrc : ringChar E = 2 := CharP.eq E (ringChar.charP E) (charP_two_of_algebra E)
  let _ : Fact (ringChar E).Prime := ⟨hrc ▸ Nat.prime_two⟩
  let _ : Algebra (ZMod (ringChar E)) E := ZMod.algebra E (ringChar E)
  obtain ⟨y, hy⟩ := FiniteField.trace_to_zmod_nondegenerate E hu
  refine ⟨y, fun h0 ↦ hy ?_⟩
  have hcast : ∀ (q : ℕ) [NeZero q] (instA : Algebra (ZMod q) E), q = 2 →
      Algebra.trace (ZMod 2) E (u * y) = 0 → @Algebra.trace (ZMod q) E _ _ instA (u * y) = 0 := by
    intro q _ instA hqp h2; subst hqp; rwa [Subsingleton.elim instA _]
  exact hcast (ringChar E) _ hrc h0

private lemma walshTransform_t1_gen_s1_eq_zero {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    (δ c a β : K) (hu : relTrace 2 m (2 * m) ((1 + c) * β) ≠ 0) :
    walshTransform (quadTraceForm (p := 2) m (t1QuadCoeff m δ c β))
      (t1GenLinearShift m δ c a β) = 0 := by
  classical
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm_pos : 0 < m := by omega
  let E := IntermediateField.frobeniusPow (ZMod 2) K m
  let _ : CharP E 2 := charP_two_of_algebra E
  have hE_card : Nat.card E = 2 ^ m := natCard_frobeniusPow_two_mul hcard
  have hfin_K : Module.finrank (ZMod 2) K = 2 * m := finrank_zmod_two_eq hcard
  have hfin_E : Module.finrank (ZMod 2) E = m := finrank_zmod_two_eq hE_card
  set u₁ := relTrace 2 m (2 * m) ((1 + c) * β)
  let u₁E : E := ⟨u₁, relTrace_mem_frobeniusPow hm_pos ⟨2, by ring⟩ hcard _⟩
  obtain ⟨yE, hyE⟩ :=
    exists_trace_zmod_two_mul_ne_zero (u := u₁E)
      (fun h ↦ hu (by simpa [u₁E] using congrArg Subtype.val h))
  have hy_ker := frobeniusPow_subset_ker_t1Quad hm hcard δ c β (yE : K) yE.2
  have hy_pow : (yE : K) ^ (2 ^ m) = (yE : K) := (mem_frobeniusPow_zmod_iff (p := 2)).mp yE.2
  have htr_fix_zero : ∀ v : K, v ^ (2 ^ m) = v → Algebra.trace (ZMod 2) K (v * (yE : K)) = 0 :=
    fun v hv ↦ FaithfulSMul.algebraMap_injective (ZMod 2) K <| by
      rw [map_zero, ← relTrace_one_eq_algebraMap_trace 2 hfin_K,
        ← relTrace_relTrace 2 one_pos hm_pos (one_dvd m) ⟨2, by ring⟩,
        relTrace_of_pow_eq hm_pos (by rw [mul_pow, hv, hy_pow]), relTrace_zero two_ne_zero]
  have hquad0 : quadTraceForm (p := 2) m (t1QuadCoeff m δ c β) (yE : K) = 0 := by
    rw [quadTraceForm_def, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hf := relTrace_two_mul_pow_eq hm_pos hcard
    have hite : ∀ (Q : Prop) [Decidable Q] (v : K), v ^ (2 ^ m) = v →
        (if Q then v else 0) ^ (2 ^ m) = if Q then v else 0 := fun Q _ v hv ↦ by
      split_ifs <;> [exact hv; exact zero_pow (pow_ne_zero _ two_ne_zero)]
    have hcf : (t1QuadCoeff m δ c β i) ^ (2 ^ m) = t1QuadCoeff m δ c β i := by
      dsimp only [t1QuadCoeff]; simp only [add_pow_expChar_pow]
      rw [hite _ _ (hf _), hite _ _ (by rw [pow_right_comm, hf _]),
        hite _ _ (by rw [mul_pow, hf _, hf _]),
        hite _ _ (by rw [mul_pow, pow_right_comm, hf _, hf _])]
    exact FaithfulSMul.algebraMap_injective (ZMod 2) K <| by
      rw [map_zero, ← relTrace_one_eq_algebraMap_trace 2 hfin_K,
        ← relTrace_relTrace 2 one_pos hm_pos (one_dvd m) ⟨2, by ring⟩,
        relTrace_of_pow_eq hm_pos (by rw [mul_pow, pow_right_comm, hcf, hy_pow]),
        relTrace_zero two_ne_zero]
  have hw_val : Algebra.trace (ZMod 2) K (-(t1GenLinearShift m δ c a β) * (yE : K)) ≠ 0 := by
    have hpow_tr : ∀ x : K, ∀ k : ℕ,
        (relTrace 2 m (2 * m) x ^ k) ^ (2 ^ m) = relTrace 2 m (2 * m) x ^ k := fun x k ↦ by
      rw [pow_right_comm, relTrace_two_mul_pow_eq hm_pos hcard]
    have hpow_fix : (δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) * relTrace 2 m (2 * m) ((1 + c) * β)) ^
        (2 ^ m) =
        δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) * relTrace 2 m (2 * m) ((1 + c) * β) := by
      rw [mul_pow, delta_exp_sum_pow_two_pow hm hcard, relTrace_two_mul_pow_eq hm_pos hcard]
    have hrest_fix : (t1GenShiftRest m δ c a β) ^ (2 ^ m) = t1GenShiftRest m δ c a β := by
      dsimp only [t1GenShiftRest]
      simp only [add_pow_expChar_pow, mul_pow, relTrace_two_mul_pow_eq hm_pos hcard, hpow_tr,
        hpow_fix]
    rw [CharTwo.neg_eq, t1GenLinearShift, add_mul, map_add, htr_fix_zero _ hrest_fix, add_zero]
    intro htr0
    have h1 := congrArg (algebraMap (ZMod 2) K) htr0
    rw [← relTrace_one_eq_algebraMap_trace 2 hfin_K,
      ← relTrace_relTrace 2 one_pos hm_pos (one_dvd m) ⟨2, by ring⟩, mul_comm ((1 + c) * β),
      relTrace_mul_of_pow_eq 2 m (2 * m) hy_pow, mul_comm (yE : K)] at h1
    have h3 : relTrace 2 1 m (u₁ * (yE : K)) =
        (algebraMap E K) (relTrace 2 1 m (u₁E * yE)) := by
      change relTrace 2 1 m ((u₁E * yE : E) : K) = _
      simp only [relTrace_def, map_sum, map_pow]; rfl
    rw [h3, relTrace_one_eq_algebraMap_trace 2 hfin_E,
      ← IsScalarTower.algebraMap_apply (ZMod 2) E K] at h1
    exact hyE (FaithfulSMul.algebraMap_injective (ZMod 2) K (by simpa using h1))
  have hnorm := normSq_walshTransform_quadTrace (K := K) hcard (t1QuadCoeff m δ c β)
    (t1GenLinearShift m δ c a β)
  rw [ite_eq_right_iff.mpr fun hall ↦ absurd (by
    have hz := hall (yE : K) hy_ker; rwa [hquad0, zero_add] at hz) hw_val] at hnorm
  exact Complex.normSq_eq_zero.mp hnorm

private lemma cDDTEntry_permPolyT1_gen_eq_sum_filter {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    (δ c a b : K) [DecidablePred (t1GenS0Pred m δ c a)] :
    (cDDTEntry (fun x : K ↦ (permPolyT1 m δ).eval x) c a b : ℂ) =
      ∑ β ∈ (Finset.univ (α := K)).filter (t1GenS0Pred m δ c a),
        ZMod.stdAddChar (Algebra.trace (ZMod 2) K
          (β * ((permPolyT1 m δ).eval a + b +
            c * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)))) := by
  let _ : CharP K 2 := charP_two_of_algebra K; let _ := Classical.decEq K
  have hK : (Fintype.card K : ℂ) = (2 : ℂ) ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hweil := cDDTEntry_permPolyT1_gen_weilSum hm hcard δ c a b
  have hterm : ∀ β : K, ZMod.stdAddChar (Algebra.trace (ZMod 2) K
      (β * ((permPolyT1 m δ).eval a + b +
        c * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)))) *
      walshTransform (quadTraceForm (p := 2) m (t1QuadCoeff m δ c β))
        (t1GenLinearShift m δ c a β) =
      if t1GenS0Pred m δ c a β then
        ZMod.stdAddChar (Algebra.trace (ZMod 2) K
          (β * ((permPolyT1 m δ).eval a + b +
            c * δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1)))) * (2 : ℂ) ^ (2 * m)
      else 0 := fun β ↦ by
    by_cases hu : relTrace 2 m (2 * m) ((1 + c) * β) = 0
    · have hq0 : t1QuadCoeff m δ c β = 0 := by ext i; simp [t1QuadCoeff, hu]
      rw [hq0, walshTransform_quadTrace_zero, hK]
      simp only [t1GenS0Pred, hu, true_and]; split_ifs <;> simp
    · simp [t1GenS0Pred, hu, walshTransform_t1_gen_s1_eq_zero hm hcard δ c a β hu]
  rw [Finset.sum_congr rfl (fun β _ ↦ hterm β), ← Finset.sum_filter, ← Finset.sum_mul] at hweil
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (hweil.trans (mul_comm _ _))

private lemma no_cubic_root_in_frobPow_of_williams {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {δ : K} (hδ_not : δ ∉ IntermediateField.frobeniusPow (ZMod 2) K m)
    (hδ_tr : Algebra.trace (ZMod 2) K δ =
      Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) K m) 1)
    (hδ_will : (williamsPoly m).eval (δ + quadConj 2 m δ)⁻¹ ≠ 0) :
    ∀ {r : ℕ}, (r = 1 ∨ r = 2) →
      let t_r := relTrace 2 m (2 * m) (δ ^ (2 ^ (m - r)))
      ∀ Z : K, Z ^ (2 ^ m) = Z → Z ^ 3 + Z + t_r⁻¹ ≠ 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm_pos : 0 < m := by omega
  let E := IntermediateField.frobeniusPow (ZMod 2) K m
  let _ : CharP E 2 := charP_two_of_algebra E
  have hE_card : Nat.card E = 2 ^ m := natCard_frobeniusPow_two_mul hcard
  have hfin_K : Module.finrank (ZMod 2) K = 2 * m := finrank_zmod_two_eq hcard
  have hfin_E : Module.finrank (ZMod 2) E = m := finrank_zmod_two_eq hE_card
  have ht_ne : relTrace 2 m (2 * m) δ ≠ 0 := fun h0 ↦ hδ_not <|
    (mem_frobeniusPow_zmod_iff (p := 2)).mpr (by
      rw [relTrace_two_mul 2 hm_pos, CharTwo.add_eq_zero] at h0; exact h0.symm)
  intro r hr t_r Z hZ_pow hcubic
  have htr_mem : t_r ∈ E := relTrace_mem_frobeniusPow hm_pos ⟨2, by ring⟩ hcard _
  have ht_eq_pow : t_r ^ (2 ^ r) = relTrace 2 m (2 * m) δ :=
    relTrace_pow_sub_eq (by rcases hr with rfl | rfl <;> omega) hm_pos hcard δ
  have htr_ne : t_r ≠ 0 := fun h0 ↦ ht_ne <| by
    rw [← ht_eq_pow, h0, zero_pow (pow_ne_zero r two_ne_zero)]
  let aE : E := (⟨t_r, htr_mem⟩ : E)⁻¹
  have haE_ne : aE ≠ 0 := inv_ne_zero fun h ↦ htr_ne (congrArg Subtype.val h)
  let ZE : E := ⟨Z, (mem_frobeniusPow_zmod_iff (p := 2)).mpr hZ_pow⟩
  have hZE_root : ZE ∈ (X ^ 3 + X + C aE : E[X]).roots := by
    rw [mem_roots (fun h0 ↦ by
      have hc := congrArg (fun p : E[X] ↦ p.coeff 3) h0
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
      norm_num at hc), IsRoot.def]
    simp only [eval_add, eval_pow, eval_X, eval_C]; exact Subtype.ext hcubic
  have hzero_roots : (X ^ 3 + X + C aE : E[X]).roots.card = 0 := by
    rw [card_roots_X_cube_add_X_add_C_eq_zero_iff_trace (by omega) hE_card haE_ne]
    refine ⟨fun htr1 ↦ ?_, fun hwill ↦ ?_⟩
    · have h1 := congrArg (algebraMap E K) (congrArg (algebraMap (ZMod 2) E) htr1)
      rw [← IsScalarTower.algebraMap_apply (ZMod 2) E K, map_one,
        IsScalarTower.algebraMap_apply (ZMod 2) E K,
        ← relTrace_one_eq_algebraMap_trace 2 hfin_E, inv_inv] at h1
      have hcoe : (algebraMap E K) (relTrace 2 1 m (⟨t_r, htr_mem⟩ + 1 : E)) =
          relTrace 2 1 m (t_r + 1) := by
        simp only [relTrace_def, map_sum, map_pow]; rfl
      rw [hcoe, relTrace_add 2 1 m] at h1; dsimp only [t_r] at h1
      have halg : algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) E 1) =
          algebraMap E K (algebraMap (ZMod 2) E (Algebra.trace (ZMod 2) E 1)) :=
        IsScalarTower.algebraMap_apply (ZMod 2) E K _
      rw [relTrace_relTrace 2 one_pos hm_pos (one_dvd m) ⟨2, by ring⟩ (δ ^ (2 ^ (m - r))),
        relTrace_one_eq_algebraMap_trace 2 hfin_K, trace_zmod_two_pow_two_pow, hδ_tr, halg,
        ← relTrace_one_eq_algebraMap_trace 2 hfin_E,
        show (algebraMap E K) (relTrace 2 1 m (1 : E)) = relTrace 2 1 m (1 : K) by
          simp [relTrace_def], CharTwo.add_self_eq_zero] at h1
      exact one_ne_zero h1.symm
    · have hwillK : (williamsPoly m).eval (t_r⁻¹ : K) = 0 := by
        have hw := congrArg (algebraMap E K) hwill
        rwa [map_zero, ← eval_map_apply (algebraMap E K) aE, map_williamsPoly] at hw
      have hpow_will := congrArg (· ^ (2 ^ r)) hwillK
      rw [zero_pow (pow_ne_zero r two_ne_zero), ← eval_williamsPoly_pow_two_pow m r, inv_pow,
        ht_eq_pow, relTrace_two_mul 2 hm_pos, ← quadConj_apply 2 m δ] at hpow_will
      exact hδ_will hpow_will
  have hpos := Multiset.card_pos_iff_exists_mem.mpr ⟨ZE, hZE_root⟩
  omega

private lemma t1GenS0Pred_shift_rewrite {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ c a β : K)
    (hu : relTrace 2 m (2 * m) ((1 + c) * β) = 0) :
    let γ := (1 + c) * β; let t := relTrace 2 m (2 * m) δ
    let t4 := relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2)))
    let x₀ := relTrace 2 m (2 * m) (a ^ (2 ^ (m - 2)))
    t1GenLinearShift m δ c a β =
      γ + t ^ 2 * γ ^ 2 + t ^ 5 * γ ^ 4 +
        x₀ ^ 2 * relTrace 2 m (2 * m) β + x₀ ^ 8 * relTrace 2 m (2 * m) (β ^ 2) +
        t4 * x₀ * relTrace 2 m (2 * m) β + t * x₀ ^ 16 * (relTrace 2 m (2 * m) β) ^ 4 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm_pos : 0 < m := by omega
  set γ := (1 + c) * β; set t := relTrace 2 m (2 * m) δ
  set t4 := relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2)))
  set x₀ := relTrace 2 m (2 * m) (a ^ (2 ^ (m - 2)))
  have hγ_pow : γ ^ (2 ^ m) = γ :=
    (CharTwo.add_eq_zero.mp (by rwa [relTrace_two_mul 2 hm_pos] at hu)).symm
  have ht4_4 : t4 ^ 4 = t := by simpa using relTrace_pow_sub_eq (r := 2) hm hm_pos hcard δ
  have hx0_2 : x₀ ^ 2 = relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1))) := by
    dsimp only [x₀]; rw [← relTrace_sq, ← pow_mul, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have hx0_4 : x₀ ^ 4 = relTrace 2 m (2 * m) a := by
    simpa using relTrace_pow_sub_eq (r := 2) hm hm_pos hcard a
  have hx0_8 : x₀ ^ 8 = relTrace 2 m (2 * m) (a ^ 2) := by
    rw [show x₀ ^ 8 = (x₀ ^ 4) ^ 2 by ring, hx0_4, relTrace_sq]
  have hx0_16 : x₀ ^ 16 = relTrace 2 m (2 * m) (a ^ 4) := by
    rw [show x₀ ^ 16 = (x₀ ^ 8) ^ 2 by ring, hx0_8, ← relTrace_sq,
      show (a ^ 2) ^ 2 = a ^ 4 by ring]
  have hd2 : relTrace 2 m (2 * m) (δ ^ 2 * γ ^ 2) = t ^ 2 * γ ^ 2 := by
    rw [mul_comm (δ ^ 2), relTrace_mul_of_pow_eq 2 m (2 * m) (by rw [pow_right_comm, hγ_pow]),
      relTrace_sq, mul_comm (γ ^ 2)]
  have hd4 : relTrace 2 m (2 * m)
      ((δ ^ (2 ^ (m - 2) + 1) + δ ^ (2 ^ (2 * m - 2) + 1)) ^ 4 * γ ^ 4) = t ^ 5 * γ ^ 4 := by
    have hfac : δ ^ (2 ^ (m - 2) + 1) + δ ^ (2 ^ (2 * m - 2) + 1) = t4 * δ := by
      dsimp only [t4]; rw [pow_add, pow_one, pow_add, pow_one, ← add_mul,
        ← add_pow_two_pow_sub_eq_relTrace hm_pos hm δ]
    rw [hfac, mul_pow, ht4_4, mul_comm (t * δ ^ 4),
      relTrace_mul_of_pow_eq 2 m (2 * m) (by rw [pow_right_comm, hγ_pow]),
      relTrace_mul_of_pow_eq 2 m (2 * m) (relTrace_two_mul_pow_eq hm_pos hcard _),
      show (4 : ℕ) = 2 ^ 2 by norm_num, ← relTrace_pow_char_pow]
    dsimp only [t]; ring
  dsimp only [t1GenLinearShift, t1GenShiftRest]
  rw [hu, mul_zero, add_zero, hd2, hd4]
  dsimp only [γ, t, t4, x₀] at hx0_2 hx0_8 hx0_16 ⊢
  rw [hx0_2, hx0_8, hx0_16]
  ring_nf

/-- **Theorem 3.1(2), subfield multiplier part**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$ ($m \ge 1$), if $\delta \in K \setminus
\mathbb{F}_{2^m}$ satisfies $\mathrm{Tr}_1^{2m}(\delta) = \mathrm{Tr}_1^m(1)$ and
$p_m((\delta + \delta^{2^m})^{-1}) \neq 0$, then `permPolyT1 m δ` is P$c$N for every
$c \in \mathbb{F}_{2^m} \setminus \{1\}$. -/
theorem isPcN_permPolyT1_not_mem {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) {δ c : K}
    (hδ_not : δ ∉ IntermediateField.frobeniusPow (ZMod 2) K m)
    (hδ_tr : Algebra.trace (ZMod 2) K δ =
      Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) K m) 1)
    (hδ_will : (williamsPoly m).eval (δ + quadConj 2 m δ)⁻¹ ≠ 0)
    (hc : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m) (hc1 : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT1 m δ).eval x) c := by
  classical
  let _ := Fintype.ofFinite K; let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hc2 : c ^ 2 = c := by simpa using (mem_frobeniusPow_zmod_iff (p := 2)).mp hc
    have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
    have hc0 : c = 0 :=
      (mul_eq_zero.mp (by linear_combination hc2 + c * h2K : c * (c + 1) = 0)).resolve_right
        fun h ↦ hc1 (CharTwo.add_eq_zero.mp h)
    have h4 : ∀ x : K, x ^ 4 = x := by simpa using pow_two_pow_card hcard
    have hinv : ∀ u : K, u ^ 2 = u → u = 0 ∨ u = 1 := fun u hu ↦
      (mul_eq_zero.mp (by linear_combination hu + u * h2K : u * (u + 1) = 0)).imp id
        CharTwo.add_eq_zero.mp
    have hδ2 : δ ^ 2 ≠ δ := fun h ↦ hδ_not ((mem_frobeniusPow_zmod_iff (p := 2)).mpr (by simpa))
    have hδ_sq : δ ^ 2 + δ = 1 := (hinv (δ ^ 2 + δ) (by
      rw [add_pow_expChar, ← pow_mul, show 2 * 2 = 4 by norm_num, h4, add_comm])).resolve_left
      fun h0 ↦ hδ2 (CharTwo.add_eq_zero.mp h0)
    have hδ3 : δ ^ 3 = 1 := by linear_combination (δ + 1) * hδ_sq - δ ^ 2 * h2K
    have hδ1_3 : (δ + 1) ^ 3 = 1 := by
      linear_combination hδ3 + hδ_sq + (δ ^ 2 + δ + 1) * h2K
    have hF : ∀ x : K, (permPolyT1 1 δ).eval x = 1 + x := fun x ↦ by
      rw [eval_permPolyT1, pow_one, show 2 ^ (2 * 1 - 2) + 2 ^ (1 - 2) + 1 = 3 by norm_num]
      rcases hinv (x ^ 2 + x) (by
        rw [add_pow_expChar, ← pow_mul, show 2 * 2 = 4 by norm_num, h4, add_comm]) with hu | hu
      · rw [hu, zero_add, hδ3]
      · rw [hu, add_comm 1 δ, hδ1_3]
    rw [hc0, isPcN_zero_iff_bijective]
    exact Finite.injective_iff_bijective.mp fun x₁ x₂ hEq ↦ add_left_cancel (by
      simpa only [hF] using hEq)
  have hm_pos : 0 < m := by omega
  rw [mem_frobeniusPow_zmod_iff (p := 2)] at hc
  have h1c_pow : (1 + c) ^ (2 ^ m) = 1 + c := by rw [add_pow_expChar_pow, one_pow, hc]
  have h1c_ne : 1 + c ≠ 0 := fun h ↦ hc1 (CharTwo.add_eq_zero.mp h).symm
  set t := relTrace 2 m (2 * m) δ; set t4 := relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2)))
  have ht4_4 : t4 ^ 4 = t := by simpa using relTrace_pow_sub_eq (r := 2) hm2 hm_pos hcard δ
  have ht2_eq : t4 ^ 2 = relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 1))) := by
    dsimp only [t4]; rw [← relTrace_sq, ← pow_mul, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have hno := no_cubic_root_in_frobPow_of_williams hm2 hcard hδ_not hδ_tr hδ_will (Or.inl rfl)
  rw [isPcN_iff, cDifferentialUniformity_eq_iff]
  have hentry : ∀ a b : K, cDDTEntry (fun x ↦ (permPolyT1 m δ).eval x) c a b = 1 := fun a b ↦ by
    have hsum := cDDTEntry_permPolyT1_gen_eq_sum_filter hm2 hcard δ c a b
    have hfilt : (Finset.univ (α := K)).filter (t1GenS0Pred m δ c a) = {0} := by
      ext β; simp only [mem_filter, mem_univ, true_and, mem_singleton, t1GenS0Pred]
      refine ⟨fun ⟨hu, hw0⟩ ↦ ?_, fun h ↦ by
        subst h; simp [t1GenLinearShift, t1GenShiftRest, relTrace_zero two_ne_zero]⟩
      rw [relTrace_mul_of_pow_eq 2 m (2 * m) h1c_pow] at hu
      have hβ : relTrace 2 m (2 * m) β = 0 := (mul_eq_zero.mp hu).resolve_left h1c_ne
      have hβ2 : relTrace 2 m (2 * m) (β ^ 2) = 0 := by rw [relTrace_sq, hβ, zero_pow two_ne_zero]
      have hu' : relTrace 2 m (2 * m) ((1 + c) * β) = 0 := by
        rw [relTrace_mul_of_pow_eq 2 m (2 * m) h1c_pow, hβ, mul_zero]
      rw [t1GenS0Pred_shift_rewrite hm2 hcard δ c a β hu', hβ, hβ2] at hw0
      simp only [mul_zero, zero_pow (by decide : 4 ≠ 0), add_zero] at hw0
      set γ := (1 + c) * β; by_contra hβ_ne
      have hγ_ne : γ ≠ 0 := mul_ne_zero h1c_ne hβ_ne
      have ht_ne : t ≠ 0 := fun h0 ↦ hδ_not <| (mem_frobeniusPow_zmod_iff (p := 2)).mpr (by
        dsimp only [t] at h0; rw [relTrace_two_mul 2 hm_pos, CharTwo.add_eq_zero] at h0
        exact h0.symm)
      have ht4_ne : t4 ≠ 0 := fun h0 ↦ ht_ne (by rw [← ht4_4, h0]; norm_num)
      have hβ_pow : β ^ (2 ^ m) = β :=
        (CharTwo.add_eq_zero.mp (by rwa [relTrace_two_mul 2 hm_pos] at hβ)).symm
      have hγ_pow : γ ^ (2 ^ m) = γ := by rw [mul_pow, h1c_pow, hβ_pow]
      have hZ_pow : (t * t4 ^ 2 * γ) ^ (2 ^ m) = t * t4 ^ 2 * γ := by
        rw [mul_pow, mul_pow, relTrace_two_mul_pow_eq hm_pos hcard,
          pow_right_comm t4, relTrace_two_mul_pow_eq hm_pos hcard, hγ_pow]
      have hcub : (t * t4 ^ 2 * γ) ^ 3 + t * t4 ^ 2 * γ + (t4 ^ 2)⁻¹ = 0 := by
        have heq : ((t * t4 ^ 2 * γ) ^ 3 + t * t4 ^ 2 * γ + (t4 ^ 2)⁻¹) * (t4 ^ 2 * γ) =
            γ + t ^ 2 * γ ^ 2 + t ^ 5 * γ ^ 4 := by
          rw [← ht4_4]; field_simp [ht4_ne]; ring
        rw [hw0, mul_eq_zero] at heq
        exact heq.resolve_right (mul_ne_zero (pow_ne_zero 2 ht4_ne) hγ_ne)
      exact hno (t * t4 ^ 2 * γ) hZ_pow (by rw [← ht2_eq]; exact hcub)
    simp only [hfilt, Finset.sum_singleton, zero_mul, map_zero, AddChar.map_zero_eq_one] at hsum
    exact_mod_cast hsum
  exact ⟨fun a b _ ↦ (hentry a b).le, 0, 0, fun h ↦ absurd h hc1, hentry 0 0⟩

/-- **Theorem 3.1(2), outside-subfield multiplier part**: over a finite field $K$
of characteristic $2$ and cardinality $2^{2m}$ ($m \ge 1$), if $\delta \in K \setminus
\mathbb{F}_{2^m}$ satisfies $\mathrm{Tr}_1^{2m}(\delta) = \mathrm{Tr}_1^m(1)$ and
$p_m((\delta + \delta^{2^m})^{-1}) \neq 0$, then the $c$-differential uniformity of
`permPolyT1 m δ` is at most $4$ for every $c \in K \setminus \mathbb{F}_{2^m}$. -/
theorem cDifferentialUniformity_le_four_permPolyT1_not_mem {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) {δ c : K}
    (hδ_not : δ ∉ IntermediateField.frobeniusPow (ZMod 2) K m)
    (hδ_tr : Algebra.trace (ZMod 2) K δ =
      Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) K m) 1)
    (hδ_will : (williamsPoly m).eval (δ + quadConj 2 m δ)⁻¹ ≠ 0)
    (hc : c ∉ IntermediateField.frobeniusPow (ZMod 2) K m) :
    cDifferentialUniformity (fun x : K ↦ (permPolyT1 m δ).eval x) c ≤ 4 := by
  classical
  let _ := Fintype.ofFinite K; let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [cDifferentialUniformity_le_iff]; intro a b _
    rw [cDDTEntry_def]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (by omega)
  have hm_pos : 0 < m := by omega
  have h1c_ne : 1 + c ≠ 0 := fun h ↦ hc ((CharTwo.add_eq_zero.mp h).symm ▸ one_mem _)
  set t := relTrace 2 m (2 * m) δ; set t4 := relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2)))
  have ht_ne : t ≠ 0 := fun h0 ↦ hδ_not <| (mem_frobeniusPow_zmod_iff (p := 2)).mpr (by
    dsimp only [t] at h0; rw [relTrace_two_mul 2 hm_pos, CharTwo.add_eq_zero] at h0; exact h0.symm)
  have ht4_4 : t4 ^ 4 = t := by simpa using relTrace_pow_sub_eq (r := 2) hm2 hm_pos hcard δ
  have ht4_ne : t4 ≠ 0 := fun h0 ↦ ht_ne (by rw [← ht4_4, h0]; norm_num)
  set μ := relTrace 2 m (2 * m) (1 + c)⁻¹
  have hno := no_cubic_root_in_frobPow_of_williams hm2 hcard hδ_not hδ_tr hδ_will (Or.inr rfl)
  rw [cDifferentialUniformity_le_iff]; intro a b _
  set x₀ := relTrace 2 m (2 * m) (a ^ (2 ^ (m - 2)))
  set B' := μ * x₀ ^ 4 + t; set C₀ := 1 + μ * x₀ ^ 2 + μ * t4 * x₀
  let S := (Finset.univ (α := K)).filter (t1GenS0Pred m δ c a)
  have hS_card : S.card ≤ 4 := by
    have hγ_eq : ∀ β ∈ S, let γ := (1 + c) * β
        t * B' ^ 4 * γ ^ 4 + B' ^ 2 * γ ^ 2 + C₀ * γ = 0 := fun β hβ ↦ by
      obtain ⟨hu, hw0⟩ := (mem_filter.mp hβ).2; set γ := (1 + c) * β
      have hγ_pow : γ ^ (2 ^ m) = γ :=
        (CharTwo.add_eq_zero.mp (by rwa [relTrace_two_mul 2 hm_pos] at hu)).symm
      have htrβ : relTrace 2 m (2 * m) β = μ * γ := by
        rw [show β = (1 + c)⁻¹ * γ by dsimp only [γ]; field_simp [h1c_ne],
          mul_comm (1 + c)⁻¹ γ, relTrace_mul_of_pow_eq 2 m (2 * m) hγ_pow, mul_comm]
      have htrβ2 : relTrace 2 m (2 * m) (β ^ 2) = μ ^ 2 * γ ^ 2 := by
        rw [relTrace_sq, htrβ, mul_pow]
      rw [t1GenS0Pred_shift_rewrite hm2 hcard δ c a β hu, htrβ, htrβ2] at hw0
      rw [← hw0]; dsimp only [B', C₀]
      simp only [add_pow_expChar, show (4 : ℕ) = 2 ^ 2 by norm_num, add_pow_expChar_pow]; ring
    by_cases hB : B' = 0
    · have hC_ne : C₀ ≠ 0 := fun hC0 ↦ by
        have hμx : μ * x₀ ^ 4 = t := CharTwo.add_eq_zero.mp (by simpa [B'] using hB)
        have hx0_ne : x₀ ≠ 0 := fun h0 ↦ ht_ne (by simpa [h0] using hμx.symm)
        have hZ_pow : ((t4 ^ 2)⁻¹ * x₀) ^ (2 ^ m) = (t4 ^ 2)⁻¹ * x₀ := by
          rw [mul_pow, inv_pow, pow_right_comm t4, relTrace_two_mul_pow_eq hm_pos hcard,
            relTrace_two_mul_pow_eq hm_pos hcard]
        have hcub : ((t4 ^ 2)⁻¹ * x₀) ^ 3 + (t4 ^ 2)⁻¹ * x₀ + t4⁻¹ = 0 := by
          have hC' : x₀ ^ 4 * C₀ = x₀ ^ 4 + (μ * x₀ ^ 4) * x₀ ^ 2 + (μ * x₀ ^ 4) * t4 * x₀ := by
            dsimp only [C₀]; ring
          rw [hC0, mul_zero, hμx, ← ht4_4] at hC'
          have hC'' : x₀ ^ 3 + t4 ^ 4 * x₀ + t4 ^ 5 = 0 :=
            mul_left_cancel₀ hx0_ne (by linear_combination -hC')
          field_simp [ht4_ne]; linear_combination hC''
        exact hno ((t4 ^ 2)⁻¹ * x₀) hZ_pow hcub
      have hS_sub : S ⊆ {0} := fun β hβ ↦ by
        have h1 := hγ_eq β hβ; rw [hB, zero_pow (by decide : 4 ≠ 0), zero_pow two_ne_zero] at h1
        simp only [mul_zero, zero_mul, zero_add] at h1
        exact mem_singleton.mpr
          ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hC_ne)).resolve_left h1c_ne)
      exact (Finset.card_le_card hS_sub).trans (by simp)
    · let P : K[X] := C (t * B' ^ 4) * X ^ 4 + C (B' ^ 2) * X ^ 2 + C C₀ * X
      have hP_ne : P ≠ 0 := fun h0 ↦ mul_ne_zero ht_ne (pow_ne_zero 4 hB) <| by
        have hc4 := congrArg (fun p : K[X] ↦ p.coeff 4) h0
        simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_zero] at hc4
        simpa using hc4
      have hP_deg : P.natDegree ≤ 4 := by dsimp only [P]; compute_degree!
      have hcard_inj : S.card ≤ (S.image fun β ↦ (1 + c) * β).card := by
        rw [Finset.card_image_of_injective _ (mul_right_injective₀ h1c_ne)]
      have himg_sub : (S.image fun β ↦ (1 + c) * β) ⊆ P.roots.toFinset := fun γ hγ ↦ by
        rcases Finset.mem_image.mp hγ with ⟨β, hβ, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]; simpa [P] using hγ_eq β hβ
      exact hcard_inj.trans ((Finset.card_le_card himg_sub).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)))
  rw [← Nat.cast_le (α := ℝ), ← Complex.natCast_re,
    cDDTEntry_permPolyT1_gen_eq_sum_filter hm2 hcard δ c a b, Complex.re_sum]
  refine (Finset.sum_le_sum fun β _ ↦ ?_).trans (by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hS_card)
  rw [stdAddChar_zmod_two_eq_ite]; split_ifs <;> norm_num

/-- **Lemma 2.2**: over a finite field $K$ of characteristic $2$ and cardinality
$2^{2m}$ ($m \ge 1$), if either $\delta \in \mathbb{F}_{2^m}$, or
$\delta \in K \setminus \mathbb{F}_{2^m}$ with
$\mathrm{Tr}_1^{2m}(\delta) = \mathrm{Tr}_1^m(1)$ and
$p_m((\delta + \delta^{2^m})^{-1}) \neq 0$, then `permPolyT1 m δ` is a permutation polynomial
of $K$. -/
theorem isPermutation_permPolyT1 {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) {δ : K}
    (hδ : δ ∈ IntermediateField.frobeniusPow (ZMod 2) K m ∨
      (δ ∉ IntermediateField.frobeniusPow (ZMod 2) K m ∧
        Algebra.trace (ZMod 2) K δ =
          Algebra.trace (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) K m) 1 ∧
        (williamsPoly m).eval (δ + quadConj 2 m δ)⁻¹ ≠ 0)) :
    (permPolyT1 m δ).IsPermutation := by
  rcases hδ with hmem | ⟨hnot, htr, hwill⟩
  · exact isPermutation_permPolyT1_of_mem hm hcard hmem
  · rw [isPermutation_iff_isPcN_zero]
    exact isPcN_permPolyT1_not_mem hm hcard hnot htr hwill (zero_mem _) zero_ne_one

end Papers.arxiv_2310_20205
