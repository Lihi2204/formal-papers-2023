module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirpa Garg, Sartaj Ul Hasan, Pantelimon
   Stanica, "The differential properties of certain permutation polynomials over finite fields",
   arXiv:2310.20205 (v1), https://arxiv.org/abs/2310.20205, DOI:
   https://doi.org/10.1142/S012905412550008X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CDiffUniformity
public import PaperLib.FieldTheory.Finite.QuadraticWalsh
public import PaperLib.FieldTheory.Finite.WilliamsCubic
public import PaperLib.FieldTheory.Finite.GoldWalsh
public import Papers.arxiv_2310_20205.WalshLemmas

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Half-Subfield Exponent-$1$ Binary Permutations over $\mathbb{F}_{2^{2m}}$

Formalizes $F(X) = (X^{2^m} + X + \delta)^{2^{2m - 2} + 2^{m - 2} + 1} + X$ over
$\mathbb{F}_{2^{2m}}$ ($\delta \in \mathbb{F}_{2^m}$) from Lemma 2.2 and
Theorem 3.1(1) of Garg, Hasan, and Stănică (`arXiv:2310.20205`), plus a
genuine-carrier counterexample at $m = 1$, under standard Lean axioms.

## Main declarations
`permPolyT1`, `permPolyT1_def`, `eval_permPolyT1`, `eval_permPolyT1_eq`,
`eval_permPolyT1_of_mem_frobeniusPow`, `isPcN_permPolyT1_of_mem`, `isAPcN_permPolyT1_of_not_mem`,
`cDifferentialUniformity_permPolyT1_of_mem_frobeniusPow`, `isPermutation_permPolyT1_of_mem`,
`counterexample_T1_one_m_one_galoisField_two_two` (in `Papers.arxiv_2310_20205`).

## Source correspondence & formalization notes
* Lemma 2.2 (`\label{L02}`, lines 162–171, $\delta \in \mathbb{F}_{2^m}$):
  `isPermutation_permPolyT1_of_mem`. Theorem 3.1(1) (`\label{T1}`, lines 307–461):
  `eval_permPolyT1_eq`, `eval_permPolyT1_of_mem_frobeniusPow`, `isPcN_permPolyT1_of_mem`,
  `isAPcN_permPolyT1_of_not_mem`, `cDifferentialUniformity_permPolyT1_of_mem_frobeniusPow`.
* Boundary case at $m = 1$: literal Theorem 3.1(1) and Lemma 2.2 state $m \ge 1$, but at $m = 1$
  ($m - 2 = -1 < 0$) over `GaloisField 2 2` ($\mathbb{F}_4$) every $\delta \in \mathbb{F}_2$ and
  $c \in \mathbb{F}_4 \setminus \mathbb{F}_2$ yields ${}_c\Delta_F = 1 \neq 2$ for both
  $(x^2 + x + \delta)^3 + x$ and $(x^2 + x + \delta)^4 + x$; thus AP$c$N requires $m \ge 2$ while
  `isPcN_permPolyT1_of_mem` and `isPermutation_permPolyT1_of_mem` hold for all $m \ge 1$.
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

/-! ### 1. Polynomial Definition and Algebraic Expansion -/

/-- The polynomial $F(X) = (X^{2^m} + X + \delta)^{2^{2m - 2} + 2^{m - 2} + 1} + X$ over a
commutative semiring $K$ from Lemma 2.2 and Theorem 3.1. -/
noncomputable def permPolyT1 {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) : K[X] :=
  (X ^ (2 ^ m) + X + C δ) ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1) + X

/-- Definitional equation for `permPolyT1`. -/
theorem permPolyT1_def {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) :
    permPolyT1 m δ = (X ^ (2 ^ m) + X + C δ) ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1) + X := by rfl

/-- Evaluation formula for `permPolyT1`. -/
@[simp, grind =]
theorem eval_permPolyT1 {K : Type*} [CommSemiring K] (m : ℕ) (δ x : K) :
    (permPolyT1 m δ).eval x =
      (x ^ (2 ^ m) + x + δ) ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1) + x := by
  simp only [permPolyT1, eval_add, eval_pow, eval_X, eval_C]

private lemma charP_two_of_algebra (K : Type*) [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp (ZMod.charP 2)

private lemma natCard_frobeniusPow_two_mul {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hcard : Nat.card K = 2 ^ (2 * m)) :
    Nat.card (IntermediateField.frobeniusPow (ZMod 2) K m) = 2 ^ m := by
  have hk : Module.finrank (ZMod 2) K = 2 * m :=
    Nat.pow_right_injective (by norm_num : 1 < 2) <| by
      have h := (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)).symm.trans hcard
      rwa [Nat.card_zmod] at h
  rw [IntermediateField.natCard_frobeniusPow_of_dvd ⟨2, by rw [hk, mul_comm]⟩, Nat.card_zmod]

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

private lemma relTrace_pow_add_one {K : Type*} [Field K] [Finite K] [CharP K 2] {m r : ℕ}
    (hm : 0 < m) (hr : r ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (x : K) :
    relTrace 2 m (2 * m) (x ^ (2 ^ (m - r) + 1) + x ^ (2 ^ (2 * m - r) + 1)) =
      relTrace 2 m (2 * m) (x ^ (2 ^ (m - r))) * relTrace 2 m (2 * m) x := by
  rw [show x ^ (2 ^ (m - r) + 1) + x ^ (2 ^ (2 * m - r) + 1) =
    relTrace 2 m (2 * m) (x ^ (2 ^ (m - r))) * x by
      rw [← add_pow_two_pow_sub_eq_relTrace hm hr x, pow_add, pow_one, pow_add, pow_one, add_mul],
    relTrace_mul_of_pow_eq 2 m (2 * m) (relTrace_two_mul_pow_eq hm hcard _)]

/-- Explicit relative-trace expansion of `permPolyT1 m δ` over a field $K$ of characteristic $2$
and cardinality $2^{2m}$ ($m \ge 2$). -/
theorem eval_permPolyT1_eq {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ x : K) :
    (permPolyT1 m δ).eval x =
      relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1) + 1) + x ^ (2 ^ (2 * m - 1) + 1)) +
        δ * relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1))) +
        (δ ^ (2 ^ (m - 2) + 1) + δ ^ (2 ^ (2 * m - 2) + 1)) *
          relTrace 2 m (2 * m) (x ^ (2 ^ (m - 2))) +
        relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2))) *
          relTrace 2 m (2 * m) (x ^ (2 ^ (m - 2) + 1) + x ^ (2 ^ (2 * m - 2) + 1)) +
        δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) * relTrace 2 m (2 * m) x +
        x + δ ^ (2 ^ (2 * m - 2) + 2 ^ (m - 2) + 1) := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm_pos : 0 < m := by omega
  set z := relTrace 2 m (2 * m) x; set z0 := relTrace 2 m (2 * m) (x ^ (2 ^ (m - 2)))
  have hz_def : x ^ (2 ^ m) + x = z := by dsimp only [z]; rw [relTrace_two_mul 2 hm_pos, add_comm]
  have hz0_def : z0 = x ^ (2 ^ (m - 2)) + x ^ (2 ^ (2 * m - 2)) :=
    (add_pow_two_pow_sub_eq_relTrace hm_pos hm x).symm
  have hz_m2 : z ^ (2 ^ (m - 2)) = z0 := by
    rw [← hz_def, add_pow_expChar_pow, ← pow_mul, ← pow_add,
      show m + (m - 2) = 2 * m - 2 by omega, hz0_def, add_comm]
  have hz_2m2 : z ^ (2 ^ (2 * m - 2)) = z0 := by
    rw [← hz_def, add_pow_expChar_pow, ← pow_mul, ← pow_add 2 m (2 * m - 2),
      show m + (2 * m - 2) = 2 * m + (m - 2) by omega, pow_add 2 (2 * m) (m - 2),
      mul_comm (2 ^ (2 * m)), pow_mul, pow_two_pow_card hcard, hz0_def, add_comm]
  have hz0_sq : z0 ^ 2 = relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1))) := by
    rw [← relTrace_sq, ← pow_mul, ← pow_succ, show m - 2 + 1 = m - 1 by omega]
  rw [eval_permPolyT1, hz_def, pow_add, pow_add, pow_one, add_pow_expChar_pow,
    add_pow_expChar_pow, hz_2m2, hz_m2, relTrace_pow_add_one hm_pos (by omega) hcard x,
    relTrace_pow_add_one hm_pos hm hcard x, ← hz0_sq,
    ← add_pow_two_pow_sub_eq_relTrace hm_pos hm δ]
  simp only [pow_add δ, pow_one]; ring

/-- Specialization of `eval_permPolyT1_eq` when $\delta \in \mathbb{F}_{2^m}$
($\delta^{2^m} = \delta$). -/
theorem eval_permPolyT1_of_mem_frobeniusPow {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) {δ : K}
    (hδ : δ ^ (2 ^ m) = δ) (x : K) :
    (permPolyT1 m δ).eval x =
      relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1) + 1) + x ^ (2 ^ (2 * m - 1) + 1)) +
        δ * relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1))) +
        δ ^ (2 ^ (m - 1)) * relTrace 2 m (2 * m) x + x + δ ^ (2 ^ (m - 1) + 1) := by
  have hδ_2m2 : δ ^ (2 ^ (2 * m - 2)) = δ ^ (2 ^ (m - 2)) := by
    rw [show 2 * m - 2 = m + (m - 2) by omega, pow_add, pow_mul, hδ]
  have htrδ : relTrace 2 m (2 * m) (δ ^ (2 ^ (m - 2))) = 0 :=
    relTrace_of_pow_eq (by omega) (by rw [← pow_mul, mul_comm (2 ^ (m - 2)), pow_mul, hδ])
  rw [eval_permPolyT1_eq hm hcard, pow_add δ (2 ^ (m - 2)) 1, pow_add δ (2 ^ (2 * m - 2)) 1,
    pow_add δ (2 ^ (m - 2)) (2 ^ (2 * m - 2)), pow_add δ (2 ^ (2 * m - 2) + 2 ^ (m - 2)) 1,
    pow_add δ (2 ^ (2 * m - 2)) (2 ^ (m - 2)), hδ_2m2, CharTwo.add_self_eq_zero, zero_mul,
    add_zero, htrδ, zero_mul, add_zero, ← pow_add, show 2 ^ (m - 2) + 2 ^ (m - 2) = 2 ^ (m - 1) by
      rw [← two_mul, ← pow_succ']; congr 1; omega, ← pow_add]

/-! ### 2. Weil-Sum Reduction and Subfield Theorem 3.1(1) -/

private lemma trace_mul_relTrace_two_mul {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) (x y : K) :
    Algebra.trace (ZMod 2) K (x * relTrace 2 m (2 * m) y) =
      Algebra.trace (ZMod 2) K (relTrace 2 m (2 * m) x * y) := by
  rw [relTrace_two_mul 2 hm, relTrace_two_mul 2 hm, mul_add, add_mul, map_add, map_add]; congr 1
  rw [← trace_zmod_two_pow_two_pow (x ^ (2 ^ m) * y) m, mul_pow, ← pow_mul, ← pow_add,
    show m + m = 2 * m by omega, pow_two_pow_card hcard]

private noncomputable def t1LinearShift {K : Type*} [CommSemiring K] (m : ℕ) (δ c a β : K) :
    K :=
  relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1))) * relTrace 2 m (2 * m) β +
    relTrace 2 m (2 * m) (a ^ 2) * relTrace 2 m (2 * m) (β ^ 2) + (1 + c) * β +
    δ ^ 2 * relTrace 2 m (2 * m) ((1 + c) ^ 2 * β ^ 2) +
    δ ^ (2 ^ (m - 1)) * relTrace 2 m (2 * m) ((1 + c) * β)

private def t1S0Pred {K : Type*} [CommSemiring K] (m : ℕ) (c a β : K) : Prop :=
  relTrace 2 m (2 * m) ((1 + c) * β) = 0 ∧
    (1 + c) * β + relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1))) * relTrace 2 m (2 * m) β +
      relTrace 2 m (2 * m) (a ^ 2) * relTrace 2 m (2 * m) (β ^ 2) = 0

private lemma add_pow_two_pow_add_one {K : Type*} [CommRing K] [CharP K 2] (r : ℕ) (x a : K) :
    (x + a) ^ (2 ^ r + 1) + x ^ (2 ^ r + 1) =
      a ^ (2 ^ r) * x + a * x ^ (2 ^ r) + a ^ (2 ^ r + 1) := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [pow_add, pow_one, pow_add, pow_one, pow_add, pow_one, add_pow_expChar_pow]
  linear_combination (x ^ (2 ^ r) * x) * (CharTwo.two_eq_zero : (2 : K) = 0)

private lemma cDDTEntry_permPolyT1_weilSum {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {δ : K} (hδ : δ ^ (2 ^ m) = δ) (c a b : K) :
    (2 : ℂ) ^ (2 * m) * (cDDTEntry (fun x : K ↦ (permPolyT1 m δ).eval x) c a b : ℂ) =
      ∑ β : K, ZMod.stdAddChar (Algebra.trace (ZMod 2) K
          (β * ((permPolyT1 m δ).eval a + b + c * δ ^ (2 ^ (m - 1) + 1)))) *
        walshTransform
          (goldBinomTraceForm (m - 1) (2 * m - 1) (relTrace 2 m (2 * m) ((1 + c) * β)))
          (t1LinearShift m δ c a β) := by
  let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero; have hm_pos : 0 < m := by omega
  let F : K → K := fun x ↦ (permPolyT1 m δ).eval x
  rw [two_pow_mul_cDDTEntry_eq_sum_zmod hcard]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [walshTransform_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]; congr 1
  let tr := relTrace 2 m (2 * m) (R := K)
  let evalF := eval_permPolyT1_of_mem_frobeniusPow hm hcard hδ
  have hF_diff : F (x + a) + F x = tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x) +
      tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1)))) + (F a + δ ^ (2 ^ (m - 1) + 1)) := by
    dsimp only [F]; rw [evalF (x + a), evalF x, evalF a]
    have hq : tr ((x + a) ^ (2 ^ (m - 1) + 1) + (x + a) ^ (2 ^ (2 * m - 1) + 1)) +
        tr (x ^ (2 ^ (m - 1) + 1) + x ^ (2 ^ (2 * m - 1) + 1)) =
        tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x) +
          tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1)))) +
          tr (a ^ (2 ^ (m - 1) + 1) + a ^ (2 ^ (2 * m - 1) + 1)) := by
      dsimp only [tr]; simp only [← relTrace_add 2 m (2 * m)]; congr 1
      linear_combination add_pow_two_pow_add_one (m - 1) x a +
        add_pow_two_pow_add_one (2 * m - 1) x a
    rw [add_pow_expChar_pow, relTrace_add 2 m (2 * m) (x ^ _), relTrace_add 2 m (2 * m) x a]
    dsimp only [tr] at hq ⊢
    linear_combination hq + (δ * tr (x ^ (2 ^ (m - 1))) + δ ^ (2 ^ (m - 1)) * tr x + x) * h2K
  set u := tr ((1 + c) * β); set γ := (1 + c) * β
  have hu_pow : u ^ (2 ^ m) = u := relTrace_two_mul_pow_eq hm_pos hcard _
  have hT_d1 : Algebra.trace (ZMod 2) K (γ * (δ * tr (x ^ (2 ^ (m - 1))))) =
      Algebra.trace (ZMod 2) K ((δ ^ 2 * tr ((1 + c) ^ 2 * β ^ 2)) * x) := by
    rw [← mul_assoc, trace_mul_relTrace_two_mul hm_pos hcard, mul_comm γ δ,
      relTrace_mul_of_pow_eq 2 m (2 * m) hδ, ← trace_zmod_two_pow_two_pow _ (m + 1), mul_pow,
      mul_pow, ← pow_mul, ← pow_add, show m - 1 + (m + 1) = 2 * m by omega,
      pow_two_pow_card hcard, pow_add, pow_one, pow_mul, hδ, pow_mul, hu_pow, ← relTrace_sq,
      mul_pow]
  have hT_a1 : Algebra.trace (ZMod 2) K
      (β * tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x)) =
      Algebra.trace (ZMod 2) K ((tr (a ^ (2 ^ (m - 1))) * tr β) * x) := by
    rw [trace_mul_relTrace_two_mul hm_pos hcard,
      add_pow_two_pow_sub_eq_relTrace hm_pos (by omega) a]
    congr 1; dsimp only [tr]; ring
  have hT_a2 : Algebra.trace (ZMod 2) K
      (β * tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1))))) =
      Algebra.trace (ZMod 2) K ((tr (a ^ 2) * tr (β ^ 2)) * x) := by
    have hx_tr : (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1))) ^ 2 = tr x := by
      dsimp only [tr]; rw [add_pow_expChar, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ,
        show m - 1 + 1 = m by omega, show 2 * m - 1 + 1 = 2 * m by omega,
        pow_two_pow_card hcard, relTrace_two_mul 2 hm_pos, add_comm]
    rw [trace_mul_relTrace_two_mul hm_pos hcard, ← trace_zmod_two_pow_two_pow _ 1, pow_one,
      mul_pow, mul_pow, ← relTrace_sq, hx_tr, ← mul_assoc,
      trace_mul_relTrace_two_mul hm_pos hcard,
      relTrace_mul_of_pow_eq 2 m (2 * m) (relTrace_two_mul_pow_eq hm_pos hcard _),
      mul_comm (tr (β ^ 2))]
  have hT_d2 : Algebra.trace (ZMod 2) K (γ * (δ ^ (2 ^ (m - 1)) * tr x)) =
      Algebra.trace (ZMod 2) K ((δ ^ (2 ^ (m - 1)) * u) * x) := by
    rw [← mul_assoc, trace_mul_relTrace_two_mul hm_pos hcard, mul_comm γ _,
      relTrace_mul_of_pow_eq 2 m (2 * m) (by rw [← pow_mul, mul_comm (2 ^ (m - 1)), pow_mul, hδ])]
  have hT_const : Algebra.trace (ZMod 2) K (γ * δ ^ (2 ^ (m - 1) + 1)) +
      Algebra.trace (ZMod 2) K (β * (F a + δ ^ (2 ^ (m - 1) + 1) + b)) =
      Algebra.trace (ZMod 2) K (β * (F a + b + c * δ ^ (2 ^ (m - 1) + 1))) := by
    rw [← map_add]; congr 1; dsimp only [γ]; linear_combination (β * δ ^ (2 ^ (m - 1) + 1)) * h2K
  rw [show β * (cDerivative F c a x - b) = γ * F x +
      β * tr ((a ^ (2 ^ (m - 1)) + a ^ (2 ^ (2 * m - 1))) * x) +
      β * tr (a * (x ^ (2 ^ (m - 1)) + x ^ (2 ^ (2 * m - 1)))) +
      β * (F a + δ ^ (2 ^ (m - 1) + 1) + b) by
    rw [cDerivative_charTwo, CharTwo.sub_eq_add]; dsimp only [γ]
    linear_combination β * hF_diff - (β * F x) * h2K,
    show F x = _ from evalF x, mul_add γ, mul_add γ, mul_add γ, mul_add γ]
  simp only [map_add]
  rw [trace_mul_relTrace_two_mul hm_pos hcard γ, hT_d1, hT_d2, hT_a1, hT_a2,
    goldBinomTraceForm_apply, CharTwo.sub_eq_add, ← hT_const]
  dsimp only [t1LinearShift, u, tr, F, γ]; simp only [add_mul, map_add]; abel

private lemma padicValNat_two_eq {x : ℕ} (v : ℕ) (hx : x ≠ 0) (h1 : 2 ^ v ∣ x)
    (h2 : ¬ 2 ^ (v + 1) ∣ x) : padicValNat 2 x = v := by
  rw [Nat.padicValNat_def]
  have := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hx).mp h1
  have := mt (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hx).mpr h2; omega

private lemma relTrace_one_add_sq {K : Type*} [Field K] [CharP K 2] {m : ℕ} (hm : 0 < m)
    (y : K) : relTrace 2 1 m y + (relTrace 2 1 m y) ^ 2 = relTrace 2 m (2 * m) y := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  rw [← relTrace_sq, relTrace_def, relTrace_def, relTrace_two_mul 2 hm, Nat.div_one, hm_eq,
    Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_congr rfl fun i _ ↦ (by
      rw [one_mul, one_mul, ← pow_mul, pow_succ', mul_comm 2] :
      y ^ (2 ^ (1 * (i + 1))) = (y ^ 2) ^ (2 ^ (1 * i))),
    show (y ^ 2) ^ (2 ^ (1 * (m - 1))) = y ^ (2 ^ m) by
      rw [one_mul, ← pow_mul, ← pow_succ', ← hm_eq], ← hm_eq]
  simp only [one_mul, mul_zero, pow_zero, pow_one]
  linear_combination (∑ i ∈ Finset.range (m - 1), (y ^ 2) ^ (2 ^ i)) *
    (CharTwo.two_eq_zero : (2 : K) = 0)

private lemma walshTransform_t1_s1_eq_zero {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {δ : K} (hδ : δ ^ (2 ^ m) = δ) {c a β : K}
    (hu : relTrace 2 m (2 * m) ((1 + c) * β) ≠ 0) :
    walshTransform (goldBinomTraceForm (m - 1) (2 * m - 1)
        (relTrace 2 m (2 * m) ((1 + c) * β))) (t1LinearShift m δ c a β) = 0 := by
  let _ : CharP K 2 := charP_two_of_algebra K
  have hm_pos : 0 < m := (by omega); have hk_pos : 0 < 2 * m := by omega
  have hab_lt : m - 1 < 2 * m - 1 := by omega
  have hgcd_eq : Nat.gcd (2 * m - 1 - (m - 1)) (2 * m) = m := by
    rw [show 2 * m - 1 - (m - 1) = m by omega, Nat.gcd_eq_left ⟨2, by ring⟩]
  set u := relTrace 2 m (2 * m) ((1 + c) * β)
  have hmem_fix := relTrace_two_mul_pow_eq hm_pos hcard
  have hu_mem : u ^ (2 ^ Nat.gcd (2 * m - 1 - (m - 1)) (2 * m)) = u := by
    rw [hgcd_eq]; exact hmem_fix _
  have hw_tr : relTrace 2 m (2 * m) (t1LinearShift m δ c a β) = u := by
    have hmul0 : ∀ x y : K, x ^ (2 ^ m) = x → y ^ (2 ^ m) = y →
        relTrace 2 m (2 * m) (x * y) = 0 := fun _ _ hx hy ↦
      relTrace_of_pow_eq hm_pos (by rw [mul_pow, hx, hy])
    have hδp : ∀ k : ℕ, (δ ^ k) ^ (2 ^ m) = δ ^ k := fun _ ↦ by rw [pow_right_comm, hδ]
    dsimp only [t1LinearShift]; simp only [relTrace_add 2 m (2 * m)]
    rw [hmul0 _ _ (hmem_fix _) (hmem_fix _), hmul0 _ _ (hmem_fix _) (hmem_fix _),
      hmul0 _ _ (hδp _) (hmem_fix _), hmul0 _ _ (hδp _) (hmem_fix _)]; ring
  rcases Nat.even_or_odd m with _ | hm_odd
  · refine walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero hcard hk_pos hab_lt.le
      hu_mem (by rw [hgcd_eq, hw_tr]; exact hu)
  · have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
    have hv_odd : ∀ k : ℕ, k % 2 = 1 → padicValNat 2 k = 0 := fun k hk ↦
      padicValNat_two_eq 0 (by omega) (one_dvd _) (by omega)
    have hne : ¬ (m - 1 ≠ 0 ∧ padicValNat 2 (m - 1) = padicValNat 2 (2 * m - 1) ∧
        padicValNat 2 (2 * m - 1) < padicValNat 2 (2 * m)) := fun ⟨_, heq, _⟩ ↦ by
      rw [hv_odd (2 * m - 1) (by omega), Nat.padicValNat_def] at heq
      have := (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) (by omega : m - 1 ≠ 0)).mp
        (by rw [pow_one]; exact ⟨(m - 1) / 2, by omega⟩); omega
    obtain ⟨η, hη_pow, hη_ne, _, hwalsh_eq⟩ := exists_pow_two_pow_add_one_eq_and_walshTransform_eq
      hcard hk_pos hab_lt hu_mem hu hne (t1LinearShift m δ c a β)
    rw [hgcd_eq] at hη_pow; rw [hwalsh_eq]
    have hv2m : padicValNat 2 (2 * m) = 1 :=
      padicValNat_two_eq 1 (by omega) (by rw [pow_one]; exact ⟨m, rfl⟩) (by omega)
    have hgcd2 : Nat.gcd (2 * m - 1 + (m - 1)) (2 * m) = 1 := by
      rw [show 2 * m - 1 + (m - 1) = 3 * m - 2 by omega]
      set g := Nat.gcd (3 * m - 2) (2 * m)
      have hcop : Nat.Coprime g 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
        have := dvd_trans h (Nat.gcd_dvd_left (3 * m - 2) (2 * m)); omega).symm
      exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_right (by
        rw [one_mul, show 2 = 3 * m - (3 * m - 2) by omega]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left
          (Nat.gcd_dvd_right _ _)) 3) (Nat.gcd_dvd_left _ _)))
    refine walshTransform_goldBinom_case2 hcard hk_pos hab_lt
      (by rw [show 2 * m - 1 - (m - 1) = m by omega, hv_odd m hm_mod, hv2m])
      (by rw [show 2 * m - 1 + (m - 1) = 3 * m - 2 by omega, hv_odd (3 * m - 2) (by omega),
        hv2m]) ?_
    rw [hgcd_eq, hgcd2, show 2 * m / 2 = m by omega, relTrace_self 2 hm_pos]
    intro htr0
    have hsum0 := congrArg (fun t : K ↦ t + t ^ 2) htr0
    rw [relTrace_one_add_sq hm_pos, relTrace_add 2 m (2 * m),
      relTrace_of_pow_eq hm_pos (one_pow _), add_zero, div_eq_mul_inv, mul_comm _ η⁻¹,
      relTrace_mul_of_pow_eq 2 m (2 * m) (by rw [inv_pow, hη_pow]), hw_tr, mul_comm η⁻¹,
      ← div_eq_mul_inv, zero_pow two_ne_zero, add_zero] at hsum0
    exact div_ne_zero hu hη_ne hsum0

private lemma cDDTEntry_permPolyT1_eq_sum_filter {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {δ : K} (hδ : δ ^ (2 ^ m) = δ) (c a b : K) [DecidablePred (t1S0Pred m c a)] :
    (cDDTEntry (fun x : K ↦ (permPolyT1 m δ).eval x) c a b : ℂ) =
      ∑ β ∈ (Finset.univ (α := K)).filter (t1S0Pred m c a),
        ZMod.stdAddChar (Algebra.trace (ZMod 2) K
          (β * ((permPolyT1 m δ).eval a + b + c * δ ^ (2 ^ (m - 1) + 1)))) := by
  let _ : CharP K 2 := charP_two_of_algebra K; let _ := Classical.decEq K
  have hK : (Fintype.card K : ℂ) = (2 : ℂ) ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card, hcard, Nat.cast_pow, Nat.cast_ofNat]
  let χ : K → ℂ := fun β ↦ ZMod.stdAddChar (Algebra.trace (ZMod 2) K
    (β * ((permPolyT1 m δ).eval a + b + c * δ ^ (2 ^ (m - 1) + 1))))
  have hweil := cDDTEntry_permPolyT1_weilSum hm hcard hδ c a b
  have hterm : ∀ β : K, χ β * walshTransform (goldBinomTraceForm (m - 1) (2 * m - 1)
      (relTrace 2 m (2 * m) ((1 + c) * β))) (t1LinearShift m δ c a β) =
      if t1S0Pred m c a β then χ β * (2 : ℂ) ^ (2 * m) else 0 := fun β ↦ by
    by_cases hu : relTrace 2 m (2 * m) ((1 + c) * β) = 0
    · have hw : t1LinearShift m δ c a β = (1 + c) * β +
          relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1))) * relTrace 2 m (2 * m) β +
          relTrace 2 m (2 * m) (a ^ 2) * relTrace 2 m (2 * m) (β ^ 2) := by
        dsimp only [t1LinearShift]
        rw [hu, show relTrace 2 m (2 * m) ((1 + c) ^ 2 * β ^ 2) = 0 by
          rw [← mul_pow, relTrace_sq, hu, zero_pow two_ne_zero],
          mul_zero, add_zero, mul_zero, add_zero]; ring
      rw [hu, hw, walshTransform_goldBinom_zero (m - 1) (2 * m - 1), hK]
      simp only [t1S0Pred, hu, true_and]; split_ifs <;> simp
    · simp [t1S0Pred, hu, walshTransform_t1_s1_eq_zero hm hcard hδ hu]
  rw [Finset.sum_congr rfl (fun β _ ↦ hterm β), ← Finset.sum_filter, ← Finset.sum_mul] at hweil
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (hweil.trans (mul_comm _ _))

private lemma relTrace_two_mul_surjective {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) :
    ∀ y ∈ IntermediateField.frobeniusPow (ZMod 2) K m, ∃ z : K, relTrace 2 m (2 * m) z = y := by
  classical
  let _ : CharP K 2 := charP_two_of_algebra K
  let E := IntermediateField.frobeniusPow (ZMod 2) K m; let _ := Fintype.ofFinite E
  have hE_card : Nat.card E = 2 ^ m := natCard_frobeniusPow_two_mul hcard
  let φ : K →+ E :=
    { toFun := fun x ↦ ⟨relTrace 2 m (2 * m) x, relTrace_mem_frobeniusPow hm ⟨2, by ring⟩ hcard x⟩
      map_zero' := Subtype.ext (relTrace_zero two_ne_zero m (2 * m))
      map_add' := fun x y ↦ Subtype.ext (relTrace_add 2 m (2 * m) x y) }
  let _ := Fintype.ofFinite φ.range
  have hker_card : Nat.card φ.ker = 2 ^ m := (Nat.card_congr (α := φ.ker) (β := E)
    { toFun := fun z ↦ ⟨z.1, (mem_frobeniusPow_zmod_iff (p := 2)).mpr (CharTwo.add_eq_zero.mp (by
        rw [← relTrace_two_mul 2 hm]
        exact congrArg Subtype.val (AddMonoidHom.mem_ker.mp z.2))).symm⟩
      invFun := fun z ↦ ⟨z.1, AddMonoidHom.mem_ker.mpr <| Subtype.ext <|
        relTrace_of_pow_eq hm ((mem_frobeniusPow_zmod_iff (p := 2) (x := z.1)).mp z.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans hE_card
  have hrange_card : Fintype.card φ.range = Fintype.card E := by
    have hidx := AddSubgroup.card_mul_index φ.ker
    rw [hker_card, AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hcard,
      show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [← pow_add, ← two_mul]] at hidx
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hE_card]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) m) hidx
  intro y hy
  obtain ⟨⟨_, ⟨z, rfl⟩⟩, hz⟩ := ((Fintype.bijective_iff_injective_and_card
    (Subtype.val : φ.range → E)).mpr ⟨Subtype.val_injective, hrange_card⟩).2 ⟨y, hy⟩
  exact ⟨z, congrArg Subtype.val hz⟩

/-- **Theorem 3.1(1), subfield multiplier part**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$ ($m \ge 1$), if $\delta \in \mathbb{F}_{2^m}$ and
$c \in \mathbb{F}_{2^m} \setminus \{1\}$, then `permPolyT1 m δ` is P$c$N (${}_c\Delta_F = 1$). -/
theorem isPcN_permPolyT1_of_mem {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) {δ c : K}
    (hδ : δ ∈ IntermediateField.frobeniusPow (ZMod 2) K m)
    (hc : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m) (hc1 : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT1 m δ).eval x) c := by
  classical
  let _ := Fintype.ofFinite K; let _ : CharP K 2 := charP_two_of_algebra K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hδ2 : δ ^ 2 = δ := by simpa using (mem_frobeniusPow_zmod_iff (p := 2)).mp hδ
    have hc2 : c ^ 2 = c := by simpa using (mem_frobeniusPow_zmod_iff (p := 2)).mp hc
    have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
    have hc0 : c = 0 :=
      (mul_eq_zero.mp (by linear_combination hc2 + c * h2K : c * (c + 1) = 0)).resolve_right
        fun h ↦ hc1 (CharTwo.add_eq_zero.mp h)
    have h4 : ∀ x : K, x ^ 4 = x := by simpa using pow_two_pow_card hcard
    have hF : ∀ x : K, (permPolyT1 1 δ).eval x = x ^ 2 + δ := fun x ↦ by
      have hy : (x ^ 2 + x + δ) ^ 2 = x ^ 2 + x + δ := by
        rw [add_pow_expChar, add_pow_expChar, ← pow_mul, show 2 * 2 = 4 by norm_num, h4, hδ2]
        ring
      rw [eval_permPolyT1, pow_one, show 2 ^ (2 * 1 - 2) + 2 ^ (1 - 2) + 1 = 3 by norm_num,
        show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hy, ← sq, hy]
      linear_combination x * h2K
    rw [hc0, isPcN_zero_iff_bijective]
    refine Finite.injective_iff_bijective.mp fun x₁ x₂ hEq ↦ ?_
    rw [hF x₁, hF x₂] at hEq
    exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [add_pow_expChar]; linear_combination hEq + x₂ ^ 2 * h2K))
  rw [mem_frobeniusPow_zmod_iff (p := 2)] at hδ hc
  have h1c_pow : (1 + c) ^ (2 ^ m) = 1 + c := by rw [add_pow_expChar_pow _ _ 2 m, one_pow, hc]
  have h1c_ne : 1 + c ≠ 0 := fun h ↦ hc1 (CharTwo.add_eq_zero.mp h).symm
  rw [isPcN_iff, cDifferentialUniformity_eq_iff]
  have hentry : ∀ a b : K, cDDTEntry (fun x ↦ (permPolyT1 m δ).eval x) c a b = 1 := fun a b ↦ by
    have hsum := cDDTEntry_permPolyT1_eq_sum_filter hm2 hcard hδ c a b
    have hfilt : (Finset.univ (α := K)).filter (t1S0Pred m c a) = {0} := by
      ext β; simp only [mem_filter, mem_univ, true_and, mem_singleton, t1S0Pred]
      refine ⟨fun ⟨hu, hw0⟩ ↦ ?_, fun h ↦ by subst h; simp [relTrace_zero two_ne_zero]⟩
      rw [relTrace_mul_of_pow_eq 2 m (2 * m) h1c_pow] at hu
      have hβ : relTrace 2 m (2 * m) β = 0 := (mul_eq_zero.mp hu).resolve_left h1c_ne
      have hβ2 : relTrace 2 m (2 * m) (β ^ 2) = 0 := by rw [relTrace_sq, hβ, zero_pow two_ne_zero]
      simp only [hβ, hβ2, mul_zero, add_zero] at hw0
      exact (mul_eq_zero.mp hw0).resolve_left h1c_ne
    simp only [hfilt, Finset.sum_singleton, zero_mul, map_zero, AddChar.map_zero_eq_one] at hsum
    exact_mod_cast hsum
  exact ⟨fun a b _ ↦ (hentry a b).le, 0, 0, fun h ↦ absurd h hc1, hentry 0 0⟩

/-- **Theorem 3.1(1), outside-subfield multiplier part**: over a finite field $K$
of characteristic $2$ and cardinality $2^{2m}$ ($m \ge 2$), if $\delta \in \mathbb{F}_{2^m}$ and
$c \in K \setminus \mathbb{F}_{2^m}$, then `permPolyT1 m δ` is AP$c$N (${}_c\Delta_F = 2$). -/
theorem isAPcN_permPolyT1_of_not_mem {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) {δ c : K}
    (hδ : δ ∈ IntermediateField.frobeniusPow (ZMod 2) K m)
    (hc : c ∉ IntermediateField.frobeniusPow (ZMod 2) K m) :
    IsAPcN (fun x : K ↦ (permPolyT1 m δ).eval x) c := by
  classical
  let _ := Fintype.ofFinite K; let _ : CharP K 2 := charP_two_of_algebra K
  have hm_pos : 0 < m := by omega
  rw [mem_frobeniusPow_zmod_iff (p := 2)] at hδ
  have hc1 : c ≠ 1 := fun h ↦ hc (h ▸ one_mem _)
  have h1c_ne : 1 + c ≠ 0 := fun h ↦ hc1 (CharTwo.add_eq_zero.mp h).symm
  set μ := relTrace 2 m (2 * m) (1 + c)⁻¹
  have hμ_mem := relTrace_mem_frobeniusPow hm_pos ⟨2, by ring⟩ hcard (1 + c)⁻¹
  have hμ_pow : μ ^ (2 ^ m) = μ := (mem_frobeniusPow_zmod_iff (p := 2)).mp hμ_mem
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hc <| (mem_frobeniusPow_zmod_iff (p := 2)).mpr <| by
    dsimp only [μ] at h0; rw [relTrace_two_mul 2 hm_pos, CharTwo.add_eq_zero, inv_pow, inv_inj,
      add_pow_expChar_pow _ _ 2 m, one_pow] at h0; linear_combination -h0
  have htr_inv : ∀ γ : K, γ ^ (2 ^ m) = γ → relTrace 2 m (2 * m) ((1 + c)⁻¹ * γ) = μ * γ ∧
      relTrace 2 m (2 * m) (((1 + c)⁻¹ * γ) ^ 2) = μ ^ 2 * γ ^ 2 := fun γ hγ ↦
    have h1 : relTrace 2 m (2 * m) ((1 + c)⁻¹ * γ) = μ * γ := by
      rw [mul_comm (1 + c)⁻¹ γ, relTrace_mul_of_pow_eq 2 m (2 * m) hγ, mul_comm]
    ⟨h1, by rw [relTrace_sq, h1, mul_pow]⟩
  have hfilt_iff : ∀ a β : K, t1S0Pred m c a β ↔
      let A := relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1)))
      β = 0 ∨ (A ≠ 0 ∧ 1 + μ * A ≠ 0 ∧ β = (1 + c)⁻¹ * ((1 + μ * A) * (μ ^ 2 * A ^ 4)⁻¹)) := by
    intro a β; set A := relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1)))
    have hB : relTrace 2 m (2 * m) (a ^ 2) = A ^ 4 := by
      have hA2 : A ^ 2 = relTrace 2 m (2 * m) a := by
        dsimp only [A]; rw [← relTrace_sq, ← pow_mul, ← pow_succ, show m - 1 + 1 = m by omega,
          relTrace_two_mul 2 hm_pos, relTrace_two_mul 2 hm_pos, ← pow_mul, ← pow_add,
          show m + m = 2 * m by omega, pow_two_pow_card hcard, add_comm]
      rw [show A ^ 4 = (A ^ 2) ^ 2 by ring, hA2, relTrace_sq]
    dsimp only [t1S0Pred]; rw [hB]; constructor
    · rintro ⟨hu, hw0⟩; by_cases hβ0 : β = 0; · exact Or.inl hβ0
      right; set γ := (1 + c) * β; have hγ_ne : γ ≠ 0 := mul_ne_zero h1c_ne hβ0
      have hβ_eq : β = (1 + c)⁻¹ * γ := by dsimp only [γ]; field_simp [h1c_ne]
      obtain ⟨htrβ, htrβ2⟩ := htr_inv γ (by
        rw [relTrace_two_mul 2 hm_pos] at hu; exact (CharTwo.add_eq_zero.mp hu).symm)
      rw [← hβ_eq] at htrβ htrβ2; rw [htrβ, htrβ2] at hw0
      have hlin : 1 + μ * A + μ ^ 2 * A ^ 4 * γ = 0 := (mul_eq_zero.mp (by
        linear_combination hw0 : γ * (1 + μ * A + μ ^ 2 * A ^ 4 * γ) = 0)).resolve_left hγ_ne
      have hA_ne : A ≠ 0 := fun h0 ↦ by simp [h0] at hlin
      have hden : μ ^ 2 * A ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hμ_ne) (pow_ne_zero 4 hA_ne)
      have h1μA : 1 + μ * A ≠ 0 := fun h0 ↦ by simp [h0, hden, hγ_ne] at hlin
      rw [add_comm (1 + μ * A), CharTwo.add_eq_zero] at hlin
      refine ⟨hA_ne, h1μA, by rw [hβ_eq]; field_simp [hden]; linear_combination hlin⟩
    · rintro (rfl | ⟨hA_ne, _, rfl⟩); · simp [relTrace_zero two_ne_zero]
      have hA_pow : A ^ (2 ^ m) = A := relTrace_two_mul_pow_eq hm_pos hcard _
      have hden : μ ^ 2 * A ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hμ_ne) (pow_ne_zero 4 hA_ne)
      set γ₂ := (1 + μ * A) * (μ ^ 2 * A ^ 4)⁻¹
      have hγ2_pow : γ₂ ^ (2 ^ m) = γ₂ := by
        dsimp only [γ₂]; rw [mul_pow, inv_pow, add_pow_expChar_pow _ _ 2 m, one_pow, mul_pow,
          mul_pow, hμ_pow, hA_pow, pow_right_comm μ, hμ_pow, pow_right_comm A, hA_pow]
      have hγ_eq : (1 + c) * ((1 + c)⁻¹ * γ₂) = γ₂ := mul_inv_cancel_left₀ h1c_ne γ₂
      obtain ⟨htrβ, htrβ2⟩ := htr_inv γ₂ hγ2_pow
      refine ⟨by rw [hγ_eq]; exact relTrace_of_pow_eq hm_pos hγ2_pow, ?_⟩
      rw [hγ_eq, htrβ, htrβ2]; linear_combination γ₂ * (by
        dsimp only [γ₂]; rw [mul_left_comm, mul_inv_cancel₀ hden, mul_one]
        exact CharTwo.add_self_eq_zero _ : 1 + μ * A + μ ^ 2 * A ^ 4 * γ₂ = 0)
  have hle : ∀ a b : K, cDDTEntry (fun x ↦ (permPolyT1 m δ).eval x) c a b ≤ 2 := fun a b ↦ by
    set A := relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1)))
    let S := (Finset.univ (α := K)).filter (t1S0Pred m c a)
    have hS_sub : S ⊆ {0, (1 + c)⁻¹ * ((1 + μ * A) * (μ ^ 2 * A ^ 4)⁻¹)} := fun β hβ ↦ by
      rcases (hfilt_iff a β).mp (mem_filter.mp hβ).2 with rfl | ⟨_, _, rfl⟩ <;>
        [exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)]
    rw [← Nat.cast_le (α := ℝ), ← Complex.natCast_re,
      cDDTEntry_permPolyT1_eq_sum_filter hm hcard hδ c a b, Complex.re_sum]
    refine (Finset.sum_le_sum fun β _ ↦ ?_).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_le_two)
    rw [stdAddChar_zmod_two_eq_ite]; split_ifs <;> norm_num
  let E := IntermediateField.frobeniusPow (ZMod 2) K m; let _ := Fintype.ofFinite E
  have hpos : 0 < (((univ : Finset E).erase 0).erase (⟨μ, hμ_mem⟩ : E)⁻¹).card := by
    have h4 : 4 ≤ (univ : Finset E).card := by
      rw [card_univ, ← Nat.card_eq_fintype_card, natCard_frobeniusPow_two_mul hcard]
      exact (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    have := pred_card_le_card_erase (s := (univ : Finset E).erase 0) (a := (⟨μ, hμ_mem⟩ : E)⁻¹)
    rw [card_erase_of_mem (mem_univ _)] at this; omega
  obtain ⟨yE, hyE⟩ := card_pos.mp hpos; rw [mem_erase, mem_erase] at hyE
  obtain ⟨z, hz⟩ := relTrace_two_mul_surjective hm_pos hcard (yE : K) yE.2
  set a : K := z ^ (2 ^ (m + 1)); set A := relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1)))
  have hAz : A = (yE : K) := by
    dsimp only [A, a]; rw [← pow_mul, ← pow_add, show m + 1 + (m - 1) = 2 * m by omega,
      pow_two_pow_card hcard, hz]
  have hA_ne0 : A ≠ 0 := by rw [hAz]; exact fun h ↦ hyE.2.1 (Subtype.ext h)
  have h1μA : 1 + μ * A ≠ 0 := fun h0 ↦ hyE.1 <| Subtype.ext <| by
    change (yE : K) = μ⁻¹; rw [← hAz]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact (CharTwo.add_eq_zero.mp h0).symm)
  set β₂ : K := (1 + c)⁻¹ * ((1 + μ * A) * (μ ^ 2 * A ^ 4)⁻¹)
  have hβ2_ne : β₂ ≠ 0 := mul_ne_zero (inv_ne_zero h1c_ne)
    (mul_ne_zero h1μA (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hμ_ne) (pow_ne_zero 4 hA_ne0))))
  have hS_two : (univ (α := K)).filter (t1S0Pred m c a) = {0, β₂} := by
    ext β; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hfilt_iff a β]
    exact ⟨fun h ↦ h.imp id (·.2.2), fun h ↦ h.imp id (fun hβ ↦ ⟨hA_ne0, h1μA, hβ⟩)⟩
  set b₀ : K := (permPolyT1 m δ).eval a + c * δ ^ (2 ^ (m - 1) + 1)
  have hsum2 := cDDTEntry_permPolyT1_eq_sum_filter hm hcard hδ c a b₀
  rw [hS_two, show (permPolyT1 m δ).eval a + b₀ + c * δ ^ (2 ^ (m - 1) + 1) = 0 by
    dsimp only [b₀]; rw [add_right_comm, CharTwo.add_self_eq_zero]] at hsum2
  simp only [mul_zero, map_zero, AddChar.map_zero_eq_one, sum_pair hβ2_ne.symm] at hsum2
  rw [isAPcN_iff, cDifferentialUniformity_eq_iff]
  exact ⟨fun a' b' _ ↦ hle a' b', a, b₀, fun h ↦ absurd h hc1, by exact_mod_cast hsum2⟩

/-- Combined **Theorem 3.1(1)**: for $m \ge 2$, $\delta \in \mathbb{F}_{2^m}$, and
$c \in K \setminus \{1\}$ over a field $K$ of cardinality $2^{2m}$, the $c$-differential
uniformity of `permPolyT1 m δ` is $1$ if $c \in \mathbb{F}_{2^m}$ and $2$ if
$c \in K \setminus \mathbb{F}_{2^m}$. -/
theorem cDifferentialUniformity_permPolyT1_of_mem_frobeniusPow {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {δ c : K} (hδ : δ ∈ IntermediateField.frobeniusPow (ZMod 2) K m) (hc1 : c ≠ 1)
    [Decidable (c ∈ IntermediateField.frobeniusPow (ZMod 2) K m)] :
    cDifferentialUniformity (fun x : K ↦ (permPolyT1 m δ).eval x) c =
      if c ∈ IntermediateField.frobeniusPow (ZMod 2) K m then 1 else 2 := by
  by_cases hc : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    exact isPcN_iff.mp (isPcN_permPolyT1_of_mem (by omega) hcard hδ hc hc1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    exact isAPcN_iff.mp (isAPcN_permPolyT1_of_not_mem hm hcard hδ hc)

/-- **Lemma 2.2**, subfield case $\delta \in \mathbb{F}_{2^m}$ ($m \ge 1$):
`permPolyT1 m δ` is a permutation polynomial of $K$. -/
theorem isPermutation_permPolyT1_of_mem {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) {δ : K}
    (hδ : δ ∈ IntermediateField.frobeniusPow (ZMod 2) K m) :
    (permPolyT1 m δ).IsPermutation := by
  rw [isPermutation_iff_isPcN_zero]
  exact isPcN_permPolyT1_of_mem hm hcard hδ (zero_mem _) zero_ne_one

/-! ### 3. Counterexample to Literal Theorem 3.1(1) at $m = 1$ -/

/-- **Counterexample to literal Theorem 3.1(1) at $m = 1$**: over `GaloisField 2 2`
($\mathbb{F}_4$), there exist $\delta \in \mathbb{F}_2$ and $c \in \mathbb{F}_4 \setminus
\mathbb{F}_2$, and for every $\delta \in \mathbb{F}_2$ and every
$c \in \mathbb{F}_4 \setminus \mathbb{F}_2$, both `permPolyT1 1 δ` ($2^{1 - 2} = 1$, exponent $3$)
and $(X^2 + X + \delta)^4 + X$ collapse to $x \mapsto x^2 + \delta$ with $c$-differential
uniformity $1 \neq 2$ (hence neither is AP$c$N). -/
theorem counterexample_T1_one_m_one_galoisField_two_two :
    (∃ δ c : GaloisField 2 2,
      δ ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 1 ∧
      c ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 1) ∧
    ∀ δ c : GaloisField 2 2,
      δ ∈ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 1 →
      c ∉ IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 1 →
      let F₁ : GaloisField 2 2 → GaloisField 2 2 := fun x ↦ (permPolyT1 1 δ).eval x
      let F₂ : GaloisField 2 2 → GaloisField 2 2 := fun x ↦ (x ^ 2 + x + δ) ^ 4 + x
      cDifferentialUniformity F₁ c = 1 ∧ ¬ IsAPcN F₁ c ∧
        cDifferentialUniformity F₂ c = 1 ∧ ¬ IsAPcN F₂ c := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  let _ : CharP (GaloisField 2 2) 2 := charP_two_of_algebra (GaloisField 2 2)
  let _ : ExpChar (GaloisField 2 2) 2 := ExpChar.prime Nat.prime_two
  have hcard : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by norm_num)
  let E := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 1
  let _ := Fintype.ofFinite E
  have hE_card : Fintype.card E = 2 := by
    have h := natCard_frobeniusPow_two_mul (m := 1) hcard
    rwa [Nat.card_eq_fintype_card, pow_one] at h
  refine ⟨?_, ?_⟩
  · have hnot : ¬ ∀ c : GaloisField 2 2, c ∈ E := fun hall ↦ by
      have hle := Fintype.card_le_of_injective (fun c ↦ (⟨c, hall c⟩ : E)) fun _ _ h ↦
        congrArg Subtype.val h
      rw [← Nat.card_eq_fintype_card, hcard, hE_card] at hle; omega
    push Not at hnot; rcases hnot with ⟨c, hc⟩; exact ⟨0, c, zero_mem E, hc⟩
  · intro δ c hδ hc
    have hδ2 : δ ^ 2 = δ := by simpa using (mem_frobeniusPow_zmod_iff (p := 2)).mp hδ
    have h1c_ne : 1 + c ≠ 0 := fun h ↦ hc ((CharTwo.add_eq_zero.mp h).symm ▸ one_mem E)
    have h2K : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
    have hy_sq : ∀ x : GaloisField 2 2, (x ^ 2 + x + δ) ^ 2 = x ^ 2 + x + δ := fun x ↦ by
      have hx4 : x ^ 4 = x := by simpa using pow_two_pow_card hcard x
      rw [add_pow_expChar _ _ 2, add_pow_expChar _ _ 2, show (x ^ 2) ^ 2 = x ^ 4 by ring, hx4,
        hδ2]; ring
    have hF1_eq : (fun x ↦ (permPolyT1 1 δ).eval x) = fun x ↦ x ^ 2 + δ := by
      funext x; simp only [eval_permPolyT1, pow_one]
      rw [show 2 ^ (2 * 1 - 2) + 2 ^ (1 - 2) + 1 = 3 by norm_num, show (3 : ℕ) = 2 + 1 by rfl,
        pow_add, pow_one, hy_sq x, ← sq, hy_sq x]; linear_combination x * h2K
    have hF2_eq : (fun x ↦ (x ^ 2 + x + δ) ^ 4 + x) = fun x ↦ x ^ 2 + δ := funext fun x ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hy_sq x, hy_sq x]; linear_combination x * h2K
    have hcd1 : cDifferentialUniformity (fun x ↦ x ^ 2 + δ) c = 1 := by
      rw [← isPcN_iff, isPcN_iff_injective_cDerivative]; intro a _ x₁ x₂ hEq
      simp only [cDerivative_apply, add_pow_expChar _ _ 2, CharTwo.sub_eq_add] at hEq
      have h0 : (1 + c) * (x₁ + x₂) ^ 2 = 0 := by
        rw [add_pow_expChar]; linear_combination hEq + (c * x₂ ^ 2 + x₂ ^ 2) * h2K
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left h1c_ne))
    have hnot_apcn : ¬ IsAPcN (fun x ↦ x ^ 2 + δ) c := by rw [isAPcN_iff, hcd1]; decide
    dsimp only; rw [hF1_eq, hF2_eq]; exact ⟨hcd1, hnot_apcn, hcd1, hnot_apcn⟩

end Papers.arxiv_2310_20205
