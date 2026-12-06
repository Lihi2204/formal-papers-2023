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

public import PaperLib.FieldTheory.Finite.CDiffUniformity
public import PaperLib.FieldTheory.Finite.QuadraticWalsh
public import PaperLib.FieldTheory.Finite.WilliamsCubic
public import PaperLib.FieldTheory.Finite.GoldWalsh

import Papers.arxiv_2310_20205.WalshLemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Half-Subfield Pair Permutations over $\mathbb{F}_{2^{2m}}$ (Theorems 3.3 and 3.5)

Formalizes the characteristic-$2$ even-extension families over $\mathbb{F}_{2^{2m}}$ ($m \ge 1$,
$3 \nmid m$) from Sections 2 and 3 (Theorems 3.3 and 3.5,
Examples 3.4, 3.6) of Garg, Hasan, and Stănică (`arXiv:2310.20205` v2), under standard Lean
axioms.

## Main declarations & source correspondence

* `permPolyT3{,_def}`, `eval_permPolyT3{,_eq}` (`main.tex` ll. 616–617), `isPcN_permPolyT3{,_m_one}`
  (Theorem 3.3, ll. 610–745, $m \ge 1$, $3 \nmid m$),
  `isPermutation_permPolyT3{,_m_one}` (Lemma 2.3, ll. 173–182, $m \ge 1$,
  $3 \nmid m$): $F_3(X) = (X^{2^m} + X + \delta)^{3 \cdot 2^{2m-2} + 2^{m-2}} + X$.
* `permPolyT4{,_def}`, `eval_permPolyT4{,_eq_eval_permPolyT3_frob}`, `isPcN_permPolyT4{,_m_one}`
  (Theorem 3.5, ll. 752–757, $m \ge 1$, $3 \nmid m$),
  `isPermutation_permPolyT4{,_m_one}` (Lemma 2.4, ll. 184–193, $m \ge 1$,
  $3 \nmid m$): $F_4(X) = (X^{2^m} + X + \delta)^{3 \cdot 2^{m-2} + 2^{2m-2}} + X$.
* `exists_primitive_galoisField_two_eight`, `example_3_4_galoisField_two_eight` (ll. 748–750);
  `exists_primitive_galoisField_two_ten`, `example_3_6_galoisField_two_ten` (ll. 760–762).

## Formalization notes

1. **$m = 1$ boundary**: $2^{m - 2}$ needs $m \ge 2$ for the expansion formula; at $m = 1$
   ($\mathbb{F}_4$), truncated `1 - 2 = 0` yields $x \mapsto x^2 + \delta$, proved separately and
   unified into $m \ge 1$ ($3 \nmid m$) in `isPcN_permPolyT3`, `isPermutation_permPolyT3`,
   `isPcN_permPolyT4`, and `isPermutation_permPolyT4`.
2. **Examples 3.4 & 3.6 at $c = 1$** (`main.tex` ll. 748–750, 760–762): $g^{255} = 1$ and
   $g^{33 \cdot 31} = 1$ fail P$1$N (`FiniteField.not_isPcN_one_charTwo`).
3. **Even $m \ge 2$ in Theorem 3.3** (`main.tex` ll. 731–745): avoids the Lemma 2.8 Case 2
   boundary restrictions via `walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero`.
-/

public section

namespace Papers.arxiv_2310_20205

open Finset Polynomial FiniteField

section Helpers

private lemma charP_two_of_algebra (K : Type*) [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp (ZMod.charP 2)

private lemma pow_two_pow_card {K : Type*} [Field K] [Finite K] {k : ℕ}
    (hcard : Nat.card K = 2 ^ k) (y : K) : y ^ (2 ^ k) = y := by
  let _ := Fintype.ofFinite K; rw [← hcard, Nat.card_eq_fintype_card]; exact pow_card y

private lemma pow_two_pow_eq_of_eq {K : Type*} [Field K] [Finite K] {k : ℕ}
    (hcard : Nat.card K = 2 ^ k) (z : K) {a b : ℕ} (r : ℕ) (hab : a + b = k + r) :
    (z ^ (2 ^ a)) ^ (2 ^ b) = z ^ (2 ^ r) := by
  rw [← pow_mul, ← pow_add, hab, pow_add, pow_mul, pow_two_pow_card hcard]

private lemma pow_two_pow_eq_of_add {M : Type*} [Monoid M] (z : M) {a b : ℕ} (c : ℕ)
    (h : a + b = c) : (z ^ (2 ^ a)) ^ (2 ^ b) = z ^ (2 ^ c) := by rw [← pow_mul, ← pow_add, h]

private lemma pow_two_pow_sq {M : Type*} [Monoid M] (z : M) (a : ℕ) :
    (z ^ (2 ^ a)) ^ 2 = z ^ (2 ^ (a + 1)) := by rw [← pow_mul, ← pow_succ]

private lemma pow_two_pow_four {M : Type*} [Monoid M] (z : M) (a : ℕ) :
    (z ^ (2 ^ a)) ^ 4 = z ^ (2 ^ (a + 2)) := by
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]

private lemma pow_pow_eq_of_pow_eq {M : Type*} [Monoid M] {z : M} {q : ℕ} (hz : z ^ q = z)
    (r : ℕ) : (z ^ r) ^ q = z ^ r := by rw [← pow_mul, mul_comm, pow_mul, hz]

private lemma trace_zmod_two_pow_two_pow {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (x : K) (r : ℕ) : Algebra.trace (ZMod 2) K (x ^ (2 ^ r)) = Algebra.trace (ZMod 2) K x := by
  let _ : CharP K 2 := charP_two_of_algebra K
  apply FaithfulSMul.algebraMap_injective (ZMod 2) K
  rw [← relTrace_one_eq_algebraMap_trace 2 rfl, ← relTrace_one_eq_algebraMap_trace 2 rfl,
    ← relTrace_pow_char_pow 2 1 (Module.finrank (ZMod 2) K) r x,
    relTrace_one_eq_algebraMap_trace 2 rfl, ← map_pow]
  congr 1; generalize Algebra.trace (ZMod 2) K x = t
  fin_cases t <;> [exact zero_pow (pow_ne_zero r two_ne_zero); exact one_pow _]

private lemma relTrace_two_pow_self_pow {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) (x : K) :
    (relTrace 2 m (2 * m) x) ^ (2 ^ m) = relTrace 2 m (2 * m) x := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [relTrace_two_mul 2 hm, add_pow_expChar_pow, pow_two_pow_eq_of_eq hcard x 0 (by omega),
    pow_zero, pow_one, add_comm]

private lemma relTrace_two_mul_of_pow_eq {K : Type*} [CommRing K] [CharP K 2] {m : ℕ}
    (hm : 0 < m) {z : K} (hz : z ^ (2 ^ m) = z) : relTrace 2 m (2 * m) z = 0 := by
  rw [relTrace_two_mul 2 hm, hz, CharTwo.add_self_eq_zero]

private lemma relTrace_one_sq_add_self {K : Type*} [CommRing K] [CharP K 2] {m : ℕ} (hm : 0 < m)
    (z : K) : (relTrace 2 1 m z) ^ 2 + relTrace 2 1 m z = z ^ (2 ^ m) + z := by
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [show relTrace 2 1 (n + 1) z = relTrace 2 1 n z + z ^ (2 ^ n) by
        rw [relTrace_def, relTrace_def, Nat.div_one, Nat.div_one, Finset.sum_range_succ, one_mul],
      add_pow_expChar, ← pow_mul, ← pow_succ]
    linear_combination ih + CharTwo.add_self_eq_zero (z ^ (2 ^ n))

private lemma no_roots_cubic_frobeniusPow {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hm_ndvd : ¬ 3 ∣ m) (hcard : Nat.card K = 2 ^ (2 * m))
    {z : K} (hz : z ^ (2 ^ m) = z) : z ^ 3 + z + 1 ≠ 0 := by
  have hfin : Module.finrank (ZMod 2) K = 2 * m := Nat.pow_right_injective (le_refl 2)
    ((congrArg (· ^ Module.finrank (ZMod 2) K) (Nat.card_zmod 2).symm).trans
      ((Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)).symm.trans hcard))
  exact fun h0 ↦ no_roots_X_cube_add_X_add_one_of_not_dvd hm_ndvd
    (by rw [IntermediateField.natCard_frobeniusPow_of_dvd (hfin ▸ dvd_mul_left m 2), Nat.card_zmod])
    ⟨z, (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := m)).mpr hz⟩ (Subtype.ext h0)

private lemma trace_mul_pow_two_pow {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {k : ℕ} (hcard : Nat.card K = 2 ^ k) (A x : K) {r : ℕ} (hr : r ≤ k) :
    Algebra.trace (ZMod 2) K (A * x ^ (2 ^ r)) =
      Algebra.trace (ZMod 2) K (A ^ (2 ^ (k - r)) * x) := by
  rw [← trace_zmod_two_pow_two_pow (A * x ^ (2 ^ r)) (k - r), mul_pow,
    pow_two_pow_eq_of_eq hcard x 0 (by omega), pow_zero, pow_one]

private lemma trace_mul_relTrace_pow {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) (A x : K) {r : ℕ} (hr : r ≤ m) :
    Algebra.trace (ZMod 2) K (A * (relTrace 2 m (2 * m) x) ^ (2 ^ r)) =
      Algebra.trace (ZMod 2) K (relTrace 2 m (2 * m) (A ^ (2 ^ (m - r))) * x) := by
  let _ : CharP K 2 := charP_two_of_algebra K; let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [relTrace_two_mul 2 hm, add_pow_expChar_pow, pow_two_pow_eq_of_add x (m + r) rfl, mul_add,
    map_add, trace_mul_pow_two_pow hcard A x (by omega), trace_mul_pow_two_pow hcard A x (by omega),
    ← map_add, ← add_mul, relTrace_two_mul 2 hm, pow_two_pow_eq_of_add A (2 * m - r) (by omega),
    show 2 * m - (m + r) = m - r by omega, add_comm (A ^ (2 ^ (m - r)))]

private lemma padicValNat_two_eq_of_dvd {x v : ℕ} (hx : x ≠ 0) (h1 : 2 ^ v ∣ x)
    (h2 : ¬ 2 ^ (v + 1) ∣ x) : padicValNat 2 x = v := by
  rw [Nat.padicValNat_def]
  have := (Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one hx).mp h1
  have := mt (Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one hx).mpr h2; omega

end Helpers

/-! ### 2. First Family: `permPolyT3` (Lemma 2.3 and Theorem 3.3) -/

section PermPolyT3

/-- $F_3(X) = (X^{2^m} + X + \delta)^{3 \cdot 2^{2m - 2} + 2^{m - 2}} + X$
over a commutative semiring $K$ (Lemma 2.3; Theorem 3.3). -/
noncomputable def permPolyT3 {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) : K[X] :=
  (X ^ (2 ^ m) + X + C δ) ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) + X

/-- Definitional equation for `permPolyT3`. -/
theorem permPolyT3_def {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) :
    permPolyT3 m δ = (X ^ (2 ^ m) + X + C δ) ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) + X := by rfl

/-- Evaluation formula for `permPolyT3`. -/
@[simp, grind =]
theorem eval_permPolyT3 {K : Type*} [CommSemiring K] (m : ℕ) (δ x : K) :
    (permPolyT3 m δ).eval x = (x ^ (2 ^ m) + x + δ) ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) + x := by
  simp only [permPolyT3_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]

private lemma eval_permPolyT3_eq_T {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ x : K) :
    let t := relTrace 2 m (2 * m) δ; let T := relTrace 2 m (2 * m) x
    (permPolyT3 m δ).eval x =
      t ^ (2 ^ (m - 2)) * T ^ (2 ^ (m - 1) + 2 ^ (m - 2)) +
        δ ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) +
        (δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) + δ ^ (2 ^ (2 * m - 1))) * T ^ (2 ^ (m - 1)) +
        x ^ (2 ^ m) + δ ^ (2 ^ (2 * m - 1)) * t ^ (2 ^ (m - 2)) * T ^ (2 ^ (m - 2)) := by
  let _ := ExpChar.prime (R := K) Nat.prime_two; have hm0 : 0 < m := by omega
  set t := relTrace 2 m (2 * m) δ; set T := relTrace 2 m (2 * m) x
  have hT_eq : T = x ^ (2 ^ m) + x := by dsimp only [T]; rw [relTrace_two_mul 2 hm0, add_comm]
  have hT_fix : T ^ (2 ^ m) = T := relTrace_two_pow_self_pow hm0 hcard x
  have hexp : 3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2) =
      2 ^ (2 * m - 1) + 2 ^ (2 * m - 2) + 2 ^ (m - 2) := by
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ']; ring
  have hprod1 : (T ^ (2 ^ (m - 2)) + δ ^ (2 ^ (2 * m - 2))) *
      (T ^ (2 ^ (m - 2)) + δ ^ (2 ^ (m - 2))) = T ^ (2 ^ (m - 1)) +
      t ^ (2 ^ (m - 2)) * T ^ (2 ^ (m - 2)) + δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) := by
    rw [mul_add, add_mul, add_mul, ← pow_add T, ← two_mul, ← pow_succ',
      show m - 2 + 1 = m - 1 by omega, pow_add δ,
      ← show δ ^ (2 ^ (m - 2)) + δ ^ (2 ^ (2 * m - 2)) = t ^ (2 ^ (m - 2)) by
        rw [show t = δ + δ ^ (2 ^ m) from relTrace_two_mul 2 hm0 δ, add_pow_expChar_pow,
          pow_two_pow_eq_of_add δ (2 * m - 2) (by omega)]]; ring
  calc (permPolyT3 m δ).eval x
      = (T ^ (2 ^ (m - 1)) + δ ^ (2 ^ (2 * m - 1))) *
          (T ^ (2 ^ (m - 1)) + t ^ (2 ^ (m - 2)) * T ^ (2 ^ (m - 2)) +
            δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2))) + x := by
        rw [eval_permPolyT3, ← hT_eq, hexp]
        conv_lhs =>
          rw [pow_add, pow_add,
            show 2 ^ (2 * m - 1) = 2 ^ m * 2 ^ (m - 1) by rw [← pow_add]; congr 1; omega,
            show 2 ^ (2 * m - 2) = 2 ^ m * 2 ^ (m - 2) by rw [← pow_add]; congr 1; omega,
            pow_mul, pow_mul, add_pow_expChar_pow T δ 2 m, hT_fix, add_pow_expChar_pow,
            add_pow_expChar_pow, add_pow_expChar_pow,
            pow_two_pow_eq_of_add δ (2 * m - 1) (by omega),
            pow_two_pow_eq_of_add δ (2 * m - 2) (by omega), mul_assoc, hprod1]
    _ = _ := by
        have hT2 : T ^ (2 ^ (m - 1)) * T ^ (2 ^ (m - 1)) = T := by
          rw [← pow_add, ← two_mul, ← pow_succ', show m - 1 + 1 = m by omega, hT_fix]
        rw [pow_add T (2 ^ (m - 1)) (2 ^ (m - 2)), pow_add δ (2 ^ (m - 2)) (2 ^ (2 * m - 2)),
          show 3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2) =
            2 ^ (2 * m - 1) + (2 ^ (m - 2) + 2 ^ (2 * m - 2)) by rw [hexp]; ring,
          pow_add δ, pow_add δ]
        linear_combination hT2 + hT_eq + CharTwo.add_self_eq_zero x

/-- Expansion of `permPolyT3` over a finite field $K$ of characteristic $2$ and cardinality
$2^{2m}$ ($m \ge 2$), matching `main.tex` lines 616–617. -/
theorem eval_permPolyT3_eq {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ x : K) :
    (permPolyT3 m δ).eval x =
      (relTrace 2 m (2 * m) δ) ^ (2 ^ (m - 2)) *
          relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1) + 2 ^ (m - 2)) +
            x ^ (2 ^ (m - 1) + 2 ^ (2 * m - 2))) +
        δ ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) +
        (δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) + δ ^ (2 ^ (2 * m - 1))) *
          (relTrace 2 m (2 * m) x) ^ (2 ^ (m - 1)) +
        x ^ (2 ^ m) +
        δ ^ (2 ^ (2 * m - 1)) * (relTrace 2 m (2 * m) δ) ^ (2 ^ (m - 2)) *
          relTrace 2 m (2 * m) (x ^ (2 ^ (m - 2))) := by
  let _ := ExpChar.prime (R := K) Nat.prime_two; have hm0 : 0 < m := by omega
  rw [eval_permPolyT3_eq_T hm hcard δ x, relTrace_pow_char_pow 2 m (2 * m) (m - 2) x,
    show (relTrace 2 m (2 * m) x) ^ (2 ^ (m - 1) + 2 ^ (m - 2)) =
        relTrace 2 m (2 * m) (x ^ (2 ^ (m - 1) + 2 ^ (m - 2)) +
          x ^ (2 ^ (m - 1) + 2 ^ (2 * m - 2))) by
      rw [pow_add, relTrace_two_mul 2 hm0 x, add_pow_expChar_pow, add_pow_expChar_pow,
        pow_two_pow_eq_of_add x (2 * m - 1) (by omega),
        pow_two_pow_eq_of_add x (2 * m - 2) (by omega)]
      conv_rhs =>
        rw [relTrace_two_mul 2 hm0, add_pow_expChar_pow, pow_add x, pow_add x, mul_pow, mul_pow]
      rw [pow_two_pow_eq_of_add x (2 * m - 1) (by omega),
        pow_two_pow_eq_of_add x (2 * m - 2) (by omega),
        pow_two_pow_eq_of_eq hcard x (m - 2) (by omega)]; ring]

private noncomputable def t3AuxU {K : Type*} [CommRing K] (m : ℕ) (δ c β : K) : K :=
  (1 + c) ^ 4 * relTrace 2 m (2 * m) δ * (relTrace 2 m (2 * m) β) ^ 4

private noncomputable def t3AuxW {K : Type*} [CommRing K] (m : ℕ) (δ c a β : K) : K :=
  (relTrace 2 m (2 * m) δ) ^ (2 ^ (m - 1)) * relTrace 2 m (2 * m) (a ^ (2 ^ (m - 1))) *
      relTrace 2 m (2 * m) (β ^ 2) +
    relTrace 2 m (2 * m) δ * relTrace 2 m (2 * m) (a ^ 2) * relTrace 2 m (2 * m) (β ^ 4) +
    (1 + c) ^ 4 * relTrace 2 m (2 * m) δ * relTrace 2 m (2 * m) (δ ^ 2 * β ^ 4) +
    (1 + c) ^ 2 * relTrace 2 m (2 * m) (β ^ 2 * (δ + δ ^ (2 ^ (m - 1) + 2 ^ (2 * m - 1)))) +
    (1 + c) * β ^ (2 ^ m)

private lemma trace_cDerivative_permPolyT3 {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m))
    (δ c a b : K) (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m) :
    ∃ Kconst : K, ∀ β x : K,
      Algebra.trace (ZMod 2) K
          (β * (cDerivative (fun z : K ↦ (permPolyT3 m δ).eval z) c a x - b)) =
        Algebra.trace (ZMod 2) K (β * Kconst) +
          (goldBinomTraceForm 1 (m + 1) (t3AuxU m δ c β) x -
            Algebra.trace (ZMod 2) K (t3AuxW m δ c a β * x)) := by
  let _ := ExpChar.prime (R := K) Nat.prime_two; have hm0 : 0 < m := by omega
  have h1c_fix : (1 + c) ^ (2 ^ m) = 1 + c := by
    rw [add_pow_expChar_pow, one_pow,
      (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := m)).mp hc_mem]
  set t := relTrace 2 m (2 * m) δ; set Ta := relTrace 2 m (2 * m) a
  have ht_fix := relTrace_two_pow_self_pow hm0 hcard δ
  have hTa_fix := relTrace_two_pow_self_pow hm0 hcard a
  set C1 : K := δ ^ (2 ^ (m - 2) + 2 ^ (2 * m - 2)) + δ ^ (2 ^ (2 * m - 1))
  set C2 : K := δ ^ (2 ^ (2 * m - 1)) * t ^ (2 ^ (m - 2))
  refine ⟨(permPolyT3 m δ).eval a + c * δ ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) + b, fun β x ↦ ?_⟩
  set Tx := relTrace 2 m (2 * m) x
  have hdiff : cDerivative (fun z : K ↦ (permPolyT3 m δ).eval z) c a x - b =
      ((permPolyT3 m δ).eval a + c * δ ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) + b) +
        (1 + c) * (t ^ (2 ^ (m - 2)) * Tx ^ (2 ^ (m - 1) + 2 ^ (m - 2)) +
          C1 * Tx ^ (2 ^ (m - 1)) + x ^ (2 ^ m) + C2 * Tx ^ (2 ^ (m - 2))) +
        (t ^ (2 ^ (m - 2)) * Ta ^ (2 ^ (m - 2)) * Tx ^ (2 ^ (m - 1)) +
          t ^ (2 ^ (m - 2)) * Ta ^ (2 ^ (m - 1)) * Tx ^ (2 ^ (m - 2))) := by
    rw [cDerivative_charTwo, CharTwo.sub_eq_add, eval_permPolyT3_eq_T hm hcard δ (x + a),
      eval_permPolyT3_eq_T hm hcard δ x, eval_permPolyT3_eq_T hm hcard δ a,
      relTrace_add 2 m (2 * m) x a, add_pow_expChar_pow, add_pow_expChar_pow,
      add_pow_expChar_pow, pow_add (Tx + Ta),
      add_pow_expChar_pow Tx Ta 2 (m - 1), add_pow_expChar_pow Tx Ta 2 (m - 2)]; ring
  have hquad : Algebra.trace (ZMod 2) K (β * ((1 + c) *
        (t ^ (2 ^ (m - 2)) * Tx ^ (2 ^ (m - 1) + 2 ^ (m - 2))))) =
      Algebra.trace (ZMod 2) K
        (t3AuxU m δ c β * (x ^ (2 ^ 1 + 1) + x ^ (2 ^ (m + 1) + 1))) := by
    set γ := β * (1 + c)
    have hγ_sum : γ ^ (2 ^ (m + 2)) + γ ^ (2 ^ 2) =
        (1 + c) ^ 4 * (relTrace 2 m (2 * m) β) ^ 4 := by
      rw [show (1 + c) ^ 4 * (relTrace 2 m (2 * m) β) ^ 4 = (relTrace 2 m (2 * m) γ) ^ 4 by
          rw [show γ = (1 + c) * β by ring, relTrace_mul_of_pow_eq 2 m (2 * m) h1c_fix, mul_pow],
        relTrace_two_mul 2 hm0 γ, add_comm γ, show (4 : ℕ) = 2 ^ 2 by norm_num,
        add_pow_expChar_pow, pow_two_pow_eq_of_add γ (m + 2) rfl]
    have htr_x : ∀ r a' b' c' : ℕ, b' + r = 2 * m → (m - 2) + r = 2 * m ∨ (m - 2) + r = m →
        (x ^ (2 ^ a')) ^ (2 ^ r) = x ^ (2 ^ c') →
        Algebra.trace (ZMod 2) K (γ * t ^ (2 ^ (m - 2)) * x ^ (2 ^ a' + 2 ^ b')) =
          Algebra.trace (ZMod 2) K (γ ^ (2 ^ r) * t * x ^ (2 ^ c' + 1)) :=
      fun r a' b' c' hb htr ha ↦ by
        have ht' : (t ^ (2 ^ (m - 2))) ^ (2 ^ r) = t := htr.elim
          (fun h ↦ by rw [pow_two_pow_eq_of_eq hcard t 0 h, pow_zero, pow_one])
          (fun h ↦ by rw [pow_two_pow_eq_of_add t m h, ht_fix])
        have hx' : (x ^ (2 ^ a' + 2 ^ b')) ^ (2 ^ r) = x ^ (2 ^ c' + 1) := by
          rw [pow_add, mul_pow, ha, pow_two_pow_eq_of_eq hcard x 0 hb, pow_zero, pow_one,
            pow_add, pow_one]
        rw [← trace_zmod_two_pow_two_pow _ r, mul_pow, mul_pow, ht', hx']
    rw [show β * ((1 + c) * (t ^ (2 ^ (m - 2)) * Tx ^ (2 ^ (m - 1) + 2 ^ (m - 2)))) =
        γ * t ^ (2 ^ (m - 2)) * Tx ^ (2 ^ (m - 1) + 2 ^ (m - 2)) by dsimp only [γ]; ring,
      show Tx ^ (2 ^ (m - 1) + 2 ^ (m - 2)) =
        (x ^ (2 ^ (m - 1) + 2 ^ (m - 2)) + x ^ (2 ^ (2 * m - 1) + 2 ^ (2 * m - 2))) +
          (x ^ (2 ^ (m - 1) + 2 ^ (2 * m - 2)) + x ^ (2 ^ (2 * m - 1) + 2 ^ (m - 2))) by
        dsimp only [Tx]; rw [pow_add, relTrace_two_mul 2 hm0 x, add_pow_expChar_pow,
          add_pow_expChar_pow, pow_two_pow_eq_of_add x (2 * m - 1) (by omega),
          pow_two_pow_eq_of_add x (2 * m - 2) (by omega), pow_add, pow_add, pow_add, pow_add]; ring,
      mul_add, mul_add, mul_add, map_add, map_add, map_add,
      htr_x (m + 2) (m - 1) (m - 2) 1 (by omega) (Or.inl (by omega))
        (pow_two_pow_eq_of_eq hcard x 1 (by omega)),
      htr_x 2 (2 * m - 1) (2 * m - 2) 1 (by omega) (Or.inr (by omega))
        (pow_two_pow_eq_of_eq hcard x 1 (by omega)),
      htr_x 2 (m - 1) (2 * m - 2) (m + 1) (by omega) (Or.inr (by omega))
        (pow_two_pow_eq_of_add x (m + 1) (by omega)),
      htr_x (m + 2) (2 * m - 1) (m - 2) (m + 1) (by omega) (Or.inl (by omega))
        (pow_two_pow_eq_of_eq hcard x (m + 1) (by omega)), ← map_add, ← map_add, ← map_add]
    congr 1; rw [t3AuxU, show (1 + c) ^ 4 * relTrace 2 m (2 * m) δ * (relTrace 2 m (2 * m) β) ^ 4 =
      ((1 + c) ^ 4 * (relTrace 2 m (2 * m) β) ^ 4) * t by dsimp only [t]; ring, ← hγ_sum]; ring
  have htr_T : ∀ {r : ℕ} (hr : r ≤ m) (P Q : K), P ^ (2 ^ m) = P →
      Algebra.trace (ZMod 2) K (β * (P * (Q * Tx ^ (2 ^ (m - r))))) =
        Algebra.trace (ZMod 2) K (P ^ (2 ^ r) *
          relTrace 2 m (2 * m) (Q ^ (2 ^ r) * β ^ (2 ^ r)) * x) := fun {r} hr P Q hP ↦ by
    dsimp only [Tx]
    rw [← mul_assoc, ← mul_assoc, trace_mul_relTrace_pow hm0 hcard _ x (Nat.sub_le m r),
      Nat.sub_sub_self hr, mul_pow, mul_pow, show (β ^ (2 ^ r) * P ^ (2 ^ r)) * Q ^ (2 ^ r) =
        P ^ (2 ^ r) * (Q ^ (2 ^ r) * β ^ (2 ^ r)) by ring,
      relTrace_mul_of_pow_eq 2 m (2 * m) (pow_pow_eq_of_pow_eq hP _)]
  have htr_T1 : ∀ {r : ℕ} (hr : r ≤ m) (P : K), P ^ (2 ^ m) = P →
      Algebra.trace (ZMod 2) K (β * (P * Tx ^ (2 ^ (m - r)))) =
        Algebra.trace (ZMod 2) K (P ^ (2 ^ r) * relTrace 2 m (2 * m) (β ^ (2 ^ r)) * x) :=
    fun hr P hP ↦ by simpa using htr_T hr P 1 hP
  rw [hdiff, mul_add, mul_add, map_add, map_add, add_assoc]
  congr 1; conv_lhs => simp only [mul_add, map_add, add_assoc]
  rw [hquad, CharTwo.sub_eq_add, goldBinomTraceForm_apply]; congr 1
  have hfix_mul : ∀ {A B : K}, A ^ (2 ^ m) = A → B ^ (2 ^ m) = B → (A * B) ^ (2 ^ m) = A * B :=
    fun hA hB ↦ by rw [mul_pow, hA, hB]
  have hδ_top : (δ ^ (2 ^ (2 * m - 1))) ^ 2 = δ := by
    simpa only [pow_one, pow_zero] using
      pow_two_pow_eq_of_eq hcard δ (a := 2 * m - 1) (b := 1) 0 (by omega)
  rw [htr_T (by omega : 1 ≤ m) (1 + c) C1 h1c_fix, pow_one, mul_comm (C1 ^ 2) (β ^ 2),
    show C1 ^ 2 = δ + δ ^ (2 ^ (m - 1) + 2 ^ (2 * m - 1)) by
      dsimp only [C1]; rw [add_pow_expChar, pow_add δ, mul_pow, hδ_top, pow_two_pow_sq,
        pow_two_pow_sq, show m - 2 + 1 = m - 1 by omega, show 2 * m - 2 + 1 = 2 * m - 1 by omega,
        ← pow_add, add_comm],
    ← mul_assoc β (1 + c), trace_mul_pow_two_pow hcard (β * (1 + c)) x (by omega),
    show 2 * m - m = m by omega, mul_pow, h1c_fix, htr_T (by omega : 2 ≤ m) (1 + c) C2 h1c_fix,
    htr_T1 (by omega : 1 ≤ m) (t ^ (2 ^ (m - 2)) * Ta ^ (2 ^ (m - 2)))
      (hfix_mul (pow_pow_eq_of_pow_eq ht_fix _) (pow_pow_eq_of_pow_eq hTa_fix _)),
    htr_T1 (by omega : 2 ≤ m) (t ^ (2 ^ (m - 2)) * Ta ^ (2 ^ (m - 1)))
      (hfix_mul (pow_pow_eq_of_pow_eq ht_fix _) (pow_pow_eq_of_pow_eq hTa_fix _)),
    pow_one, show (2 ^ 2 : ℕ) = 4 by norm_num,
    show C2 ^ 4 = t * δ ^ 2 by
      dsimp only [C2]; rw [mul_pow, pow_two_pow_four t (m - 2), show m - 2 + 2 = m by omega, ht_fix,
        show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hδ_top, mul_comm],
    mul_assoc t (δ ^ 2) (β ^ 4), relTrace_mul_of_pow_eq 2 m (2 * m) ht_fix, mul_pow, mul_pow,
    pow_two_pow_sq, pow_two_pow_sq, show m - 2 + 1 = m - 1 by omega, pow_two_pow_four t (m - 2),
    show m - 2 + 2 = m by omega, ht_fix,
    show (Ta ^ (2 ^ (m - 1))) ^ 4 = Ta ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_two_pow_sq,
        show m - 1 + 1 = m by omega, hTa_fix],
    relTrace_pow_char_pow 2 m (2 * m) (m - 1) a,
    show Ta ^ 2 = relTrace 2 m (2 * m) (a ^ 2) by
      simpa only [pow_one] using relTrace_pow_char_pow 2 m (2 * m) 1 a]
  simp only [← map_add, ← add_mul]; rw [t3AuxW]; congr 2; ring

private lemma t3AuxW_relTrace {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm0 : 0 < m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ c a β : K)
    (hc_fix : c ^ (2 ^ m) = c) :
    relTrace 2 m (2 * m) (t3AuxW m δ c a β) = (1 + c) * relTrace 2 m (2 * m) β := by
  let _ := ExpChar.prime (R := K) Nat.prime_two
  have h1c_fix : (1 + c) ^ (2 ^ m) = 1 + c := by rw [add_pow_expChar_pow, one_pow, hc_fix]
  have htr := relTrace_two_pow_self_pow hm0 hcard
  have hz : ∀ A : K, A ^ (2 ^ m) = A → relTrace 2 m (2 * m) A = 0 :=
    fun A hA ↦ relTrace_two_mul_of_pow_eq hm0 hA
  have hfix : ∀ A B : K, A ^ (2 ^ m) = A → B ^ (2 ^ m) = B → (A * B) ^ (2 ^ m) = A * B :=
    fun A B hA hB ↦ by rw [mul_pow, hA, hB]
  dsimp only [t3AuxW]
  simp only [relTrace_add 2 m (2 * m)]
  rw [hz _ (hfix _ _ (hfix _ _ (pow_pow_eq_of_pow_eq (htr δ) _) (htr _)) (htr _)),
    hz _ (hfix _ _ (hfix _ _ (htr _) (htr _)) (htr _)),
    hz _ (hfix _ _ (hfix _ _ (pow_pow_eq_of_pow_eq h1c_fix _) (htr _)) (htr _)),
    hz _ (hfix _ _ (pow_pow_eq_of_pow_eq h1c_fix _) (htr _)),
    zero_add, zero_add, zero_add, zero_add,
    relTrace_mul_of_pow_eq 2 m (2 * m) h1c_fix, relTrace_two_mul 2 hm0,
    ← pow_mul, ← pow_add, show m + m = 2 * m by omega, pow_two_pow_card hcard,
    add_comm (β ^ (2 ^ m)) β, ← relTrace_two_mul 2 hm0]

private lemma isPcN_permPolyT3_of_relTrace_ne_zero {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m) (hm_ndvd : ¬ 3 ∣ m)
    (hcard : Nat.card K = 2 ^ (2 * m)) (δ c : K)
    (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m) (hc_ne : c ≠ 1)
    (ht0 : relTrace 2 m (2 * m) δ ≠ 0) : IsPcN (fun x : K ↦ (permPolyT3 m δ).eval x) c := by
  classical
  let _ := Fintype.ofFinite K
  let _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hm0 : 0 < m := by omega
  have hc_fix : c ^ (2 ^ m) = c :=
    (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := m)).mp hc_mem
  have h1c_ne : 1 + c ≠ 0 := fun h0 ↦ hc_ne (CharTwo.add_eq_zero.mp h0).symm
  have h1c_fix : (1 + c) ^ (2 ^ m) = 1 + c := by rw [add_pow_expChar_pow, one_pow, hc_fix]
  set t := relTrace 2 m (2 * m) δ
  have ht_fix : t ^ (2 ^ m) = t := relTrace_two_pow_self_pow hm0 hcard δ
  rw [isPcN_iff]
  refine le_antisymm ?_ (one_le_cDifferentialUniformity _ _)
  rw [cDifferentialUniformity_le_iff]
  intro a b _
  have hweil := two_pow_mul_cDDTEntry_eq_sum_zmod hcard (fun x : K ↦ (permPolyT3 m δ).eval x) c a b
  obtain ⟨Kconst, hK⟩ := trace_cDerivative_permPolyT3 hm hcard δ c a b hc_mem
  let Sβ : K → ℂ := fun β ↦ ∑ x : K, ZMod.stdAddChar
    (Algebra.trace (ZMod 2) K (β * (cDerivative (fun z : K ↦ (permPolyT3 m δ).eval z) c a x - b)))
  have hfactor : ∀ β : K, Sβ β = ZMod.stdAddChar (Algebra.trace (ZMod 2) K (β * Kconst)) *
      walshTransform (goldBinomTraceForm 1 (m + 1) (t3AuxU m δ c β)) (t3AuxW m δ c a β) :=
    fun β ↦ by
      rw [walshTransform_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hK β x, AddChar.map_add_eq_mul]
  have hS1 : ∀ β : K, relTrace 2 m (2 * m) β ≠ 0 →
      walshTransform (goldBinomTraceForm 1 (m + 1) (t3AuxU m δ c β)) (t3AuxW m δ c a β) = 0 := by
    intro β hβ
    have hu0 : t3AuxU m δ c β ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h1c_ne) ht0) (pow_ne_zero 4 hβ)
    have hd1 : Nat.gcd ((m + 1) - 1) (2 * m) = m := by
      rw [Nat.add_sub_cancel]; exact Nat.gcd_eq_left (dvd_mul_left m 2)
    have hu_fix' : (t3AuxU m δ c β) ^ (2 ^ Nat.gcd ((m + 1) - 1) (2 * m)) = t3AuxU m δ c β := by
      rw [hd1]; dsimp only [t3AuxU]; rw [mul_pow, mul_pow, pow_pow_eq_of_pow_eq h1c_fix 4,
        ht_fix, pow_pow_eq_of_pow_eq (relTrace_two_pow_self_pow hm0 hcard β) 4]
    have hw_tr_ne : relTrace 2 m (2 * m) (t3AuxW m δ c a β) ≠ 0 :=
      (t3AuxW_relTrace hm0 hcard δ c a β hc_fix) ▸ mul_ne_zero h1c_ne hβ
    by_cases hm_even : 2 ∣ m
    · exact walshTransform_goldBinomTraceForm_eq_zero_of_relTrace_ne_zero hcard (by omega)
        (by omega) hu_fix' (hd1.symm ▸ hw_tr_ne)
    · have hv1 : padicValNat 2 1 = 0 :=
        padicValNat_two_eq_of_dvd one_ne_zero (one_dvd 1) (by decide)
      have hvm1 : 0 < padicValNat 2 (m + 1) := by
        rw [Nat.padicValNat_def]
        have := (Nat.pow_dvd_iff_le_multiplicity Nat.prime_two.ne_one (by omega : m + 1 ≠ 0)).mp
          (pow_one 2 ▸ (by omega : 2 ∣ m + 1)); omega
      obtain ⟨η, hη_pow, hη0, _, hwalsh_eq⟩ := exists_pow_two_pow_add_one_eq_and_walshTransform_eq
        hcard (by omega) (by omega) hu_fix' hu0 (fun ⟨_, h01, _⟩ ↦ by omega) (t3AuxW m δ c a β)
      rw [hd1] at hη_pow; rw [hwalsh_eq]
      have hd2 : Nat.gcd ((m + 1) + 1) (2 * m) = 1 := by
        have hg_cop : (Nat.gcd ((m + 1) + 1) (2 * m)).Coprime 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
            hm_even (by have := dvd_trans h (Nat.gcd_dvd_left _ _); omega)).symm
        have hd_a : Nat.gcd (m + 1 + 1) (2 * m) ∣ m + 1 + 1 := Nat.gcd_dvd_left _ _
        have hd_m : Nat.gcd (m + 1 + 1) (2 * m) ∣ m :=
          hg_cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right (m + 1 + 1) (2 * m))
        have hd_2 : Nat.gcd (m + 1 + 1) (2 * m) ∣ 2 := by
          have hd_sub := Nat.dvd_sub hd_a hd_m
          rwa [show m + 1 + 1 - m = 2 by omega] at hd_sub
        have hd_g : Nat.gcd (m + 1 + 1) (2 * m) ∣ Nat.gcd (Nat.gcd (m + 1 + 1) (2 * m)) 2 :=
          Nat.dvd_gcd dvd_rfl hd_2
        rw [hg_cop.gcd_eq_one] at hd_g
        exact Nat.dvd_one.mp hd_g
      have htr_ne : relTrace 2 (Nat.gcd ((m + 1) - 1) (2 * m)) (2 * m / 2)
          (relTrace 2 (Nat.gcd ((m + 1) + 1) (2 * m)) (2 * m / 2)
            (t3AuxW m δ c a β / η + 1)) ≠ 0 := by
        rw [hd1, hd2, Nat.mul_div_cancel_left m two_pos, relTrace_self 2 hm0]; intro h0
        have hsq := relTrace_one_sq_add_self hm0 (t3AuxW m δ c a β / η + 1)
        rw [h0, zero_pow two_ne_zero, zero_add, add_pow_expChar_pow, one_pow, div_eq_mul_inv,
          mul_pow, inv_pow, hη_pow, show (t3AuxW m δ c a β) ^ (2 ^ m) * η⁻¹ + 1 +
            (t3AuxW m δ c a β * η⁻¹ + 1) = relTrace 2 m (2 * m) (t3AuxW m δ c a β) / η by
            rw [relTrace_two_mul 2 hm0, div_eq_mul_inv]
            linear_combination (CharTwo.two_eq_zero : (2 : K) = 0)] at hsq
        exact (div_eq_zero_iff.mp hsq.symm).elim hw_tr_ne hη0
      have hv2m : padicValNat 2 (2 * m) = 1 :=
        padicValNat_two_eq_of_dvd (by omega) ⟨m, by ring⟩ fun ⟨k, hk⟩ ↦ hm_even ⟨k, by omega⟩
      exact walshTransform_goldBinom_case2 hcard (by omega) (by omega)
        (by rw [Nat.add_sub_cancel, padicValNat_two_eq_of_dvd (v := 0) hm0.ne' (one_dvd m)
          (by simpa using hm_even), hv2m])
        (by rw [show (m + 1) + 1 = m + 2 by omega, padicValNat_two_eq_of_dvd (v := 0) (by omega)
          (one_dvd _) (by simpa using fun h : 2 ∣ m + 2 ↦ hm_even (by omega)), hv2m]) htr_ne
  let B0 : Finset K := Finset.univ.filter fun β : K ↦ relTrace 2 m (2 * m) β = 0
  have hS0_term : ∀ β ∈ B0, Sβ β = if β = 0 then (Fintype.card K : ℂ) else 0 := by
    intro β hβ; have hβ_tr := (Finset.mem_filter.mp hβ).2
    have hβ_fix : β ^ (2 ^ m) = β :=
      (CharTwo.add_eq_zero.mp (relTrace_two_mul 2 hm0 β ▸ hβ_tr)).symm
    have hw_eq : t3AuxW m δ c a β =
        (1 + c) * β + (1 + c) ^ 4 * t ^ 3 * β ^ 4 + (1 + c) ^ 2 * t * β ^ 2 := by
      dsimp only [t3AuxW]
      rw [relTrace_two_mul_of_pow_eq hm0 (z := β ^ 2) (pow_pow_eq_of_pow_eq hβ_fix 2),
        relTrace_two_mul_of_pow_eq hm0 (z := β ^ 4) (pow_pow_eq_of_pow_eq hβ_fix 4), hβ_fix,
        show relTrace 2 m (2 * m) (δ ^ 2 * β ^ 4) = β ^ 4 * t ^ 2 by
          rw [mul_comm (δ ^ 2), relTrace_mul_of_pow_eq 2 m (2 * m)
              (pow_pow_eq_of_pow_eq hβ_fix 4), relTrace_two_mul 2 hm0, ← pow_mul, mul_comm 2,
            pow_mul, ← add_pow_expChar, ← relTrace_two_mul 2 hm0 δ],
        show relTrace 2 m (2 * m) (β ^ 2 * (δ + δ ^ (2 ^ (m - 1) + 2 ^ (2 * m - 1)))) =
            β ^ 2 * t by
          rw [relTrace_mul_of_pow_eq 2 m (2 * m) (pow_pow_eq_of_pow_eq hβ_fix 2),
            relTrace_add 2 m (2 * m), relTrace_two_mul_of_pow_eq hm0
              (z := δ ^ (2 ^ (m - 1) + 2 ^ (2 * m - 1))) (by rw [pow_add, mul_pow,
                pow_two_pow_eq_of_add δ (2 * m - 1) (by omega),
                pow_two_pow_eq_of_eq hcard δ (m - 1) (by omega), mul_comm, ← pow_add]),
            add_zero]]; ring
    have hw0_imp : t3AuxW m δ c a β = 0 → β = 0 := fun hw0 ↦ by
      set Z := (1 + c) * t * β
      have hZ_eq : Z * (Z ^ 3 + Z + 1) = 0 := by
        rw [← mul_zero t, ← hw0]; dsimp only [Z]; rw [hw_eq]; ring
      exact (mul_eq_zero.mp (by
        linear_combination (mul_eq_zero.mp hZ_eq).resolve_right (no_roots_cubic_frobeniusPow
          hm_ndvd hcard (by dsimp only [Z]; rw [mul_pow, mul_pow, h1c_fix, ht_fix, hβ_fix])) :
        ((1 + c) * t) * β = 0)).resolve_left (mul_ne_zero h1c_ne ht0)
    rw [hfactor β, show t3AuxU m δ c β = 0 by dsimp only [t3AuxU]; rw [hβ_tr]; simp,
      walshTransform_goldBinom_zero]
    by_cases hβ0 : β = 0
    · subst hβ0; simp [hw_eq, AddChar.map_zero_eq_one]
    · simp [mt hw0_imp hβ0, hβ0]
  have hS0_sum : (∑ β ∈ B0, Sβ β) = (Fintype.card K : ℂ) := by
    rw [Finset.sum_congr rfl hS0_term, ← Finset.add_sum_erase B0 _ (by simp [B0] : (0 : K) ∈ B0),
      Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_erase.mp hβ).1, add_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hS1_sum : (∑ β ∈ B0ᶜ, Sβ β) = 0 := Finset.sum_eq_zero fun β hβ ↦ by
    rw [Finset.mem_compl, Finset.mem_filter] at hβ
    rw [hfactor β, hS1 β fun h0 ↦ hβ ⟨Finset.mem_univ β, h0⟩, mul_zero]
  change (2 : ℂ) ^ (2 * m) * (cDDTEntry (fun x : K ↦ (permPolyT3 m δ).eval x) c a b : ℂ) =
    ∑ β : K, Sβ β at hweil
  rw [← Finset.sum_add_sum_compl B0 Sβ, hS0_sum, hS1_sum, add_zero, ← Nat.card_eq_fintype_card,
    hcard] at hweil
  have h1 : (cDDTEntry (fun x : K ↦ (permPolyT3 m δ).eval x) c a b : ℂ) = 1 := by
    push_cast at hweil
    exact mul_left_cancel₀ (pow_ne_zero (2 * m) two_ne_zero) (by simpa only [mul_one] using hweil)
  exact (by exact_mod_cast h1 : cDDTEntry (fun x : K ↦ (permPolyT3 m δ).eval x) c a b = 1).le

/-- Boundary $m = 1$ ($\mathbb{F}_4$) of Theorem 3.3: `permPolyT3 1 δ` evaluates to
$x^2 + \delta$, P$c$N for $c \in \mathbb{F}_2 \setminus \{1\} = \{0\}$. -/
theorem isPcN_permPolyT3_m_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] (hcard : Nat.card K = 4) (δ : K)
    {c : K} (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) K 1) (hc_ne : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT3 1 δ).eval x) c := by
  let _ := ExpChar.prime (R := K) Nat.prime_two
  have hc_fix : c ^ 2 = c := by
    simpa using (mem_frobeniusPow_zmod_iff (K := K) (p := 2) (m := 1)).mp hc_mem
  have hc0 : c = 0 :=
    (mul_eq_zero.mp (by linear_combination hc_fix : c * (c - 1) = 0)).resolve_right
      (sub_ne_zero.mpr hc_ne)
  have hev : ∀ x : K, (permPolyT3 1 δ).eval x = x ^ 2 + δ := fun x ↦ by
    have h4 : (x ^ 2 + x + δ) ^ 4 = x ^ 2 + x + δ := by
      simpa using pow_two_pow_card (show Nat.card K = 2 ^ 2 by simpa using hcard) (x ^ 2 + x + δ)
    rw [eval_permPolyT3]; norm_num; rw [h4]; linear_combination CharTwo.add_self_eq_zero x
  rw [hc0, isPcN_zero_iff_bijective]
  refine Finite.injective_iff_bijective.mp fun x₁ x₂ hx ↦ ?_; rw [hev, hev] at hx
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
    (by rw [sub_pow_expChar]; linear_combination hx : (x₁ - x₂) ^ 2 = 0))

/-- Boundary case $m = 1$ ($\mathbb{F}_4$) of Lemma 2.3. -/
theorem isPermutation_permPolyT3_m_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    (hcard : Nat.card K = 4) (δ : K) : (permPolyT3 1 δ).IsPermutation := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2; rw [isPermutation_iff_isPcN_zero]
  exact isPcN_permPolyT3_m_one hcard δ (zero_mem _) zero_ne_one

/-- **Theorem 3.3**: for $m \ge 1$ with $3 \nmid m$ and a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$, for any $\delta \in K$,
$F_3(X)$ is P$c$N for every $c \in \mathbb{F}_{2^m} \setminus \{1\}$. -/
theorem isPcN_permPolyT3 {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 1 ≤ m) (hm_ndvd : ¬ 3 ∣ m)
    (hcard : Nat.card K = 2 ^ (2 * m)) (δ : K)
    {c : K} (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m) (hc_ne : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT3 m δ).eval x) c := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num at hcard; exact isPcN_permPolyT3_m_one hcard δ hc_mem hc_ne
  · let _ := ExpChar.prime (R := K) Nat.prime_two; have hm0 : 0 < m := by omega
    by_cases ht0 : relTrace 2 m (2 * m) δ = 0
    · have hδ_fix : δ ^ (2 ^ m) = δ :=
      (CharTwo.add_eq_zero.mp (relTrace_two_mul 2 hm0 δ ▸ ht0)).symm
      have hev_lin : ∀ x : K, (permPolyT3 m δ).eval x = x ^ (2 ^ m) + δ := fun x ↦ by
        set y := x ^ (2 ^ m) + x + δ
        have hy_fix : y ^ (2 ^ m) = y := by
          dsimp only [y]; rw [add_pow_expChar_pow, add_pow_expChar_pow,
            pow_two_pow_eq_of_eq hcard x 0 (by omega), pow_zero, pow_one, hδ_fix]; ring
        rw [eval_permPolyT3]; change y ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) + x = x ^ (2 ^ m) + δ
        rw [pow_add, mul_comm 3, pow_mul, show 2 * m - 2 = m + (m - 2) by omega, pow_add, pow_mul,
          hy_fix, ← pow_mul, ← pow_add, show 2 ^ (m - 2) * 3 + 2 ^ (m - 2) = 2 ^ m by
            rw [show 2 ^ (m - 2) * 3 + 2 ^ (m - 2) = 2 ^ (m - 2) * 2 ^ 2 by ring, ← pow_add]
            congr 1; omega, hy_fix]
        dsimp only [y]; linear_combination CharTwo.add_self_eq_zero x
      rw [isPcN_iff_injective_cDerivative]; intro a _ x₁ x₂ hEq
      rw [cDerivative_charTwo, cDerivative_charTwo, hev_lin (x₁ + a), hev_lin x₁,
        hev_lin (x₂ + a), hev_lin x₂] at hEq; simp only [add_pow_expChar_pow] at hEq
      have hpow := mul_left_cancel₀ (fun h0 ↦ hc_ne (CharTwo.add_eq_zero.mp h0).symm)
        (by linear_combination hEq : (1 + c) * x₁ ^ (2 ^ m) = (1 + c) * x₂ ^ (2 ^ m))
      exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero m two_ne_zero)).mp
        (by rw [sub_pow_expChar_pow, hpow, sub_self]))
    · exact isPcN_permPolyT3_of_relTrace_ne_zero hm2 hm_ndvd hcard δ c hc_mem hc_ne ht0

/-- **Lemma 2.3**: for $m \ge 1$ with $3 \nmid m$ over $K$ of characteristic $2$
and cardinality $2^{2m}$, `permPolyT3 m δ` is a permutation polynomial of $K$. -/
theorem isPermutation_permPolyT3 {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 1 ≤ m) (hm_ndvd : ¬ 3 ∣ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ : K) :
    (permPolyT3 m δ).IsPermutation := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2; rw [isPermutation_iff_isPcN_zero]
  exact isPcN_permPolyT3 hm hm_ndvd hcard δ (zero_mem _) zero_ne_one

end PermPolyT3

/-! ### 3. Second Family: `permPolyT4` (Lemma 2.4 and Theorem 3.5) -/

section PermPolyT4

/-- $F_4(X) = (X^{2^m} + X + \delta)^{3 \cdot 2^{m - 2} + 2^{2m - 2}} + X$
over a commutative semiring $K$ (Lemma 2.4; Theorem 3.5). -/
noncomputable def permPolyT4 {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) : K[X] :=
  (X ^ (2 ^ m) + X + C δ) ^ (3 * 2 ^ (m - 2) + 2 ^ (2 * m - 2)) + X

/-- Definitional equation for `permPolyT4`. -/
theorem permPolyT4_def {K : Type*} [CommSemiring K] (m : ℕ) (δ : K) :
    permPolyT4 m δ = (X ^ (2 ^ m) + X + C δ) ^ (3 * 2 ^ (m - 2) + 2 ^ (2 * m - 2)) + X := by rfl

/-- Evaluation formula for `permPolyT4`. -/
@[simp, grind =]
theorem eval_permPolyT4 {K : Type*} [CommSemiring K] (m : ℕ) (δ x : K) :
    (permPolyT4 m δ).eval x = (x ^ (2 ^ m) + x + δ) ^ (3 * 2 ^ (m - 2) + 2 ^ (2 * m - 2)) + x := by
  simp only [permPolyT4_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]

/-- Frobenius-conjugate reduction: for $m \ge 2$ and $|K| = 2^{2m}$ in characteristic $2$,
evaluating `permPolyT4 m δ` coincides pointwise with `permPolyT3 m (δ ^ (2 ^ m))`. -/
theorem eval_permPolyT4_eq_eval_permPolyT3_frob {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ x : K) :
    (permPolyT4 m δ).eval x = (permPolyT3 m (δ ^ (2 ^ m))).eval x := by
  let _ := ExpChar.prime (R := K) Nat.prime_two; set y := x ^ (2 ^ m) + x + δ
  rw [eval_permPolyT4, eval_permPolyT3, ← show y ^ (2 ^ m) = x ^ (2 ^ m) + x + δ ^ (2 ^ m) by
    dsimp only [y]; rw [add_pow_expChar_pow, add_pow_expChar_pow,
      pow_two_pow_eq_of_eq hcard x 0 (by omega), pow_zero, pow_one]; ring]
  change y ^ (3 * 2 ^ (m - 2) + 2 ^ (2 * m - 2)) + x =
    (y ^ (2 ^ m)) ^ (3 * 2 ^ (2 * m - 2) + 2 ^ (m - 2)) + x
  rw [pow_add, pow_add, mul_comm 3, pow_mul, mul_comm 3, pow_mul,
    pow_two_pow_eq_of_eq hcard y (m - 2) (by omega), pow_two_pow_eq_of_add y (2 * m - 2) (by omega)]

/-- Boundary case $m = 1$ ($\mathbb{F}_4$) of Theorem 3.5. -/
theorem isPcN_permPolyT4_m_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] (hcard : Nat.card K = 4) (δ : K)
    {c : K} (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) K 1) (hc_ne : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT4 1 δ).eval x) c := by
  rw [show permPolyT4 1 δ = permPolyT3 1 δ by rw [permPolyT4_def, permPolyT3_def]]
  exact isPcN_permPolyT3_m_one hcard δ hc_mem hc_ne

/-- Boundary case $m = 1$ ($\mathbb{F}_4$) of Lemma 2.4. -/
theorem isPermutation_permPolyT4_m_one {K : Type*} [Field K] [Finite K] [CharP K 2]
    (hcard : Nat.card K = 4) (δ : K) : (permPolyT4 1 δ).IsPermutation := by
  rw [show permPolyT4 1 δ = permPolyT3 1 δ by rw [permPolyT4_def, permPolyT3_def]]
  exact isPermutation_permPolyT3_m_one hcard δ

/-- **Theorem 3.5**: for $m \ge 1$ with $3 \nmid m$ and a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$, for any $\delta \in K$,
$F_4(X)$ is P$c$N for every $c \in \mathbb{F}_{2^m} \setminus \{1\}$. -/
theorem isPcN_permPolyT4 {K : Type*} [Field K] [Finite K] [CharP K 2]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 1 ≤ m) (hm_ndvd : ¬ 3 ∣ m)
    (hcard : Nat.card K = 2 ^ (2 * m)) (δ : K)
    {c : K} (hc_mem : c ∈ IntermediateField.frobeniusPow (ZMod 2) K m) (hc_ne : c ≠ 1) :
    IsPcN (fun x : K ↦ (permPolyT4 m δ).eval x) c := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num at hcard; exact isPcN_permPolyT4_m_one hcard δ hc_mem hc_ne
  · rw [show (fun x : K ↦ (permPolyT4 m δ).eval x) = fun x ↦ (permPolyT3 m (δ ^ (2 ^ m))).eval x
      from funext (eval_permPolyT4_eq_eval_permPolyT3_frob hm2 hcard δ)]
    exact isPcN_permPolyT3 hm hm_ndvd hcard (δ ^ (2 ^ m)) hc_mem hc_ne

/-- **Lemma 2.4**: for $m \ge 1$ with $3 \nmid m$ over $K$ of characteristic $2$
and cardinality $2^{2m}$, `permPolyT4 m δ` is a permutation polynomial of $K$. -/
theorem isPermutation_permPolyT4 {K : Type*} [Field K] [Finite K] [CharP K 2]
    {m : ℕ} (hm : 1 ≤ m) (hm_ndvd : ¬ 3 ∣ m) (hcard : Nat.card K = 2 ^ (2 * m)) (δ : K) :
    (permPolyT4 m δ).IsPermutation := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2; rw [isPermutation_iff_isPcN_zero]
  exact isPcN_permPolyT4 hm hm_ndvd hcard δ (zero_mem _) zero_ne_one

end PermPolyT4

/-! ### 4. Examples 3.4 and 3.6 over $\mathbb{F}_{2^8}$ and $\mathbb{F}_{2^{10}}$ -/

section Examples

private lemma primitive_pow_data {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (g : Kˣ) (hg : Subgroup.zpowers g = ⊤) (hcard : Nat.card K = 2 ^ (2 * m)) :
    (g : K) ^ (2 ^ (2 * m) - 1) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < 2 ^ m - 1 →
      (g : K) ^ ((2 ^ m + 1) * k) ∈ IntermediateField.frobeniusPow (ZMod 2) K m ∧
        (g : K) ^ ((2 ^ m + 1) * k) ≠ 1 := by
  classical
  let _ := Fintype.ofFinite K
  have hord : orderOf g = 2 ^ (2 * m) - 1 := by
    rw [← Nat.card_zpowers, hg, Nat.card_congr (Subgroup.topEquiv (G := Kˣ)).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  have hg_pow : (g : K) ^ (2 ^ (2 * m) - 1) = 1 := by
    simpa using congrArg Units.val
      (show g ^ (2 ^ (2 * m) - 1) = 1 by rw [← hord, pow_orderOf_eq_one])
  have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 two_pos
  have hmul_sub : (2 ^ m + 1) * (2 ^ m - 1) = 2 ^ (2 * m) - 1 := by
    have h2m : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add, two_mul]
    zify [h1m, Nat.one_le_pow (2 * m) 2 two_pos] at h2m ⊢; nlinarith
  refine ⟨hg_pow, fun k hk1 hk2 ↦ ⟨?_, fun h1 ↦ ?_⟩⟩
  · rw [mem_frobeniusPow_zmod_iff, ← pow_mul, show (2 ^ m + 1) * k * 2 ^ m =
        (2 ^ (2 * m) - 1) * k + (2 ^ m + 1) * k by zify [h1m] at hmul_sub ⊢; nlinarith,
      pow_add, pow_mul, hg_pow, one_pow, one_mul]
  · rcases hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using h1)) with ⟨t, ht⟩
    have hk_eq : k = (2 ^ m - 1) * t := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 ^ m + 1)
      (by rw [ht, ← hmul_sub, mul_assoc])
    have ht0 : t ≠ 0 := fun h ↦ by simp [h] at hk_eq; omega
    have := Nat.le_mul_of_pos_right (2 ^ m - 1) (Nat.pos_of_ne_zero ht0); omega

/-- Unconditional existence of a primitive element in `(GaloisField 2 8)ˣ`. -/
theorem exists_primitive_galoisField_two_eight :
    ∃ g : (GaloisField 2 8)ˣ, Subgroup.zpowers g = ⊤ :=
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 8)ˣ)
  ⟨g, eq_top_iff.mpr fun x _ ↦ hg x⟩

/-- **Example 3.4** (`main.tex` ll. 748–750): over `GaloisField 2 8`, for any primitive $g$ and
any $\delta$, $F(X) = (X^{16} + X + \delta)^{196} + X$ is a permutation polynomial, P$c$N for
$c \in \{0\} \cup \{g^{17 k} : 1 \le k \le 14\}$, and not P$c$N at $c = g^{255} = 1$. -/
theorem example_3_4_galoisField_two_eight (g : (GaloisField 2 8)ˣ)
    (hg : Subgroup.zpowers g = ⊤) (δ : GaloisField 2 8) :
    permPolyT3 4 δ = (X ^ 16 + X + C δ) ^ 196 + X ∧
    (permPolyT3 4 δ).IsPermutation ∧
    IsPcN (fun x : GaloisField 2 8 ↦ (permPolyT3 4 δ).eval x) 0 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      IsPcN (fun x : GaloisField 2 8 ↦ (permPolyT3 4 δ).eval x)
        ((g : GaloisField 2 8) ^ (17 * k))) ∧
    ((g : GaloisField 2 8) ^ 255 = 1 ∧
      ¬ IsPcN (fun x : GaloisField 2 8 ↦ (permPolyT3 4 δ).eval x)
        ((g : GaloisField 2 8) ^ 255)) := by
  let _ : CharP (GaloisField 2 8) 2 := charP_two_of_algebra (GaloisField 2 8)
  have hcard : Nat.card (GaloisField 2 8) = 2 ^ (2 * 4) := GaloisField.card 2 8 (by decide)
  obtain ⟨hg255, hpow⟩ := primitive_pow_data g hg hcard; norm_num at hg255
  refine ⟨by rw [permPolyT3_def]; norm_num,
    isPermutation_permPolyT3 (by decide) (by decide) hcard δ,
    isPcN_permPolyT3 (by decide) (by decide) hcard δ (zero_mem _) zero_ne_one,
    fun k hk1 hk14 ↦ let ⟨hmem, hne⟩ := hpow k hk1 (by omega)
      isPcN_permPolyT3 (by decide) (by decide) hcard δ hmem hne,
    hg255, by rw [hg255]; exact not_isPcN_one_charTwo _⟩

/-- Unconditional existence of a primitive element in `(GaloisField 2 10)ˣ`. -/
theorem exists_primitive_galoisField_two_ten :
    ∃ g : (GaloisField 2 10)ˣ, Subgroup.zpowers g = ⊤ :=
  let ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 10)ˣ)
  ⟨g, eq_top_iff.mpr fun x _ ↦ hg x⟩

/-- **Example 3.6** (`main.tex` ll. 760–762): over `GaloisField 2 10`, for any primitive $g$ and
any $\delta$, $F(X) = (X^{32} + X + \delta)^{280} + X$ is a permutation polynomial, P$c$N for
$c \in \{0\} \cup \{g^{33 k} : 1 \le k \le 30\}$, and not P$c$N at $c = g^{33 \cdot 31} = 1$. -/
theorem example_3_6_galoisField_two_ten (g : (GaloisField 2 10)ˣ)
    (hg : Subgroup.zpowers g = ⊤) (δ : GaloisField 2 10) :
    permPolyT4 5 δ = (X ^ 32 + X + C δ) ^ 280 + X ∧
    (permPolyT4 5 δ).IsPermutation ∧
    IsPcN (fun x : GaloisField 2 10 ↦ (permPolyT4 5 δ).eval x) 0 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 30 →
      IsPcN (fun x : GaloisField 2 10 ↦ (permPolyT4 5 δ).eval x)
        ((g : GaloisField 2 10) ^ (33 * k))) ∧
    ((g : GaloisField 2 10) ^ (33 * 31) = 1 ∧
      ¬ IsPcN (fun x : GaloisField 2 10 ↦ (permPolyT4 5 δ).eval x)
        ((g : GaloisField 2 10) ^ (33 * 31))) := by
  let _ : CharP (GaloisField 2 10) 2 := charP_two_of_algebra (GaloisField 2 10)
  have hcard : Nat.card (GaloisField 2 10) = 2 ^ (2 * 5) := GaloisField.card 2 10 (by decide)
  obtain ⟨hg1023, hpow⟩ := primitive_pow_data g hg hcard; norm_num at hg1023
  refine ⟨by rw [permPolyT4_def]; norm_num,
    isPermutation_permPolyT4 (by decide) (by decide) hcard δ,
    isPcN_permPolyT4 (by decide) (by decide) hcard δ (zero_mem _) zero_ne_one,
    fun k hk1 hk30 ↦ let ⟨hmem, hne⟩ := hpow k hk1 (by omega)
      isPcN_permPolyT4 (by decide) (by decide) hcard δ hmem hne,
    hg1023, by rw [hg1023]; exact not_isPcN_one_charTwo _⟩

end Examples

end Papers.arxiv_2310_20205
