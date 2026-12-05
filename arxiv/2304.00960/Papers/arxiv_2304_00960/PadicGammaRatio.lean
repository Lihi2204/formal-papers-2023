module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihong He, Xiaoxia Wang, "Two curious
   q-supercongruences and their extensions", arXiv:2304.00960, https://arxiv.org/abs/2304.00960,
   DOI: https://doi.org/10.1515/forum-2023-0164. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00960.Bridge
public import PaperLib.NumberTheory.Padics.MoritaCongruence

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $q \to 1$ Rational-Pochhammer Specialization and Morita $p$-adic Gamma Ratio Formula

Bridges $q$-supercongruences modulo $\Phi_p(q)^2$ to rational congruences modulo $p^2$ and
Morita's $p$-adic Gamma function $\Gamma_p$ for He and Wang (`arXiv:2304.00960`), *Two curious
$q$-supercongruences and their extensions*.

## Main declarations

* `Papers.arxiv_2304_00960.polyQPochhammerStep`, `polyQPochhammerNegStep`: integer
  polynomial factors clearing $(1 - q)^k$ from $(q^a; q^d)_k$ and $(q^{r-d}; q^d)_k$.
* `Papers.arxiv_2304_00960.thm4_rat_qModEq_of_qModEq`, `thm3_rat_qModEq_of_qModEq`: $q \to 1$
  rational congruence bridges at a prime $n = p$.
* `Papers.arxiv_2304_00960.padic_pow_dvd_ofRat_sub_of_qModEq`,
  `padic_sq_dvd_ofRat_sub_of_qModEq`: lifting `Rat.QModEq (p ^ m)` to `ℤ_[p]`.
* `Papers.arxiv_2304_00960.factorial_div_pow_modEq_moritaGamma`: repaired $p$-adic Gamma
  factorial-ratio congruence modulo $p^2$ under `d.Coprime r` for odd primes `p`.
* `Papers.arxiv_2304_00960.factorial_div_pow_moritaGamma_counterexample`: counterexample at
  `(d, r, p) = (10, 5, 5)` when `d.Coprime r` is omitted.

## Source correspondence

* `main.tex`:
  - $q \to 1$ limits of Theorem 4.1 (, `(4.1)`) and Theorem 4.2 (,
    `(4.2)`) at prime $n = p$ (`main.tex:463-480`, used in Corollary 4.3 ):
    `thm4_rat_qModEq_of_qModEq`, `thm3_rat_qModEq_of_qModEq`.
  - Unnumbered $p$-adic Gamma ratio formula (`main.tex:481-486`):
    `factorial_div_pow_modEq_moritaGamma` (repaired) and
    `factorial_div_pow_moritaGamma_counterexample`.

## Formalization notes

* The unnumbered $p$-adic Gamma ratio formula (`main.tex:481-486`) omits $\gcd(d, r) = 1$,
  without which $(p + r)/d$ and $-r/d$ can still be well-defined in $\mathbb{Z}_p$ while the
  modulo-$p^2$ congruence fails (witnessed at `(d, r, p) = (10, 5, 5)` by
  `factorial_div_pow_moritaGamma_counterexample`, where $6 \not\equiv 1 \pmod{25}$). Adding
  `d.Coprime r` yields the unconditional congruence `factorial_div_pow_modEq_moritaGamma` for all
  odd primes $p$ with $p \equiv -r \pmod d$ (see `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### `q → 1` `polyQInt` and `ratPochhammer` bridges -/

section QToOneBridge

/-- Factoring `1 - q ^ m` in `RatFunc ℚ` via `(1 - q) * [m]_q`. -/
theorem one_sub_ratFunc_X_pow (m : ℕ) :
    1 - (RatFunc.X : RatFunc ℚ) ^ m = (1 - (RatFunc.X : RatFunc ℚ)) * algebraMap
      (Polynomial ℚ) (RatFunc ℚ) ((QAnalogue.polyQInt ℤ m).map (Int.castRingHom ℚ)) := by
  rw [QAnalogue.map_polyQInt, QAnalogue.polyQInt_def]
  simpa only [map_mul, map_sub, map_one, map_pow, RatFunc.algebraMap_X] using (congrArg
    (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (QAnalogue.one_sub_mul_qInt Polynomial.X m)).symm

/-- Factoring `q ^ m * (1 - q ^ (-(m : ℤ)))` in `RatFunc ℚ` via `-(1 - q) * [m]_q`. -/
theorem ratFunc_X_pow_mul_one_sub_neg_zpow (m : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ m * (1 - (RatFunc.X : RatFunc ℚ) ^ (-(m : ℤ))) =
      -((1 - (RatFunc.X : RatFunc ℚ)) * algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((QAnalogue.polyQInt ℤ m).map (Int.castRingHom ℚ))) := by
  rw [mul_sub, mul_one, ← zpow_natCast (RatFunc.X : RatFunc ℚ) m, ← zpow_add₀ RatFunc.X_ne_zero,
    add_neg_cancel, zpow_zero, zpow_natCast, ← neg_sub 1 ((RatFunc.X : RatFunc ℚ) ^ m),
    one_sub_ratFunc_X_pow]

/-- When `¬ n ∣ m`, `Polynomial.cyclotomic n ℚ` is coprime to `[m]_X` over `ℚ`. -/
theorem isCoprime_cyclotomic_polyQInt_map_rat {n m : ℕ} (hnm : ¬ n ∣ m) :
    IsCoprime (Polynomial.cyclotomic n ℚ) ((QAnalogue.polyQInt ℤ m).map (Int.castRingHom ℚ)) := by
  rw [QAnalogue.map_polyQInt]; exact isCoprime_cyclotomic_polyQInt hnm

/-- Evaluation of `QAnalogue.polyQInt ℤ m` at `1 : ℤ` equals `(m : ℤ)`. -/
theorem polyQInt_eval_one (m : ℕ) : (QAnalogue.polyQInt ℤ m).eval (1 : ℤ) = (m : ℤ) := by
  rw [QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left]

/-- Relating `∏ j < k, (a + d * j)` in `ℚ` to `d ^ k * NumberTheory.ratPochhammer (a / d) k`. -/
theorem prod_range_add_mul_eq_pow_mul_ratPochhammer (a : ℤ) {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    ∏ j ∈ Finset.range k, ((a + (d : ℤ) * (j : ℤ) : ℤ) : ℚ) =
      (d : ℚ) ^ k * NumberTheory.ratPochhammer ((a : ℚ) / (d : ℚ)) k := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [NumberTheory.ratPochhammer_eq_prod_range, show (d : ℚ) ^ k = ∏ _j ∈ Finset.range k,
    (d : ℚ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; field_simp [hd0]

/-- Specialization at `a = d`: `∏ j < k, (d + d * j) = d ^ k * k!`. -/
theorem prod_range_mul_succ_eq_pow_mul_factorial {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    ∏ j ∈ Finset.range k, (((d : ℤ) + (d : ℤ) * (j : ℤ) : ℤ) : ℚ) =
      (d : ℚ) ^ k * (k.factorial : ℚ) := by
  rw [prod_range_add_mul_eq_pow_mul_ratPochhammer (d : ℤ) hd k, Int.cast_natCast,
    div_self (Nat.cast_ne_zero.mpr hd), NumberTheory.ratPochhammer_one]

/-- From `d.Coprime r` and `(p : ℤ) ≡ -(r : ℤ) [ZMOD d]` with `p` prime, deduce `¬ p ∣ d`. -/
theorem not_prime_dvd_of_coprime_modeq {d r p : ℕ} (hp : p.Prime) (hcop : d.Coprime r)
    (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) : ¬ p ∣ d := fun hpd ↦ by
  have hdvd : d ∣ p + r := Int.natCast_dvd_natCast.mp
    (by simpa only [sub_neg_eq_add, Nat.cast_add] using hmod.symm.dvd)
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd ((Nat.dvd_add_right dvd_rfl).mp (hpd.trans hdvd)))

/-- Decomposition `p + r = m * d` and bounds `1 ≤ m < p` for `m = (p + r) / d`. -/
theorem modeq_div_bounds {d r p : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hdr : r < d)
    (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    let m := (p + r) / d; p + r = m * d ∧ 1 ≤ m ∧ m < p := by
  intro m
  have hmul : p + r = m * d := (Nat.div_mul_cancel (Int.natCast_dvd_natCast.mp
    (by simpa only [sub_neg_eq_add, Nat.cast_add] using hmod.symm.dvd))).symm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  refine ⟨hmul, hm1, (eq_or_lt_of_le hm1).elim (· ▸ hp.one_lt) fun hm_gt ↦ ?_⟩
  zify at hmul ⊢; nlinarith

/-- Polynomial `∏ j < k, polyQInt ℤ (a + d * j)` clearing `(1 - q) ^ k` from `(q^a; q^d)_k`. -/
@[expose] noncomputable def polyQPochhammerStep (a d k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range k, QAnalogue.polyQInt ℤ (a + d * j)

/-- Definitional unfolding of `polyQPochhammerStep`. -/
theorem polyQPochhammerStep_def (a d k : ℕ) :
    polyQPochhammerStep a d k = ∏ j ∈ Finset.range k, QAnalogue.polyQInt ℤ (a + d * j) := rfl

/-- Factorization of `(q ^ a; q ^ d)_k` in `RatFunc ℚ` as `(1 - q) ^ k * polyQPochhammerStep`. -/
theorem qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep (a d k : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (a : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
      k = (1 - (RatFunc.X : RatFunc ℚ)) ^ k * algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((polyQPochhammerStep a d k).map (Int.castRingHom ℚ)) := by
  rw [TauCeti.qPochhammer_def, polyQPochhammerStep_def, Polynomial.map_prod, map_prod,
    Finset.prod_congr rfl fun j _ ↦ by
      rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) j, ← zpow_mul,
        ← zpow_add₀ RatFunc.X_ne_zero, ← Nat.cast_mul, ← Nat.cast_add, zpow_natCast,
        one_sub_ratFunc_X_pow],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- Evaluation of `polyQPochhammerStep a d k` at `1` in `ℚ`. -/
theorem polyQPochhammerStep_eval_one (a : ℕ) {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    (((polyQPochhammerStep a d k).eval (1 : ℤ) : ℤ) : ℚ) =
      (d : ℚ) ^ k * NumberTheory.ratPochhammer ((a : ℚ) / (d : ℚ)) k := by
  rw [polyQPochhammerStep_def, Polynomial.eval_prod]; push_cast
  simp_rw [polyQInt_eval_one, Nat.cast_add, Nat.cast_mul]
  exact prod_range_add_mul_eq_pow_mul_ratPochhammer (a : ℤ) hd k

/-- Evaluation of `polyQPochhammerStep d d k` at `1` in `ℚ`: `d ^ k * k!`. -/
theorem polyQPochhammerStep_base_eval_one {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    (((polyQPochhammerStep d d k).eval (1 : ℤ) : ℤ) : ℚ) = (d : ℚ) ^ k * (k.factorial : ℚ) := by
  rw [polyQPochhammerStep_eval_one d hd k, div_self (Nat.cast_ne_zero.mpr hd),
    NumberTheory.ratPochhammer_one]

private lemma coprime_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) (p : ℕ)
    (hf : ∀ i ∈ s, (f i).natAbs.Coprime p) : (∏ i ∈ s, f i).natAbs.Coprime p :=
  Finset.prod_induction f (fun x ↦ x.natAbs.Coprime p)
    (fun _ _ ha hb ↦ by rw [Int.natAbs_mul]; exact ha.mul_left hb) (by simp) hf

/-- When `¬ p ∣ d` and `k < p`, `polyQPochhammerStep d d k` is nonzero, `p`-coprime at `1`,
and coprime to `Polynomial.cyclotomic p ℚ` over `ℚ`. -/
theorem polyQPochhammerStep_base_coprime {d p k : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hk : k < p) : polyQPochhammerStep d d k ≠ 0 ∧ (polyQPochhammerStep d d k).eval (1 : ℤ) ≠ 0 ∧
      IsCoprime (Polynomial.cyclotomic p ℚ)
        ((polyQPochhammerStep d d k).map (Int.castRingHom ℚ)) ∧
      ((polyQPochhammerStep d d k).eval (1 : ℤ)).natAbs.Coprime p := by
  have hnd : ∀ j ∈ Finset.range k, ¬ p ∣ d + d * j := fun j hj hdvd ↦
    (hp.dvd_mul.mp (by rwa [show d * (j + 1) = d + d * j by ring])).elim hpd
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by have := Finset.mem_range.mp hj; omega))
  have hev : (polyQPochhammerStep d d k).eval (1 : ℤ) ≠ 0 := by
    rw [polyQPochhammerStep_def, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj; rw [polyQInt_eval_one]
    exact Int.natCast_ne_zero.mpr fun h0 ↦ hnd j hj (h0 ▸ dvd_zero p)
  refine ⟨fun h0 ↦ hev (by simp [h0]), hev,
    by rw [polyQPochhammerStep_def, Polynomial.map_prod]
       exact IsCoprime.prod_right fun j hj ↦ isCoprime_cyclotomic_polyQInt_map_rat (hnd j hj),
    by rw [polyQPochhammerStep_def, Polynomial.eval_prod]
       exact coprime_natAbs_prod _ _ p fun j hj ↦ by
         rw [polyQInt_eval_one, Int.natAbs_natCast]
         exact (hp.coprime_iff_not_dvd.mpr (hnd j hj)).symm⟩

/-- Polynomial numerator factor for `(q ^ (r - d); q ^ d)_k` when `r < d`. -/
@[expose] noncomputable def polyQPochhammerNegStep (r d : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | m + 1 => -QAnalogue.polyQInt ℤ (d - r) * polyQPochhammerStep r d m

/-- Factorization of `(q ^ ((r : ℤ) - d); q ^ d)_k` (`r < d`) in `RatFunc ℚ`. -/
theorem qPochhammer_neg_eq_zpow_mul_one_sub_pow_mul_polyQPochhammerNegStep
    {r d : ℕ} (hdr : r < d) (k : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
        ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k =
      (RatFunc.X : RatFunc ℚ) ^ (if k = 0 then (0 : ℤ) else -((d - r : ℕ) : ℤ)) *
        (1 - (RatFunc.X : RatFunc ℚ)) ^ k * algebraMap (Polynomial ℚ) (RatFunc ℚ)
          ((polyQPochhammerNegStep r d k).map (Int.castRingHom ℚ)) := by
  rcases k with _ | m
  · simp [polyQPochhammerNegStep]
  · have h2 : 1 - (RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)) =
        (RatFunc.X : RatFunc ℚ) ^ (-((d - r : ℕ) : ℤ)) * (-((1 - (RatFunc.X : RatFunc ℚ)) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((QAnalogue.polyQInt ℤ (d - r)).map
            (Int.castRingHom ℚ)))) := by
      rw [show (r : ℤ) - (d : ℤ) = -((d - r : ℕ) : ℤ) by omega,
        ← ratFunc_X_pow_mul_one_sub_neg_zpow (d - r), ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    rw [TauCeti.qPochhammer_succ_left, ← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel, h2,
      qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep]
    simp only [Nat.succ_ne_zero, ↓reduceIte, polyQPochhammerNegStep, Polynomial.map_mul,
      Polynomial.map_neg, map_mul, map_neg, pow_succ']; ring

/-- Evaluation of `polyQPochhammerNegStep r d k` at `1` in `ℚ` when `r < d`. -/
theorem polyQPochhammerNegStep_eval_one {r d : ℕ} (hdr : r < d) (k : ℕ) :
    (((polyQPochhammerNegStep r d k).eval (1 : ℤ) : ℤ) : ℚ) =
      (d : ℚ) ^ k * NumberTheory.ratPochhammer (((r : ℤ) - (d : ℤ) : ℚ) / (d : ℚ)) k := by
  have hd_ne : d ≠ 0 := by omega
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  rcases k with _ | m
  · simp [polyQPochhammerNegStep]
  · simp only [polyQPochhammerNegStep, Polynomial.eval_mul, Polynomial.eval_neg,
      polyQInt_eval_one, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    rw [polyQPochhammerStep_eval_one r hd_ne m, NumberTheory.ratPochhammer_succ_left, pow_succ',
      show ((r : ℚ) - (d : ℚ)) / (d : ℚ) + 1 = (r : ℚ) / (d : ℚ) by field_simp [hd0]; ring,
      show -((d - r : ℕ) : ℚ) = (r : ℚ) - (d : ℚ) by rw [Nat.cast_sub hdr.le]; ring]
    field_simp [hd0]

private lemma sum_div_sub_div_eq {K : Type*} [Field K] (s : Finset ℕ) (N D : ℕ → K)
    (NR DR : K) (hD : ∀ k ∈ s, D k ≠ 0) (hDR : DR ≠ 0) :
    (∑ k ∈ s, N k / D k) - NR / DR = (DR * (∑ k ∈ s, N k * ∏ j ∈ s.erase k, D j) -
      NR * ∏ k ∈ s, D k) / (DR * ∏ k ∈ s, D k) := by
  have h1 : (∑ k ∈ s, (N k / D k) * (DR * ∏ j ∈ s, D j)) =
      DR * ∑ k ∈ s, N k * ∏ j ∈ s.erase k, D j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.mul_prod_erase s D hk]; field_simp [hD k hk]
  rw [eq_div_iff (mul_ne_zero hDR (Finset.prod_ne_zero_iff.mpr hD)), sub_mul, Finset.sum_mul, h1,
    show (NR / DR) * (DR * ∏ j ∈ s, D j) = NR * ∏ k ∈ s, D k by field_simp [hDR]]

private lemma neg_factor_rf_eq {r d : ℕ} (hdr : r < d) (hasNeg : Bool) (k : ℕ) :
    (if hasNeg then TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
        ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k else 1) * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k =
      (1 - (RatFunc.X : RatFunc ℚ)) ^ (if hasNeg then k else 0) *
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((if hasNeg then polyQPochhammerNegStep r d k *
          Polynomial.X ^ (if k = 0 then 0 else d * k - (d - r))
          else Polynomial.X ^ (d * k)).map (Int.castRingHom ℚ)) := by
  cases hasNeg
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, pow_zero, Polynomial.map_pow,
      Polynomial.map_X, map_pow, RatFunc.algebraMap_X]
    rw [← zpow_natCast, ← zpow_mul, ← Nat.cast_mul, zpow_natCast]
  · rcases k with _ | m
    · simp [polyQPochhammerNegStep]
    · rw [qPochhammer_neg_eq_zpow_mul_one_sub_pow_mul_polyQPochhammerNegStep hdr (m + 1)]
      have hx : (RatFunc.X : RatFunc ℚ) ^ (-((d - r : ℕ) : ℤ)) *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ (m + 1) =
          (RatFunc.X : RatFunc ℚ) ^ (d * (m + 1) - (d - r)) := by
        rw [← zpow_natCast _ (m + 1), ← zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_natCast]
        congr 1; zify [le_trans (Nat.sub_le d r) (Nat.le_mul_of_pos_right d m.succ_pos)]; ring
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, RatFunc.algebraMap_X]
      linear_combination (1 - (RatFunc.X : RatFunc ℚ)) ^ (m + 1) * algebraMap (Polynomial ℚ)
        (RatFunc ℚ) ((polyQPochhammerNegStep r d (m + 1)).map (Int.castRingHom ℚ)) * hx

private lemma neg_factor_eval_one {r d : ℕ} (hdr : r < d) (hasNeg : Bool) (k : ℕ) :
    (((if hasNeg then polyQPochhammerNegStep r d k *
          Polynomial.X ^ (if k = 0 then 0 else d * k - (d - r))
        else Polynomial.X ^ (d * k)).eval (1 : ℤ) : ℤ) : ℚ) =
      (d : ℚ) ^ (if hasNeg then k else 0) *
        (if hasNeg then NumberTheory.ratPochhammer (((r : ℤ) - (d : ℤ) : ℚ) / d) k else 1) := by
  cases hasNeg
  · simp
  · simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one]; exact polyQPochhammerNegStep_eval_one hdr k

private lemma qToOne_main_bridge {d r p : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    (hp : p.Prime) (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) (e : ℤ) (a b : ℕ) (hasNeg : Bool)
    (hdab : a + b + (if hasNeg then 1 else 0) = d) (P : Polynomial ℤ) (F_rf : RatFunc ℚ)
    (Pq : ℚ) (hF_rf : F_rf = (1 - (RatFunc.X : RatFunc ℚ)) ^ (r + 1) *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.map (Int.castRingHom ℚ)))
    (hPq : ((P.eval (1 : ℤ) : ℤ) : ℚ) = Pq * (d : ℚ) ^ (r + 1))
    (hq : RatFunc.QModEq (Polynomial.cyclotomic p ℚ ^ 2) (∑ k ∈ Finset.range p,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ a * TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ b *
          (if hasNeg then TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k else 1) * ((RatFunc.X : RatFunc ℚ) ^
            (d : ℤ)) ^ k) / TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      (F_rf * TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (p - 1 - (p + r) / d) *
          (RatFunc.X : RatFunc ℚ) ^ e / ((if hasNeg then -1 else (1 : RatFunc ℚ)) *
          (-1 : RatFunc ℚ) ^ (p - 1 - (p + r) / d) * TauCeti.qPochhammer
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
            ((p + r) / d) ^ (d - 1)))) :
    Rat.QModEq (p ^ 2) (∑ k ∈ Finset.range p, (NumberTheory.ratPochhammer
        (((d + r : ℕ) : ℚ) / d) k ^ a * NumberTheory.ratPochhammer ((r : ℚ) / d) k ^ b *
        (if hasNeg then NumberTheory.ratPochhammer (((r : ℤ) - d : ℚ) / d) k else 1)) /
        (k.factorial : ℚ) ^ d)
      (Pq * (((p - 1 - (p + r) / d).factorial : ℚ) / ((((p + r) / d).factorial : ℚ) ^ (d - 1) *
        ((if hasNeg then -1 else (1 : ℚ)) * ((-1 : ℚ) ^ (p - 1 - (p + r) / d)))))) := by
  let ι := Int.castRingHom ℚ; let φ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  let m := (p + r) / d; let N := p - 1 - m; let sgnP : Polynomial ℤ := if hasNeg then -1 else 1
  have hpd := not_prime_dvd_of_coprime_modeq hp hcop hmod
  obtain ⟨hmul, hm1, hmp⟩ := modeq_div_bounds hp hr hdr hmod
  have hd0 : d ≠ 0 := (by omega); have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have h1x : 1 - (RatFunc.X : RatFunc ℚ) ≠ 0 := by
    simpa only [zpow_one] using one_sub_ratFunc_X_zpow_ne_zero (z := 1) one_ne_zero
  let N_k : ℕ → Polynomial ℤ := fun k ↦ polyQPochhammerStep (d + r) d k ^ a *
    polyQPochhammerStep r d k ^ b * (if hasNeg then polyQPochhammerNegStep r d k *
      Polynomial.X ^ (if k = 0 then 0 else d * k - (d - r)) else Polynomial.X ^ (d * k))
  let D_k : ℕ → Polynomial ℤ := fun k ↦ polyQPochhammerStep d d k ^ d
  let ePos := if 0 ≤ e then e.natAbs else 0; let eNeg := if 0 ≤ e then 0 else (-e).natAbs
  let NR : Polynomial ℤ := P * polyQPochhammerStep d d N * Polynomial.X ^ ePos
  let DR : Polynomial ℤ := sgnP * (-1 : Polynomial ℤ) ^ N *
    polyQPochhammerStep d d m ^ (d - 1) * Polynomial.X ^ eNeg
  obtain ⟨hm_ne, hm_ev, hm_cop, hm_evcop⟩ := polyQPochhammerStep_base_coprime hp hpd hmp
  have hsgn : sgnP ≠ 0 ∧ sgnP.eval (1 : ℤ) ≠ 0 ∧
      IsCoprime (Polynomial.cyclotomic p ℚ) (sgnP.map ι) ∧
      (sgnP.eval (1 : ℤ)).natAbs.Coprime p ∧ φ (sgnP.map ι) = (if hasNeg then -1 else 1) ∧
      ((sgnP.eval (1 : ℤ) : ℤ) : ℚ) = (if hasNeg then -1 else 1) := by
    cases hasNeg <;> simp [sgnP, isCoprime_one_right, isCoprime_one_right.neg_right]
  have hD : ∀ k ∈ Finset.range p, D_k k ≠ 0 ∧ (D_k k).eval (1 : ℤ) ≠ 0 ∧
      IsCoprime (Polynomial.cyclotomic p ℚ) ((D_k k).map ι) ∧
      ((D_k k).eval (1 : ℤ)).natAbs.Coprime p := fun k hk ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := polyQPochhammerStep_base_coprime hp hpd (Finset.mem_range.mp hk)
    exact ⟨pow_ne_zero _ h1, by simp [D_k, h2],
      by simp only [D_k, Polynomial.map_pow]; exact h3.pow_right,
      by simp only [D_k, Polynomial.eval_pow, Int.natAbs_pow]; exact h4.pow_left d⟩
  have hDR : DR ≠ 0 ∧ DR.eval (1 : ℤ) ≠ 0 ∧ IsCoprime (Polynomial.cyclotomic p ℚ) (DR.map ι) ∧
      (DR.eval (1 : ℤ)).natAbs.Coprime p := by
    simp only [DR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_X, one_pow, mul_one, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one]
    exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hsgn.1 (by simp)) (pow_ne_zero _ hm_ne))
        (pow_ne_zero _ Polynomial.X_ne_zero),
      mul_ne_zero (mul_ne_zero hsgn.2.1 (by simp)) (pow_ne_zero _ hm_ev),
      ((hsgn.2.2.1.mul_right (isCoprime_one_right.neg_right).pow_right).mul_right
        hm_cop.pow_right).mul_right (isCoprime_cyclotomic_X_pow p eNeg),
      hsgn.2.2.2.1.mul_left (hm_evcop.pow_left (d - 1))⟩
  have hexp_m : r + 1 + N = m * (d - 1) := by
    have hmulZ : (p : ℤ) + r = m * d := by exact_mod_cast hmul
    dsimp only [N]; zify [hm1, hp.pos, show m ≤ p - 1 by omega, show 1 ≤ d by omega]; linarith
  have hq' : RatFunc.QModEq (Polynomial.cyclotomic p ℚ ^ 2)
      (∑ k ∈ Finset.range p, φ ((N_k k).map ι) / φ ((D_k k).map ι))
      (φ (NR.map ι) / φ (DR.map ι)) := by
    refine hq.congr ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep (d + r) d k,
        qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep r d k,
        qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep d d k, mul_assoc _ _ ((_ ^ _) ^ k),
        neg_factor_rf_eq hdr hasNeg k]
      let Q := 1 - (RatFunc.X : RatFunc ℚ)
      have h1q : Q ^ (k * a) * Q ^ (k * b) * Q ^ (if hasNeg then k else 0) = Q ^ (k * d) := by
        rw [← pow_add, ← pow_add, ← hdab]; cases hasNeg <;> simp [mul_add]
      simp only [N_k, D_k, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, mul_pow,
        ← pow_mul]
      rw [mul_mul_mul_comm (Q ^ (k * a)), mul_mul_mul_comm _ _ (Q ^ (if hasNeg then k else 0)),
        h1q, mul_div_mul_left _ _ (pow_ne_zero _ h1x)]
    · rw [hF_rf, qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep d d N,
        qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep d d m]
      have hXe : (RatFunc.X : RatFunc ℚ) ^ e = φ ((Polynomial.X ^ ePos : Polynomial ℤ).map ι) /
          φ ((Polynomial.X ^ eNeg : Polynomial ℤ).map ι) := by
        simp only [ePos, eNeg, φ, Polynomial.map_pow, Polynomial.map_X, map_pow,
          RatFunc.algebraMap_X]
        split_ifs with he
        · rw [pow_zero, div_one, ← zpow_natCast, Int.natAbs_of_nonneg he]
        · rw [pow_zero, one_div, ← zpow_natCast, Int.natAbs_of_nonneg (by omega), ← zpow_neg,
            neg_neg]
      let Q := 1 - (RatFunc.X : RatFunc ℚ)
      have hN_eq : Q ^ (r + 1) * φ (P.map ι) * (Q ^ N * φ ((polyQPochhammerStep d d N).map ι)) *
          φ ((Polynomial.X ^ ePos : Polynomial ℤ).map ι) = Q ^ (m * (d - 1)) * φ (NR.map ι) := by
        simp only [NR, Polynomial.map_mul, map_mul, ← hexp_m, pow_add]; ring
      have hD_eq : φ ((Polynomial.X ^ eNeg : Polynomial ℤ).map ι) * ((if hasNeg then -1 else
          (1 : RatFunc ℚ)) * (-1 : RatFunc ℚ) ^ N * (Q ^ (m * (d - 1)) *
          φ ((polyQPochhammerStep d d m).map ι) ^ (d - 1))) =
          Q ^ (m * (d - 1)) * φ (DR.map ι) := by
        simp only [DR, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
          Polynomial.map_one, map_mul, map_pow, map_neg, map_one, hsgn.2.2.2.2.1]; ring
      rw [hXe, mul_div_assoc', div_div, mul_pow, ← pow_mul, hN_eq, hD_eq,
        mul_div_mul_left _ _ (pow_ne_zero _ h1x)]
  let B := DR * ∏ k ∈ Finset.range p, D_k k
  let A := DR * (∑ k ∈ Finset.range p, N_k k * ∏ j ∈ (Finset.range p).erase k, D_k j) -
    NR * ∏ k ∈ Finset.range p, D_k k
  have hφ : ∀ {P0 : Polynomial ℤ}, P0 ≠ 0 → φ (P0.map ι) ≠ 0 := fun hP0 ↦
    RatFunc.algebraMap_ne_zero fun h0 ↦
      hP0 (Polynomial.map_injective ι Int.cast_injective (by simpa using h0))
  have hrat0 := qModEq_cyclotomic_prime_sq_eval_one hp
    (mul_ne_zero hDR.1 (Finset.prod_ne_zero_iff.mpr fun k hk ↦ (hD k hk).1))
    (by simp only [Polynomial.eval_mul, Polynomial.eval_prod]
        exact mul_ne_zero hDR.2.1 (Finset.prod_ne_zero_iff.mpr fun k hk ↦ (hD k hk).2.1))
    (by simp only [Polynomial.map_mul, Polynomial.map_prod]
        exact hDR.2.2.1.mul_right (IsCoprime.prod_right fun k hk ↦ (hD k hk).2.2.1))
    (by simp only [Polynomial.eval_mul, Polynomial.eval_prod, Int.natAbs_mul]
        exact hDR.2.2.2.mul_left (coprime_natAbs_prod _ _ p fun k hk ↦ (hD k hk).2.2.2))
    (by rw [RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num, sub_zero,
          show φ (A.map ι) / φ (B.map ι) = (∑ k ∈ Finset.range p,
            φ ((N_k k).map ι) / φ ((D_k k).map ι)) - φ (NR.map ι) / φ (DR.map ι) by
          rw [sum_div_sub_div_eq (Finset.range p) _ _ _ _ (fun k hk ↦ hφ (hD k hk).1) (hφ hDR.1)]
          simp only [A, B, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum,
            Polynomial.map_prod, map_sub, map_mul, map_sum, map_prod]]
        rwa [RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num] at hq')
  have hABev : ((A.eval (1 : ℤ) : ℤ) : ℚ) / ((B.eval (1 : ℤ) : ℤ) : ℚ) =
      (∑ k ∈ Finset.range p, (((N_k k).eval (1 : ℤ) : ℤ) : ℚ) /
        (((D_k k).eval (1 : ℤ) : ℤ) : ℚ)) -
        (((NR.eval (1 : ℤ) : ℤ) : ℚ) / ((DR.eval (1 : ℤ) : ℤ) : ℚ)) := by
    rw [sum_div_sub_div_eq (Finset.range p) _ _ _ _
      (fun k hk ↦ Int.cast_ne_zero.mpr (hD k hk).2.1) (Int.cast_ne_zero.mpr hDR.2.1)]
    simp only [A, B, ← Polynomial.coe_evalRingHom (1 : ℤ), map_sub, map_mul, map_sum, map_prod,
      Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_prod]
  have hLHS : (∑ k ∈ Finset.range p, (((N_k k).eval (1 : ℤ) : ℤ) : ℚ) /
      (((D_k k).eval (1 : ℤ) : ℤ) : ℚ)) = ∑ k ∈ Finset.range p,
        (NumberTheory.ratPochhammer (((d + r : ℕ) : ℚ) / d) k ^ a *
          NumberTheory.ratPochhammer ((r : ℚ) / d) k ^ b *
          (if hasNeg then NumberTheory.ratPochhammer (((r : ℤ) - d : ℚ) / d) k else 1)) /
        (k.factorial : ℚ) ^ d := Finset.sum_congr rfl fun k _ ↦ by
    simp only [N_k, D_k, Polynomial.eval_mul, Polynomial.eval_pow, Int.cast_mul, Int.cast_pow]
    rw [polyQPochhammerStep_eval_one (d + r) hd0 k, polyQPochhammerStep_eval_one r hd0 k,
      neg_factor_eval_one hdr hasNeg k, polyQPochhammerStep_base_eval_one hd0 k, mul_pow,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show k * d = k * a + k * b +
        (if hasNeg then k else 0) by cases hasNeg <;> simp [← hdab, mul_add], pow_add, pow_add]
    push_cast; field_simp [hdq, Nat.factorial_ne_zero k]
  have hRHS : (((NR.eval (1 : ℤ) : ℤ) : ℚ) / ((DR.eval (1 : ℤ) : ℤ) : ℚ)) =
      Pq * (((p - 1 - (p + r) / d).factorial : ℚ) / ((((p + r) / d).factorial : ℚ) ^ (d - 1) *
        ((if hasNeg then -1 else (1 : ℚ)) * ((-1 : ℚ) ^ (p - 1 - (p + r) / d))))) := by
    simp only [NR, DR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_X, one_pow, mul_one, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    rw [hsgn.2.2.2.2.2, hPq, polyQPochhammerStep_base_eval_one hd0 N,
      polyQPochhammerStep_base_eval_one hd0 m, mul_pow, ← pow_mul, ← hexp_m, pow_add]
    field_simp [hdq, Nat.factorial_ne_zero m]; dsimp only [m, N]; ring
  rw [hABev, hLHS, hRHS, Rat.qModEq_iff, sub_zero] at hrat0; exact Rat.qModEq_iff.mpr hrat0

/-- Rational $q \to 1$ specialization at a prime `n = p` for sums containing a negative-order
factor `(q^{r-d}; q^d)_k`. -/
theorem thm4_rat_qModEq_of_qModEq {d r p : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    (hp : p.Prime) (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) {e : ℤ}
    (hq : RatFunc.QModEq (Polynomial.cyclotomic p ℚ ^ 2)
      (∑ k ∈ Finset.range p, (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r) * TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (r - 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ^ r *
        (1 - (RatFunc.X : RatFunc ℚ) ^ ((d - r : ℕ) : ℤ)) * TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          (p - 1 - (p + r) / d) * (RatFunc.X : RatFunc ℚ) ^ e / (-(-1 : RatFunc ℚ) ^
          (p - 1 - (p + r) / d) * TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((p + r) / d) ^ (d - 1)))) :
    Rat.QModEq (p ^ 2) (∑ k ∈ Finset.range p, (NumberTheory.ratPochhammer
        (((d + r : ℕ) : ℚ) / d) k ^ (d - r) * NumberTheory.ratPochhammer ((r : ℚ) / d) k ^
        (r - 1) * NumberTheory.ratPochhammer (((r : ℤ) - d : ℚ) / d) k) / (k.factorial : ℚ) ^ d)
      (((d - r : ℚ) / d) * ((r : ℚ) / d) ^ r * (((p - 1 - (p + r) / d).factorial : ℚ) /
        ((((p + r) / d).factorial : ℚ) ^ (d - 1) * (-((-1 : ℚ) ^ (p - 1 - (p + r) / d)))))) := by
  let P4 := QAnalogue.polyQInt ℤ r ^ r * QAnalogue.polyQInt ℤ (d - r)
  simpa only [↓reduceIte, neg_mul, one_mul] using qToOne_main_bridge hr hdr hcop hp hmod e
    (d - r) (r - 1) true (by simp only [↓reduceIte]; omega) P4 ((1 - (RatFunc.X : RatFunc ℚ) ^
      (r : ℤ)) ^ r * (1 - (RatFunc.X : RatFunc ℚ) ^ ((d - r : ℕ) : ℤ)))
    (((d - r : ℚ) / d) * ((r : ℚ) / d) ^ r)
    (by rw [zpow_natCast, zpow_natCast, one_sub_ratFunc_X_pow r, one_sub_ratFunc_X_pow (d - r)]
        simp only [P4, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, mul_pow,
          pow_succ]; ring)
    (by simp only [P4, Polynomial.eval_mul, Polynomial.eval_pow, Int.cast_mul, Int.cast_pow,
          polyQInt_eval_one, Int.cast_natCast, div_pow, pow_succ]
        rw [Nat.cast_sub hdr.le]; field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)])
    (by simpa [mul_assoc] using hq)

/-- Rational $q \to 1$ specialization at a prime `n = p` for sums of
`(q^{d+r}; q^d)_k^{d-r-1} (q^r; q^d)_k^{r+1} / (q^d; q^d)_k^d`. -/
theorem thm3_rat_qModEq_of_qModEq {d r p : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    (hp : p.Prime) (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) {e : ℤ}
    (hq : RatFunc.QModEq (Polynomial.cyclotomic p ℚ ^ 2)
      (∑ k ∈ Finset.range p, (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r - 1) * TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (r + 1) *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) / TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ^ (r + 1) * TauCeti.qPochhammer
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          (p - 1 - (p + r) / d) * (RatFunc.X : RatFunc ℚ) ^ e / ((-1 : RatFunc ℚ) ^
          (p - 1 - (p + r) / d) * TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((p + r) / d) ^ (d - 1)))) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.range p, (NumberTheory.ratPochhammer (((d + r : ℕ) : ℚ) / d) k ^ (d - r - 1) *
          NumberTheory.ratPochhammer ((r : ℚ) / d) k ^ (r + 1)) / (k.factorial : ℚ) ^ d)
      (((r : ℚ) / d) ^ (r + 1) * (((p - 1 - (p + r) / d).factorial : ℚ) /
        ((((p + r) / d).factorial : ℚ) ^ (d - 1) * ((-1 : ℚ) ^ (p - 1 - (p + r) / d))))) := by
  let P3 := QAnalogue.polyQInt ℤ r ^ (r + 1)
  simpa using qToOne_main_bridge hr hdr hcop hp hmod e (d - r - 1) (r + 1) false
    (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) P3
    ((1 - (RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ^ (r + 1)) (((r : ℚ) / d) ^ (r + 1))
    (by rw [zpow_natCast, one_sub_ratFunc_X_pow r]
        simp only [P3, Polynomial.map_pow, map_pow, mul_pow])
    (by simp only [P3, Polynomial.eval_pow, Int.cast_pow, polyQInt_eval_one, Int.cast_natCast]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega : d ≠ 0)))])
    (by simpa using hq)

end QToOneBridge

/-! ### Rational congruence to `ℤ_[p]` divisibility and `PadicInt.ofRat` compatibility -/

section OfRatBridge

private lemma isModInt_iff {p : ℕ} (hp : p.Prime) (x : ℚ) : Rat.IsModIntegral p x ↔ ¬ p ∣ x.den :=
  by rw [Rat.isModIntegral_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd]

/-- Denominator nondivisibility for natural-number powers of a rational. -/
theorem not_dvd_pow_den {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : ¬ p ∣ q.den) (n : ℕ) :
    ¬ p ∣ (q ^ n).den := (isModInt_iff hp _).mp (((isModInt_iff hp q).mpr hq).pow n)

/-- Compatibility of `PadicInt.ofRat p` with natural-number powers on `p`-integral rationals. -/
theorem ofRat_pow {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) (n : ℕ) :
    PadicInt.ofRat p (q ^ n) = PadicInt.ofRat p q ^ n :=
  Nat.recOn n (by simp) fun n ih ↦ by
    rw [pow_succ, pow_succ, PadicInt.ofRat_mul (not_dvd_pow_den Fact.out hq n) hq, ih]

/-- Denominator nondivisibility and `PadicInt.ofRat` compatibility for finite sums. -/
theorem ofRat_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den ∧
      PadicInt.ofRat p (∑ i ∈ s, f i) = ∑ i ∈ s, PadicInt.ofRat p (f i) := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(isModInt_iff hp _).mp (((isModInt_iff hp _).mpr h1).add
      ((isModInt_iff hp _).mpr h2.1)), (PadicInt.ofRat_add h1 h2.1).trans (congrArg _ h2.2)⟩

/-- Denominator nondivisibility and `PadicInt.ofRat` compatibility for finite products. -/
theorem ofRat_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∏ i ∈ s, f i).den ∧
      PadicInt.ofRat p (∏ i ∈ s, f i) = ∏ i ∈ s, PadicInt.ofRat p (f i) := by
  classical
  have hp : p.Prime := Fact.out
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨(isModInt_iff hp _).mp (((isModInt_iff hp _).mpr h1).mul
      ((isModInt_iff hp _).mpr h2.1)), (PadicInt.ofRat_mul h1 h2.1).trans (congrArg _ h2.2)⟩

/-- Denominator nondivisibility for `(a : ℚ) / (d : ℚ)` when `¬ p ∣ d`. -/
theorem not_dvd_int_div_natCast_den {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (a : ℤ) :
    ¬ p ∣ ((a : ℚ) / (d : ℚ)).den :=
  (isModInt_iff hp _).mp ((Rat.isModIntegral_intCast p a).div_natCast
    (fun h0 ↦ hpd (h0 ▸ dvd_zero p)) (hp.coprime_iff_not_dvd.mpr hpd).symm)

/-- Compatibility of `PadicInt.ofRat` with `(a : ℚ) / (d : ℚ)` when `¬ p ∣ d`. -/
theorem ofRat_int_div_natCast {p d : ℕ} [Fact p.Prime] (hpd : ¬ p ∣ d) (a : ℤ) :
    PadicInt.ofRat p ((a : ℚ) / (d : ℚ)) = (a : ℤ_[p]) * Ring.inverse (d : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  rw [PadicInt.ofRat_div_natCast (by simp [hp.not_dvd_one]) hpd, PadicInt.ofRat_intCast]

/-- Canceling a `p`-unit rational denominator inside `ofRat p (a / b) * ofRat p b`. -/
theorem ofRat_div_mul_cancel {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) (hbn : ¬ p ∣ b.num.natAbs) :
    PadicInt.ofRat p (a / b) * PadicInt.ofRat p b = PadicInt.ofRat p a := by
  rw [PadicInt.ofRat_div ha hb hbn, mul_assoc,
    Ring.inverse_mul_cancel _ (PadicInt.isUnit_ofRat hb hbn), mul_one]

/-- Denominator nondivisibility of `NumberTheory.ratPochhammer ((a : ℚ) / d) k` for `¬ p ∣ d`. -/
theorem not_dvd_ratPochhammer_den {p d : ℕ} [Fact p.Prime] (hpd : ¬ p ∣ d) (a : ℤ) (k : ℕ) :
    ¬ p ∣ (NumberTheory.ratPochhammer ((a : ℚ) / (d : ℚ)) k).den := by
  have hp : p.Prime := Fact.out
  rw [NumberTheory.ratPochhammer_eq_prod_range, ← isModInt_iff hp]
  exact Rat.isModIntegral_prod _ _ fun j _ ↦ ((isModInt_iff hp _).mpr
    (not_dvd_int_div_natCast_den hp hpd a)).add (Rat.isModIntegral_natCast p j)

/-- From `Rat.QModEq (p ^ m) x y` (`1 ≤ m`) deduce `(p : ℤ_[p]) ^ m ∣ ofRat p x - ofRat p y`. -/
theorem padic_pow_dvd_ofRat_sub_of_qModEq {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) {x y : ℚ}
    (h : Rat.QModEq (p ^ m) x y) : (p : ℤ_[p]) ^ m ∣ PadicInt.ofRat p x - PadicInt.ofRat p y := by
  have hp : p.Prime := Fact.out; rw [Rat.qModEq_iff] at h
  have hmi : Rat.IsModIntegral p (x - y) := (isModInt_iff hp _).mpr fun hd ↦
    hp.not_dvd_one (h.1.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega)))
  have hstep : ∀ {u v : ℚ}, Rat.IsModIntegral p (u - v) → p ∣ u.den → p ∣ v.den :=
    fun huv hu ↦ by_contra fun hv ↦ (isModInt_iff hp _).mp
      (by simpa only [sub_add_cancel] using huv.add ((isModInt_iff hp _).mpr hv)) hu
  by_cases hx : p ∣ x.den
  · simp only [PadicInt.ofRat_def, Ring.inverse_non_unit _ (mt PadicInt.isUnit_natCast_iff.mp
      (not_not.mpr hx)), Ring.inverse_non_unit _ (mt PadicInt.isUnit_natCast_iff.mp
      (not_not.mpr (hstep hmi hx))), mul_zero, sub_zero, dvd_zero]
  · have hy : ¬ p ∣ y.den := mt (hstep (by simpa only [neg_sub] using hmi.neg)) hx
    rw [← PadicInt.ofRat_sub hx hy, PadicInt.ofRat_def]
    exact dvd_mul_of_dvd_left
      ((PadicInt.pow_p_dvd_int_iff m _).mpr (@Nat.cast_pow ℤ _ p m ▸ h.2)) _

/-- Passing from `Rat.QModEq (p ^ 2) x y` to `(p : ℤ_[p]) ^ 2 ∣ ofRat p x - ofRat p y`. -/
theorem padic_sq_dvd_ofRat_sub_of_qModEq {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (h : Rat.QModEq (p ^ 2) x y) : (p : ℤ_[p]) ^ 2 ∣ PadicInt.ofRat p x - PadicInt.ofRat p y :=
  padic_pow_dvd_ofRat_sub_of_qModEq (by decide) h

end OfRatBridge

/-! ### $p$-adic Gamma ratio congruence modulo $p^2$ -/

section PadicGammaRatio

private lemma moritaGamma_natCast_eq_factorial {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n)
    (hnp : n ≤ p) :
    PadicInt.moritaGamma (n : ℤ_[p]) = (-1 : ℤ_[p]) ^ n * ((n - 1).factorial : ℤ_[p]) := by
  have hflt : (Finset.Ico 1 n).filter (fun j ↦ ¬ p ∣ j) = Finset.Ico 1 n := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
    exact fun hj ↦ Nat.not_dvd_of_pos_of_lt hj.1 (lt_of_lt_of_le hj.2 hnp)
  rw [PadicInt.moritaGamma_natCast, PadicInt.moritaSeq_def, hflt]
  push_cast; rw [← Nat.cast_prod, ← Nat.sub_add_cancel hn1, Finset.prod_Ico_id_eq_factorial]; rfl

/-- Morita $p$-adic Gamma factorial-ratio congruence modulo $p^2$: for any odd prime `p`,
positive integers `r < d` with `d.Coprime r`, and `(p : ℤ) ≡ -(r : ℤ) [ZMOD d]`, setting
`m := (p + r) / d`, we have `1 ≤ m ∧ m < p` and
`(p : ℤ_[p]) ^ 2 ∣ ofRat p ((p - 1 - m)! / m! ^ (d - 1)) - (-((-1)^m) * Γ_p(-r/d)^d)`. -/
theorem factorial_div_pow_modEq_moritaGamma {p d r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r) (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    let m := (p + r) / d; (1 ≤ m ∧ m < p) ∧ (p : ℤ_[p]) ^ 2 ∣
      PadicInt.ofRat p (((p - 1 - m).factorial : ℚ) / (m.factorial : ℚ) ^ (d - 1)) -
        (-((-1 : ℤ_[p]) ^ m) * PadicInt.moritaGamma (PadicInt.ofRat p (-(r : ℚ) / d)) ^ d) := by
  have hp : p.Prime := Fact.out; intro m
  obtain ⟨hmul, hm1, hmp⟩ := modeq_div_bounds hp hr hdr hmod
  have hpd := not_prime_dvd_of_coprime_modeq hp hcop hmod
  have hd_unit : IsUnit (d : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr hpd
  let x : ℤ_[p] := PadicInt.ofRat p (-(r : ℚ) / d); let c : ℤ_[p] := PadicInt.ofRat p (1 / d)
  have hdx : (d : ℤ_[p]) * x = -(r : ℤ_[p]) := by
    dsimp [x]; rw [show -(r : ℚ) / d = ((-(r : ℤ) : ℤ) : ℚ) / d by push_cast; ring,
      ofRat_int_div_natCast hpd, Int.cast_neg, Int.cast_natCast, mul_left_comm,
      Ring.mul_inverse_cancel _ hd_unit, mul_one]
  have hdc : (d : ℤ_[p]) * c = 1 := by
    dsimp [c]; rw [show (1 : ℚ) / d = ((1 : ℤ) : ℚ) / d by simp, ofRat_int_div_natCast hpd,
      Int.cast_one, one_mul, Ring.mul_inverse_cancel _ hd_unit]
  have hdm : (d : ℤ_[p]) * m = p + r := by exact_mod_cast (mul_comm d m).trans hmul.symm
  have hshift1 : x + ((d - 1 : ℕ) : ℤ_[p]) * c * p = ((p - m : ℕ) : ℤ_[p]) := by
    refine hd_unit.mul_left_cancel ?_; rw [Nat.cast_sub hmp.le]
    have hd1 : ((d - 1 : ℕ) : ℤ_[p]) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    linear_combination hdx + ((d - 1 : ℕ) : ℤ_[p]) * p * hdc + p * hd1 + hdm
  have hshift2 : 1 - x + c * p = ((m + 1 : ℕ) : ℤ_[p]) := by
    refine hd_unit.mul_left_cancel ?_; push_cast; linear_combination -hdx + p * hdc - hdm
  have href : PadicInt.moritaReflectionRep x = p - m := by
    rw [PadicInt.moritaReflectionRep_def, (PadicInt.appr_eq_iff_norm_sub_le x
      (by rw [pow_one]; omega : p - m < p ^ 1)).mpr (by
        rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one, Ideal.mem_span_singleton]
        exact ⟨-(((d - 1 : ℕ) : ℤ_[p]) * c), by rw [← hshift1]; ring⟩),
      ite_eq_right_iff.mpr fun _ ↦ by omega]
  have hcong := PadicInt.moritaGamma_shift_pow_modEq_sq hp2 (show 1 ≤ d by omega) x c
  rw [hshift1, hshift2, href, moritaGamma_natCast_eq_factorial (by omega) (Nat.sub_le p m),
    moritaGamma_natCast_eq_factorial (by omega) (by omega), show p - m - 1 = p - 1 - m by omega,
    Nat.add_sub_cancel] at hcong
  have hpar : (-1 : ℤ_[p]) ^ (d * (p - m)) * (-1 : ℤ_[p]) ^ ((d - 1) * (m + 1)) =
      -((-1 : ℤ_[p]) ^ m) := by
    have hmp' : m ≤ p := hmp.le
    refine (isUnit_one.neg.pow (m + 1)).mul_right_cancel ?_
    rw [← pow_add, ← pow_add, show d * (p - m) + (d - 1) * (m + 1) + (m + 1) = d * (p + 1) by
      zify [show 1 ≤ d by omega, hmp']; ring, pow_succ' (-1 : ℤ_[p]) m, neg_one_mul,
      neg_mul_neg, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow]
    exact (((hp.eq_two_or_odd'.resolve_left hp2).add_odd odd_one).mul_left d).neg_one_pow
  have h2 : (-1 : ℤ_[p]) ^ (d * (p - m)) * (-1 : ℤ_[p]) ^ (p - m) *
      (-1 : ℤ_[p]) ^ ((d - 1) * (p - m)) = 1 := by
    rw [← pow_add, ← pow_add, show d * (p - m) + (p - m) + (d - 1) * (p - m) =
      2 * (d * (p - m)) by zify [show 1 ≤ d by omega]; ring, (even_two_mul _).neg_one_pow]
  have hclear := dvd_mul_of_dvd_right hcong ((-1 : ℤ_[p]) ^ (d * (p - m)))
  rw [show (-1 : ℤ_[p]) ^ (d * (p - m)) * (((-1 : ℤ_[p]) ^ (p - m) *
      ((p - 1 - m).factorial : ℤ_[p])) * (-1 : ℤ_[p]) ^ ((d - 1) * (p - m)) -
      PadicInt.moritaGamma x ^ d * ((-1 : ℤ_[p]) ^ (m + 1) * (m.factorial : ℤ_[p])) ^ (d - 1)) =
      ((p - 1 - m).factorial : ℤ_[p]) - (-((-1 : ℤ_[p]) ^ m) * PadicInt.moritaGamma x ^ d *
        (m.factorial : ℤ_[p]) ^ (d - 1)) by
    rw [mul_pow, ← pow_mul, mul_comm (m + 1) (d - 1)]
    linear_combination ((p - 1 - m).factorial : ℤ_[p]) * h2 -
      PadicInt.moritaGamma x ^ d * (m.factorial : ℤ_[p]) ^ (d - 1) * hpar] at hclear
  have hm_ndvd : ¬ p ∣ m.factorial := by rw [hp.dvd_factorial]; omega
  have hm_unit : IsUnit ((m.factorial : ℤ_[p]) ^ (d - 1)) :=
    (PadicInt.isUnit_natCast_iff.mpr hm_ndvd).pow (d - 1)
  rw [← show PadicInt.ofRat p (((p - 1 - m).factorial : ℚ) / (m.factorial : ℚ) ^ (d - 1)) *
      (m.factorial : ℤ_[p]) ^ (d - 1) = ((p - 1 - m).factorial : ℤ_[p]) by
    rw [← Nat.cast_pow m.factorial, PadicInt.ofRat_div_natCast (by simp [hp.not_dvd_one])
      (mt hp.dvd_of_dvd_pow hm_ndvd), PadicInt.ofRat_natCast, Nat.cast_pow, mul_assoc,
      Ring.inverse_mul_cancel _ hm_unit, mul_one], ← sub_mul] at hclear
  refine ⟨⟨hm1, hmp⟩, ?_⟩
  simpa only [mul_assoc, Ring.mul_inverse_cancel _ hm_unit, mul_one] using
    dvd_mul_of_dvd_left hclear (Ring.inverse ((m.factorial : ℤ_[p]) ^ (d - 1)))

end PadicGammaRatio

/-! ### Explicit counterexample without `gcd(d, r) = 1` -/

section Counterexample

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Explicit counterexample showing coprimality `d.Coprime r` cannot be dropped from the
$p$-adic Gamma factorial-ratio congruence even when `-r / d ∈ ℤ_p`: at `d = 10, r = 5, p = 5`,
all remaining inequalities and `5 ≡ -5 (mod 10)` hold, yet
`(6 : ℤ_[5]) ≢ Γ_5(-1 / 2)^{10} ≡ 1 (mod 25)`. -/
theorem factorial_div_pow_moritaGamma_counterexample :
    0 < (5 : ℕ) ∧ (5 : ℕ) < 10 ∧ Nat.Prime 5 ∧ 5 ≤ 5 ∧
      ((5 : ℕ) : ℤ) ≡ -((5 : ℕ) : ℤ) [ZMOD (10 : ℕ)] ∧ ¬ ((5 : ℤ_[5]) ^ 2 ∣
        PadicInt.ofRat 5 (((5 - 1 - (5 + 5) / 10).factorial : ℚ) /
            (((5 + 5) / 10).factorial : ℚ) ^ (10 - 1)) -
          (-((-1 : ℤ_[5]) ^ ((5 + 5) / 10)) *
            PadicInt.moritaGamma (PadicInt.ofRat 5 (-(5 : ℚ) / 10)) ^ 10)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun hdvd ↦ ?_⟩
  have hq6 : (((5 - 1 - (5 + 5) / 10).factorial : ℚ) /
      (((5 + 5) / 10).factorial : ℚ) ^ (10 - 1)) = ((6 : ℕ) : ℚ) := by norm_num [Nat.factorial]
  rw [hq6, PadicInt.ofRat_natCast, show -((-1 : ℤ_[5]) ^ ((5 + 5) / 10)) = 1 by norm_num, one_mul,
    show PadicInt.ofRat 5 (-(5 : ℚ) / 10) = PadicInt.ofRat 5 (-1 / 2) by norm_num] at hdvd
  have hclose : ((5 : ℕ) : ℤ_[5]) ^ 2 ∣ PadicInt.ofRat 5 (-1 / 2) - ((12 : ℕ) : ℤ_[5]) :=
    ⟨PadicInt.ofRat 5 (-1 / 2), by
      rw [← PadicInt.ofRat_natCast 5 12, ← PadicInt.ofRat_sub (by norm_num) (by norm_num),
        ← Nat.cast_pow, ← PadicInt.ofRat_natCast 5 (5 ^ 2),
        ← PadicInt.ofRat_mul (by norm_num) (by norm_num)]; norm_num⟩
  have hgam : ((5 : ℕ) : ℤ_[5]) ^ 2 ∣
      PadicInt.moritaGamma (PadicInt.ofRat 5 (-1 / 2)) - (PadicInt.moritaSeq 5 12 : ℤ_[5]) := by
    rw [← PadicInt.moritaGamma_natCast (p := 5) 12]
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hclose ⊢
    exact (PadicInt.norm_moritaGamma_sub_le (p := 5) (by decide) _ _).trans hclose
  have h25 : (25 : ℤ) ∣ 6 - PadicInt.moritaSeq 5 12 ^ 10 := by
    have hadd := dvd_add (by simpa only [Nat.cast_ofNat] using hdvd)
      (hgam.trans (sub_dvd_pow_sub_pow _ _ 10))
    rw [sub_add_sub_cancel] at hadd
    have hdiff : ((5 : ℕ) : ℤ_[5]) ^ 2 ∣ ((6 - PadicInt.moritaSeq 5 12 ^ 10 : ℤ) : ℤ_[5]) := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Nat.cast_ofNat] using hadd
    rw [PadicInt.pow_p_dvd_int_iff] at hdiff; norm_num at hdiff; exact hdiff
  have hm12 : PadicInt.moritaSeq 5 12 ≡ 11 [ZMOD 25] := by rw [PadicInt.moritaSeq_def]; decide
  have hdiv25 : (25 : ℤ) ∣ 6 - 11 ^ 10 := by
    simpa only [sub_add_cancel] using dvd_add (Int.ModEq.sub (.refl 6) (hm12.pow 10)).dvd h25
  revert hdiv25; decide

end Counterexample

end Papers.arxiv_2304_00960
