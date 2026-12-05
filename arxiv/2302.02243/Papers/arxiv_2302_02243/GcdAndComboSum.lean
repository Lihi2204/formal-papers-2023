module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel B. Shapiro, "Divisibility Properties
   of Integer Sequences", arXiv:2302.02243, https://arxiv.org/abs/2302.02243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02243.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GCD Sequences and ComboSum Sequences

This module formalizes Subsections 4.1 and 4.2 of Daniel B. Shapiro's preprint
*Divisibility Properties for Integer Sequences* (`arXiv:2302.02243`) under standard Lean axioms:

1. **GCD sequences are divisor-products**: `IsGCDSeq.isDivisorProd` proves directly from
   `StrongDivisibility.IsStrongDivisibilitySeq.dvd_iff_apparition_dvd`, $p$-adic valuations,
   and multiplicative Möbius inversion that every GCD sequence is a divisor-product.
2. **Closure and examples of GCD sequences**: `IsGCDSeq.gcd` (pointwise GCD $f \wedge g$),
   `IsGCDSeq.comp` and `IsGCDSeq.comp_natAbs` (composition $f \circ g$), and the
   Mersenne--Fibonacci sequence `powFibSubOne` ($n \mapsto 2^{F_n} - 1$) via
   `isGCDSeq_powFibSubOne`.
3. **Generalized Pascal recurrence and ComboSum sequences**: `binomidCoeffQ_recurse`,
   `binomidCoeff_recurse`, and `binomidCoeff_recurse_int`; the Bézout characterization
   `isComboSum_iff_bezout`; `IsGCDSeq.isComboSum`; `IsComboSum.isBinomid`;
   `IsComboSum.dvd_mul` and `IsComboSum.isDivisible`; and the separation sequence
   `almostConstTwo` ($(1, 2, 2, \dots)$), which satisfies `IsComboSum` while failing
   `IsDivisorProd` and `IsGCDSeq`.

## Main declarations

* `Papers.arxiv_2302_02243.IsGCDSeq.isDivisorProd`: every GCD sequence is a divisor-product.
* `Papers.arxiv_2302_02243.IsGCDSeq.gcd`, `Papers.arxiv_2302_02243.IsGCDSeq.comp`,
  `Papers.arxiv_2302_02243.IsGCDSeq.comp_natAbs`,
  `Papers.arxiv_2302_02243.isGCDSeq_twoPowSubOne`,
  `Papers.arxiv_2302_02243.powFibSubOne`,
  `Papers.arxiv_2302_02243.isGCDSeq_powFibSubOne`.
* `Papers.arxiv_2302_02243.binomidCoeffQ_recurse`,
  `Papers.arxiv_2302_02243.binomidCoeff_recurse`,
  `Papers.arxiv_2302_02243.binomidCoeff_recurse_int`.
* `Papers.arxiv_2302_02243.isComboSum_iff_bezout`,
  `Papers.arxiv_2302_02243.IsGCDSeq.isComboSum`,
  `Papers.arxiv_2302_02243.IsComboSum.isBinomid`,
  `Papers.arxiv_2302_02243.IsComboSum.dvd_mul`,
  `Papers.arxiv_2302_02243.IsComboSum.isDivisible`.
* `Papers.arxiv_2302_02243.almostConstTwo`,
  `Papers.arxiv_2302_02243.isComboSum_almostConstTwo`,
  `Papers.arxiv_2302_02243.not_isDivisorProd_almostConstTwo`,
  `Papers.arxiv_2302_02243.not_isGCDSeq_almostConstTwo`.

## Source correspondence

* `main.tex` (`arXiv:2302.02243`, lines 1024--1126):
  * Theorem  (`main.tex:1053-1056`): `IsGCDSeq.isDivisorProd`.
  * Note on closure and $2^{F_n} - 1$ (`main.tex:1058`): `IsGCDSeq.gcd`, `IsGCDSeq.comp`,
    `IsGCDSeq.comp_natAbs`, `powFibSubOne`, `isGCDSeq_powFibSubOne`.
  * Lemma  (`main.tex:1074-1086`): `binomidCoeff_recurse`,
    `binomidCoeff_recurse_int`.
  * Definition  & Bézout equivalence (`main.tex:1091-1103`):
    `isComboSum_iff_bezout`, `IsGCDSeq.isComboSum`.
  * Proposition  (`main.tex:1106-1113`): `IsComboSum.isBinomid`.
  * Divisibility and separation (`main.tex:1117-1121`): `IsComboSum.isDivisible`,
    `almostConstTwo`, `isComboSum_almostConstTwo`, `not_isDivisorProd_almostConstTwo`.
-/

public section

namespace Papers.arxiv_2302_02243

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### GCD sequences are divisor-products -/

private noncomputable def moebiusInvQ (f : ℕ → ℤ) (n : ℕ) : ℚ :=
  ∏ d ∈ n.divisors, (f d : ℚ) ^ μ (n / d)

private lemma moebiusInvQ_ne_zero {f : ℕ → ℤ} (hf : IsNeverZero f) (n : ℕ) :
    moebiusInvQ f n ≠ 0 := by
  rw [moebiusInvQ]
  refine Finset.prod_ne_zero_iff.mpr fun d hd ↦ zpow_ne_zero _ ?_
  exact Int.cast_ne_zero.mpr (hf.ne_zero (Nat.pos_of_mem_divisors hd))

private lemma divProdQ_moebiusInvQ {f : ℕ → ℤ} (hf : IsNeverZero f) {n : ℕ} (hn : 1 ≤ n) :
    divProdQ (moebiusInvQ f) n = (f n : ℚ) := by
  rw [divProdQ_def]
  have hf_ne : ∀ k : ℕ, 0 < k → moebiusInvQ f k ≠ 0 := fun k _ ↦ moebiusInvQ_ne_zero hf k
  have hg_ne : ∀ k : ℕ, 0 < k → (f k : ℚ) ≠ 0 :=
    fun k hk ↦ Int.cast_ne_zero.mpr (hf.ne_zero hk)
  refine (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hf_ne hg_ne).mpr
    (fun k _ ↦ ?_) n hn
  rw [Nat.prod_divisorsAntidiagonal' (fun x y ↦ (f y : ℚ) ^ μ x), moebiusInvQ]

private lemma padicValRat_prod_of_ne_zero {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (g : ι → ℚ) (hg : ∀ i ∈ s, g i ≠ 0) :
    padicValRat p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValRat p (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have ha_ne : g a ≠ 0 := hg a (mem_cons_self a s)
    have hs_ne : ∀ i ∈ s, g i ≠ 0 := fun i hi ↦ hg i (mem_cons_of_mem hi)
    have hprod_ne : ∏ i ∈ s, g i ≠ 0 := prod_ne_zero_iff.mpr hs_ne
    rw [prod_cons, sum_cons, padicValRat.mul ha_ne hprod_ne, ih hs_ne]

private lemma padicValRat_moebiusInvQ {f : ℕ → ℤ} (hf : IsNeverZero f) {p : ℕ} [Fact p.Prime]
    (n : ℕ) :
    padicValRat p (moebiusInvQ f n) =
      ∑ d ∈ n.divisors, μ (n / d) * (padicValInt p (f d) : ℤ) := by
  rw [moebiusInvQ, padicValRat_prod_of_ne_zero]
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [padicValRat.zpow, padicValRat.of_int]
  · intro d hd
    have hfd : f d ≠ 0 := hf.ne_zero (Nat.pos_of_mem_divisors hd)
    exact zpow_ne_zero _ (Int.cast_ne_zero.mpr hfd)

private lemma padicValInt_eq_sum_Icc_int {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) {K : ℕ}
    (hK : padicValInt p z ≤ K) :
    (padicValInt p z : ℤ) =
      ∑ k ∈ Finset.Icc 1 K, if ((p ^ k : ℕ) : ℤ) ∣ z then (1 : ℤ) else 0 := by
  have hfilt : {k ∈ Finset.Icc 1 K | ((p ^ k : ℕ) : ℤ) ∣ z} =
      Finset.Icc 1 (padicValInt p z) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Int.natCast_pow, padicValInt_dvd_iff, hz,
      false_or]
    omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  omega

private lemma sum_divisors_dvd_moebius_div {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (∑ d ∈ n.divisors, if r ∣ d then μ (n / d) else 0) = if r = n then 1 else 0 := by
  by_cases hrn : r ∣ n
  · obtain ⟨m, hm⟩ := hrn
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm; omega
    have hmr : m = 1 ↔ r = n := by
      constructor
      · intro h1; subst h1; linarith
      · intro hreq; nlinarith
    rw [← Finset.sum_filter]
    have hbij : ∑ d ∈ {d ∈ n.divisors | r ∣ d}, μ (n / d) =
        ∑ e ∈ m.divisors, μ (m / e) := by
      refine Finset.sum_bij (fun d _ ↦ d / r) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rw [Nat.mem_divisors]
        refine ⟨?_, hm_pos.ne'⟩
        have hdm : r * (d / r) ∣ r * m := by
          rw [Nat.mul_div_cancel' hd.2, ← hm]
          exact hd.1.1
        exact (Nat.mul_dvd_mul_iff_left hr).mp hdm
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_filter] at hd₁ hd₂
        calc
          d₁ = r * (d₁ / r) := (Nat.mul_div_cancel' hd₁.2).symm
          _ = r * (d₂ / r) := by rw [heq]
          _ = d₂ := Nat.mul_div_cancel' hd₂.2
      · intro e he
        rw [Nat.mem_divisors] at he
        refine ⟨r * e, ?_, Nat.mul_div_cancel_left e hr⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hm ▸ Nat.mul_dvd_mul_left r he.1, hn.ne'⟩, dvd_mul_right r e⟩
      · intro d hd
        rw [Finset.mem_filter] at hd
        obtain ⟨k, hk⟩ := hd.2
        have hk_div : d / r = k := by rw [hk, Nat.mul_div_cancel_left k hr]
        rw [hk_div, hm, hk, Nat.mul_div_mul_left m k hr]
    have hsum_m : ∑ e ∈ m.divisors, μ (m / e) = if m = 1 then 1 else 0 := by
      open ArithmeticFunction.zeta in
      calc
        ∑ e ∈ m.divisors, μ (m / e)
          = ∑ e ∈ m.divisors, μ e := Nat.sum_div_divisors m (fun e ↦ μ e)
        _ = ((μ * ζ : ArithmeticFunction ℤ) m) := by rw [← ArithmeticFunction.coe_mul_zeta_apply]
        _ = (1 : ArithmeticFunction ℤ) m := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
        _ = if m = 1 then 1 else 0 := by simp [ArithmeticFunction.one_apply]
    rw [hbij, hsum_m]
    simp [hmr]
  · have hzero : ∀ d ∈ n.divisors, (if r ∣ d then μ (n / d) else 0) = 0 := by
      intro d hd
      refine ite_eq_right_iff.mpr fun hrd ↦ ?_
      exact False.elim (hrn (dvd_trans hrd (Nat.dvd_of_mem_divisors hd)))
    have hne : r ≠ n := fun heq ↦ hrn (heq ▸ dvd_rfl)
    rw [Finset.sum_eq_zero hzero, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]

private lemma padicValRat_moebiusInvQ_nonneg {f : ℕ → ℤ} (hf : IsGCDSeq f) {p : ℕ}
    [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ padicValRat p (moebiusInvQ f n) := by
  have hS : StrongDivisibility.IsStrongDivisibilitySeq f := isGCDSeq_iff.mp hf
  have hnz : IsNeverZero f := isNeverZero_iff.mpr fun k hk ↦ hS.ne_zero hk
  rw [padicValRat_moebiusInvQ hnz n]
  set K : ℕ := n.divisors.sup (fun d ↦ padicValInt p (f d))
  have hterm : ∀ d ∈ n.divisors,
      μ (n / d) * (padicValInt p (f d) : ℤ) =
        ∑ k ∈ Finset.Icc 1 K,
          if 0 < StrongDivisibility.apparition f (p ^ k) ∧
              StrongDivisibility.apparition f (p ^ k) ∣ d then μ (n / d) else 0 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hfd_ne : f d ≠ 0 := hnz.ne_zero hd_pos
    have hle : padicValInt p (f d) ≤ K :=
      Finset.le_sup (f := fun x ↦ padicValInt p (f x)) hd
    rw [padicValInt_eq_sum_Icc_int hfd_ne hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdvd_iff : ((p ^ k : ℕ) : ℤ) ∣ f d ↔
        0 < StrongDivisibility.apparition f (p ^ k) ∧
          StrongDivisibility.apparition f (p ^ k) ∣ d := by
      rcases Nat.eq_zero_or_pos (StrongDivisibility.apparition f (p ^ k)) with h0 | hpos
      · simp only [h0, Nat.lt_irrefl, false_and, iff_false]
        exact hS.not_dvd_of_apparition_eq_zero h0 hd_pos
      · simp only [hpos, true_and]
        exact hS.dvd_iff_apparition_dvd hpos hd_pos
    simp only [hdvd_iff]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos (StrongDivisibility.apparition f (p ^ k)) with h0 | hpos
  · simp [h0]
  · have hcond : ∀ d ∈ n.divisors,
        (if 0 < StrongDivisibility.apparition f (p ^ k) ∧
            StrongDivisibility.apparition f (p ^ k) ∣ d then μ (n / d) else 0) =
          if StrongDivisibility.apparition f (p ^ k) ∣ d then μ (n / d) else 0 := by
      intro d _
      simp [hpos]
    rw [Finset.sum_congr rfl hcond, sum_divisors_dvd_moebius_div (by omega) hpos]
    split_ifs <;> norm_num

private lemma rat_den_eq_one_of_forall_prime_nonneg_padicValRat {q : ℚ}
    (hq : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) :
    q.den = 1 := by
  by_contra hden
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
  have : Fact p.Prime := ⟨hp⟩
  have hor := Rat.num_or_den_zero_padicVal q hp
  have hmult : 1 ≤ multiplicity p q.den := one_le_multiplicity_of_dvd q.den_nz hdvd
  have hnum0 : padicValInt p q.num = 0 := hor.resolve_right (by omega)
  have hval : padicValRat p q < 0 := by
    rw [padicValRat_def, hnum0]
    omega
  exact absurd (hq p hp) (not_le_of_gt hval)

/-- Every GCD sequence is a divisor-product (`GCD-divprod`): if `IsGCDSeq f`, then there
exists an integer sequence `g : ℕ → ℤ` such that $f(n) = \prod_{d \mid n} g(d)$ for all
$n \ge 1$. -/
theorem IsGCDSeq.isDivisorProd {f : ℕ → ℤ} (hf : IsGCDSeq f) : IsDivisorProd f := by
  have hS : StrongDivisibility.IsStrongDivisibilitySeq f := isGCDSeq_iff.mp hf
  have hnz : IsNeverZero f := isNeverZero_iff.mpr fun n hn ↦ hS.ne_zero hn
  rw [isDivisorProd_iff]
  refine ⟨hnz, fun n ↦ (moebiusInvQ f n).num, fun n hn ↦ ?_⟩
  have hcast : ∀ k, 1 ≤ k → ((moebiusInvQ f k).num : ℚ) = moebiusInvQ f k := by
    intro k hk
    have hden : (moebiusInvQ f k).den = 1 :=
      rat_den_eq_one_of_forall_prime_nonneg_padicValRat fun p hp ↦ by
        have : Fact p.Prime := ⟨hp⟩
        exact padicValRat_moebiusInvQ_nonneg hf k hk
    have hnum := Rat.num_div_den (moebiusInvQ f k)
    rw [hden, Nat.cast_one, div_one] at hnum
    exact hnum
  apply Int.cast_injective (α := ℚ)
  rw [← divProdQ_intCast, divProdQ_def]
  have hcongr : ∏ d ∈ n.divisors, ((moebiusInvQ f d).num : ℚ) =
      ∏ d ∈ n.divisors, moebiusInvQ f d := by
    refine Finset.prod_congr rfl fun d hd ↦ hcast d (Nat.pos_of_mem_divisors hd)
  rw [hcongr, ← divProdQ_def, divProdQ_moebiusInvQ hnz hn]

/-! ### Closure of GCD sequences and the sequence $2^{F_n} - 1$ -/

/-- The pointwise greatest common divisor $n \mapsto \gcd(f_n, g_n)$ of two GCD sequences is a
GCD sequence. -/
theorem IsGCDSeq.gcd {f g : ℕ → ℤ} (hf : IsGCDSeq f) (hg : IsGCDSeq g) :
    IsGCDSeq (fun n ↦ (Int.gcd (f n) (g n) : ℤ)) := by
  rw [isGCDSeq_iff_explicit, isNeverZero_iff]
  obtain ⟨hf_nz, hf_gcd⟩ := isGCDSeq_iff_explicit.mp hf
  obtain ⟨hg_nz, hg_gcd⟩ := isGCDSeq_iff_explicit.mp hg
  refine ⟨fun n hn ↦ ?_, fun m n hm hn ↦ ?_⟩
  · exact Int.natCast_ne_zero.mpr (Int.gcd_pos_of_ne_zero_left (g n) (hf_nz.ne_zero hn)).ne'
  · rw [Int.gcd_natCast_natCast, Int.natAbs_natCast, Int.gcd_def, Int.gcd_def, Int.gcd_def]
    rw [Nat.gcd_assoc, Nat.gcd_left_comm (g m).natAbs, ← Nat.gcd_assoc]
    rw [← Int.gcd_def, ← Int.gcd_def, hf_gcd m n hm hn, hg_gcd m n hm hn]

/-- Composition $n \mapsto f(|g_n|)$ of two GCD sequences is a GCD sequence (valid even when $g$
takes negative values). -/
theorem IsGCDSeq.comp_natAbs {f g : ℕ → ℤ} (hf : IsGCDSeq f) (hg : IsGCDSeq g) :
    IsGCDSeq (fun n ↦ f (g n).natAbs) := by
  rw [isGCDSeq_iff_explicit, isNeverZero_iff]
  obtain ⟨hf_nz, hf_gcd⟩ := isGCDSeq_iff_explicit.mp hf
  obtain ⟨hg_nz, hg_gcd⟩ := isGCDSeq_iff_explicit.mp hg
  refine ⟨fun n hn ↦ ?_, fun m n hm hn ↦ ?_⟩
  · exact hf_nz.ne_zero (Int.natAbs_pos.mpr (hg_nz.ne_zero hn))
  · have hm_pos : 1 ≤ (g m).natAbs := Int.natAbs_pos.mpr (hg_nz.ne_zero hm)
    have hn_pos : 1 ≤ (g n).natAbs := Int.natAbs_pos.mpr (hg_nz.ne_zero hn)
    rw [hf_gcd _ _ hm_pos hn_pos, ← Int.gcd_eq_natAbs_gcd_natAbs, hg_gcd m n hm hn]

/-- Composition $n \mapsto f(g_n)$ of two GCD sequences (with $g_n > 0$ for all $n \ge 1$) is
a GCD sequence. -/
theorem IsGCDSeq.comp {f g : ℕ → ℤ} (hf : IsGCDSeq f) (hg : IsGCDSeq g)
    (hpos : ∀ n, 1 ≤ n → 0 < g n) :
    IsGCDSeq (fun n ↦ f (g n).toNat) := by
  rw [isGCDSeq_iff_explicit, isNeverZero_iff]
  obtain ⟨hcomp_nz, hcomp_gcd⟩ := isGCDSeq_iff_explicit.mp (hf.comp_natAbs hg)
  have htoNat : ∀ k, 1 ≤ k → (g k).toNat = (g k).natAbs := by
    intro k hk
    have hnonneg : 0 ≤ g k := (hpos k hk).le
    have hcast : ((g k).toNat : ℤ) = ((g k).natAbs : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg, Int.natAbs_of_nonneg hnonneg]
    exact Int.ofNat.inj hcast
  refine ⟨fun n hn ↦ ?_, fun m n hm hn ↦ ?_⟩
  · rw [htoNat n hn]
    exact hcomp_nz.ne_zero hn
  · have hgcd_pos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n (by omega)
    rw [htoNat m hm, htoNat n hn, htoNat (Nat.gcd m n) hgcd_pos]
    exact hcomp_gcd m n hm hn

/-- The sequence $n \mapsto 2^n - 1$ is a GCD sequence. -/
theorem isGCDSeq_twoPowSubOne : IsGCDSeq (fun n ↦ (2 : ℤ) ^ n - 1) := by
  have hstrong : Nat.IsStrongDvdSequence (fun n ↦ 2 ^ n - 1) :=
    fun a b ↦ Nat.pow_sub_one_gcd_pow_sub_one 2 a b
  have hne : ∀ n, 1 ≤ n → 2 ^ n - 1 ≠ 0 := by
    intro n hn
    have h1 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by decide)
    omega
  have hS := StrongDivisibility.IsStrongDivisibilitySeq.of_nat_isStrongDvdSequence hstrong hne
  have heq : (fun n ↦ ((2 ^ n - 1 : ℕ) : ℤ)) = fun n ↦ (2 : ℤ) ^ n - 1 := by
    funext n
    have hle : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Int.natCast_sub hle, Int.natCast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [isGCDSeq_iff, ← heq]
  exact hS

/-- The Mersenne--Fibonacci sequence $n \mapsto 2^{F_n} - 1$. -/
def powFibSubOne (n : ℕ) : ℤ :=
  2 ^ Nat.fib n - 1

/-- Unfolding equality for `powFibSubOne`. -/
theorem powFibSubOne_def :
    powFibSubOne = fun n ↦ (2 : ℤ) ^ Nat.fib n - 1 := by
  rfl

/-- Evaluation of `powFibSubOne`. -/
@[simp, grind =]
theorem powFibSubOne_apply (n : ℕ) :
    powFibSubOne n = 2 ^ Nat.fib n - 1 := by
  rfl

/-- The Mersenne--Fibonacci sequence $n \mapsto 2^{F_n} - 1$ is a GCD sequence. -/
theorem isGCDSeq_powFibSubOne : IsGCDSeq powFibSubOne := by
  have hfib : IsGCDSeq (fun n ↦ (Nat.fib n : ℤ)) :=
    isGCDSeq_iff.mpr StrongDivisibility.isStrongDivisibilitySeq_fib
  have hpos : ∀ n, 1 ≤ n → 0 < (Nat.fib n : ℤ) :=
    fun n hn ↦ Int.natCast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hcomp := isGCDSeq_twoPowSubOne.comp hfib hpos
  have heq : (fun n ↦ (2 : ℤ) ^ (Nat.fib n : ℤ).toNat - 1) = powFibSubOne := by
    funext n
    simp [powFibSubOne_apply]
  rwa [heq] at hcomp

/-- The Mersenne--Fibonacci sequence $n \mapsto 2^{F_n} - 1$ is a divisor-product. -/
theorem isDivisorProd_powFibSubOne : IsDivisorProd powFibSubOne :=
  isGCDSeq_powFibSubOne.isDivisorProd

/-! ### Generalized Pascal recurrence and ComboSum sequences -/

/-- Generalized Pascal-type recurrence for rational nomid coefficients: if $1 \le k \le n$,
$f_1, \dots, f_n \ne 0$, and $f_{n+1} = u f_{n-k+1} + v f_k$, then
$\binom{n+1}{k}_f = u \binom{n}{k}_f + v \binom{n}{k-1}_f$. -/
theorem binomidCoeffQ_recurse {f : ℕ → ℚ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hf : IsNeverZeroUpToQ n f) {u v : ℚ}
    (hrec : f (n + 1) = u * f (n - k + 1) + v * f k) :
    binomidCoeffQ f (n + 1) k = u * binomidCoeffQ f n k + v * binomidCoeffQ f n (k - 1) := by
  have hk_le_succ : k ≤ n + 1 := Nat.le_succ_of_le hkn
  have hk1_le_n : k - 1 ≤ n := (Nat.sub_le k 1).trans hkn
  rw [binomidCoeffQ_of_le hk_le_succ, binomidCoeffQ_of_le hkn, binomidCoeffQ_of_le hk1_le_n]
  have hnk1 : n + 1 - k = (n - k) + 1 := by omega
  have hnk2 : n - (k - 1) = (n - k) + 1 := by omega
  have hfac_n : binomidFactorialQ f n ≠ 0 := hf.binomidFactorialQ_ne_zero le_rfl
  have hfac_km1 : binomidFactorialQ f (k - 1) ≠ 0 := hf.binomidFactorialQ_ne_zero hk1_le_n
  have hfac_nk : binomidFactorialQ f (n - k) ≠ 0 :=
    hf.binomidFactorialQ_ne_zero (Nat.sub_le n k)
  have hfk : f k ≠ 0 := (isNeverZeroUpToQ_iff.mp hf) k hk1 hkn
  have hfnk : f (n - k + 1) ≠ 0 :=
    (isNeverZeroUpToQ_iff.mp hf) (n - k + 1) (by omega) (by omega)
  have hfac_k : binomidFactorialQ f k = binomidFactorialQ f (k - 1) * f k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp
  have hfac_nk1 : binomidFactorialQ f (n - k + 1) =
      binomidFactorialQ f (n - k) * f (n - k + 1) :=
    binomidFactorialQ_succ f (n - k)
  rw [binomidFactorialQ_succ f n, hnk1, hnk2, hfac_nk1, hfac_k, hrec]
  field_simp

/-- Generalized Pascal-type recurrence for integer sequences with rational multipliers: if
$1 \le k \le n$, $f_1, \dots, f_n \ne 0$, and $f_{n+1} = u f_{n-k+1} + v f_k$, then
$\binom{n+1}{k}_f = u \binom{n}{k}_f + v \binom{n}{k-1}_f$. -/
theorem binomidCoeff_recurse {f : ℕ → ℤ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hf : IsNeverZeroUpTo n f) {u v : ℚ}
    (hrec : (f (n + 1) : ℚ) = u * (f (n - k + 1) : ℚ) + v * (f k : ℚ)) :
    binomidCoeff f (n + 1) k = u * binomidCoeff f n k + v * binomidCoeff f n (k - 1) := by
  simp only [binomidCoeff_def]
  exact binomidCoeffQ_recurse hk1 hkn (isNeverZeroUpToQ_intCast_iff.mpr hf) hrec

/-- Generalized Pascal-type recurrence for integer sequences with integer multipliers $u, v \in
\mathbb{Z}$. -/
theorem binomidCoeff_recurse_int {f : ℕ → ℤ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hf : IsNeverZeroUpTo n f) {u v : ℤ}
    (hrec : f (n + 1) = u * f (n - k + 1) + v * f k) :
    binomidCoeff f (n + 1) k =
      (u : ℚ) * binomidCoeff f n k + (v : ℚ) * binomidCoeff f n (k - 1) := by
  refine binomidCoeff_recurse hk1 hkn hf ?_
  exact_mod_cast hrec

private lemma int_gcd_dvd_iff_exists_linear {a b c : ℤ} :
    (Int.gcd a b : ℤ) ∣ c ↔ ∃ u v : ℤ, c = u * a + v * b := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨Int.gcdA a b * q, Int.gcdB a b * q, ?_⟩
    rw [Int.gcd_eq_gcd_ab a b]
    ring
  · rintro ⟨u, v, rfl⟩
    exact Int.dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) u)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) v)

/-- Bézout characterization of `IsComboSum`: an integer sequence $f$ is ComboSum if and only if
it is never-zero on $n \ge 1$ and for every $m, n \ge 1$ there exist $u, v \in \mathbb{Z}$ with
$f_{m+n} = u f_m + v f_n$. -/
theorem isComboSum_iff_bezout {f : ℕ → ℤ} :
    IsComboSum f ↔
      IsNeverZero f ∧ ∀ m n, 1 ≤ m → 1 ≤ n → ∃ u v : ℤ, f (m + n) = u * f m + v * f n := by
  rw [isComboSum_iff]
  refine and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun m n ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact int_gcd_dvd_iff_exists_linear

/-- Every GCD sequence is a ComboSum sequence. -/
theorem IsGCDSeq.isComboSum {f : ℕ → ℤ} (hf : IsGCDSeq f) : IsComboSum f := by
  have hS : StrongDivisibility.IsStrongDivisibilitySeq f := isGCDSeq_iff.mp hf
  rw [isComboSum_iff, isNeverZero_iff]
  refine ⟨fun n hn ↦ hS.ne_zero hn, fun m n hm hn ↦ ?_⟩
  set d : ℕ := Nat.gcd m n
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left n (by omega)
  have hd_dvd : d ∣ m + n := Nat.dvd_add (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)
  have hfd_dvd : f d ∣ f (m + n) := hS.dvd_of_dvd hd_pos (by omega) hd_dvd
  rw [hS.gcd_eq hm hn]
  exact dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) hfd_dvd

/-- Every ComboSum sequence is binomid (`gcd-criterion`). -/
theorem IsComboSum.isBinomid {f : ℕ → ℤ} (hf : IsComboSum f) : IsBinomid f := by
  obtain ⟨hnz, hbez⟩ := isComboSum_iff_bezout.mp hf
  rw [isBinomid_iff]
  refine ⟨hnz, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨1, by rw [binomidCoeff_self (hnz.upTo 0)]; rfl⟩
  | succ n ih =>
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨1, by rw [binomidCoeff_zero_right (hnz.upTo (n + 1))]; rfl⟩
    · by_cases hkn : k = n + 1
      · subst hkn
        exact ⟨1, by rw [binomidCoeff_self (hnz.upTo (n + 1))]; rfl⟩
      · have hk1 : 1 ≤ k := by omega
        have hk_le : k ≤ n := by omega
        obtain ⟨u, v, huv⟩ := hbez (n - k + 1) k (by omega) hk1
        have hsum : n - k + 1 + k = n + 1 := by omega
        rw [hsum] at huv
        obtain ⟨a, ha⟩ := ih k hk_le
        obtain ⟨b, hb⟩ := ih (k - 1) (by omega)
        refine ⟨u * a + v * b, ?_⟩
        rw [binomidCoeff_recurse_int hk1 hk_le (hnz.upTo n) huv, ha, hb]
        push_cast
        ring

/-- Every GCD sequence is binomid. -/
theorem IsGCDSeq.isBinomid {f : ℕ → ℤ} (hf : IsGCDSeq f) : IsBinomid f :=
  hf.isComboSum.isBinomid

/-- Every ComboSum sequence satisfies $f_n \mid f_{kn}$ for all $n, k \ge 1$. -/
theorem IsComboSum.dvd_mul {f : ℕ → ℤ} (hf : IsComboSum f) {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) : f n ∣ f (k * n) := by
  obtain ⟨_, hbez⟩ := isComboSum_iff_bezout.mp hf
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨u, v, huv⟩ := hbez (k * n) n (Nat.mul_pos hk hn) hn
    rw [Nat.succ_mul, huv]
    exact Int.dvd_add (dvd_mul_of_dvd_right ih u) (dvd_mul_of_dvd_right dvd_rfl v)

/-- Every ComboSum sequence is a divisibility sequence. -/
theorem IsComboSum.isDivisible {f : ℕ → ℤ} (hf : IsComboSum f) : IsDivisible f := by
  obtain ⟨hnz, _⟩ := isComboSum_iff.mp hf
  rw [isDivisible_iff]
  refine ⟨hnz, fun k n hk hn hkn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hkn
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hn
  rw [mul_comm]
  exact hf.dvd_mul hk hm

/-- Every GCD sequence is a divisibility sequence. -/
theorem IsGCDSeq.isDivisible {f : ℕ → ℤ} (hf : IsGCDSeq f) : IsDivisible f :=
  hf.isComboSum.isDivisible

/-- The Mersenne--Fibonacci sequence $n \mapsto 2^{F_n} - 1$ is binomid. -/
theorem isBinomid_powFibSubOne : IsBinomid powFibSubOne :=
  isGCDSeq_powFibSubOne.isBinomid

/-- The separation witness $(1, 2, 2, 2, \dots)$, taking value $1$ for $n \le 1$ and $2$ for
$n \ge 2$. -/
def almostConstTwo (n : ℕ) : ℤ :=
  if n ≤ 1 then 1 else 2

/-- Unfolding equality for `almostConstTwo`. -/
theorem almostConstTwo_def :
    almostConstTwo = fun n ↦ if n ≤ 1 then 1 else 2 := by
  rfl

/-- Evaluation of `almostConstTwo`. -/
@[simp, grind =]
theorem almostConstTwo_apply (n : ℕ) :
    almostConstTwo n = if n ≤ 1 then 1 else 2 := by
  rfl

/-- The sequence $(1, 2, 2, 2, \dots)$ is ComboSum. -/
theorem isComboSum_almostConstTwo : IsComboSum almostConstTwo := by
  rw [isComboSum_iff, isNeverZero_iff]
  refine ⟨fun n _ ↦ ?_, fun m n hm hn ↦ ?_⟩
  · rw [almostConstTwo_apply]
    split_ifs <;> omega
  · have hmn : almostConstTwo (m + n) = 2 := by
      rw [almostConstTwo_apply, ite_eq_right_iff.mpr (by omega)]
    rw [hmn]
    by_cases hm1 : m = 1
    · subst hm1
      have hm_val : almostConstTwo 1 = 1 := by simp
      rw [hm_val, Int.gcd_one_left]
      exact one_dvd 2
    · by_cases hn1 : n = 1
      · subst hn1
        have hn_val : almostConstTwo 1 = 1 := by simp
        rw [hn_val, Int.gcd_one_right]
        exact one_dvd 2
      · have hm_val : almostConstTwo m = 2 :=
          by rw [almostConstTwo_apply, ite_eq_right_iff.mpr (by omega)]
        have hn_val : almostConstTwo n = 2 :=
          by rw [almostConstTwo_apply, ite_eq_right_iff.mpr (by omega)]
        rw [hm_val, hn_val]
        norm_num

/-- The sequence $(1, 2, 2, 2, \dots)$ is not a divisor-product. -/
theorem not_isDivisorProd_almostConstTwo : ¬ IsDivisorProd almostConstTwo := by
  rw [isDivisorProd_iff]
  rintro ⟨_, g, hg⟩
  have h1 : g 1 = 1 := by
    have := hg 1 (by decide)
    rw [divProd_one] at this
    simpa using this.symm
  have h2 : g 2 = 2 := by
    have := hg 2 (by decide)
    have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
    rw [divProd_def, hdiv, Finset.prod_pair (by decide), h1, one_mul] at this
    simpa using this.symm
  have h3 : g 3 = 2 := by
    have := hg 3 (by decide)
    have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
    rw [divProd_def, hdiv, Finset.prod_pair (by decide), h1, one_mul] at this
    simpa using this.symm
  have h6 := hg 6 (by decide)
  have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [divProd_def, hdiv6] at h6
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({6} : Finset ℕ)),
    Finset.prod_singleton, h1, h2, h3] at h6
  have h6val : almostConstTwo 6 = 2 := by simp
  rw [h6val] at h6
  omega

/-- The sequence $(1, 2, 2, 2, \dots)$ is not a GCD sequence. -/
theorem not_isGCDSeq_almostConstTwo : ¬ IsGCDSeq almostConstTwo :=
  fun h ↦ not_isDivisorProd_almostConstTwo h.isDivisorProd

end Papers.arxiv_2302_02243
