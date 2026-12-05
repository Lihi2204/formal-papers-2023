module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilda Rech Bansimba, Regis Freguin
   Babindamana, Basile Guy R. Bossoto, "A Continued Fraction-Hyperbola based Attack on RSA
   cryptosystem", arXiv:2304.03957 (v1), https://arxiv.org/abs/2304.03957v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.AlgorithmicNumberTheory.EuclideanCRT
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2304_03957.Defs

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

/-!
# Continued-Fraction RSA Attack Algorithm, Benchmarks, and Stride Parallelization

This module formalizes the continued-fraction RSA factorization and private-key recovery
algorithm on upper-branch hyperbola points, its experimental modulus benchmarks and repaired
factor/totient formulas, and multi-processor index-stride parallelization under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2304_03957.decimalDigitCount`, `attackDelta`, `attackPerturbedRatio`,
  `ratConvergents`, `candidateSum`, `isNontrivialFactorHit`: base-$10$ digit counts, candidate
  perturbations, computable continued-fraction convergents matching `GenContFract.of` (with length
  given by `Computability.euclidSteps`), and nontrivial greatest common divisor checks.
* `Papers.arxiv_2304_03957.verbatimFactors`, `verbatimTotient`, `repairedFactors`,
  `repairedTotient`, `attackCheckIndex`, `attackStep1Repaired`, `attackStep2RecoverKey`:
  unreduced vs. repaired factor/totient formulas, sequential candidate search, and Bézout
  private-key recovery on `ZMod n`, together with `repairedFactors_correct`,
  `attackStep2RecoverKey_mem`, `attackStep1Repaired_decrypt_encrypt`, and the end-to-end
  non-vacuity witness `attackStep1Repaired_669_100_witness`.
* `Papers.arxiv_2304_03957.isRSAModulus_14893`, `example_14893_benchmark`,
  `example_14893_verbatim_discrepancy`, `isRSAModulus_439007603`,
  `example_439007603_benchmark`, `example_439007603_verbatim_discrepancy`: experimental modulus
  benchmarks and counterexamples to the unreduced factor/totient expressions.
* `Papers.arxiv_2304_03957.cpuStrideIndices`, `pairwiseDisjoint_cpuStrideIndices`,
  `biUnion_cpuStrideIndices_eq_Icc`, `cpuStrideIndices_two_partition`,
  `parallel_stride_iff_attackStep1Repaired`: stride-$M$ multi-processor partition of $[0, b]$
  and parallel search equivalence.

## Source correspondence

* `Attack_Hyperbola_RSA.tex`, Section 2.3 (lines 467–529) of `arXiv:2304.03957v1`:
  * Algorithm 1 (`\label{attack}`, lines 470–499): `decimalDigitCount`, `attackDelta`,
    `attackPerturbedRatio`, `ratConvergents`, `mem_ratConvergents_iff`,
    `length_ratConvergents_eq_euclidSteps`, `candidateSum`, `isNontrivialFactorHit`,
    `verbatimFactors`, `verbatimTotient`, `repairedFactors`, `repairedTotient`,
    `attackCheckIndex`, `attackStep1Repaired`, `attackStep2RecoverKey`,
    `repairedFactors_correct`, `attackStep2RecoverKey_mem`, `attackStep1Repaired_decrypt_encrypt`,
    `attackStep1Repaired_669_100_witness`.
  * Example 2.4 (`\label{table:experiments}`, lines 502–520): `isRSAModulus_14893`,
    `example_14893_benchmark`, `example_14893_verbatim_discrepancy`, `isRSAModulus_439007603`,
    `example_439007603_benchmark`, `example_439007603_verbatim_discrepancy`.
  * Remark 2.5 (lines 522–529): `cpuStrideIndices`, `pairwiseDisjoint_cpuStrideIndices`,
    `biUnion_cpuStrideIndices_eq_Icc`, `cpuStrideIndices_two_partition`,
    `parallel_stride_iff_attackStep1Repaired`.

## Formalization Notes

* In Algorithm 1 (lines 484 and 492 of `arXiv:2304.03957v1`), when a convergent
  $c = \alpha'_{i3} / \alpha'_{j3}$ satisfies $g = \gcd(n, \alpha'_{i3} + \alpha'_{j3}) \notin
  \{1, n\}$, returning $(\alpha'_{i3} + \alpha'_{j3}, g)$ and computing
  $\psi = (\alpha'_{i3} + \alpha'_{j3} - 1)(g - 1)$ either duplicates $g$ when
  $\alpha'_{i3} + \alpha'_{j3} = g$ (yielding $(281, 281)$ and $\psi = 78400 \neq 14560 =
  \varphi(14893)$ on $n = 14893$) or outputs a non-divisor multiple of $g$ when
  $\alpha'_{i3} + \alpha'_{j3} > g$ (yielding $245868219 \nmid 439007603$ on $n = 439007603$).
  Replacing the factor pair by $(n / g, g)$ and the totient formula by $(n / g - 1)(g - 1)$
  recovers $\{p, q\}$, $\varphi(n)$, and a valid private exponent $d$ with
  $(p, q, n, e, d) \in \mathcal{K}$.
-/

public section

namespace Papers.arxiv_2304_03957

open PaperLib

/-! ### Base-10 digit counts, reduced hyperbola ratios, and Euclidean step counter -/

/-- Number of base-$10$ digits of a natural number $m$, with convention $0 \mapsto 0$. -/
def decimalDigitCount (m : ℕ) : ℕ :=
  (Nat.digits 10 m).length

theorem decimalDigitCount_def (m : ℕ) : decimalDigitCount m = (Nat.digits 10 m).length := by rfl

@[simp]
theorem decimalDigitCount_zero : decimalDigitCount 0 = 0 := by simp [decimalDigitCount]

/-- For $1 \le d$, $m$ has $d$ base-$10$ digits if and only if $10^{d - 1} \le m < 10^d$. -/
theorem decimalDigitCount_eq_iff {m d : ℕ} (hd : 1 ≤ d) :
    decimalDigitCount m = d ↔ 10 ^ (d - 1) ≤ m ∧ m < 10 ^ d := by
  rw [decimalDigitCount_def]
  have hlt : (Nat.digits 10 m).length ≤ d ↔ m < 10 ^ d :=
    Nat.digits_length_le_iff (by norm_num) m
  have hge : (Nat.digits 10 m).length ≤ d - 1 ↔ m < 10 ^ (d - 1) :=
    Nat.digits_length_le_iff (by norm_num) m
  omega

private lemma rat_den_dvd_of_eq_div {q : ℚ} {a : ℤ} {b : ℕ} (hq : q = (a : ℚ) / (b : ℚ)) :
    q.den ∣ b := by
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb
  · exact dvd_zero q.den
  · have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hqdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff hqdQ hbQ).mp (q.num_div_den.trans hq)
    have hmulZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmulQ
    have hdvdZ : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
    have hdvdN : q.den ∣ q.num.natAbs * b := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvdN

private lemma rat_num_den_of_coprime {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num = (a : ℤ) ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hdvd1 : q.den ∣ b := rat_den_dvd_of_eq_div rfl
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hqdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hqdQ hbQ).mp q.num_div_den
  have hqnum_nonneg : 0 ≤ q.num :=
    Rat.num_nonneg.mpr (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b))
  have hmulN : q.num.natAbs * b = a * q.den := by
    have hmulZ : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hmulQ
    rw [← Int.natAbs_of_nonneg hqnum_nonneg] at hmulZ
    exact_mod_cast hmulZ
  have hdvd2 : b ∣ q.den := hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  have hden : q.den = b := Nat.dvd_antisymm hdvd1 hdvd2
  have hnumN : q.num.natAbs = a := Nat.eq_of_mul_eq_mul_right hb (hden ▸ hmulN)
  exact ⟨(Int.natAbs_of_nonneg hqnum_nonneg).symm.trans (by rw [hnumN]), hden⟩

/-- For every odd modulus $n \ge 3$, the reduced numerator and denominator of $x_{P_4} / y_{P_4}$
are $(n + 1) / 2$ and $(n - 1) / 2$. -/
theorem pointRatio_rsaPoint4_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    pointRatioNum (rsaPoint4 n) = (n + 1) / 2 ∧
      pointRatioDen (rsaPoint4 n) = (n - 1) / 2 ∧
      pointRatio (rsaPoint4 n) = (((n + 1) / 2 : ℕ) : ℚ) / (((n - 1) / 2 : ℕ) : ℚ) := by
  rcases hodd with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hdiv2 : (2 * m + 1 - 1) / 2 = m := by omega
  have hratio : pointRatio (rsaPoint4 (2 * m + 1)) = ((m + 1 : ℕ) : ℚ) / (m : ℚ) := by
    simp only [pointRatio_apply, rsaPoint4_fst, rsaPoint4_snd]
    have hden_ne : ((((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1 : ℤ) : ℚ) ≠ 0 := by
      have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      push_cast; nlinarith
    rw [div_eq_div_iff hden_ne (by positivity)]
    push_cast; ring
  obtain ⟨hnum, hden⟩ := rat_num_den_of_coprime hm (by simp : Nat.Coprime (m + 1) m)
  rw [pointRatioNum_def, pointRatioDen_def, hratio, hnum, hden, hdiv1, hdiv2]
  exact ⟨Int.natAbs_natCast (m + 1), rfl, by push_cast; rfl⟩

/-- For every ordered RSA modulus $n = pq$, the reduced coordinate ratio of $P_3$ has numerator
$(q + 1) / 2$, denominator $(q - 1) / 2$, and coordinate sum $\alpha_{i3} + \alpha_{j3} = q$. -/
theorem pointRatio_rsaPoint3_of_isRSAModulus {n p q : ℕ} (h : IsRSAModulus n p q) :
    pointRatioNum (rsaPoint3 p q) = (q + 1) / 2 ∧
      pointRatioDen (rsaPoint3 p q) = (q - 1) / 2 ∧
      pointRatioNum (rsaPoint3 p q) + pointRatioDen (rsaPoint3 p q) = q := by
  rw [isRSAModulus_iff] at h
  rcases h with ⟨hp, hq, hp2, hpq, _⟩
  rcases hq.odd_of_ne_two (by omega) with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hdiv2 : (2 * m + 1 - 1) / 2 = m := by omega
  have hratio : pointRatio (rsaPoint3 p (2 * m + 1)) = ((m + 1 : ℕ) : ℚ) / (m : ℚ) := by
    simp only [pointRatio_apply, rsaPoint3_fst, rsaPoint3_snd]
    have hden_ne : (((p : ℤ) * (((2 * m + 1 : ℕ) : ℤ) ^ 2 - 1) : ℤ) : ℚ) ≠ 0 := by
      have hpQ : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.pos
      have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      push_cast; exact mul_ne_zero (by linarith) (by nlinarith)
    rw [div_eq_div_iff hden_ne (by positivity)]
    push_cast; ring
  obtain ⟨hnum, hden⟩ := rat_num_den_of_coprime (by omega : 0 < m)
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m))
  rw [pointRatioNum_def, pointRatioDen_def, hratio, hnum, hden, hdiv1, hdiv2]
  refine ⟨Int.natAbs_natCast (m + 1), rfl, ?_⟩
  rw [Int.natAbs_natCast]; omega

/-! ### Candidate perturbations, computable continued-fraction convergents, and key recovery -/

/-- Candidate perturbation
$\delta(n, i) = \frac{1 + \alpha_{j4}}{\alpha_{j4}} \cdot
\frac{i}{10^{\lfloor k / 2 \rfloor + 1 + d(i)}} - \frac{1}{\alpha_{j4}}$
for modulus $n$ and loop index $i$, where $\alpha_{j4} = \mathrm{den}(x_{P_4} / y_{P_4})$,
$k = d(n)$, and $d(\cdot)$ is the base-$10$ digit count. -/
def attackDelta (n i : ℕ) : ℚ :=
  ((1 + (pointRatioDen (rsaPoint4 n) : ℚ)) / (pointRatioDen (rsaPoint4 n) : ℚ)) *
    ((i : ℚ) / (10 : ℚ) ^ (decimalDigitCount n / 2 + 1 + decimalDigitCount i)) -
    1 / (pointRatioDen (rsaPoint4 n) : ℚ)

theorem attackDelta_def (n i : ℕ) :
    attackDelta n i =
      ((1 + (pointRatioDen (rsaPoint4 n) : ℚ)) / (pointRatioDen (rsaPoint4 n) : ℚ)) *
        ((i : ℚ) / (10 : ℚ) ^ (decimalDigitCount n / 2 + 1 + decimalDigitCount i)) -
        1 / (pointRatioDen (rsaPoint4 n) : ℚ) := by rfl

/-- Perturbed coordinate ratio $\frac{\alpha_{i4}}{\alpha_{j4}} + \delta(n, i)$ tested at
loop index $i$. -/
def attackPerturbedRatio (n i : ℕ) : ℚ :=
  pointRatio (rsaPoint4 n) + attackDelta n i

theorem attackPerturbedRatio_def (n i : ℕ) :
    attackPerturbedRatio n i = pointRatio (rsaPoint4 n) + attackDelta n i := by rfl

@[simp]
theorem attackPerturbedRatio_apply (n i : ℕ) :
    attackPerturbedRatio n i = pointRatio (rsaPoint4 n) + attackDelta n i := by rfl

/-- For every odd modulus $n \ge 3$ and index $i$, the $-1 / \alpha_{j4}$ term cancels against
$\alpha_{i4} / \alpha_{j4} = 1 + 1 / \alpha_{j4}$ in `attackPerturbedRatio n i`. -/
theorem attackPerturbedRatio_eq_one_add_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (i : ℕ) :
    attackPerturbedRatio n i =
      1 + ((1 + (pointRatioDen (rsaPoint4 n) : ℚ)) / (pointRatioDen (rsaPoint4 n) : ℚ)) *
        ((i : ℚ) / (10 : ℚ) ^ (decimalDigitCount n / 2 + 1 + decimalDigitCount i)) := by
  rw [attackPerturbedRatio_apply]
  obtain ⟨_, hden, hrat⟩ := pointRatio_rsaPoint4_of_odd hn hodd
  have hnum_eq : ((n + 1) / 2 : ℕ) = 1 + (n - 1) / 2 := by rcases hodd with ⟨m, rfl⟩; omega
  rw [attackDelta_def, hrat, hden, hnum_eq]
  push_cast
  have hpos : (0 : ℚ) < (((n - 1) / 2 : ℕ) : ℚ) := by
    exact_mod_cast (show 1 ≤ (n - 1) / 2 by omega)
  have hne : (((n - 1) / 2 : ℕ) : ℚ) ≠ 0 := hpos.ne'
  field_simp; ring

private lemma inv_fract_den_lt {ξ : ℚ} (h : Int.fract ξ ≠ 0) :
    (Int.fract ξ)⁻¹.den < ξ.den := by
  set f : ℚ := Int.fract ξ
  have hf_pos : 0 < f := lt_of_le_of_ne (Int.fract_nonneg ξ) (Ne.symm h)
  have hf_lt : f < 1 := Int.fract_lt_one ξ
  have hf_eq : f = ((ξ.num - ⌊ξ⌋ * (ξ.den : ℤ) : ℤ) : ℚ) / (ξ.den : ℚ) := by
    have hden_ne : (ξ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.pos.ne'
    calc
      f = (ξ.num : ℚ) / (ξ.den : ℚ) - (⌊ξ⌋ : ℚ) := by dsimp [f]; rw [Int.fract, ξ.num_div_den]
      _ = ((ξ.num - ⌊ξ⌋ * (ξ.den : ℤ) : ℤ) : ℚ) / (ξ.den : ℚ) := by push_cast; field_simp
  have hf_den_le : f.den ≤ ξ.den := Nat.le_of_dvd ξ.pos (rat_den_dvd_of_eq_div hf_eq)
  have hf_num_pos : 0 < f.num := Rat.num_pos.mpr hf_pos
  have hf_num_lt : f.num.natAbs < f.den := by
    have hltQ : (f.num : ℚ) / (f.den : ℚ) < 1 := f.num_div_den.symm ▸ hf_lt
    have hltZ : f.num < (f.den : ℤ) := by
      exact_mod_cast (div_lt_one (Nat.cast_pos.mpr f.pos)).mp hltQ
    omega
  have hinv_eq : f⁻¹ = ((f.den : ℤ) : ℚ) / (f.num.natAbs : ℚ) := by
    have hnumZ : (f.num.natAbs : ℤ) = f.num := Int.natAbs_of_nonneg hf_num_pos.le
    calc
      f⁻¹ = (f.den : ℚ) / (f.num : ℚ) := by conv_lhs => rw [← f.num_div_den, inv_div]
      _ = ((f.den : ℤ) : ℚ) / (f.num.natAbs : ℚ) := by
        rw [← Int.cast_natCast f.num.natAbs, hnumZ, Int.cast_natCast]
  have hinv_le : f⁻¹.den ≤ f.num.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hf_num_pos.ne') (rat_den_dvd_of_eq_div hinv_eq)
  exact lt_of_le_of_lt hinv_le (lt_of_lt_of_le hf_num_lt hf_den_le)

/-- Computable list of continued-fraction convergents of a rational number $\xi \in \mathbb{Q}$,
generated by Euclidean floor-and-reciprocal recursion. -/
def ratConvergents (ξ : ℚ) : List ℚ :=
  if h : Int.fract ξ = 0 then
    [(⌊ξ⌋ : ℚ)]
  else
    (⌊ξ⌋ : ℚ) :: (ratConvergents (Int.fract ξ)⁻¹).map (fun c ↦ (⌊ξ⌋ : ℚ) + 1 / c)
termination_by ξ.den
decreasing_by exact inv_fract_den_lt h

theorem ratConvergents_def (ξ : ℚ) :
    ratConvergents ξ =
      if Int.fract ξ = 0 then [(⌊ξ⌋ : ℚ)]
      else (⌊ξ⌋ : ℚ) :: (ratConvergents (Int.fract ξ)⁻¹).map (fun c ↦ (⌊ξ⌋ : ℚ) + 1 / c) := by
  rw [ratConvergents]; simp

/-- Every element of `ratConvergents ξ` is a convergent of `GenContFract.of ξ`, and conversely
every convergent `(GenContFract.of ξ).convs m` lies in `ratConvergents ξ`. -/
theorem mem_ratConvergents_iff (ξ : ℚ) (c : ℚ) :
    c ∈ ratConvergents ξ ↔ ∃ m : ℕ, (GenContFract.of ξ).convs m = c := by
  induction hden : ξ.den using Nat.strong_induction_on generalizing ξ c with
  | _ d ih =>
    rw [ratConvergents_def]
    split_ifs with hfr
    · simp only [List.mem_singleton]
      have hξ_int : ξ = ((⌊ξ⌋ : ℤ) : ℚ) := by have : ξ - (⌊ξ⌋ : ℚ) = 0 := hfr; linarith
      have hterm : (GenContFract.of ξ).TerminatedAt 0 := by
        rw [hξ_int, GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt,
          GenContFract.of_s_of_int]; rfl
      constructor
      · rintro rfl
        exact ⟨0, by rw [GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]⟩
      · rintro ⟨m, rfl⟩
        rw [GenContFract.convs_stable_of_terminated (Nat.zero_le m) hterm,
          GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]
    · simp only [List.mem_cons, List.mem_map]
      have hlt : (Int.fract ξ)⁻¹.den < d := hden ▸ inv_fract_den_lt hfr
      constructor
      · rintro (rfl | ⟨c', hc', rfl⟩)
        · exact ⟨0, by rw [GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]⟩
        · obtain ⟨m, rfl⟩ := (ih _ hlt (Int.fract ξ)⁻¹ c' rfl).mp hc'
          exact ⟨m + 1, GenContFract.convs_succ (v := ξ) m⟩
      · rintro ⟨m, rfl⟩
        rcases m with _ | m
        · left; rw [GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]
        · right
          refine ⟨(GenContFract.of (Int.fract ξ)⁻¹).convs m,
            (ih _ hlt (Int.fract ξ)⁻¹ _ rfl).mpr ⟨m, rfl⟩,
            (GenContFract.convs_succ (v := ξ) m).symm⟩

/-- For every positive rational $\xi > 0$, the number of convergents produced by
`ratConvergents ξ` equals the exact Euclidean step count
`Computability.euclidSteps ξ.num.natAbs ξ.den`. -/
theorem length_ratConvergents_eq_euclidSteps {ξ : ℚ} (hξ : 0 < ξ) :
    (ratConvergents ξ).length = Computability.euclidSteps ξ.num.natAbs ξ.den := by
  induction hden : ξ.den using Nat.strong_induction_on generalizing ξ with
  | _ d ih =>
    rw [← hden]
    set a : ℕ := ξ.num.natAbs
    set b : ℕ := ξ.den
    have hb : 0 < b := ξ.pos
    have ha_eq : (a : ℤ) = ξ.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hξ).le
    have hξ_div : ξ = (a : ℚ) / (b : ℚ) := by rw [← ξ.num_div_den, ← ha_eq, Int.cast_natCast]
    have hfloor : ⌊ξ⌋ = ((a / b : ℕ) : ℤ) := by
      rw [hξ_div, Rat.floor_natCast_div_natCast]; norm_cast
    have hfract : Int.fract ξ = ((a % b : ℕ) : ℚ) / (b : ℚ) := by
      have hdiv_mod : (a : ℚ) = (b : ℚ) * ((a / b : ℕ) : ℚ) + ((a % b : ℕ) : ℚ) := by
        exact_mod_cast (Nat.div_add_mod a b).symm
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      calc
        Int.fract ξ = (a : ℚ) / (b : ℚ) - ((a / b : ℕ) : ℚ) := by
          rw [Int.fract, hfloor, hξ_div]; push_cast; rfl
        _ = ((a % b : ℕ) : ℚ) / (b : ℚ) := by rw [hdiv_mod]; field_simp; ring
    rw [ratConvergents_def]
    split_ifs with hfr
    · have hmod0 : a % b = 0 := by
        have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        have h0 : ((a % b : ℕ) : ℚ) / (b : ℚ) = 0 := hfract.symm.trans hfr
        exact_mod_cast (div_eq_zero_iff.mp h0).resolve_right hbQ
      rw [List.length_singleton, Computability.euclidSteps_of_pos a hb, hmod0,
        Computability.euclidSteps_zero]
    · have hlt : (Int.fract ξ)⁻¹.den < d := hden ▸ inv_fract_den_lt hfr
      have hinv_pos : 0 < (Int.fract ξ)⁻¹ :=
        inv_pos.mpr (lt_of_le_of_ne (Int.fract_nonneg ξ) (Ne.symm hfr))
      have hmod_pos : 0 < a % b := by
        by_contra h0
        have hm0 : a % b = 0 := by omega
        rw [hm0, Nat.cast_zero, zero_div] at hfract
        exact hfr hfract
      have hinv_eq : (Int.fract ξ)⁻¹ = (b : ℚ) / ((a % b : ℕ) : ℚ) := by rw [hfract, inv_div]
      have hcop_mod : Nat.Coprime b (a % b) := by
        have hcop_ab : Nat.Coprime a b := ξ.reduced
        rw [Nat.Coprime]
        exact (Nat.gcd_comm b (a % b)).trans
          ((Nat.gcd_rec b a).symm.trans ((Nat.gcd_comm b a).trans hcop_ab))
      obtain ⟨hinv_num, hinv_den⟩ := rat_num_den_of_coprime hmod_pos hcop_mod
      rw [← hinv_eq] at hinv_num hinv_den
      have hinv_abs : (Int.fract ξ)⁻¹.num.natAbs = b := by rw [hinv_num, Int.natAbs_natCast]
      rw [List.length_cons, List.length_map, ih _ hlt hinv_pos rfl, hinv_abs, hinv_den,
        Computability.euclidSteps_of_pos a hb, Nat.add_comm 1]

/-- Numerator-plus-denominator candidate sum $\alpha'_{i3} + \alpha'_{j3}$ of a reduced
rational convergent $c \in \mathbb{Q}$. -/
def candidateSum (c : ℚ) : ℕ :=
  c.num.natAbs + c.den

theorem candidateSum_def (c : ℚ) : candidateSum c = c.num.natAbs + c.den := by rfl

@[simp]
theorem candidateSum_apply (c : ℚ) : candidateSum c = c.num.natAbs + c.den := by rfl

/-- Every rational convergent has strictly positive candidate sum $\alpha'_{i3} + \alpha'_{j3}$. -/
theorem candidateSum_pos (c : ℚ) : 0 < candidateSum c := by
  have h : 0 < c.den := c.pos
  rw [candidateSum_def]; omega

/-- Boolean test checking whether $\gcd(n, \alpha'_{i3} + \alpha'_{j3}) \notin \{1, n\}$. -/
def isNontrivialFactorHit (n : ℕ) (c : ℚ) : Bool :=
  let g := Nat.gcd n (candidateSum c)
  decide (g ≠ 1 ∧ g ≠ n)

theorem isNontrivialFactorHit_def (n : ℕ) (c : ℚ) :
    isNontrivialFactorHit n c =
      (let g := Nat.gcd n (candidateSum c); decide (g ≠ 1 ∧ g ≠ n)) := by rfl

@[simp]
theorem isNontrivialFactorHit_eq_true_iff (n : ℕ) (c : ℚ) :
    isNontrivialFactorHit n c = true ↔
      Nat.gcd n (candidateSum c) ≠ 1 ∧ Nat.gcd n (candidateSum c) ≠ n := by
  simp [isNontrivialFactorHit]

/-- Unreduced factor-pair formula
$(\alpha'_{i3} + \alpha'_{j3},\, \gcd(n, \alpha'_{i3} + \alpha'_{j3}))$ written literally in the
source pseudocode. -/
def verbatimFactors (n : ℕ) (c : ℚ) : ℕ × ℕ :=
  (candidateSum c, Nat.gcd n (candidateSum c))

theorem verbatimFactors_def (n : ℕ) (c : ℚ) :
    verbatimFactors n c = (candidateSum c, Nat.gcd n (candidateSum c)) := by rfl

/-- Unreduced Euler-totient expression
$(\alpha'_{i3} + \alpha'_{j3} - 1)(\gcd(n, \alpha'_{i3} + \alpha'_{j3}) - 1)$ written literally
in the source pseudocode. -/
def verbatimTotient (n : ℕ) (c : ℚ) : ℕ :=
  (candidateSum c - 1) * (Nat.gcd n (candidateSum c) - 1)

theorem verbatimTotient_def (n : ℕ) (c : ℚ) :
    verbatimTotient n c = (candidateSum c - 1) * (Nat.gcd n (candidateSum c) - 1) := by rfl

/-- Repaired nontrivial factor pair $(n / g,\, g)$ with
$g = \gcd(n, \alpha'_{i3} + \alpha'_{j3})$. -/
def repairedFactors (n : ℕ) (c : ℚ) : ℕ × ℕ :=
  let g := Nat.gcd n (candidateSum c)
  (n / g, g)

theorem repairedFactors_def (n : ℕ) (c : ℚ) :
    repairedFactors n c = (let g := Nat.gcd n (candidateSum c); (n / g, g)) := by rfl

/-- Repaired Euler-totient expression $(n / g - 1)(g - 1)$ with
$g = \gcd(n, \alpha'_{i3} + \alpha'_{j3})$. -/
def repairedTotient (n : ℕ) (c : ℚ) : ℕ :=
  let g := Nat.gcd n (candidateSum c)
  (n / g - 1) * (g - 1)

theorem repairedTotient_def (n : ℕ) (c : ℚ) :
    repairedTotient n c = (let g := Nat.gcd n (candidateSum c); (n / g - 1) * (g - 1)) := by rfl

/-- Per-index convergent check at loop index $i$: when $\delta(n, i) > 0$, returns the first
convergent of $\alpha_{i4}/\alpha_{j4} + \delta(n, i)$ yielding a nontrivial factor of $n$. -/
def attackCheckIndex (n i : ℕ) : Option ℚ :=
  if 0 < attackDelta n i then
    (ratConvergents (pointRatio (rsaPoint4 n) + attackDelta n i)).find?
      (isNontrivialFactorHit n)
  else
    none

theorem attackCheckIndex_def (n i : ℕ) :
    attackCheckIndex n i =
      if 0 < attackDelta n i then
        (ratConvergents (pointRatio (rsaPoint4 n) + attackDelta n i)).find?
          (isNontrivialFactorHit n)
      else none := by rfl

/-- Repaired sequential factor-search loop over $1 \le i \le b$, returning $(n / g, g)$ on the
first nontrivial factor hit. -/
def attackStep1Repaired (n b : ℕ) : Option (ℕ × ℕ) :=
  ((List.range' 1 b).findSome? (attackCheckIndex n)).map (repairedFactors n)

theorem attackStep1Repaired_def (n b : ℕ) :
    attackStep1Repaired n b =
      ((List.range' 1 b).findSome? (attackCheckIndex n)).map (repairedFactors n) := by rfl

/-- Extended-Euclidean private-exponent recovery returning the canonical representative
$d \in \{0, \dots, \psi - 1\}$ of the Bézout coefficient of $e$ modulo $\psi$. -/
def attackStep2RecoverKey (e ψ : ℕ) : ℕ :=
  ((Int.gcdA e ψ % (ψ : ℤ) + (ψ : ℤ)) % (ψ : ℤ)).toNat

theorem attackStep2RecoverKey_def (e ψ : ℕ) :
    attackStep2RecoverKey e ψ = ((Int.gcdA e ψ % (ψ : ℤ) + (ψ : ℤ)) % (ψ : ℤ)).toNat := by rfl

private lemma gcd_eq_factor_of_hit {n p q : ℕ} (hRSA : IsRSAModulus n p q) {c : ℚ}
    (hhit : isNontrivialFactorHit n c = true) :
    Nat.gcd n (candidateSum c) = p ∨ Nat.gcd n (candidateSum c) = q := by
  rw [isRSAModulus_iff] at hRSA
  rcases hRSA with ⟨hp, hq, _, _, rfl⟩
  rw [isNontrivialFactorHit_eq_true_iff] at hhit
  rcases hhit with ⟨hne1, hnen⟩
  set g := Nat.gcd (p * q) (candidateSum c)
  have hdvd : g ∣ p * q := Nat.gcd_dvd_left (p * q) (candidateSum c)
  rcases hp.eq_one_or_self_of_dvd (Nat.gcd g p) (Nat.gcd_dvd_right g p) with hcop | hpdvd
  · have hgp : Nat.Coprime g p := hcop
    rcases hq.eq_one_or_self_of_dvd g (hgp.dvd_of_dvd_mul_left hdvd) with h1 | hq_eq
    · exact absurd h1 hne1
    · exact Or.inr hq_eq
  · rcases (hpdvd ▸ Nat.gcd_dvd_left g p : p ∣ g) with ⟨m, hm⟩
    have hmq : m ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos (hm ▸ hdvd)
    rcases hq.eq_one_or_self_of_dvd m hmq with rfl | rfl
    · exact Or.inl (by omega)
    · exact absurd hm hnen

/-- For every ordered RSA modulus $n = pq$ and any rational $c$ passing `isNontrivialFactorHit`,
`repairedFactors n c` recovers $\{p, q\}$ and `repairedTotient n c` equals $\varphi(n)$. -/
theorem repairedFactors_correct {n p q : ℕ} (hRSA : IsRSAModulus n p q) {c : ℚ}
    (hhit : isNontrivialFactorHit n c = true) :
    ({(repairedFactors n c).1, (repairedFactors n c).2} : Finset ℕ) = {p, q} ∧
      repairedTotient n c = Nat.totient n := by
  have hgcd := gcd_eq_factor_of_hit hRSA hhit
  rw [isRSAModulus_iff] at hRSA
  rcases hRSA with ⟨hp, hq, _, hpq_lt, rfl⟩
  have htot : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq_lt.ne),
      Nat.totient_prime hp, Nat.totient_prime hq]
  rw [repairedFactors_def, repairedTotient_def, htot]
  rcases hgcd with hg | hg
  · dsimp only; rw [hg, Nat.mul_div_right q hp.pos, Finset.pair_comm, mul_comm]; exact ⟨rfl, rfl⟩
  · dsimp only; rw [hg, Nat.mul_div_left p hq.pos]; exact ⟨rfl, rfl⟩

/-- For every ordered RSA modulus $n = pq$, valid public exponent $1 < e < \varphi(n)$ coprime
to $\varphi(n)$, and any rational $c$ passing `isNontrivialFactorHit n c = true`, the recovered
exponent $d = \mathrm{attackStep2RecoverKey}(e, \mathrm{repairedTotient}(n, c))$ satisfies
$(p, q, n, e, d) \in \mathcal{K}$, $ed \equiv 1 \pmod{\varphi(n)}$, and
$\mathcal{D}_k(\mathcal{E}_k(m)) = m$ for all $m \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem attackStep2RecoverKey_mem {n p q e : ℕ} (hRSA : IsRSAModulus n p q)
    (he1 : 1 < e) (he2 : e < Nat.totient n) (hcop : Nat.Coprime e (Nat.totient n))
    {c : ℚ} (hhit : isNontrivialFactorHit n c = true) :
    let d := attackStep2RecoverKey e (repairedTotient n c)
    (p, q, n, e, d) ∈ rsaKeySpace ∧
      e * d ≡ 1 [MOD Nat.totient n] ∧
      ∀ m : ZMod n, rsaDecrypt n d (rsaEncrypt n e m) = m := by
  have htot_eq : repairedTotient n c = Nat.totient n := (repairedFactors_correct hRSA hhit).2
  set ψ := Nat.totient n
  have hψ_gt : 1 < ψ := lt_trans he1 he2
  have hψZ_pos : (0 : ℤ) < (ψ : ℤ) := by positivity
  set d := attackStep2RecoverKey e (repairedTotient n c)
  have hd_eq : d = ((Int.gcdA e ψ % (ψ : ℤ) + (ψ : ℤ)) % (ψ : ℤ)).toNat := by
    simp only [d, attackStep2RecoverKey_def, htot_eq]
  have hdZ : (d : ℤ) = (Int.gcdA e ψ % (ψ : ℤ) + (ψ : ℤ)) % (ψ : ℤ) := by
    rw [hd_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ hψZ_pos.ne')]
  have hd_mod : (d : ℤ) ≡ Int.gcdA e ψ [ZMOD (ψ : ℤ)] := by
    rw [hdZ]
    calc
      (Int.gcdA e ψ % (ψ : ℤ) + (ψ : ℤ)) % (ψ : ℤ)
          ≡ Int.gcdA e ψ % (ψ : ℤ) + (ψ : ℤ) [ZMOD (ψ : ℤ)] := Int.mod_modEq _ _
      _ ≡ Int.gcdA e ψ % (ψ : ℤ) + 0 [ZMOD (ψ : ℤ)] :=
          (Int.ModEq.refl _).add (Int.modEq_zero_iff_dvd.mpr (dvd_refl _))
      _ ≡ Int.gcdA e ψ [ZMOD (ψ : ℤ)] := by rw [add_zero]; exact Int.mod_modEq _ _
  have hbezout : (1 : ℤ) = (e : ℤ) * Int.gcdA e ψ + (ψ : ℤ) * Int.gcdB e ψ := by
    have hgcd := Nat.gcd_eq_gcd_ab e ψ
    rwa [hcop.gcd_eq_one, Nat.cast_one] at hgcd
  have hedZ : ((e * d : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (ψ : ℤ)] := by
    push_cast
    calc
      (e : ℤ) * (d : ℤ) ≡ (e : ℤ) * Int.gcdA e ψ [ZMOD (ψ : ℤ)] :=
        (Int.ModEq.refl _).mul hd_mod
      _ ≡ (e : ℤ) * Int.gcdA e ψ + (ψ : ℤ) * Int.gcdB e ψ [ZMOD (ψ : ℤ)] := by
        have hzero : (0 : ℤ) ≡ (ψ : ℤ) * Int.gcdB e ψ [ZMOD (ψ : ℤ)] :=
          (Int.modEq_zero_iff_dvd.mpr ⟨Int.gcdB e ψ, rfl⟩).symm
        have hadd := (Int.ModEq.refl ((e : ℤ) * Int.gcdA e ψ)).add hzero
        rwa [add_zero] at hadd
      _ = 1 := hbezout.symm
  have hed : e * d ≡ 1 [MOD ψ] := Int.natCast_modEq_iff.mp hedZ
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    have hed0 : 0 ≡ 1 [MOD ψ] := by
      have hmul0 : e * d = 0 := by rw [hd_zero, mul_zero]
      rwa [hmul0] at hed
    have h01 : 0 % ψ = 1 % ψ := hed0
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hψ_gt] at h01; omega
  rw [isRSAModulus_iff] at hRSA
  rcases hRSA with ⟨hp, hq, _, hpq_lt, hn_eq⟩
  have hk : (p, q, n, e, d) ∈ rsaKeySpace := by
    rw [rsaKeySpace_def]
    exact ⟨hp.pos, hq.pos, hn_eq ▸ Nat.mul_pos hp.pos hq.pos, by omega, hd_pos,
      hp, hq, hpq_lt.ne, hn_eq, he1, he2, hcop, hed⟩
  exact ⟨hk, hed, rsaDecrypt_rsaEncrypt hk⟩

private lemma findSome_eq_some_exists {α β : Type*} {f : α → Option β} :
    ∀ {l : List α} {y : β}, l.findSome? f = some y → ∃ x ∈ l, f x = some y
  | [], _, h => by simp at h
  | x :: xs, y, h => by
    simp only [List.findSome?_cons] at h
    cases hfx : f x with
    | some b =>
      rw [hfx] at h; injection h with hb
      exact ⟨x, List.mem_cons_self, hb ▸ hfx⟩
    | none =>
      rw [hfx] at h
      obtain ⟨z, hz, hfz⟩ := findSome_eq_some_exists h
      exact ⟨z, List.mem_cons_of_mem x hz, hfz⟩

/-- Whenever `attackStep1Repaired n b` outputs `some (u, v)`, `{u, v} = {p, q}`,
`(u - 1) * (v - 1) = Nat.totient n`, and `attackStep2RecoverKey` recovers a valid RSA
decryption exponent inverting `rsaEncrypt n e` on all of `ZMod n`. -/
theorem attackStep1Repaired_decrypt_encrypt {n p q b e u v : ℕ}
    (hRSA : IsRSAModulus n p q) (he1 : 1 < e) (he2 : e < Nat.totient n)
    (hcop : Nat.Coprime e (Nat.totient n))
    (hstep1 : attackStep1Repaired n b = some (u, v)) :
    ({u, v} : Finset ℕ) = {p, q} ∧
      (u - 1) * (v - 1) = Nat.totient n ∧
      let d := attackStep2RecoverKey e ((u - 1) * (v - 1))
      (p, q, n, e, d) ∈ rsaKeySpace ∧
        ∀ m : ZMod n, rsaDecrypt n d (rsaEncrypt n e m) = m := by
  rw [attackStep1Repaired_def, Option.map_eq_some_iff] at hstep1
  rcases hstep1 with ⟨c, hfind, huv⟩
  obtain ⟨i, _, hi⟩ := findSome_eq_some_exists hfind
  rw [attackCheckIndex_def] at hi
  split_ifs at hi with hδ
  have hhit : isNontrivialFactorHit n c = true := List.find?_some hi
  have hcorr := repairedFactors_correct hRSA hhit
  have hu : u = (repairedFactors n c).1 := (congr_arg Prod.fst huv).symm
  have hv : v = (repairedFactors n c).2 := (congr_arg Prod.snd huv).symm
  have hprod : (u - 1) * (v - 1) = repairedTotient n c := by
    rw [hu, hv, repairedFactors_def, repairedTotient_def]
  have hkey := attackStep2RecoverKey_mem hRSA he1 he2 hcop hhit
  refine ⟨by rw [hu, hv]; exact hcorr.1, hprod.trans hcorr.2, ?_⟩
  rw [hprod]; exact ⟨hkey.1, hkey.2.2⟩

/-! ### Experimental modulus benchmarks and unreduced-formula counterexamples -/

/-- Prime factorization benchmark $14893 = 53 \times 281$. -/
theorem isRSAModulus_14893 : IsRSAModulus 14893 53 281 := by rw [isRSAModulus_iff]; norm_num

/-- On $n = 14893 = 53 \times 281$ with $\delta = 7 / 10^3$, $c = 141 / 140$ is a convergent of
$x_{P_4}/y_{P_4} + 7 / 10^3$, satisfies $\gcd(141 + 140, 14893) = 281$, and yields
`repairedFactors 14893 (141 / 140) = (53, 281)` and
`repairedTotient 14893 (141 / 140) = Nat.totient 14893 = 14560`. -/
theorem example_14893_benchmark :
    (∃ k : ℕ,
      (GenContFract.of (pointRatio (rsaPoint4 14893) + 7 / 10 ^ 3)).convs k = 141 / 140) ∧
      Nat.gcd (141 + 140) 14893 = 281 ∧
      repairedFactors 14893 (141 / 140) = (53, 281) ∧
      repairedTotient 14893 (141 / 140) = Nat.totient 14893 ∧
      Nat.totient 14893 = 14560 := by
  have hconv :
      (GenContFract.of (pointRatio (rsaPoint4 14893) + 7 / 10 ^ 3)).convs 1 = 141 / 140 := by
    rw [GenContFract.convs_succ, GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]
    simp only [pointRatio_apply, rsaPoint4_fst, rsaPoint4_snd, Int.fract]; norm_num
  have htot : Nat.totient 14893 = 14560 := by
    have hmul : (14893 : ℕ) = 53 * 281 := by norm_num
    have hp53 : Nat.Prime 53 := by norm_num
    have hp281 : Nat.Prime 281 := by norm_num
    rw [hmul, Nat.totient_mul ((Nat.coprime_primes hp53 hp281).mpr (by norm_num)),
      Nat.totient_prime hp53, Nat.totient_prime hp281]
  refine ⟨⟨1, hconv⟩, by norm_num, ?_, ?_, htot⟩
  · rw [repairedFactors_def, candidateSum_def]; norm_num
  · rw [repairedTotient_def, candidateSum_def, htot]; norm_num

/-- Counterexample on $n = 14893 = 53 \times 281$: for the convergent $c = 141 / 140$, the
unreduced expressions return `(281, 281)` (omitting the prime factor $53$) and
`verbatimTotient 14893 (141 / 140) = 78400 ≠ Nat.totient 14893`. -/
theorem example_14893_verbatim_discrepancy :
    isNontrivialFactorHit 14893 (141 / 140) = true ∧
      verbatimFactors 14893 (141 / 140) = (281, 281) ∧
      53 ∉ ({(verbatimFactors 14893 (141 / 140)).1,
        (verbatimFactors 14893 (141 / 140)).2} : Finset ℕ) ∧
      verbatimTotient 14893 (141 / 140) = 78400 ∧
      verbatimTotient 14893 (141 / 140) ≠ Nat.totient 14893 := by
  have htot : Nat.totient 14893 = 14560 := example_14893_benchmark.2.2.2.2
  have hvf : verbatimFactors 14893 (141 / 140) = (281, 281) := by
    rw [verbatimFactors_def, candidateSum_def]; norm_num
  have hvt : verbatimTotient 14893 (141 / 140) = 78400 := by
    rw [verbatimTotient_def, candidateSum_def]; norm_num
  refine ⟨?_, hvf, ?_, hvt, by omega⟩
  · rw [isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
  · rw [hvf]; simp

/-- Prime factorization benchmark $439007603 = 13931 \times 31513$. -/
theorem isRSAModulus_439007603 : IsRSAModulus 439007603 13931 31513 := by
  rw [isRSAModulus_iff]; norm_num

/-- On $n = 439007603 = 13931 \times 31513$ with $\delta = 969 / (5 \cdot 10^7)$,
$c = 122935301 / 122932918$ is a convergent of $x_{P_4}/y_{P_4} + 969 / (5 \cdot 10^7)$,
satisfies $\gcd(122935301 + 122932918, 439007603) = 13931$, and yields
`repairedFactors 439007603 c = (31513, 13931)` and
`repairedTotient 439007603 c = Nat.totient 439007603`. -/
theorem example_439007603_benchmark :
    let c : ℚ := 122935301 / 122932918
    (∃ k : ℕ,
      (GenContFract.of (pointRatio (rsaPoint4 439007603) + 969 / (5 * 10 ^ 7))).convs k = c) ∧
      Nat.gcd (122935301 + 122932918) 439007603 = 13931 ∧
      repairedFactors 439007603 c = (31513, 13931) ∧
      repairedTotient 439007603 c = Nat.totient 439007603 := by
  dsimp only
  have hconv :
      (GenContFract.of (pointRatio (rsaPoint4 439007603) + 969 / (5 * 10 ^ 7))).convs 7 =
        122935301 / 122932918 := by
    simp only [pointRatio_apply, rsaPoint4_fst, rsaPoint4_snd]
    iterate 7 rw [GenContFract.convs_succ]
    rw [GenContFract.zeroth_conv_eq_h, GenContFract.of_h_eq_floor]
    simp only [Int.fract]; norm_num
  have htot : Nat.totient 439007603 = 438962160 := by
    have hmul : (439007603 : ℕ) = 13931 * 31513 := by norm_num
    have hp1 : Nat.Prime 13931 := by norm_num
    have hp2 : Nat.Prime 31513 := by norm_num
    rw [hmul, Nat.totient_mul ((Nat.coprime_primes hp1 hp2).mpr (by norm_num)),
      Nat.totient_prime hp1, Nat.totient_prime hp2]
  refine ⟨⟨7, hconv⟩, by norm_num, ?_, ?_⟩
  · rw [repairedFactors_def, candidateSum_def]; norm_num
  · rw [repairedTotient_def, candidateSum_def, htot]; norm_num

/-- Counterexample on $n = 439007603 = 13931 \times 31513$: for $c = 122935301 / 122932918$,
`candidateSum c = 245868219` does not divide $439007603$, and `verbatimTotient` disagrees
with $\varphi(439007603)$. -/
theorem example_439007603_verbatim_discrepancy :
    let c : ℚ := 122935301 / 122932918
    isNontrivialFactorHit 439007603 c = true ∧
      ¬(candidateSum c ∣ 439007603) ∧
      verbatimTotient 439007603 c ≠ Nat.totient 439007603 := by
  dsimp only
  have htot : Nat.totient 439007603 = 438962160 := by
    rw [← example_439007603_benchmark.2.2.2, repairedTotient_def, candidateSum_def]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
  · rw [candidateSum_def]; norm_num
  · rw [verbatimTotient_def, candidateSum_def, htot]; norm_num

/-! ### Stride-$M$ multi-processor index partition and parallel search equivalence -/

/-- Residue-class stride slice $\{i \in [0, b] \mid i \bmod M = r\}$ assigned to processor $r$. -/
def cpuStrideIndices (b M r : ℕ) : Finset ℕ :=
  (Finset.Icc 0 b).filter (fun i ↦ i % M = r)

theorem cpuStrideIndices_def (b M r : ℕ) :
    cpuStrideIndices b M r = (Finset.Icc 0 b).filter (fun i ↦ i % M = r) := by rfl

@[simp]
theorem mem_cpuStrideIndices_iff {b M r i : ℕ} :
    i ∈ cpuStrideIndices b M r ↔ i ≤ b ∧ i % M = r := by simp [cpuStrideIndices]

/-- Across residue classes $r \in \{0, \dots, M - 1\}$, the stride index sets
`cpuStrideIndices b M r` are pairwise disjoint. -/
theorem pairwiseDisjoint_cpuStrideIndices (b M : ℕ) :
    (↑(Finset.range M) : Set ℕ).PairwiseDisjoint (cpuStrideIndices b M) := by
  intro r₁ _ r₂ _ hne
  change Disjoint (cpuStrideIndices b M r₁) (cpuStrideIndices b M r₂)
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_cpuStrideIndices_iff] at hi₁ hi₂
  exact hne (hi₁.2.symm.trans hi₂.2)

/-- For $0 < M$, the union of `cpuStrideIndices b M r` over $r \in \{0, \dots, M - 1\}$ equals
`Finset.Icc 0 b`. -/
theorem biUnion_cpuStrideIndices_eq_Icc (b : ℕ) {M : ℕ} (hM : 0 < M) :
    (Finset.range M).biUnion (cpuStrideIndices b M) = Finset.Icc 0 b := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_cpuStrideIndices_iff, Finset.mem_Icc,
    Nat.zero_le, true_and]
  exact ⟨fun ⟨_, _, hib, _⟩ ↦ hib, fun hib ↦ ⟨i % M, Nat.mod_lt i hM, hib, rfl⟩⟩

/-- Two-processor specialization ($M = 2$): even indices `cpuStrideIndices b 2 0` and odd
indices `cpuStrideIndices b 2 1` form a disjoint partition of `Finset.Icc 0 b`. -/
theorem cpuStrideIndices_two_partition (b : ℕ) :
    Disjoint (cpuStrideIndices b 2 0) (cpuStrideIndices b 2 1) ∧
      cpuStrideIndices b 2 0 ∪ cpuStrideIndices b 2 1 = Finset.Icc 0 b := by
  refine ⟨pairwiseDisjoint_cpuStrideIndices b 2 (by simp) (by simp) (by decide), ?_⟩
  have h := biUnion_cpuStrideIndices_eq_Icc b (show 0 < 2 by decide)
  have hr : Finset.range 2 = {0, 1} := by decide
  simpa [hr] using h

private lemma attackCheckIndex_zero (n : ℕ) : attackCheckIndex n 0 = none := by
  rw [attackCheckIndex_def, ite_eq_right_iff]
  intro hpos; exfalso
  rw [attackDelta_def, Nat.cast_zero, zero_div, mul_zero, zero_sub] at hpos
  have hnonneg : (0 : ℚ) ≤ 1 / (pointRatioDen (rsaPoint4 n) : ℚ) := by positivity
  linarith

private lemma isSome_findSome_iff {α β : Type*} (l : List α) (f : α → Option β) :
    (l.findSome? f).isSome = true ↔ ∃ x ∈ l, (f x).isSome = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findSome?_cons, List.mem_cons]
    cases hfx : f x with
    | some y => simp [hfx]
    | none => simp [hfx, ih]

/-- Evaluating `attackCheckIndex n` in parallel across the $M$ processor slices
`cpuStrideIndices b M r` ($0 \le r < M$, $0 < M$) finds a nontrivial factor if and only if
sequential `attackStep1Repaired n b` succeeds. -/
theorem parallel_stride_iff_attackStep1Repaired (n b : ℕ) {M : ℕ} (hM : 0 < M) :
    (∃ r ∈ Finset.range M, ∃ i ∈ cpuStrideIndices b M r,
      (attackCheckIndex n i).isSome = true) ↔
      (attackStep1Repaired n b).isSome = true := by
  rw [attackStep1Repaired_def, Option.isSome_map, isSome_findSome_iff]
  constructor
  · rintro ⟨r, _, i, hi, hisome⟩
    rw [mem_cpuStrideIndices_iff] at hi
    rcases hi with ⟨hib, _⟩
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
    · rw [attackCheckIndex_zero] at hisome; simp at hisome
    · refine ⟨i, ?_, hisome⟩
      rw [List.mem_range'_1]; omega
  · rintro ⟨i, hi, hisome⟩
    rw [List.mem_range'_1] at hi
    exact ⟨i % M, Finset.mem_range.mpr (Nat.mod_lt i hM), i,
      mem_cpuStrideIndices_iff.mpr ⟨by omega, rfl⟩, hisome⟩

/-- End-to-end intended-domain non-vacuity witness for `attackStep1Repaired_decrypt_encrypt` and
`parallel_stride_iff_attackStep1Repaired` on the RSA modulus $n = 669 = 3 \times 223$ with search
bound $b = 10^2 = 100$ and public exponent $e = 5$: `attackStep1Repaired 669 (10 ^ 2)` returns
`some (223, 3)` (first hitting at $i = 3$ with convergent $667/665$, while $i = 9$ hits the exact
$P_3$ ratio $112/111$), `attackStep2RecoverKey` recovers $d = 89$ with
$(3, 223, 669, 5, 89) \in \mathcal{K}$, and the two-processor stride search succeeds. -/
theorem attackStep1Repaired_669_100_witness :
    IsRSAModulus 669 3 223 ∧
      1 < 5 ∧ 5 < Nat.totient 669 ∧ Nat.Coprime 5 (Nat.totient 669) ∧
      attackStep1Repaired 669 (10 ^ 2) = some (223, 3) ∧
      attackCheckIndex 669 9 = some (112 / 111) ∧
      attackStep2RecoverKey 5 ((223 - 1) * (3 - 1)) = 89 ∧
      (3, 223, 669, 5, 89) ∈ rsaKeySpace ∧
      (∃ r ∈ Finset.range 2, ∃ i ∈ cpuStrideIndices (10 ^ 2) 2 r,
        (attackCheckIndex 669 i).isSome = true) := by
  have hRSA : IsRSAModulus 669 3 223 := by rw [isRSAModulus_iff]; norm_num
  have htot : Nat.totient 669 = 444 := by
    have hmul : (669 : ℕ) = 3 * 223 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp223 : Nat.Prime 223 := by norm_num
    rw [hmul, Nat.totient_mul ((Nat.coprime_primes hp3 hp223).mpr (by norm_num)),
      Nat.totient_prime hp3, Nat.totient_prime hp223]
  have hden669 : pointRatioDen (rsaPoint4 669) = 334 :=
    (pointRatio_rsaPoint4_of_odd (by norm_num) ⟨334, by norm_num⟩).2.1
  have hrat669 : pointRatio (rsaPoint4 669) = 335 / 334 := by
    rw [(pointRatio_rsaPoint4_of_odd (by norm_num) ⟨334, by norm_num⟩).2.2]; norm_num
  have hdig669 : decimalDigitCount 669 = 3 :=
    (decimalDigitCount_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hdig1 : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → decimalDigitCount i = 1 := fun i hi1 hi9 ↦
    (decimalDigitCount_eq_iff le_rfl).mpr ⟨by omega, by omega⟩
  have hchk1 : attackCheckIndex 669 1 = none := by
    rw [attackCheckIndex_def, attackDelta_def, hden669, hdig669, hdig1 1 le_rfl (by omega)]
    norm_num
  have hchk2 : attackCheckIndex 669 2 = none := by
    rw [attackCheckIndex_def, attackDelta_def, hden669, hdig669, hdig1 2 (by omega) (by omega)]
    norm_num
  have hconvs_step : ∀ ξ : ℚ, Int.fract ξ ≠ 0 →
      ratConvergents ξ =
        (⌊ξ⌋ : ℚ) :: (ratConvergents (Int.fract ξ)⁻¹).map (fun c ↦ (⌊ξ⌋ : ℚ) + 1 / c) := by
    intro ξ hfr
    rw [ratConvergents_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hfr)]
  have hchk3 : attackCheckIndex 669 3 = some (667 / 665) := by
    rw [attackCheckIndex_def, attackDelta_def, hrat669, hden669, hdig669,
      hdig1 3 (by omega) (by omega)]
    push_cast
    have hδ3 : (0 : ℚ) < (1 + 334) / 334 * (3 / 10 ^ (3 / 2 + 1 + 1)) - 1 / 334 := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hδ3 h)]
    have hξ3 : (335 / 334 : ℚ) +
        ((1 + 334) / 334 * (3 / 10 ^ (3 / 2 + 1 + 1)) - 1 / 334) =
        67001 / 66800 := by norm_num
    rw [hξ3, hconvs_step _ (by rw [Int.fract]; norm_num)]
    have hf1 : (Int.fract (67001 / 66800 : ℚ))⁻¹ = 66800 / 201 := by rw [Int.fract]; norm_num
    rw [hf1, hconvs_step _ (by rw [Int.fract]; norm_num)]
    have hf2 : (Int.fract (66800 / 201 : ℚ))⁻¹ = 201 / 68 := by rw [Int.fract]; norm_num
    rw [hf2, hconvs_step _ (by rw [Int.fract]; norm_num)]
    simp only [List.map_cons, List.find?_cons]
    have hfl0 : (⌊(67001 / 66800 : ℚ)⌋ : ℚ) = 1 := by norm_num
    have hfl1 : (⌊(66800 / 201 : ℚ)⌋ : ℚ) = 332 := by norm_num
    have hfl2 : (⌊(201 / 68 : ℚ)⌋ : ℚ) = 2 := by norm_num
    rw [hfl0, hfl1, hfl2]
    have hm0 : isNontrivialFactorHit 669 1 = false := by
      rw [Bool.eq_false_iff, Ne, isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
    have hm1 : isNontrivialFactorHit 669 (1 + 1 / (332 : ℚ)) = false := by
      have h1 : (1 + 1 / (332 : ℚ)) = 333 / 332 := by norm_num
      rw [h1, Bool.eq_false_iff, Ne, isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
    have hm2 : isNontrivialFactorHit 669 (1 + 1 / (332 + 1 / (2 : ℚ))) = true := by
      have h2 : (1 + 1 / (332 + 1 / (2 : ℚ))) = 667 / 665 := by norm_num
      rw [h2, isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
    rw [hm0, hm1, hm2]; norm_num
  have hchk9 : attackCheckIndex 669 9 = some (112 / 111) := by
    rw [attackCheckIndex_def, attackDelta_def, hrat669, hden669, hdig669,
      hdig1 9 (by omega) le_rfl]
    push_cast
    have hδ9 : (0 : ℚ) < (1 + 334) / 334 * (9 / 10 ^ (3 / 2 + 1 + 1)) - 1 / 334 := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hδ9 h)]
    have hξ9 : (335 / 334 : ℚ) +
        ((1 + 334) / 334 * (9 / 10 ^ (3 / 2 + 1 + 1)) - 1 / 334) =
        67403 / 66800 := by norm_num
    rw [hξ9, hconvs_step _ (by rw [Int.fract]; norm_num)]
    have hf1 : (Int.fract (67403 / 66800 : ℚ))⁻¹ = 66800 / 603 := by rw [Int.fract]; norm_num
    rw [hf1, hconvs_step _ (by rw [Int.fract]; norm_num)]
    have hf2 : (Int.fract (66800 / 603 : ℚ))⁻¹ = 603 / 470 := by rw [Int.fract]; norm_num
    rw [hf2, hconvs_step _ (by rw [Int.fract]; norm_num)]
    simp only [List.map_cons, List.find?_cons]
    have hfl0 : (⌊(67403 / 66800 : ℚ)⌋ : ℚ) = 1 := by norm_num
    have hfl1 : (⌊(66800 / 603 : ℚ)⌋ : ℚ) = 110 := by norm_num
    have hfl2 : (⌊(603 / 470 : ℚ)⌋ : ℚ) = 1 := by norm_num
    rw [hfl0, hfl1, hfl2]
    have hm0 : isNontrivialFactorHit 669 1 = false := by
      rw [Bool.eq_false_iff, Ne, isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
    have hm1 : isNontrivialFactorHit 669 (1 + 1 / (110 : ℚ)) = false := by
      have h1 : (1 + 1 / (110 : ℚ)) = 111 / 110 := by norm_num
      rw [h1, Bool.eq_false_iff, Ne, isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
    have hm2 : isNontrivialFactorHit 669 (1 + 1 / (110 + 1 / (1 : ℚ))) = true := by
      have h2 : (1 + 1 / (110 + 1 / (1 : ℚ))) = 112 / 111 := by norm_num
      rw [h2, isNontrivialFactorHit_eq_true_iff, candidateSum_def]; norm_num
    rw [hm0, hm1, hm2]; norm_num
  have hstep1 : attackStep1Repaired 669 (10 ^ 2) = some (223, 3) := by
    have hrng : List.range' 1 (10 ^ 2) = 1 :: 2 :: 3 :: List.range' 4 97 := rfl
    rw [attackStep1Repaired_def, hrng]
    simp only [List.findSome?_cons, hchk1, hchk2, hchk3, Option.map_some]
    rw [repairedFactors_def, candidateSum_def]; norm_num
  have he1 : 1 < 5 := by decide
  have he2 : 5 < Nat.totient 669 := by rw [htot]; decide
  have hcop : Nat.Coprime 5 (Nat.totient 669) := by rw [htot]; norm_num
  have hdec := attackStep1Repaired_decrypt_encrypt hRSA he1 he2 hcop hstep1
  set d := attackStep2RecoverKey 5 ((223 - 1) * (3 - 1))
  have hk_d : (3, 223, 669, 5, d) ∈ rsaKeySpace := hdec.2.2.1
  have hd_lt : d < 444 := by
    have hltZ : ((Int.gcdA (5 : ℕ) (444 : ℕ) % (444 : ℕ) + (444 : ℕ)) % (444 : ℕ)) < 444 :=
      Int.emod_lt_of_pos _ (by norm_num)
    have hnnZ : 0 ≤ ((Int.gcdA (5 : ℕ) (444 : ℕ) % (444 : ℕ) + (444 : ℕ)) % (444 : ℕ)) :=
      Int.emod_nonneg _ (by norm_num)
    have hd_eq :
        (d : ℤ) = (Int.gcdA (5 : ℕ) (444 : ℕ) % (444 : ℕ) + (444 : ℕ)) % (444 : ℕ) := by
      change (attackStep2RecoverKey 5 444 : ℤ) = _
      rw [attackStep2RecoverKey_def, Int.toNat_of_nonneg hnnZ]
    omega
  have hd : d = 89 := by
    have hed : 5 * d ≡ 1 [MOD 444] := by
      rw [rsaKeySpace_def] at hk_d
      simpa [htot] using hk_d.2.2.2.2.2.2.2.2.2.2.2.2
    have hmod89 : 5 * d ≡ 5 * 89 [MOD 444] := hed.trans (by decide : 1 ≡ 5 * 89 [MOD 444])
    have hd_mod : d % 444 = 89 % 444 :=
      Nat.ModEq.cancel_left_of_coprime (by norm_num : Nat.Coprime 444 5) hmod89
    omega
  have hk : (3, 223, 669, 5, 89) ∈ rsaKeySpace := hd ▸ hk_d
  have hpar : ∃ r ∈ Finset.range 2, ∃ i ∈ cpuStrideIndices (10 ^ 2) 2 r,
      (attackCheckIndex 669 i).isSome = true :=
    (parallel_stride_iff_attackStep1Repaired 669 (10 ^ 2) (by decide)).mpr (by rw [hstep1]; rfl)
  exact ⟨hRSA, he1, he2, hcop, hstep1, hchk9, hd, hk, hpar⟩

end Papers.arxiv_2304_03957

end
