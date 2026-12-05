module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Chatzakos, Gergely Harcos, Ikuya
   Kaneko, "The Prime Geodesic Theorem in Arithmetic Progressions", arXiv:2309.04186 (v1),
   https://arxiv.org/abs/2309.04186v1 (DOI: https://doi.org/10.1093/imrn/rnae198). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_04186.ElementaryEstimates
public import Papers.arxiv_2309_04186.ZagierKloosterman

import PaperLib.NumberTheory.Kloosterman.CompositeBound

/-!
# Equidistribution of Zagier Coefficients $\lambda_q(t^2 - 4)$ in Arithmetic Progressions

Formalizes the equidistribution asymptotic for Zagier coefficients $\lambda_q(t^2 - 4)$ summed
over integers $3 \le t \le X$ in an arithmetic progression $t \equiv r \pmod{p^n}$ with
$\gcd(q, p) = 1$, together with its weighted short-interval consequence obtained via partial
summation.

1. **Uniform equidistribution in arithmetic progressions**: combining the Kloosterman average
   identity (`zagierCoeff_sq_sub_four_eq_kloostermanSum`), Estermann's composite
   Kloosterman bound (`Int.norm_kloostermanSum_le_card_divisors`), and geometric-series exponential
   sum bounds (`Papers.arxiv_2309_04186.sum_norm_sum_Icc_filter_modEq_stdExp_le`), we prove
   $\sum_{3 \le t \le X,\, t \equiv r \pmod{p^n}} \lambda_q(t^2 - 4) =
   \frac{X}{p^n}\frac{\mu(b)}{b} + O_\varepsilon(q^{1/2 + \varepsilon})$ uniformly in
   $p, n, r, q, X$, where $b = \mathrm{sf}(q)$ is the squarefree part of $q$.
2. **Weighted short-interval sum**: applying weighted partial summation on
   $(\lfloor X \rfloor, \lfloor X' \rfloor]$ with $X = \sqrt{x} + 1/\sqrt{x}$ and
   $X' = \sqrt{x+u} + 1/\sqrt{x+u}$ for $1 \le x$ and $\sqrt{x} \le u \le x$, we prove
   $2 \sum_{X < t \le X',\, t \equiv r \pmod{p^n}} t \lambda_q(t^2 - 4) =
   \frac{u}{p^n}\frac{\mu(b)}{b} + O_\varepsilon(X q^{1/2 + \varepsilon})$.

## Main declarations

- `Papers.arxiv_2309_04186.sum_zagierCoeff_modEq_asymptotic`
- `Papers.arxiv_2309_04186.two_mul_sum_weighted_zagierCoeff_Ioc`

## Source correspondence

- arXiv:2309.04186v1:
  - Proposition 2.1 (lines 219–242): `Papers.arxiv_2309_04186.sum_zagierCoeff_modEq_asymptotic`.
  - Lines 286–290 (in proof of Proposition 2.2):
    `Papers.arxiv_2309_04186.two_mul_sum_weighted_zagierCoeff_Ioc`.
-/

@[expose] public section

namespace Papers.arxiv_2309_04186

open ArithmeticFunction CircleMethod Finset
open scoped Moebius

private lemma kloostermanSum_zero_left_one_eq_moebius {d : ℕ} (hd : 1 ≤ d) :
    Int.kloostermanSum 0 1 d = (μ d : ℂ) := by
  have : NeZero d := ⟨by omega⟩
  rw [Int.kloostermanSum_comm, Int.kloostermanSum_zero_right_eq_ramanujanSum d 1]
  have h1 : (1 : ℤ).natAbs = 1 := rfl
  rw [h1, Nat.ramanujanSum_eq_sum_divisors_filter]
  have hfilt : d.divisors.filter (fun m ↦ m ∣ 1) = {1} := by
    ext m
    simp only [mem_filter, Nat.mem_divisors, mem_singleton, Nat.dvd_one]
    exact ⟨fun ⟨_, hm1⟩ ↦ hm1, by rintro rfl; exact ⟨⟨one_dvd d, by omega⟩, rfl⟩⟩
  rw [hfilt, sum_singleton, Nat.div_one]
  simp

private lemma sum_moebius_div_sq_divisors {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors with (∃ q₁ ≤ q, q₁ ^ 2 * d = q), (μ d : ℝ) / (d : ℝ) =
      (μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ) := by
  set b := squarefreePart q
  set c := squarePartRoot q
  have hbc : b * c ^ 2 = q := squarefreePart_mul_squarePartRoot_sq hq
  have hb_pos : 1 ≤ b := squarefreePart_pos q
  have hc_pos : 1 ≤ c := squarePartRoot_pos q
  have hmem : b ∈ q.divisors.filter (fun d ↦ ∃ q₁ ≤ q, q₁ ^ 2 * d = q) := by
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨c ^ 2, hbc.symm⟩, by omega⟩, c, ?_, by linarith⟩
    have hcle : c ≤ c ^ 2 := by nlinarith
    have hmul : c ^ 2 * 1 ≤ c ^ 2 * b := Nat.mul_le_mul_left (c ^ 2) hb_pos
    linarith
  refine Finset.sum_eq_single b (fun d hd hdb ↦ ?_) (fun hnot ↦ absurd hmem hnot)
  rw [mem_filter] at hd
  obtain ⟨q₁, _, hq₁⟩ := hd.2
  have hnsq : ¬ Squarefree d := by
    intro hsq
    have hq₁_pos : 1 ≤ q₁ := by
      by_contra h0
      have hq10 : q₁ = 0 := by omega
      rw [hq10, zero_pow two_ne_zero, zero_mul] at hq₁
      omega
    have heq := eq_squarefreePart_and_squarePartRoot_of_mul_sq hq hsq hq₁_pos
      (by rw [mul_comm]; exact hq₁)
    exact hdb heq.1
  rw [moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_div]

private lemma abs_card_Icc_filter_modEq_sub_div_le {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {X : ℝ}
    (hX : 0 ≤ X) :
    |(((Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)])).card : ℝ) -
        X / (m : ℝ)| ≤ 5 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1 := card_Icc_filter_modEq_sub_div_le hm r ⌊X⌋₊
  have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  have hfl_lt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have h2 : |(⌊X⌋₊ : ℝ) / (m : ℝ) - X / (m : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hm_pos]
    have hnum : |(⌊X⌋₊ : ℝ) - X| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc |(⌊X⌋₊ : ℝ) - X| / (m : ℝ) ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right hnum hm_pos.le
      _ ≤ 1 / 1 := div_le_div_of_nonneg_left zero_le_one zero_lt_one hm1
      _ = 1 := div_one 1
  have htri :
      |(((Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)])).card : ℝ) -
          X / (m : ℝ)| ≤
        |(((Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)])).card : ℝ) -
          (⌊X⌋₊ : ℝ) / (m : ℝ)| + |(⌊X⌋₊ : ℝ) / (m : ℝ) - X / (m : ℝ)| := by
    have heq :
        (((Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)])).card : ℝ) -
          X / (m : ℝ) =
        ((((Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (m : ℤ)])).card : ℝ) -
          (⌊X⌋₊ : ℝ) / (m : ℝ)) + ((⌊X⌋₊ : ℝ) / (m : ℝ) - X / (m : ℝ)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

private lemma log_add_one_le_rpow {δ y : ℝ} (hδ : 0 < δ) (hy : 1 ≤ y) :
    Real.log y + 1 ≤ (1 / δ + 1) * y ^ δ := by
  have hy_pos : 0 < y := by linarith
  have h1 : Real.log (y ^ δ) ≤ y ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos δ)
  rw [Real.log_rpow hy_pos] at h1
  have hlog : Real.log y ≤ (1 / δ) * y ^ δ := by
    rw [show (1 / δ) * y ^ δ = y ^ δ / δ by ring, le_div_iff₀ hδ]
    linarith
  have hone : 1 ≤ y ^ δ := Real.one_le_rpow hy hδ.le
  linarith

private lemma sum_zagierCoeff_modEq_complex_eq {p n : ℕ} (r : ℤ) {q : ℕ} (hq : 1 ≤ q) (X : ℝ) :
    ((∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
        zagierCoeff q ((t : ℤ) ^ 2 - 4) : ℝ) : ℂ) =
      ((((Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])).card : ℝ) *
          ((μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ)) : ℂ) +
        ∑ d ∈ q.divisors with (∃ q₁ ≤ q, q₁ ^ 2 * d = q),
          (1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
                stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) := by
  set S := (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])
  set D := q.divisors.filter (fun d ↦ ∃ q₁ ≤ q, q₁ ^ 2 * d = q)
  have hsub : ((∑ t ∈ S, zagierCoeff q ((t : ℤ) ^ 2 - 4) : ℝ) : ℂ) =
      ∑ t ∈ S, ∑ d ∈ D, (1 / (d : ℂ)) * ∑ k ∈ Finset.range d,
        stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) * Int.kloostermanSum ((k : ℤ) ^ 2) 1 d := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
    exact zagierCoeff_sq_sub_four_eq_kloostermanSum ht3 hq
  rw [hsub, Finset.sum_comm]
  have hinner : ∀ d ∈ D,
      (∑ t ∈ S, (1 / (d : ℂ)) * ∑ k ∈ Finset.range d,
          stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) * Int.kloostermanSum ((k : ℤ) ^ 2) 1 d) =
        (((S.card : ℝ) * ((μ d : ℝ) / (d : ℝ)) : ℝ) : ℂ) +
          (1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hrange : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), mul_add]
    congr 1
    · have h0 : (∑ t ∈ S, stdExp (((0 : ℕ) : ℝ) * (t : ℝ) / (d : ℝ)) *
          Int.kloostermanSum (((0 : ℕ) : ℤ) ^ 2) 1 d) =
          (S.card : ℂ) * (μ d : ℂ) := by
        have hterm : ∀ t ∈ S,
            stdExp (((0 : ℕ) : ℝ) * (t : ℝ) / (d : ℝ)) *
              Int.kloostermanSum (((0 : ℕ) : ℤ) ^ 2) 1 d = (μ d : ℂ) := fun _ _ ↦ by
          simp [kloostermanSum_zero_left_one_eq_moebius hd1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [h0]
      push_cast
      ring
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  congr 1
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_moebius_div_sq_divisors hq]
  push_cast
  rfl

private lemma norm_kloosterman_tail_term_le {p n : ℕ} (r : ℤ) {d q : ℕ}
    (hd1 : 1 ≤ d) (hd_dvd : d ∣ q) (hq : 1 ≤ q) (hcop : Nat.Coprime q p) (X : ℝ) :
    ‖(1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
        Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
          ∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
            stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ ≤
      (q.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := by
  set S := (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])
  have hd_le_q : d ≤ q := Nat.le_of_dvd hq hd_dvd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_cop : Nat.Coprime d p := hcop.coprime_dvd_left hd_dvd
  have hk_bound : ∀ k ∈ Finset.Ico 1 d,
      ‖Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
          ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ ≤
        ((d.divisors.card : ℝ) * Real.sqrt d) *
          ‖∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ := by
    intro k _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hkl := Int.norm_kloostermanSum_le_card_divisors hd1 ((k : ℤ) ^ 2) 1
    have hgcd : Int.gcd ((k : ℤ) ^ 2) 1 = 1 := by simp [Int.gcd_def]
    simpa [hgcd] using hkl
  have hsum_k :
      ‖∑ k ∈ Finset.Ico 1 d, Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
          ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ ≤
        (d.divisors.card : ℝ) * Real.sqrt d * ((d : ℝ) * (Real.log (d : ℝ) + 1)) := by
    calc ‖∑ k ∈ Finset.Ico 1 d, Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
            ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖
        ≤ ∑ k ∈ Finset.Ico 1 d,
            ‖Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 d,
            ((d.divisors.card : ℝ) * Real.sqrt d) *
              ‖∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ :=
          Finset.sum_le_sum hk_bound
      _ = ((d.divisors.card : ℝ) * Real.sqrt d) *
            ∑ k ∈ Finset.Ico 1 d,
              ‖∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ ((d.divisors.card : ℝ) * Real.sqrt d) * ((d : ℝ) * (Real.log (d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (sum_norm_sum_Icc_filter_modEq_stdExp_le r hd1 hd_cop X) (by positivity)
  have hdiv_le : (d.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hd_dvd)
  have hlog_le : Real.log (d : ℝ) + 1 ≤ Real.log (q : ℝ) + 1 := by
    gcongr
  have hsqrt_le : Real.sqrt (d : ℝ) ≤ Real.sqrt (q : ℝ) := by
    gcongr
  have hlog_nn : 0 ≤ Real.log (d : ℝ) + 1 := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    linarith
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (d : ℝ)) *
        ‖∑ k ∈ Finset.Ico 1 d, Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
            ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖
      ≤ (1 / (d : ℝ)) *
          ((d.divisors.card : ℝ) * Real.sqrt d * ((d : ℝ) * (Real.log (d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
    _ = (d.divisors.card : ℝ) * (Real.log (d : ℝ) + 1) * Real.sqrt (d : ℝ) := by
        field_simp [hd_pos.ne']
    _ ≤ (q.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := by
        gcongr

/-- Uniform equidistribution of the Zagier coefficients $\lambda_q(t^2 - 4)$ in arithmetic
progressions: for every $\varepsilon > 0$ there exists $C > 0$ such that for all odd primes
$p \ge 3$, integers $n \ge 1$, $r \in \mathbb{Z}$, $q \ge 1$ with $\gcd(q, p) = 1$, and $X \ge 0$,
$$\left|\sum_{\substack{3 \le t \le X \\ t \equiv r \pmod{p^n}}} \lambda_q(t^2 - 4) -
\frac{X}{p^n}\frac{\mu(\mathrm{sf}(q))}{\mathrm{sf}(q)}\right| \le C q^{1/2 + \varepsilon}.$$ -/
theorem sum_zagierCoeff_modEq_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℤ) (q : ℕ),
        1 ≤ q → Nat.Coprime q p → ∀ (X : ℝ), 0 ≤ X →
          |(∑ t ∈ (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
              zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
            (X / ((p ^ n : ℕ) : ℝ)) *
              ((ArithmeticFunction.moebius (squarefreePart q) : ℝ) /
                (squarefreePart q : ℝ))| ≤
            C * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨Cτ, hCτ_pos, hCτ⟩ := divisors_card_le_rpow (ε / 3) (by linarith)
  refine ⟨5 + Cτ ^ 2 * (3 / ε + 1), by positivity, fun p hp hp3 n hn r q hq hcop X hX ↦ ?_⟩
  set S := (Finset.Icc 3 ⌊X⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)])
  set D := q.divisors.filter (fun d ↦ ∃ q₁ ≤ q, q₁ ^ 2 * d = q)
  set b := squarefreePart q
  have hpn1 : 1 ≤ p ^ n := by
    have h3 : 3 ≤ p ^ n := calc
      3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
    omega
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsplit_C :
      (((∑ t ∈ S, zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
          (X / ((p ^ n : ℕ) : ℝ)) * ((μ b : ℝ) / (b : ℝ)) : ℝ) : ℂ) =
        ((((S.card : ℝ) - X / ((p ^ n : ℕ) : ℝ)) * ((μ b : ℝ) / (b : ℝ)) : ℝ) : ℂ) +
          ∑ d ∈ D, (1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ)) := by
    rw [Complex.ofReal_sub, sum_zagierCoeff_modEq_complex_eq r hq X]
    push_cast
    ring
  have hmain_err :
      |((S.card : ℝ) - X / ((p ^ n : ℕ) : ℝ)) * ((μ b : ℝ) / (b : ℝ))| ≤ 5 := by
    rw [abs_mul]
    have hcard := abs_card_Icc_filter_modEq_sub_div_le hpn1 r hX
    have hmu : |(μ b : ℝ) / (b : ℝ)| ≤ 1 := by
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast squarefreePart_pos q
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast squarefreePart_pos q
      have hmu1 : |(μ b : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := b)
      rw [abs_div, abs_of_pos hb_pos]
      calc |(μ b : ℝ)| / (b : ℝ) ≤ 1 / (b : ℝ) := div_le_div_of_nonneg_right hmu1 hb_pos.le
        _ ≤ 1 / 1 := div_le_div_of_nonneg_left zero_le_one zero_lt_one hb1
        _ = 1 := div_one 1
    calc |(S.card : ℝ) - X / ((p ^ n : ℕ) : ℝ)| * |(μ b : ℝ) / (b : ℝ)|
        ≤ 5 * 1 := mul_le_mul hcard hmu (abs_nonneg _) (by norm_num)
      _ = 5 := mul_one 5
  have htail_term : ∀ d ∈ D,
      ‖(1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
          Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
            ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ ≤
        (q.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := fun d hd ↦
    norm_kloosterman_tail_term_le r
      (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hq hcop X
  have htail_sum :
      ‖∑ d ∈ D, (1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
          Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
            ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ ≤
        Cτ ^ 2 * (3 / ε + 1) * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
    have hD_le : (D.card : ℝ) ≤ (q.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hq_tau : (q.divisors.card : ℝ) ≤ Cτ * (q : ℝ) ^ (ε / 3) := hCτ q hq
    have hq_log : Real.log (q : ℝ) + 1 ≤ (3 / ε + 1) * (q : ℝ) ^ (ε / 3) := by
      have h := log_add_one_le_rpow (δ := ε / 3) (by linarith) hq_ge1
      rwa [show (1 : ℝ) / (ε / 3) = 3 / ε by field_simp] at h
    have hlog_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
      have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
      linarith
    have hrpow_prod :
        (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (1 / 2 : ℝ) =
          (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1; ring
    calc ‖∑ d ∈ D, (1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖
        ≤ ∑ d ∈ D, ‖(1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ D, (q.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) :=
          Finset.sum_le_sum htail_term
      _ = (D.card : ℝ) * ((q.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q.divisors.card : ℝ) *
            ((q.divisors.card : ℝ) * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ)) := by
          gcongr
      _ ≤ (Cτ * (q : ℝ) ^ (ε / 3)) *
            ((Cτ * (q : ℝ) ^ (ε / 3)) * ((3 / ε + 1) * (q : ℝ) ^ (ε / 3)) *
              (q : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = Cτ ^ 2 * (3 / ε + 1) *
            ((q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3) * (q : ℝ) ^ (ε / 3) *
              (q : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = Cτ ^ 2 * (3 / ε + 1) * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by rw [hrpow_prod]
  have h1_le_rpow : (1 : ℝ) ≤ (q : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
    Real.one_le_rpow hq_ge1 (by linarith)
  have habs_eq :
      |(∑ t ∈ S, zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
          (X / ((p ^ n : ℕ) : ℝ)) * ((μ b : ℝ) / (b : ℝ))| =
        ‖(((∑ t ∈ S, zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
          (X / ((p ^ n : ℕ) : ℝ)) * ((μ b : ℝ) / (b : ℝ)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hsplit_C]
  calc ‖((((S.card : ℝ) - X / ((p ^ n : ℕ) : ℝ)) * ((μ b : ℝ) / (b : ℝ)) : ℝ) : ℂ) +
          ∑ d ∈ D, (1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖
      ≤ ‖((((S.card : ℝ) - X / ((p ^ n : ℕ) : ℝ)) * ((μ b : ℝ) / (b : ℝ)) : ℝ) : ℂ)‖ +
          ‖∑ d ∈ D, (1 / (d : ℂ)) * ∑ k ∈ Finset.Ico 1 d,
            Int.kloostermanSum ((k : ℤ) ^ 2) 1 d *
              ∑ t ∈ S, stdExp (((k : ℝ) * (t : ℝ)) / (d : ℝ))‖ := norm_add_le _ _
    _ ≤ 5 + Cτ ^ 2 * (3 / ε + 1) * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add hmain_err htail_sum
    _ ≤ 5 * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) + Cτ ^ 2 * (3 / ε + 1) * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
        nlinarith
    _ = (5 + Cτ ^ 2 * (3 / ε + 1)) * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by ring

private lemma floor_endpoint_bounds {x u : ℝ} (hx : 1 ≤ x) (hux_lo : Real.sqrt x ≤ u)
    (hux_hi : u ≤ x) :
    let X := Real.sqrt x + 1 / Real.sqrt x
    let X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
    2 ≤ ⌊X⌋₊ ∧ ⌊X⌋₊ ≤ ⌊X'⌋₊ ∧ (⌊X'⌋₊ : ℝ) ≤ 2 * X ∧
      |((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2) - u| ≤ 7 * X := by
  intro X X'
  set s := Real.sqrt x
  set s' := Real.sqrt (x + u)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hx
  have hs_pos : 0 < s := by linarith
  have hu_nn : 0 ≤ u := le_trans (Real.sqrt_nonneg x) hux_lo
  have hxu_ge1 : 1 ≤ x + u := by linarith
  have hs'_ge_s : s ≤ s' := Real.sqrt_le_sqrt (by linarith)
  have hs'_pos : 0 < s' := by linarith
  have hX_ge2 : 2 ≤ X := by
    have hsq : 0 ≤ (s - 1) ^ 2 := sq_nonneg _
    have hmul : 2 * s ≤ s ^ 2 + 1 := by nlinarith
    have hX_eq : X = (s ^ 2 + 1) / s := by
      change s + 1 / s = (s ^ 2 + 1) / s
      field_simp [hs_pos.ne']
    rw [hX_eq, le_div_iff₀ hs_pos]
    exact hmul
  have hX_le_X' : X ≤ X' := by
    have hdiff : X' - X = (s' - s) * (1 - 1 / (s * s')) := by
      change (s' + 1 / s') - (s + 1 / s) = (s' - s) * (1 - 1 / (s * s'))
      field_simp [hs_pos.ne', hs'_pos.ne']; ring
    have hprod1 : 1 ≤ s * s' := by nlinarith
    have hinv_le : 1 / (s * s') ≤ 1 := (div_le_one (by positivity)).mpr hprod1
    have hnn : 0 ≤ X' - X := by
      rw [hdiff]
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hX'_le_2X : X' ≤ 2 * X := by
    have hs'_le : s' ≤ 2 * s := by
      have hsq : s' ^ 2 ≤ (2 * s) ^ 2 := by
        rw [Real.sq_sqrt (by linarith : 0 ≤ x + u), mul_pow, Real.sq_sqrt (by linarith : 0 ≤ x)]
        nlinarith
      nlinarith [sq_nonneg (s' - 2 * s)]
    have hinv_le : 1 / s' ≤ 1 / s := one_div_le_one_div_of_le hs_pos hs'_ge_s
    change s' + 1 / s' ≤ 2 * (s + 1 / s)
    linarith [show (0 : ℝ) < 1 / s by positivity]
  have hA2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; exact hX_ge2)
  have hAB : ⌊X⌋₊ ≤ ⌊X'⌋₊ := Nat.floor_mono hX_le_X'
  have hX_nn : 0 ≤ X := by linarith
  have hX'_nn : 0 ≤ X' := by linarith
  have hA_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_nn
  have hA_lt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hB_le : (⌊X'⌋₊ : ℝ) ≤ X' := Nat.floor_le hX'_nn
  have hB_lt : X' < (⌊X'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X'
  have hB_le_2X : (⌊X'⌋₊ : ℝ) ≤ 2 * X := hB_le.trans hX'_le_2X
  have hX_sq : X ^ 2 = x + 2 + 1 / x := by
    change (s + 1 / s) ^ 2 = x + 2 + 1 / x
    have hs2 : s ^ 2 = x := Real.sq_sqrt (by linarith)
    rw [← hs2]
    field_simp [hs_pos.ne']
    ring
  have hX'_sq : X' ^ 2 = (x + u) + 2 + 1 / (x + u) := by
    change (s' + 1 / s') ^ 2 = (x + u) + 2 + 1 / (x + u)
    have hs'2 : s' ^ 2 = x + u := Real.sq_sqrt (by linarith)
    rw [← hs'2]
    field_simp [hs'_pos.ne']
    ring
  have hsq_diff : |X' ^ 2 - X ^ 2 - u| ≤ 1 := by
    have heq : X' ^ 2 - X ^ 2 - u = -(u / (x * (x + u))) := by
      rw [hX'_sq, hX_sq]
      field_simp [show x ≠ 0 by linarith, show x + u ≠ 0 by linarith]
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    nlinarith
  have hB_sq_diff : |(⌊X'⌋₊ : ℝ) ^ 2 - X' ^ 2| ≤ 4 * X := by
    have heq : (⌊X'⌋₊ : ℝ) ^ 2 - X' ^ 2 = -(X' - (⌊X'⌋₊ : ℝ)) * (X' + (⌊X'⌋₊ : ℝ)) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
    have h1 : X' - (⌊X'⌋₊ : ℝ) ≤ 1 := by linarith
    have h2 : X' + (⌊X'⌋₊ : ℝ) ≤ 4 * X := by linarith
    nlinarith
  have hA_sq_diff : |X ^ 2 - (⌊X⌋₊ : ℝ) ^ 2| ≤ 2 * X := by
    have heq : X ^ 2 - (⌊X⌋₊ : ℝ) ^ 2 = (X - (⌊X⌋₊ : ℝ)) * (X + (⌊X⌋₊ : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
    have h1 : X - (⌊X⌋₊ : ℝ) ≤ 1 := by linarith
    have h2 : X + (⌊X⌋₊ : ℝ) ≤ 2 * X := by linarith
    nlinarith
  have htotal : |((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2) - u| ≤ 7 * X := by
    have heq : ((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2) - u =
        ((⌊X'⌋₊ : ℝ) ^ 2 - X' ^ 2) + (X ^ 2 - (⌊X⌋₊ : ℝ) ^ 2) + (X' ^ 2 - X ^ 2 - u) := by ring
    rw [heq]
    have htri1 := abs_add_le
      (((⌊X'⌋₊ : ℝ) ^ 2 - X' ^ 2) + (X ^ 2 - (⌊X⌋₊ : ℝ) ^ 2)) (X' ^ 2 - X ^ 2 - u)
    have htri2 := abs_add_le ((⌊X'⌋₊ : ℝ) ^ 2 - X' ^ 2) (X ^ 2 - (⌊X⌋₊ : ℝ) ^ 2)
    linarith
  exact ⟨hA2, hAB, hB_le_2X, htotal⟩

/-- Weighted short-interval equidistribution for Zagier coefficients $\lambda_q(t^2 - 4)$:
for every $\varepsilon > 0$ there exists $C > 0$ such that for all odd primes $p \ge 3$, integers
$n \ge 1$, $r \in \mathbb{Z}$, $q \ge 1$ with $\gcd(q, p) = 1$, $x \ge 1$, and
$\sqrt{x} \le u \le x$, setting $X = \sqrt{x} + 1/\sqrt{x}$ and
$X' = \sqrt{x+u} + 1/\sqrt{x+u}$,
$$\left|2 \sum_{\substack{X < t \le X' \\ t \equiv r \pmod{p^n}}} t\,\lambda_q(t^2 - 4) -
\frac{u}{p^n}\frac{\mu(\mathrm{sf}(q))}{\mathrm{sf}(q)}\right| \le C X q^{1/2 + \varepsilon}.$$ -/
theorem two_mul_sum_weighted_zagierCoeff_Ioc :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℤ) (q : ℕ),
        1 ≤ q → Nat.Coprime q p → ∀ (x u : ℝ), 1 ≤ x → Real.sqrt x ≤ u → u ≤ x →
          let X := Real.sqrt x + 1 / Real.sqrt x
          let X' := Real.sqrt (x + u) + 1 / Real.sqrt (x + u)
          |(2 * ∑ t ∈ (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter
                (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
              (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
            (u / ((p ^ n : ℕ) : ℝ)) *
              ((ArithmeticFunction.moebius (squarefreePart q) : ℝ) /
                (squarefreePart q : ℝ))| ≤
            C * X * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_zagierCoeff_modEq_asymptotic ε hε
  refine ⟨8 * C₁ + 11, by positivity, fun p hp hp3 n hn r q hq hcop x u hx hux_lo hux_hi ↦ ?_⟩
  intro X X'
  obtain ⟨hA2, hAB, hB_le_2X, hsq_err⟩ := floor_endpoint_bounds hx hux_lo hux_hi
  set α : ℝ :=
    (1 / ((p ^ n : ℕ) : ℝ)) * ((μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ))
  set E : ℝ := C₁ * (q : ℝ) ^ ((1 / 2 : ℝ) + ε)
  let f : ℕ → ℝ := fun t ↦
    if (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)] then zagierCoeff q ((t : ℤ) ^ 2 - 4) else 0
  have hf : ∀ N : ℕ, 2 ≤ N → N ≤ ⌊X'⌋₊ →
      |(∑ t ∈ Finset.Icc 3 N, f t) - α * (N : ℝ)| ≤ E := by
    intro N _ _
    have hsum_eq : ∑ t ∈ Finset.Icc 3 N, f t =
        ∑ t ∈ (Finset.Icc 3 N).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
          zagierCoeff q ((t : ℤ) ^ 2 - 4) := by
      dsimp [f]; rw [← Finset.sum_filter]
    have hαN : α * (N : ℝ) = ((N : ℝ) / ((p ^ n : ℕ) : ℝ)) *
        ((μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ)) := by
      dsimp [α]; ring
    rw [hsum_eq, hαN]
    have h := hC₁ p hp hp3 n hn r q hq hcop (N : ℝ) (Nat.cast_nonneg N)
    rwa [Nat.floor_natCast] at h
  have hps := partial_summation_Ioc_weighted hA2 hAB hf
  have hfilt_eq : ∑ t ∈ Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊, (t : ℝ) * f t =
      ∑ t ∈ (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
        (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [f]; split_ifs <;> simp
  rw [hfilt_eq] at hps
  have hα_abs : |α| ≤ 1 := by
    have hpn1 : 1 ≤ p ^ n := by
      have h3 : 3 ≤ p ^ n := calc
        3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
      omega
    have hpn_pos : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := by positivity
    have hpn_ge1 : (1 : ℝ) ≤ ((p ^ n : ℕ) : ℝ) := by exact_mod_cast hpn1
    have hb_pos : (0 : ℝ) < squarefreePart q := by exact_mod_cast squarefreePart_pos q
    have hb_ge1 : (1 : ℝ) ≤ squarefreePart q := by exact_mod_cast squarefreePart_pos q
    have hmu1 : |(μ (squarefreePart q) : ℝ)| ≤ 1 := by
      exact_mod_cast abs_moebius_le_one (n := squarefreePart q)
    have h1 : |1 / ((p ^ n : ℕ) : ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one hpn_pos).mpr hpn_ge1
    have h2 : |(μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hb_pos]
      calc |(μ (squarefreePart q) : ℝ)| / (squarefreePart q : ℝ)
          ≤ 1 / (squarefreePart q : ℝ) := div_le_div_of_nonneg_right hmu1 hb_pos.le
        _ ≤ 1 / 1 := div_le_div_of_nonneg_left zero_le_one zero_lt_one hb_ge1
        _ = 1 := div_one 1
    dsimp [α]
    rw [abs_mul]
    calc |1 / ((p ^ n : ℕ) : ℝ)| * |(μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ)|
        ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hαu : (u / ((p ^ n : ℕ) : ℝ)) * ((μ (squarefreePart q) : ℝ) / (squarefreePart q : ℝ)) =
      α * u := by
    dsimp [α]; ring
  have hX_nn : 0 ≤ X := by
    have : (2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hA2
    have := Nat.floor_le (show 0 ≤ X by dsimp [X]; positivity)
    linarith
  have hq_rpow : (1 : ℝ) ≤ (q : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
    Real.one_le_rpow (by exact_mod_cast hq) (by linarith)
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  rw [hαu]
  have hsplit :
      (2 * ∑ t ∈ (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter
            (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
          (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) - α * u =
        ((2 * ∑ t ∈ (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter
              (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
            (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
          α * ((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2)) +
        α * (((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2) - u) := by ring
  rw [hsplit]
  calc |((2 * ∑ t ∈ (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter
              (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
            (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
          α * ((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2)) +
        α * (((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2) - u)|
      ≤ |(2 * ∑ t ∈ (Finset.Ioc ⌊X⌋₊ ⌊X'⌋₊).filter
              (fun t : ℕ ↦ (t : ℤ) ≡ r [ZMOD (p ^ n : ℤ)]),
            (t : ℝ) * zagierCoeff q ((t : ℤ) ^ 2 - 4)) -
          α * ((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2)| +
        |α| * |((⌊X'⌋₊ : ℝ) ^ 2 - (⌊X⌋₊ : ℝ) ^ 2) - u| := by
        rw [← abs_mul]
        exact abs_add_le _ _
    _ ≤ (4 * (⌊X'⌋₊ : ℝ) * E + 2 * |α| * (⌊X'⌋₊ : ℝ)) + |α| * (7 * X) := by
        gcongr
    _ ≤ (4 * (2 * X) * E + 2 * 1 * (2 * X)) + 1 * (7 * X) := by
        gcongr
    _ = 8 * C₁ * X * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) + 11 * X := by
        dsimp [E]; ring
    _ ≤ 8 * C₁ * X * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) +
          11 * X * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
        nlinarith
    _ = (8 * C₁ + 11) * X * (q : ℝ) ^ ((1 / 2 : ℝ) + ε) := by ring

end Papers.arxiv_2309_04186
