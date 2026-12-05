module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06317.TypeOne

/-!
# Type-II Variant Euler Harmonic Sums and Quadratic Harmonic Difference Sums

Formalizes Theorem `\ref{Theorem2.3}` (`\eqref{Thm23-eq}`) and Corollary `\ref{Cor2.4}`
(`\eqref{Cor2.4-eq}` and `\eqref{Cor2.4-eq-a}`) of Batir and Choi,
*Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`).

## Main declarations

* `Papers.arxiv_2301_06317.hasSum_typeTwo_euler_sum`,
  `Papers.arxiv_2301_06317.tsum_typeTwo_euler_sum`: Theorem `\ref{Theorem2.3}`
  (`\eqref{Thm23-eq}`).
* `Papers.arxiv_2301_06317.hasSum_quadratic_harmonic_diff_shifted_betaMixedDeriv`,
  `Papers.arxiv_2301_06317.tsum_quadratic_harmonic_diff_shifted_eq_betaMixedDeriv`,
  `Papers.arxiv_2301_06317.hasSum_quadratic_harmonic_diff_shifted`,
  `Papers.arxiv_2301_06317.tsum_quadratic_harmonic_diff_shifted`: Corollary `\ref{Cor2.4}`,
  equation `\eqref{Cor2.4-eq}`.
* `Papers.arxiv_2301_06317.hasSum_quadratic_harmonic_diff_betaMixedDeriv`,
  `Papers.arxiv_2301_06317.tsum_quadratic_harmonic_diff_eq_betaMixedDeriv`,
  `Papers.arxiv_2301_06317.hasSum_quadratic_harmonic_diff`,
  `Papers.arxiv_2301_06317.tsum_quadratic_harmonic_diff`: Corollary `\ref{Cor2.4}`,
  equation `\eqref{Cor2.4-eq-a}`.

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 3, `\ref{Theorem2.3}` (`\eqref{Thm23-eq}`):
    `hasSum_typeTwo_euler_sum`, `tsum_typeTwo_euler_sum`.
  - Section 3, `\ref{Cor2.4}` (`\eqref{Cor2.4-eq}`–`\eqref{Cor2.4-eq-a}`):
    `hasSum_quadratic_harmonic_diff_shifted`, `tsum_quadratic_harmonic_diff_shifted`,
    `hasSum_quadratic_harmonic_diff`, `tsum_quadratic_harmonic_diff`.

## Formalization notes

None for `\ref{Theorem2.3}` or `\ref{Cor2.4}`.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators ContDiff

/-! ### Helper identities for binomial indices, polygamma derivatives, and `cubicZetaPsi` -/

private theorem succ_mul_choose_add_succ' (n j : ℕ) :
    (j + 1) * (n + (j + 1)).choose (j + 1) = (n + j + 1) * (n + j).choose j := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ n + (j + 1))
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n + j)
  rw [show n + (j + 1) - (j + 1) = n by omega] at h1
  rw [show n + j - j = n by omega] at h2
  have hfac_n : 0 < n.factorial := Nat.factorial_pos n
  have hfac_j : 0 < j.factorial := Nat.factorial_pos j
  have h3 : ((j + 1) * (n + (j + 1)).choose (j + 1)) * (j.factorial * n.factorial) =
      ((n + j + 1) * (n + j).choose j) * (j.factorial * n.factorial) := by
    calc ((j + 1) * (n + (j + 1)).choose (j + 1)) * (j.factorial * n.factorial)
        = (n + (j + 1)).choose (j + 1) * ((j + 1) * j.factorial) * n.factorial := by ring
      _ = (n + (j + 1)).choose (j + 1) * (j + 1).factorial * n.factorial := by
          rw [Nat.factorial_succ j]
      _ = (n + (j + 1)).factorial := h1
      _ = (n + j + 1) * (n + j).factorial := by
          rw [show n + (j + 1) = (n + j) + 1 by omega, Nat.factorial_succ (n + j)]
      _ = (n + j + 1) * ((n + j).choose j * j.factorial * n.factorial) := by rw [← h2]
      _ = ((n + j + 1) * (n + j).choose j) * (j.factorial * n.factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h3

private theorem nonpole_nat_add_one' (n m : ℕ) : (n : ℂ) + 1 ≠ -(m : ℂ) := by
  intro hm
  have := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

private theorem nonpole_one_nat' (m : ℕ) : (1 : ℂ) ≠ -(m : ℂ) := by
  simpa using nonpole_nat_add_one' 0 m

private theorem nonpole_ball_one' {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) (1 / 2)) (m : ℕ) :
    z ≠ -(m : ℂ) := by
  intro hm
  have hd : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h1 : 1 / 2 < z.re := by
    have hre := Complex.abs_re_le_norm (z - 1)
    have hlow : -(1 / 2 : ℝ) < (z - 1).re := neg_lt_of_abs_lt (hre.trans_lt hd)
    have hsub : (z - 1).re = z.re - 1 := by simp
    linarith
  rw [hm, Complex.neg_re, Complex.natCast_re] at h1
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem iteratedDeriv_polygamma_eq' (m k : ℕ) (z : ℂ) :
    iteratedDeriv k (Complex.polygamma m) z = Complex.polygamma (m + k) z := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (Complex.polygamma m) = Complex.polygamma (m + 1) :=
      funext fun w ↦ (Complex.polygamma_succ m w).symm
    rw [iteratedDeriv_succ', hderiv, ih (m + 1), show m + 1 + k = m + (k + 1) by omega]

private theorem polygamma_one_of_pos {s : ℕ} (hs : 1 ≤ s) :
    Complex.polygamma s 1 =
      -((-1 : ℂ) ^ s * (s.factorial : ℂ) * riemannZeta ((s + 1 : ℕ) : ℂ)) := by
  have h := genHarmonicC_succ_eq_zeta_add_polygamma hs 0
  simp only [genHarmonicC_zero_left, Nat.cast_zero, zero_add] at h
  have hs_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hsign : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have heq : (-1 : ℂ) ^ s / (s.factorial : ℂ) * Complex.polygamma s 1 =
      -riemannZeta ((s + 1 : ℕ) : ℂ) := by
    linear_combination -h
  calc Complex.polygamma s 1
      = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) * ((s.factorial : ℂ) / (s.factorial : ℂ)) *
          Complex.polygamma s 1 := by rw [hsign, div_self hs_ne, one_mul, one_mul]
    _ = (-1 : ℂ) ^ s * (s.factorial : ℂ) *
          ((-1 : ℂ) ^ s / (s.factorial : ℂ) * Complex.polygamma s 1) := by ring
    _ = -((-1 : ℂ) ^ s * (s.factorial : ℂ) * riemannZeta ((s + 1 : ℕ) : ℂ)) := by
        rw [heq]; ring

private theorem contDiffAt_polygamma_one' (m : ℕ) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (Complex.polygamma m) 1 := by
  have h1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k hk ↦
    nonpole_one_nat' k (by linear_combination hk)
  have ha : AnalyticAt ℂ (Complex.polygamma m) (1 : ℂ) := Complex.analyticAt_polygamma m h1
  exact ha.contDiffAt.of_le le_top

private theorem contDiffAt_digamma_one' (n : WithTop ℕ∞) :
    ContDiffAt ℂ n Complex.digamma 1 := by
  have heq : Complex.digamma = Complex.polygamma 0 := funext fun z ↦ (Complex.polygamma_zero z).symm
  rw [heq]
  exact contDiffAt_polygamma_one' 0 n

private theorem sum_range_eq_sum_Icc_succ (s : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range s, f (k + 1)) = ∑ k ∈ Finset.Icc 1 s, f k := by
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
      rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_range_succ_split_ends' {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range (r + 1), f k) = f 0 + f r + ∑ k ∈ Finset.Icc 1 (r - 1), f k := by
  rcases r with _ | s
  · omega
  rw [Finset.sum_range_succ, Finset.sum_range_succ', sum_range_eq_sum_Icc_succ, Nat.add_sub_cancel]
  ring

private theorem sum_range_succ_split_bot {r : ℕ} (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range (r + 1), f k) = f 0 + ∑ k ∈ Finset.Icc 1 r, f k := by
  rw [Finset.sum_range_succ', sum_range_eq_sum_Icc_succ, add_comm]

/-! ### Theorem `\ref{Theorem2.3}` (`\eqref{Thm23-eq}`) -/

/-- **Theorem `\ref{Theorem2.3}` (`\eqref{Thm23-eq}`)** (series form):
For $n \in \mathbb{Z}_{\ge 0}$ and $m \in \mathbb{N}$ ($m \ge 1$),
$$\sum_{k=0}^{\infty}\frac{H_k^2-H_k^{(2)}}{(n+k+1)^{m+1}\binom{n+k}{k}} =
\frac{(-1)^{n-1}}{3}\sum_{k=1}^{n}\frac{(-1)^{k-1}}{k^m}\binom{n}{k}
\Big\{H_n^3+2H_n^{(3)}+3H_n H_n^{(2)}-H_{n-k}^3-2H_{n-k}^{(3)}-3H_{n-k}H_{n-k}^{(2)}\Big\}$$
$$+\frac{(-1)^{m+n}}{m!}\Big\{(H_n^2+H_n^{(2)})\,F_1(n,m)-H_n\,F_2(n,m)
+\frac{1}{3}\,F_3(n,m)\Big\}.$$ -/
theorem hasSum_typeTwo_euler_sum (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
        (((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)))
      ((-1 : ℂ) ^ ((n : ℤ) - 1) / 3 *
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) +
        (-1 : ℂ) ^ (m + n) / (m.factorial : ℂ) *
          (((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) * betaMixedDeriv 1 m (n : ℂ) 1 -
            (harmonic n : ℂ) * betaMixedDeriv 2 m (n : ℂ) 1 +
            (1 / 3 : ℂ) * betaMixedDeriv 3 m (n : ℂ) 1)) := by
  have hx_re : -(m : ℝ) < ((n : ℂ)).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have h3 := hasSum_iteratedDeriv_betaShift_binom_series (x := (n : ℂ)) 3 m hm hx_re
    (nonpole_nat_add_one' n)
  have h2 := hasSum_iteratedDeriv_betaShift_binom_series (x := (n : ℂ)) 2 m hm hx_re
    (nonpole_nat_add_one' n)
  have h1 := hasSum_iteratedDeriv_betaShift_binom_series (x := (n : ℂ)) 1 m hm hx_re
    (nonpole_nat_add_one' n)
  have hL3 : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        (iteratedDeriv 3 (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ) -
          3 * (harmonic n : ℂ) *
            iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ) +
          3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
            deriv (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ)))
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 3 m (n : ℂ) 1 -
        3 * (harmonic n : ℂ) * ((-1 : ℂ) ^ m / (m.factorial : ℂ) *
          betaMixedDeriv 2 m (n : ℂ) 1) +
        3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
          ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 1 m (n : ℂ) 1)) := by
    refine ((h3.sub (h2.mul_left (3 * (harmonic n : ℂ)))).add
      (h1.mul_left (3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2)))).congr_fun fun k ↦ ?_
    simp only [iteratedDeriv_one]
    ring
  have hsplit := (hasSum_nat_add_iff' n).mpr hL3
  have hhead : (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        (iteratedDeriv 3 (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ) -
          3 * (harmonic n : ℂ) *
            iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ) +
          3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
            deriv (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ))) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
        (cubicHarmonicCombo n - cubicHarmonicCombo (n - k)) := by
    rw [← sum_range_eq_sum_Icc_succ n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_cast : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hk_cast, L3_gammaChoose_nat_head (show k + 1 ≤ n by omega)]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hhead] at hsplit
  have hscaled := hsplit.mul_left ((-1 : ℂ) ^ n / 3)
  have hrhs : (-1 : ℂ) ^ n / 3 *
        ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 3 m (n : ℂ) 1 -
          3 * (harmonic n : ℂ) * ((-1 : ℂ) ^ m / (m.factorial : ℂ) *
            betaMixedDeriv 2 m (n : ℂ) 1) +
          3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) *
            ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 1 m (n : ℂ) 1) -
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) =
      (-1 : ℂ) ^ ((n : ℤ) - 1) / 3 *
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) +
        (-1 : ℂ) ^ (m + n) / (m.factorial : ℂ) *
          (((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) * betaMixedDeriv 1 m (n : ℂ) 1 -
            (harmonic n : ℂ) * betaMixedDeriv 2 m (n : ℂ) 1 +
            (1 / 3 : ℂ) * betaMixedDeriv 3 m (n : ℂ) 1) := by
    have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m + n) := by
      rw [← pow_add, add_comm]
    have hzpow : (-1 : ℂ) ^ ((n : ℤ) - 1) = -(-1 : ℂ) ^ n := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_one]
      ring
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [hzpow]
    field_simp [hfac_ne]
    linear_combination (betaMixedDeriv 3 m (n : ℂ) 1 -
      3 * (harmonic n : ℂ) * betaMixedDeriv 2 m (n : ℂ) 1 +
      3 * ((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) * betaMixedDeriv 1 m (n : ℂ) 1) * hpow
  rw [hrhs] at hscaled
  refine hscaled.congr_fun fun j ↦ ?_
  have hidx : ((j + n : ℕ) : ℂ) + 1 = ((n + 1 + j : ℕ) : ℂ) := by push_cast; ring
  rw [hidx, L3_gammaChoose_nat_tail n j]
  have hch_c : (((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)) =
      ((n + j + 1 : ℕ) : ℂ) * ((n + j).choose j : ℂ) := by
    exact_mod_cast succ_mul_choose_add_succ' n j
  rw [hch_c, show n + 1 + j = n + j + 1 by omega]
  have hsign : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (j + n) * (-1 : ℂ) ^ j) = 1 := by
    rw [← pow_add, ← pow_add, show n + (j + n + j) = 2 * (n + j) by omega, pow_mul]
    norm_num
  have hpow_eq : ((n + j + 1 : ℕ) : ℂ) ^ m * ((n + j + 1 : ℕ) : ℂ) =
      ((n + j + 1 : ℕ) : ℂ) ^ (m + 1) := by
    rw [pow_succ]
  symm
  calc (-1 : ℂ) ^ n / 3 *
        ((-1 : ℂ) ^ (j + n) / ((n + j + 1 : ℕ) : ℂ) ^ m *
          (3 * (-1 : ℂ) ^ j * ((harmonic j : ℂ) ^ 2 - genHarmonicC j 2) /
            (((n + j + 1 : ℕ) : ℂ) * ((n + j).choose j : ℂ))))
      = ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ (j + n) * (-1 : ℂ) ^ j)) *
          ((harmonic j : ℂ) ^ 2 - genHarmonicC j 2) /
          ((((n + j + 1 : ℕ) : ℂ) ^ m * ((n + j + 1 : ℕ) : ℂ)) * ((n + j).choose j : ℂ)) := by
        ring
    _ = ((harmonic j : ℂ) ^ 2 - genHarmonicC j 2) /
          (((n + j + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + j).choose j : ℂ)) := by
        rw [hsign, one_mul, hpow_eq]

/-- **Theorem `\ref{Theorem2.3}` (`\eqref{Thm23-eq}`)** (`tsum` form). -/
theorem tsum_typeTwo_euler_sum (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
        (((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ))) =
      (-1 : ℂ) ^ ((n : ℤ) - 1) / 3 *
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            (cubicHarmonicCombo n - cubicHarmonicCombo (n - k))) +
        (-1 : ℂ) ^ (m + n) / (m.factorial : ℂ) *
          (((harmonic n : ℂ) ^ 2 + genHarmonicC n 2) * betaMixedDeriv 1 m (n : ℂ) 1 -
            (harmonic n : ℂ) * betaMixedDeriv 2 m (n : ℂ) 1 +
            (1 / 3 : ℂ) * betaMixedDeriv 3 m (n : ℂ) 1) :=
  (hasSum_typeTwo_euler_sum n hm).tsum_eq

/-! ### Corollary `\ref{Cor2.4}` (`\eqref{Cor2.4-eq}` and `\eqref{Cor2.4-eq-a}`) -/

private theorem deriv_cubicZetaPsi_sub_one {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) :
    deriv (fun w : ℂ ↦ cubicZetaPsi (w - 1)) z =
      -3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) * Complex.polygamma 1 z +
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 2 z -
        Complex.polygamma 3 z +
        3 * Complex.digamma z * Complex.polygamma 2 z +
        3 * (Complex.polygamma 1 z * Complex.polygamma 1 z) -
        6 * (Real.eulerMascheroniConstant : ℂ) * (Complex.digamma z * Complex.polygamma 1 z) -
        3 * ((Complex.digamma z * Complex.digamma z) * Complex.polygamma 1 z) := by
  have hz_add : ∀ k : ℕ, z + (k : ℂ) ≠ 0 := fun k hk ↦ hz k (by linear_combination hk)
  have hd0 : HasDerivAt Complex.digamma (Complex.polygamma 1 z) z := by
    have h := (Complex.analyticAt_polygamma 0 hz_add).differentiableAt.hasDerivAt
    have heq : Complex.polygamma 0 = Complex.digamma := funext Complex.polygamma_zero
    rw [heq] at h
    simpa [Complex.polygamma_one] using h
  have hd1 : HasDerivAt (Complex.polygamma 1) (Complex.polygamma 2 z) z := by
    have h := (Complex.analyticAt_polygamma 1 hz_add).differentiableAt.hasDerivAt
    rwa [← Complex.polygamma_succ] at h
  have hd2 : HasDerivAt (Complex.polygamma 2) (Complex.polygamma 3 z) z := by
    have h := (Complex.analyticAt_polygamma 2 hz_add).differentiableAt.hasDerivAt
    rwa [← Complex.polygamma_succ] at h
  have h1 := ((hasDerivAt_const z (-(Real.eulerMascheroniConstant : ℂ) ^ 3 -
      3 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 2 - 2 * riemannZeta 3)).sub
    (hd0.const_mul (3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2)))).add
    (hd1.const_mul (3 * (Real.eulerMascheroniConstant : ℂ)))
  have h2 := ((h1.sub hd2).add ((hd0.const_mul 3).mul hd1)).sub
    ((hd0.pow 2).const_mul (3 * (Real.eulerMascheroniConstant : ℂ)))
  have htot := h2.sub (hd0.pow 3)
  have hfun : (fun w : ℂ ↦ cubicZetaPsi (w - 1)) =
      (((((fun _ : ℂ ↦ -(Real.eulerMascheroniConstant : ℂ) ^ 3 -
          3 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 2 - 2 * riemannZeta 3) -
          (fun w : ℂ ↦ 3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) *
            Complex.digamma w)) +
          (fun w : ℂ ↦ 3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 1 w)) -
          Complex.polygamma 2 + (fun w : ℂ ↦ 3 * Complex.digamma w) * Complex.polygamma 1 -
          (fun w : ℂ ↦ 3 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma w ^ 2)) -
          Complex.digamma ^ 3) :=
    funext fun w ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      rw [cubicZetaPsi_def, sub_add_cancel]
  rw [hfun]
  refine htot.deriv.trans ?_
  norm_num
  ring

private theorem iteratedDeriv_digamma_sq_one {l : ℕ} (hl : 1 ≤ l) :
    iteratedDeriv l (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 =
      2 * (Real.eulerMascheroniConstant : ℂ) * (-1 : ℂ) ^ l * (l.factorial : ℂ) *
          riemannZeta ((l + 1 : ℕ) : ℂ) +
        (-1 : ℂ) ^ l * (l.factorial : ℂ) * ∑ j ∈ Finset.Icc 1 (l - 1),
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
  have hcd := contDiffAt_digamma_one' (l : ℕ∞)
  rw [iteratedDeriv_fun_mul hcd hcd]
  simp only [← Complex.polygamma_def]
  rw [sum_range_succ_split_ends' hl]
  have h0 : (l.choose 0 : ℂ) * Complex.polygamma 0 1 * Complex.polygamma (l - 0) 1 =
      -(Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l 1 := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Complex.polygamma_zero,
      Complex.digamma_one]
  have hl_end : (l.choose l : ℂ) * Complex.polygamma l 1 * Complex.polygamma (l - l) 1 =
      -(Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l 1 := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Complex.polygamma_zero,
      Complex.digamma_one]
    ring
  rw [h0, hl_end, polygamma_one_of_pos hl]
  have hmid : (∑ j ∈ Finset.Icc 1 (l - 1),
        (l.choose j : ℂ) * Complex.polygamma j 1 * Complex.polygamma (l - j) 1) =
      (-1 : ℂ) ^ l * (l.factorial : ℂ) * ∑ j ∈ Finset.Icc 1 (l - 1),
        riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjl : j ≤ l := by omega
    have hlj1 : 1 ≤ l - j := by omega
    rw [polygamma_one_of_pos hj1, polygamma_one_of_pos hlj1]
    have hch : (l.choose j : ℂ) * (j.factorial : ℂ) * ((l - j).factorial : ℂ) =
        (l.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjl
    have hpow : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (l - j) = (-1 : ℂ) ^ l := by
      rw [← pow_add, Nat.add_sub_of_le hjl]
    calc (l.choose j : ℂ) * (-((-1 : ℂ) ^ j * (j.factorial : ℂ) *
            riemannZeta ((j + 1 : ℕ) : ℂ))) *
          (-((-1 : ℂ) ^ (l - j) * ((l - j).factorial : ℂ) *
            riemannZeta ((l - j + 1 : ℕ) : ℂ)))
        = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (l - j)) *
            ((l.choose j : ℂ) * (j.factorial : ℂ) * ((l - j).factorial : ℂ)) *
            (riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ l * (l.factorial : ℂ) *
            (riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) := by
          rw [hpow, hch]
  rw [hmid]
  ring

private theorem betaMixedDeriv_three_zero_one_term45 (r : ℕ) :
    3 * iteratedDeriv r (fun z : ℂ ↦ Complex.digamma z * Complex.polygamma 2 z) 1 +
      3 * iteratedDeriv r (fun z : ℂ ↦ Complex.polygamma 1 z * Complex.polygamma 1 z) 1 =
      -(3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma (r + 2) 1) -
        3 * riemannZeta 2 * (-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) *
          riemannZeta ((r + 2 : ℕ) : ℂ) -
        3 * (-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) *
          ∑ i ∈ Finset.Icc 1 r, ((i + 1 : ℕ) : ℂ) *
            riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ) := by
  have hcd0 := contDiffAt_digamma_one' (r : ℕ∞)
  have hcd1 := contDiffAt_polygamma_one' 1 (r : ℕ∞)
  have hcd2 := contDiffAt_polygamma_one' 2 (r : ℕ∞)
  rw [iteratedDeriv_fun_mul hcd0 hcd2, iteratedDeriv_fun_mul hcd1 hcd1]
  simp_rw [← Complex.polygamma_def, iteratedDeriv_polygamma_eq', add_comm 1, add_comm 2]
  rw [sum_range_succ_split_bot (f := fun k ↦ (r.choose k : ℂ) * Complex.polygamma k 1 *
      Complex.polygamma (r - k + 2) 1)]
  rw [sum_range_succ_split_bot (f := fun j ↦ (r.choose j : ℂ) * Complex.polygamma (j + 1) 1 *
      Complex.polygamma (r - j + 1) 1)]
  have h4_0 : 3 * ((r.choose 0 : ℂ) * Complex.polygamma 0 1 * Complex.polygamma (r - 0 + 2) 1) =
      -(3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma (r + 2) 1) := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Complex.polygamma_zero,
      Complex.digamma_one]
    ring
  have h5_0 : 3 * ((r.choose 0 : ℂ) * Complex.polygamma (0 + 1) 1 *
        Complex.polygamma (r - 0 + 1) 1) =
      -(3 * riemannZeta 2 * (-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) *
        riemannZeta ((r + 2 : ℕ) : ℂ)) := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, Nat.sub_zero,
      polygamma_one_of_pos le_rfl, polygamma_one_of_pos (by omega : 1 ≤ r + 1)]
    norm_num [Nat.factorial]
    ring_nf
  have h4_sum : 3 * (∑ k ∈ Finset.Icc 1 r, (r.choose k : ℂ) * Complex.polygamma k 1 *
        Complex.polygamma (r - k + 2) 1) =
      -3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) * ∑ i ∈ Finset.Icc 1 r,
        (i : ℂ) * (i + 1 : ℂ) * riemannZeta ((i + 2 : ℕ) : ℂ) *
          riemannZeta ((r + 2 - i : ℕ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ r + 1 - k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hk; omega,
        by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun i hi ↦ ⟨r + 1 - i, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hi; omega,
        by rw [Finset.mem_Icc] at hi; omega⟩, by rw [Finset.mem_Icc] at hi; omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hkr : k ≤ r := hk.2
    rw [polygamma_one_of_pos hk1, polygamma_one_of_pos (by omega : 1 ≤ r - k + 2)]
    have hch : (r.choose k : ℂ) * (k.factorial : ℂ) * ((r - k).factorial : ℂ) =
        (r.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have hfac2 : ((r - k + 2).factorial : ℂ) =
        (((r - k + 1 : ℕ) : ℂ) * ((r - k + 2 : ℕ) : ℂ)) * ((r - k).factorial : ℂ) := by
      rw [Nat.factorial_succ (r - k + 1), Nat.factorial_succ (r - k), Nat.cast_mul, Nat.cast_mul]
      ring
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (r - k + 2) = -(-1 : ℂ) ^ (r + 1) := by
      rw [← pow_add, show k + (r - k + 2) = (r + 1) + 1 by omega, pow_succ]
      ring
    have heq_idx1 : (r + 1 - k : ℕ) + 2 = r - k + 3 := by omega
    have heq_idx2 : r + 2 - (r + 1 - k) = k + 1 := by omega
    have heq_cast1 : ((r + 1 - k : ℕ) : ℂ) = ((r - k + 1 : ℕ) : ℂ) := by congr 1; omega
    have heq_cast2 : ((r - k + 1 : ℕ) : ℂ) + 1 = ((r - k + 2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [heq_idx1, heq_idx2, heq_cast1, heq_cast2, show r - k + 2 + 1 = r - k + 3 by omega, hfac2]
    calc 3 * ((r.choose k : ℂ) * (-((-1 : ℂ) ^ k * (k.factorial : ℂ) *
            riemannZeta ((k + 1 : ℕ) : ℂ))) *
          (-((-1 : ℂ) ^ (r - k + 2) * ((((r - k + 1 : ℕ) : ℂ) * ((r - k + 2 : ℕ) : ℂ)) *
            ((r - k).factorial : ℂ)) * riemannZeta ((r - k + 3 : ℕ) : ℂ))))
        = 3 * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (r - k + 2)) *
            ((r.choose k : ℂ) * (k.factorial : ℂ) * ((r - k).factorial : ℂ)) *
            ((r - k + 1 : ℕ) : ℂ) * ((r - k + 2 : ℕ) : ℂ) *
            riemannZeta ((r - k + 3 : ℕ) : ℂ) * riemannZeta ((k + 1 : ℕ) : ℂ) := by ring
      _ = -3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
            (((r - k + 1 : ℕ) : ℂ) * ((r - k + 2 : ℕ) : ℂ) *
            riemannZeta ((r - k + 3 : ℕ) : ℂ) * riemannZeta ((k + 1 : ℕ) : ℂ)) := by
          rw [hpow, hch]; ring
  have h5_sum : 3 * (∑ j ∈ Finset.Icc 1 r, (r.choose j : ℂ) * Complex.polygamma (j + 1) 1 *
        Complex.polygamma (r - j + 1) 1) =
      -3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) * ∑ i ∈ Finset.Icc 1 r,
        (i + 1 : ℂ) * ((r + 1 - i : ℕ) : ℂ) * riemannZeta ((i + 2 : ℕ) : ℂ) *
          riemannZeta ((r + 2 - i : ℕ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hi.1
    have hir : i ≤ r := hi.2
    rw [polygamma_one_of_pos (by omega : 1 ≤ i + 1),
      polygamma_one_of_pos (by omega : 1 ≤ r - i + 1)]
    have hch : (r.choose i : ℂ) * (i.factorial : ℂ) * ((r - i).factorial : ℂ) =
        (r.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
    have hpow : (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (r + 1 - i) = -(-1 : ℂ) ^ (r + 1) := by
      rw [← pow_add, show i + 1 + (r + 1 - i) = (r + 1) + 1 by omega, pow_succ]
      ring
    have heq_sub1 : r - i + 1 + 1 = r + 2 - i := by omega
    have heq_sub2 : r - i + 1 = r + 1 - i := by omega
    rw [Nat.factorial_succ i, Nat.factorial_succ (r - i), Nat.cast_mul, Nat.cast_mul,
      heq_sub1, heq_sub2, show i + 1 + 1 = i + 2 by omega]
    push_cast
    calc 3 * ((r.choose i : ℂ) * (-((-1 : ℂ) ^ (i + 1) * (((i : ℂ) + 1) * (i.factorial : ℂ)) *
            riemannZeta ((i : ℂ) + 2))) *
          (-((-1 : ℂ) ^ (r + 1 - i) *
            (((r + 1 - i : ℕ) : ℂ) * ((r - i).factorial : ℂ)) *
            riemannZeta ((r + 2 - i : ℕ) : ℂ))))
        = 3 * ((-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (r + 1 - i)) *
            ((r.choose i : ℂ) * (i.factorial : ℂ) * ((r - i).factorial : ℂ)) *
            (((i : ℂ) + 1) * ((r + 1 - i : ℕ) : ℂ) *
            riemannZeta ((i : ℂ) + 2) * riemannZeta ((r + 2 - i : ℕ) : ℂ)) := by ring
      _ = -3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
            (((i : ℂ) + 1) * ((r + 1 - i : ℕ) : ℂ) *
            riemannZeta ((i : ℂ) + 2) * riemannZeta ((r + 2 - i : ℕ) : ℂ)) := by
          rw [hpow, hch]; ring
  rw [mul_add, mul_add, h4_0, h5_0, h4_sum, h5_sum]
  have hcomb : (∑ i ∈ Finset.Icc 1 r, (i : ℂ) * (i + 1 : ℂ) *
        riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ)) +
      (∑ i ∈ Finset.Icc 1 r, (i + 1 : ℂ) * ((r + 1 - i : ℕ) : ℂ) *
        riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ)) =
      ((r + 1 : ℕ) : ℂ) * ∑ i ∈ Finset.Icc 1 r, ((i + 1 : ℕ) : ℂ) *
        riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [Nat.cast_sub (by omega : i ≤ r + 1)]
    push_cast
    ring
  have hfac_succ : ((r + 1).factorial : ℂ) = ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac_succ]
  have h45 : (-3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
        ∑ i ∈ Finset.Icc 1 r, (i : ℂ) * (i + 1 : ℂ) *
          riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ)) +
      (-3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
        ∑ i ∈ Finset.Icc 1 r, (i + 1 : ℂ) * ((r + 1 - i : ℕ) : ℂ) *
          riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ)) =
      -3 * (-1 : ℂ) ^ (r + 1) * (((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ)) *
        ∑ i ∈ Finset.Icc 1 r, ((i + 1 : ℕ) : ℂ) *
          riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ) := by
    rw [← mul_add, hcomb]
    ring
  linear_combination h45

private theorem betaMixedDeriv_three_zero_one_term67 (r : ℕ) :
    -6 * (Real.eulerMascheroniConstant : ℂ) *
        iteratedDeriv r (fun z : ℂ ↦ Complex.digamma z * Complex.polygamma 1 z) 1 -
      3 * iteratedDeriv r
        (fun z : ℂ ↦ (Complex.digamma z * Complex.digamma z) * Complex.polygamma 1 z) 1 =
      -3 * (Real.eulerMascheroniConstant : ℂ) ^ 2 * (-1 : ℂ) ^ (r + 1) *
          ((r + 1).factorial : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ) +
        3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) * ∑ l ∈ Finset.Icc 1 r,
          ((r + 1 - l : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
  have hcd0 := contDiffAt_digamma_one' (r : ℕ∞)
  have hcd1 := contDiffAt_polygamma_one' 1 (r : ℕ∞)
  have hcd00 := hcd0.mul hcd0
  rw [iteratedDeriv_fun_mul hcd0 hcd1, iteratedDeriv_fun_mul hcd00 hcd1]
  simp_rw [← Complex.polygamma_def, iteratedDeriv_polygamma_eq', add_comm 1]
  rw [sum_range_succ_split_bot (f := fun j ↦ (r.choose j : ℂ) * Complex.polygamma j 1 *
      Complex.polygamma (r - j + 1) 1)]
  rw [sum_range_succ_split_bot (f := fun l ↦ (r.choose l : ℂ) *
      iteratedDeriv l (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 *
      Complex.polygamma (r - l + 1) 1)]
  have h6_0 : -6 * (Real.eulerMascheroniConstant : ℂ) *
        ((r.choose 0 : ℂ) * Complex.polygamma 0 1 * Complex.polygamma (r - 0 + 1) 1) =
      -6 * (Real.eulerMascheroniConstant : ℂ) ^ 2 * (-1 : ℂ) ^ (r + 1) *
        ((r + 1).factorial : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ) := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Complex.polygamma_zero,
      Complex.digamma_one, polygamma_one_of_pos (by omega : 1 ≤ r + 1)]
    ring
  have h7_0 : -3 * ((r.choose 0 : ℂ) *
        iteratedDeriv 0 (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 *
        Complex.polygamma (r - 0 + 1) 1) =
      3 * (Real.eulerMascheroniConstant : ℂ) ^ 2 * (-1 : ℂ) ^ (r + 1) *
        ((r + 1).factorial : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ) := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
      Complex.digamma_one, polygamma_one_of_pos (by omega : 1 ≤ r + 1)]
    ring
  have h6_sum : -6 * (Real.eulerMascheroniConstant : ℂ) *
        (∑ l ∈ Finset.Icc 1 r, (r.choose l : ℂ) * Complex.polygamma l 1 *
          Complex.polygamma (r - l + 1) 1) =
      -6 * (Real.eulerMascheroniConstant : ℂ) * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
        ∑ l ∈ Finset.Icc 1 r, ((r + 1 - l : ℕ) : ℂ) *
          riemannZeta ((l + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hl1 : 1 ≤ l := hl.1
    have hlr : l ≤ r := hl.2
    rw [polygamma_one_of_pos hl1, polygamma_one_of_pos (by omega : 1 ≤ r - l + 1)]
    have hch : (r.choose l : ℂ) * (l.factorial : ℂ) * ((r - l).factorial : ℂ) =
        (r.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlr
    have hpow : (-1 : ℂ) ^ l * (-1 : ℂ) ^ (r + 1 - l) = (-1 : ℂ) ^ (r + 1) := by
      rw [← pow_add, show l + (r + 1 - l) = r + 1 by omega]
    rw [Nat.factorial_succ (r - l), Nat.cast_mul, show r - l + 1 + 1 = r + 2 - l by omega,
      show r - l + 1 = r + 1 - l by omega]
    calc -6 * (Real.eulerMascheroniConstant : ℂ) * ((r.choose l : ℂ) *
            (-((-1 : ℂ) ^ l * (l.factorial : ℂ) * riemannZeta ((l + 1 : ℕ) : ℂ))) *
            (-((-1 : ℂ) ^ (r + 1 - l) *
              (((r + 1 - l : ℕ) : ℂ) * ((r - l).factorial : ℂ)) *
              riemannZeta ((r + 2 - l : ℕ) : ℂ))))
        = -6 * (Real.eulerMascheroniConstant : ℂ) * ((-1 : ℂ) ^ l * (-1 : ℂ) ^ (r + 1 - l)) *
            ((r.choose l : ℂ) * (l.factorial : ℂ) * ((r - l).factorial : ℂ)) *
            (((r + 1 - l : ℕ) : ℂ) * riemannZeta ((l + 1 : ℕ) : ℂ) *
              riemannZeta ((r + 2 - l : ℕ) : ℂ)) := by ring
      _ = -6 * (Real.eulerMascheroniConstant : ℂ) * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
            (((r + 1 - l : ℕ) : ℂ) * riemannZeta ((l + 1 : ℕ) : ℂ) *
              riemannZeta ((r + 2 - l : ℕ) : ℂ)) := by
          rw [hpow, hch]
  have h7_sum : -3 * (∑ l ∈ Finset.Icc 1 r, (r.choose l : ℂ) *
        iteratedDeriv l (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 *
        Complex.polygamma (r - l + 1) 1) =
      6 * (Real.eulerMascheroniConstant : ℂ) * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
          (∑ l ∈ Finset.Icc 1 r, ((r + 1 - l : ℕ) : ℂ) *
            riemannZeta ((l + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ)) +
        3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) * ∑ l ∈ Finset.Icc 1 r,
          ((r + 1 - l : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hl1 : 1 ≤ l := hl.1
    have hlr : l ≤ r := hl.2
    rw [iteratedDeriv_digamma_sq_one hl1, polygamma_one_of_pos (by omega : 1 ≤ r - l + 1)]
    have hch : (r.choose l : ℂ) * (l.factorial : ℂ) * ((r - l).factorial : ℂ) =
        (r.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlr
    have hpow : (-1 : ℂ) ^ l * (-1 : ℂ) ^ (r + 1 - l) = (-1 : ℂ) ^ (r + 1) := by
      rw [← pow_add, show l + (r + 1 - l) = r + 1 by omega]
    rw [Nat.factorial_succ (r - l), Nat.cast_mul, show r - l + 1 + 1 = r + 2 - l by omega,
      show r - l + 1 = r + 1 - l by omega]
    set S : ℂ := ∑ j ∈ Finset.Icc 1 (l - 1),
      riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)
    calc -3 * ((r.choose l : ℂ) *
            (2 * (Real.eulerMascheroniConstant : ℂ) * (-1 : ℂ) ^ l * (l.factorial : ℂ) *
                riemannZeta ((l + 1 : ℕ) : ℂ) +
              (-1 : ℂ) ^ l * (l.factorial : ℂ) * S) *
            (-((-1 : ℂ) ^ (r + 1 - l) *
              (((r + 1 - l : ℕ) : ℂ) * ((r - l).factorial : ℂ)) *
              riemannZeta ((r + 2 - l : ℕ) : ℂ))))
        = 3 * ((-1 : ℂ) ^ l * (-1 : ℂ) ^ (r + 1 - l)) *
            ((r.choose l : ℂ) * (l.factorial : ℂ) * ((r - l).factorial : ℂ)) *
            ((r + 1 - l : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ) *
            (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta ((l + 1 : ℕ) : ℂ) + S) := by
          ring
      _ = 3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) * ((r + 1 - l : ℕ) : ℂ) *
            riemannZeta ((r + 2 - l : ℕ) : ℂ) *
            (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta ((l + 1 : ℕ) : ℂ) + S) := by
          rw [hpow, hch]
      _ = 6 * (Real.eulerMascheroniConstant : ℂ) * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
            (((r + 1 - l : ℕ) : ℂ) * riemannZeta ((l + 1 : ℕ) : ℂ) *
              riemannZeta ((r + 2 - l : ℕ) : ℂ)) +
          3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) *
            (((r + 1 - l : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ) * S) := by
          ring
  have hLHS : -6 * (Real.eulerMascheroniConstant : ℂ) *
        ((r.choose 0 : ℂ) * Complex.polygamma 0 1 * Complex.polygamma (r - 0 + 1) 1 +
          ∑ l ∈ Finset.Icc 1 r,
            (r.choose l : ℂ) * Complex.polygamma l 1 * Complex.polygamma (r - l + 1) 1) -
      3 * ((r.choose 0 : ℂ) *
          iteratedDeriv 0 (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 *
          Complex.polygamma (r - 0 + 1) 1 +
        ∑ l ∈ Finset.Icc 1 r,
          (r.choose l : ℂ) *
            iteratedDeriv l (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 *
            Complex.polygamma (r - l + 1) 1) =
      (-6 * (Real.eulerMascheroniConstant : ℂ) *
          ((r.choose 0 : ℂ) * Complex.polygamma 0 1 * Complex.polygamma (r - 0 + 1) 1) +
        -6 * (Real.eulerMascheroniConstant : ℂ) * ∑ l ∈ Finset.Icc 1 r,
          (r.choose l : ℂ) * Complex.polygamma l 1 * Complex.polygamma (r - l + 1) 1) +
      (-3 * ((r.choose 0 : ℂ) *
          iteratedDeriv 0 (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 *
          Complex.polygamma (r - 0 + 1) 1) +
        -3 * ∑ l ∈ Finset.Icc 1 r,
          (r.choose l : ℂ) *
            iteratedDeriv l (fun z : ℂ ↦ Complex.digamma z * Complex.digamma z) 1 *
            Complex.polygamma (r - l + 1) 1) := by ring
  rw [hLHS, h6_0, h6_sum, h7_0, h7_sum]
  ring

private theorem betaMixedDeriv_three_zero_one {m : ℕ} (hm : 1 ≤ m) :
    (-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1 =
      ((m + 1 : ℂ) * (m + 2 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j + 1 : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
  let r : ℕ := m - 1
  have hrm : r + 1 = m := by omega
  have hnp0 : ∀ k : ℕ, (0 : ℂ) + 1 ≠ -(k : ℂ) := fun k ↦ by simpa using nonpole_one_nat' k
  have hcomm : betaMixedDeriv 3 (r + 1) 0 1 =
      iteratedDeriv r (deriv fun w : ℂ ↦ iteratedDeriv 3 (fun t : ℂ ↦ betaShift t w) 0) 1 := by
    rw [betaMixedDeriv_def, betaShift_iteratedDeriv_comm hnp0 nonpole_one_nat' 3 (r + 1),
      iteratedDeriv_succ']
  have hev1 : (fun w : ℂ ↦ iteratedDeriv 3 (fun t : ℂ ↦ betaShift t w) 0) =ᶠ[𝓝 (1 : ℂ)]
      fun w : ℂ ↦ cubicZetaPsi (w - 1) := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact iteratedDeriv_three_betaShift_zero (nonpole_ball_one' hw)
  have hev2 : deriv (fun w : ℂ ↦ cubicZetaPsi (w - 1)) =ᶠ[𝓝 (1 : ℂ)]
      fun w : ℂ ↦
        -3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) * Complex.polygamma 1 w +
          3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 2 w -
          Complex.polygamma 3 w +
          3 * Complex.digamma w * Complex.polygamma 2 w +
          3 * (Complex.polygamma 1 w * Complex.polygamma 1 w) -
          6 * (Real.eulerMascheroniConstant : ℂ) * (Complex.digamma w * Complex.polygamma 1 w) -
          3 * ((Complex.digamma w * Complex.digamma w) * Complex.polygamma 1 w) := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact deriv_cubicZetaPsi_sub_one (nonpole_ball_one' hw)
  have hev_tot : (deriv fun w : ℂ ↦ iteratedDeriv 3 (fun t : ℂ ↦ betaShift t w) 0) =ᶠ[𝓝 (1 : ℂ)]
      fun w : ℂ ↦
        ((-3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) * Complex.polygamma 1 w +
            3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 2 w -
            Complex.polygamma 3 w) +
          (3 * (Complex.digamma w * Complex.polygamma 2 w) +
            3 * (Complex.polygamma 1 w * Complex.polygamma 1 w))) +
          (-6 * (Real.eulerMascheroniConstant : ℂ) * (Complex.digamma w * Complex.polygamma 1 w) -
            3 * ((Complex.digamma w * Complex.digamma w) * Complex.polygamma 1 w)) := by
    filter_upwards [hev1.deriv, hev2] with w hw1 hw2
    rw [hw1, hw2]
    ring
  have hcd0 := contDiffAt_digamma_one' (r : ℕ∞)
  have hcd1 := contDiffAt_polygamma_one' 1 (r : ℕ∞)
  have hcd2 := contDiffAt_polygamma_one' 2 (r : ℕ∞)
  have hcd3 := contDiffAt_polygamma_one' 3 (r : ℕ∞)
  have hcA : ContDiffAt ℂ (r : ℕ∞) (fun w : ℂ ↦
      -3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) * Complex.polygamma 1 w +
        3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma 2 w -
        Complex.polygamma 3 w) 1 :=
    ((contDiffAt_const.mul hcd1).add (contDiffAt_const.mul hcd2)).sub hcd3
  have hcB : ContDiffAt ℂ (r : ℕ∞) (fun w : ℂ ↦
      3 * (Complex.digamma w * Complex.polygamma 2 w) +
        3 * (Complex.polygamma 1 w * Complex.polygamma 1 w)) 1 :=
    (contDiffAt_const.mul (hcd0.mul hcd2)).add (contDiffAt_const.mul (hcd1.mul hcd1))
  have hcC : ContDiffAt ℂ (r : ℕ∞) (fun w : ℂ ↦
      -6 * (Real.eulerMascheroniConstant : ℂ) * (Complex.digamma w * Complex.polygamma 1 w) -
        3 * ((Complex.digamma w * Complex.digamma w) * Complex.polygamma 1 w)) 1 :=
    (contDiffAt_const.mul (hcd0.mul hcd1)).sub (contDiffAt_const.mul ((hcd0.mul hcd0).mul hcd1))
  have hiter : betaMixedDeriv 3 (r + 1) 0 1 =
      ((-3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) *
          Complex.polygamma (r + 1) 1 +
          3 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma (r + 2) 1 -
          Complex.polygamma (r + 3) 1) +
        (3 * iteratedDeriv r (fun w : ℂ ↦ Complex.digamma w * Complex.polygamma 2 w) 1 +
          3 * iteratedDeriv r (fun w : ℂ ↦ Complex.polygamma 1 w * Complex.polygamma 1 w) 1)) +
        (-6 * (Real.eulerMascheroniConstant : ℂ) *
            iteratedDeriv r (fun w : ℂ ↦ Complex.digamma w * Complex.polygamma 1 w) 1 -
          3 * iteratedDeriv r
            (fun w : ℂ ↦ (Complex.digamma w * Complex.digamma w) * Complex.polygamma 1 w) 1) := by
    rw [hcomm, hev_tot.iteratedDeriv_eq r, iteratedDeriv_fun_add (hcA.add hcB) hcC,
      iteratedDeriv_fun_add hcA hcB,
      iteratedDeriv_fun_sub ((contDiffAt_const.mul hcd1).add (contDiffAt_const.mul hcd2)) hcd3,
      iteratedDeriv_fun_add (contDiffAt_const.mul hcd1) (contDiffAt_const.mul hcd2),
      iteratedDeriv_fun_add (contDiffAt_const.mul (hcd0.mul hcd2))
        (contDiffAt_const.mul (hcd1.mul hcd1)),
      iteratedDeriv_fun_sub (contDiffAt_const.mul (hcd0.mul hcd1))
        (contDiffAt_const.mul ((hcd0.mul hcd0).mul hcd1))]
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_polygamma_eq', add_comm 1, add_comm 2,
      add_comm 3]
  rw [betaMixedDeriv_three_zero_one_term45 r, betaMixedDeriv_three_zero_one_term67 r,
    polygamma_one_of_pos (by omega : 1 ≤ r + 1),
    polygamma_one_of_pos (by omega : 1 ≤ r + 3)] at hiter
  have hpow3 : (-1 : ℂ) ^ (r + 3) = (-1 : ℂ) ^ (r + 1) := by
    rw [show r + 3 = (r + 1) + 2 by omega, pow_add]; norm_num
  have hfac3 : ((r + 3).factorial : ℂ) =
      (((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ)) * ((r + 1).factorial : ℂ) := by
    rw [Nat.factorial_succ (r + 2), Nat.factorial_succ (r + 1), Nat.cast_mul, Nat.cast_mul]
    ring
  have hfac1 : ((r + 1).factorial : ℂ) = ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hpow3, hfac3] at hiter
  have hval : betaMixedDeriv 3 (r + 1) 0 1 =
      (-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) *
        ((((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ)) * riemannZeta ((r + 4 : ℕ) : ℂ) -
          3 * ∑ i ∈ Finset.Icc 1 r, ((i + 1 : ℕ) : ℂ) *
            riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ)) +
        3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) * ∑ l ∈ Finset.Icc 1 r,
          ((r + 1 - l : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
    rw [hiter]
    ring
  set S1 : ℂ := ∑ i ∈ Finset.Icc 1 r, ((i + 1 : ℕ) : ℂ) *
    riemannZeta ((i + 2 : ℕ) : ℂ) * riemannZeta ((r + 2 - i : ℕ) : ℂ)
  set S2 : ℂ := ∑ l ∈ Finset.Icc 1 r, ((r + 1 - l : ℕ) : ℂ) *
    riemannZeta ((r + 2 - l : ℕ) : ℂ) *
      ∑ j ∈ Finset.Icc 1 (l - 1),
        riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)
  have hrhs_eq :
      ((m + 1 : ℂ) * (m + 2 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j + 1 : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) =
      (((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ) / 3) * riemannZeta ((r + 4 : ℕ) : ℂ) -
        S1 + (1 / ((r + 1 : ℕ) : ℂ)) * S2 := by
    rw [← hrm]
    simp only [Nat.add_sub_cancel, show r + 1 + 3 = r + 4 by omega,
      show r + 1 + 1 = r + 2 by omega, S1, S2]
    have hS2_eq : (∑ l ∈ Finset.Icc 1 r, ((r + 1 - l : ℕ) : ℂ) *
          riemannZeta ((r + 1 - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) =
        ∑ l ∈ Finset.Icc 1 r, ((r + 1 - l : ℕ) : ℂ) * riemannZeta ((r + 2 - l : ℕ) : ℂ) *
          ∑ j ∈ Finset.Icc 1 (l - 1),
            riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      rw [show r + 1 - l + 1 = r + 2 - l by omega]
    rw [hS2_eq]
    push_cast
    ring
  rw [hrhs_eq, ← hrm, hval]
  have hfac_ne : ((r + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (r + 1).factorial_ne_zero
  have hr_ne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hsign : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (r + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ (r + 1) / (3 * ((r + 1).factorial : ℂ)) *
        ((-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) *
          ((((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ)) * riemannZeta ((r + 4 : ℕ) : ℂ) - 3 * S1) +
          3 * (-1 : ℂ) ^ (r + 1) * (r.factorial : ℂ) * S2)
      = ((-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (r + 1)) *
          (((r + 1).factorial : ℂ) / ((r + 1).factorial : ℂ)) *
          ((((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ)) * riemannZeta ((r + 4 : ℕ) : ℂ) - 3 * S1) / 3 +
        ((-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (r + 1)) *
          (3 * (r.factorial : ℂ) / (3 * ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ))) * S2 := by
        rw [hfac1]; ring
    _ = (((r + 2 : ℕ) : ℂ) * ((r + 3 : ℕ) : ℂ) / 3) * riemannZeta ((r + 4 : ℕ) : ℂ) -
          S1 + (1 / ((r + 1 : ℕ) : ℂ)) * S2 := by
        rw [hsign, div_self hfac_ne]
        have hr_fac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
        field_simp [hr_ne, hr_fac_ne]

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq}` (intermediate Beta-derivative form)**
(`HasSum`):
For $m \in \mathbb{N}$ ($m \ge 1$),
$$\sum_{k=0}^{\infty}\frac{H_k^2-H_k^{(2)}}{(k+1)^{m+1}} =
\frac{(-1)^m}{3\,m!} F_3(0, m).$$ -/
theorem hasSum_quadratic_harmonic_diff_shifted_betaMixedDeriv {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1))
      ((-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1) := by
  have h1 := hasSum_typeTwo_euler_sum 0 hm
  simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one,
    Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, harmonic_zero, Rat.cast_zero,
    genHarmonicC_zero_left, Nat.cast_zero] at h1
  have h1_rhs : (-1 : ℂ) ^ ((0 : ℤ) - 1) / 3 * 0 +
      (-1 : ℂ) ^ (m + 0) / (m.factorial : ℂ) *
        (((0 : ℂ) ^ 2 + 0) * betaMixedDeriv 1 m 0 1 -
          0 * betaMixedDeriv 2 m 0 1 + (1 / 3 : ℂ) * betaMixedDeriv 3 m 0 1) =
      (-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1 := by
    rw [add_zero]
    ring
  rwa [h1_rhs] at h1

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq}` (intermediate Beta-derivative form)**
(`tsum`). -/
theorem tsum_quadratic_harmonic_diff_shifted_eq_betaMixedDeriv {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1)) =
      (-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1 :=
  (hasSum_quadratic_harmonic_diff_shifted_betaMixedDeriv hm).tsum_eq

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq}`** (`HasSum` form):
For $m \in \mathbb{N}$ ($m \ge 1$),
$$\sum_{k=0}^{\infty}\frac{H_k^2-H_k^{(2)}}{(k+1)^{m+1}} =
\frac{(m+1)(m+2)}{3}\zeta(m+3) - \sum_{j=1}^{m-1}(j+1)\zeta(j+2)\zeta(m+1-j) +
\frac{1}{m}\sum_{\ell=1}^{m-1}(m-\ell)\zeta(m-\ell+1)\sum_{j=1}^{\ell-1}\zeta(j+1)\zeta(\ell-j+1).$$
-/
theorem hasSum_quadratic_harmonic_diff_shifted {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1))
      (((m + 1 : ℂ) * (m + 2 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j + 1 : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) := by
  have h := hasSum_quadratic_harmonic_diff_shifted_betaMixedDeriv hm
  rwa [betaMixedDeriv_three_zero_one hm] at h

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq}`** (`tsum` form). -/
theorem tsum_quadratic_harmonic_diff_shifted {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1)) =
      ((m + 1 : ℂ) * (m + 2 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j + 1 : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) :=
  (hasSum_quadratic_harmonic_diff_shifted hm).tsum_eq

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq-a}` (intermediate Beta-derivative form)**
(`HasSum`):
For $m \in \mathbb{N}$ ($m \ge 1$),
$$\sum_{k=1}^{\infty}\frac{H_k^2-H_k^{(2)}}{k^{m+1}} =
\frac{(-1)^m}{3\,m!} F_3(0, m) + (m+2)\zeta(m+3) - \sum_{j=1}^{m}\zeta(j+1)\zeta(m+2-j).$$ -/
theorem hasSum_quadratic_harmonic_diff_betaMixedDeriv {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦
        ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1))
      ((-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1 +
        (m + 2 : ℂ) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ)) := by
  have h1 := hasSum_quadratic_harmonic_diff_shifted_betaMixedDeriv hm
  have h2 := (hasSum_euler_harmonic_shifted_zero (m := m + 2) (by omega)).mul_left 2
  have h2_rhs : 2 * (((m + 2 : ℕ) : ℂ) * riemannZeta ((m + 2 + 1 : ℕ) : ℂ) -
      ∑ j ∈ Finset.Icc 1 (m + 2 - 2),
        riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ)) / 2 =
      (m + 2 : ℂ) * riemannZeta ((m + 3 : ℕ) : ℂ) -
      ∑ j ∈ Finset.Icc 1 m,
        riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) := by
    rw [show m + 2 + 1 = m + 3 by omega, show m + 2 - 2 = m by omega]
    push_cast
    ring
  have h2' : HasSum (fun k : ℕ ↦ 2 * ((harmonic k : ℂ) / ((k + 1 : ℕ) : ℂ) ^ (m + 2)))
      ((m + 2 : ℂ) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ)) := by
    convert h2 using 1
    linear_combination -h2_rhs
  have htot := h1.add h2'
  have hrhs : (-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1 +
      ((m + 2 : ℂ) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ)) =
      (-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1 +
        (m + 2 : ℂ) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) := by ring
  rw [hrhs] at htot
  refine htot.congr_fun fun k ↦ ?_
  rw [harmonic_succ, genHarmonicC_succ]
  have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div, Complex.cpow_two]
  rw [pow_succ ((k + 1 : ℕ) : ℂ) (m + 1)]
  field_simp [hk_ne]
  ring

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq-a}` (intermediate Beta-derivative form)**
(`tsum`). -/
theorem tsum_quadratic_harmonic_diff_eq_betaMixedDeriv {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ,
        ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1)) =
      (-1 : ℂ) ^ m / (3 * (m.factorial : ℂ)) * betaMixedDeriv 3 m 0 1 +
        (m + 2 : ℂ) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) :=
  (hasSum_quadratic_harmonic_diff_betaMixedDeriv hm).tsum_eq

private theorem sum_Icc_one_eq_add_Icc_two {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 m, f j) = f 1 + ∑ j ∈ Finset.Icc 2 m, f j := by
  have heq : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [heq, Finset.sum_insert (by simp)]

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq-a}`** (`HasSum` form):
For $m \in \mathbb{N}$ ($m \ge 1$),
$$\sum_{k=1}^{\infty}\frac{H_k^2-H_k^{(2)}}{k^{m+1}} =
\frac{(m+2)(m+4)}{3}\zeta(m+3) - \zeta(2)\zeta(m+1) -
2\sum_{j=2}^{m}\zeta(j+1)\zeta(m+2-j) - \sum_{j=1}^{m-1}j\,\zeta(j+2)\zeta(m+1-j)$$
$$+\frac{1}{m}\sum_{\ell=1}^{m-1}(m-\ell)\zeta(m-\ell+1)
\sum_{j=1}^{\ell-1}\zeta(j+1)\zeta(\ell-j+1).$$
-/
theorem hasSum_quadratic_harmonic_diff {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦
        ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1))
      (((m + 2 : ℂ) * (m + 4 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        riemannZeta 2 * riemannZeta ((m + 1 : ℕ) : ℂ) -
        2 * ∑ j ∈ Finset.Icc 2 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) := by
  have h := hasSum_quadratic_harmonic_diff_betaMixedDeriv hm
  rw [betaMixedDeriv_three_zero_one hm] at h
  have hsplit1 : (∑ j ∈ Finset.Icc 1 m,
        riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ)) =
      riemannZeta 2 * riemannZeta ((m + 1 : ℕ) : ℂ) +
        ∑ j ∈ Finset.Icc 2 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) := by
    rw [sum_Icc_one_eq_add_Icc_two hm]
    simp only [Nat.reduceAdd, Nat.cast_ofNat, show m + 2 - 1 = m + 1 by omega]
  have hsplit2 : (∑ j ∈ Finset.Icc 1 (m - 1),
        (j + 1 : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ)) =
      (∑ j ∈ Finset.Icc 1 (m - 1),
        (j : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ)) +
      ∑ j ∈ Finset.Icc 2 m,
        riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) := by
    have hadd : (∑ j ∈ Finset.Icc 1 (m - 1),
          (j + 1 : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ)) =
        (∑ j ∈ Finset.Icc 1 (m - 1),
          (j : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ)) +
        ∑ j ∈ Finset.Icc 1 (m - 1),
          riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hshift : (∑ j ∈ Finset.Icc 1 (m - 1),
          riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ)) =
        ∑ j ∈ Finset.Icc 2 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun j _ ↦ ?_)
      rw [show j + 1 + 1 = j + 2 by omega, show m + 2 - (j + 1) = m + 1 - j by omega]
    rw [hadd, hshift]
  have hrhs : (((m + 1 : ℂ) * (m + 2 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j + 1 : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) +
        (m + 2 : ℂ) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) =
      ((m + 2 : ℂ) * (m + 4 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        riemannZeta 2 * riemannZeta ((m + 1 : ℕ) : ℂ) -
        2 * ∑ j ∈ Finset.Icc 2 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
    rw [hsplit1, hsplit2]
    ring
  rwa [hrhs] at h

/-- **Corollary `\ref{Cor2.4}`, equation `\eqref{Cor2.4-eq-a}`** (`tsum` form). -/
theorem tsum_quadratic_harmonic_diff {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ,
        ((harmonic (k + 1) : ℂ) ^ 2 - genHarmonicC (k + 1) 2) / ((k + 1 : ℕ) : ℂ) ^ (m + 1)) =
      ((m + 2 : ℂ) * (m + 4 : ℂ) / 3) * riemannZeta ((m + 3 : ℕ) : ℂ) -
        riemannZeta 2 * riemannZeta ((m + 1 : ℕ) : ℂ) -
        2 * ∑ j ∈ Finset.Icc 2 m,
          riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((m + 2 - j : ℕ) : ℂ) -
        ∑ j ∈ Finset.Icc 1 (m - 1),
          (j : ℂ) * riemannZeta ((j + 2 : ℕ) : ℂ) * riemannZeta ((m + 1 - j : ℕ) : ℂ) +
        (1 / (m : ℂ)) * ∑ l ∈ Finset.Icc 1 (m - 1),
          ((m - l : ℕ) : ℂ) * riemannZeta ((m - l + 1 : ℕ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 (l - 1),
              riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) :=
  (hasSum_quadratic_harmonic_diff hm).tsum_eq

end

end Papers.arxiv_2301_06317
