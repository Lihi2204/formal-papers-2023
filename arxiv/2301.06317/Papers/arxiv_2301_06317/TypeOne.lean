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

public import Papers.arxiv_2301_06317.GammaBinomDerivs

/-!
# Type-I Variant Euler Harmonic Sums and Euler's Classical Formula

Formalizes Theorem `\ref{Thm2.1}` (`\eqref{Thm2.1-eq}`) and Corollary `\ref{Cor2.2}`
(`\eqref{e:5}`, together with the equivalent unshifted form `\eqref{e:5-a}`) of Batir and Choi,
*Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`).

## Main declarations

* `Papers.arxiv_2301_06317.hasSum_typeOne_euler_sum`,
  `Papers.arxiv_2301_06317.tsum_typeOne_euler_sum`: Theorem `\ref{Thm2.1}` (`\eqref{Thm2.1-eq}`).
* `Papers.arxiv_2301_06317.hasSum_euler_harmonic_shifted_zero`,
  `Papers.arxiv_2301_06317.tsum_euler_harmonic_shifted_zero`,
  `Papers.arxiv_2301_06317.hasSum_euler_harmonic_shifted`,
  `Papers.arxiv_2301_06317.tsum_euler_harmonic_shifted`: Corollary `\ref{Cor2.2}` (`\eqref{e:5}`).
* `Papers.arxiv_2301_06317.hasSum_euler_harmonic`,
  `Papers.arxiv_2301_06317.tsum_euler_harmonic`: unshifted Euler sum `\eqref{e:5-a}`.

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 1, `\eqref{e:5}`–`\eqref{e:5-a}`:
    `tsum_euler_harmonic_shifted`, `tsum_euler_harmonic`.
  - Section 3, `\ref{Thm2.1}` (`\eqref{Thm2.1-eq}`):
    `hasSum_typeOne_euler_sum`, `tsum_typeOne_euler_sum`.
  - Section 3, `\ref{Cor2.2}` (`\eqref{e:5}`):
    `hasSum_euler_harmonic_shifted`, `tsum_euler_harmonic_shifted`.

## Formalization notes

None; `\ref{Thm2.1}` drops the unused dummy variables $x, z$ from the source statement because
they do not appear in `\eqref{Thm2.1-eq}`.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators ContDiff

/-! ### Helper identities for binomial indices, polygamma derivatives, and zeta series -/

private theorem succ_mul_choose_add_succ (n j : ℕ) :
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

private theorem nonpole_nat_add_one (n m : ℕ) : (n : ℂ) + 1 ≠ -(m : ℂ) := by
  intro hm
  have := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

private theorem nonpole_one_nat (m : ℕ) : (1 : ℂ) ≠ -(m : ℂ) := by
  simpa using nonpole_nat_add_one 0 m

private theorem nonpole_ball_one {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) (1 / 2)) (m : ℕ) :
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

private theorem iteratedDeriv_polygamma_eq (m k : ℕ) (z : ℂ) :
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

private theorem contDiffAt_polygamma_one (m : ℕ) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (Complex.polygamma m) 1 := by
  have h1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k hk ↦
    nonpole_one_nat k (by linear_combination hk)
  have ha : AnalyticAt ℂ (Complex.polygamma m) (1 : ℂ) := Complex.analyticAt_polygamma m h1
  exact ha.contDiffAt.of_le le_top

private theorem contDiffAt_digamma_one (n : WithTop ℕ∞) : ContDiffAt ℂ n Complex.digamma 1 := by
  have heq : Complex.digamma = Complex.polygamma 0 := funext fun z ↦ (Complex.polygamma_zero z).symm
  rw [heq]
  exact contDiffAt_polygamma_one 0 n

private theorem sum_range_succ_split_ends {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range (r + 1), f k) = f 0 + f r + ∑ k ∈ Finset.Icc 1 (r - 1), f k := by
  rcases r with _ | s
  · omega
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hsum : (∑ k ∈ Finset.range s, f (k + 1)) = ∑ k ∈ Finset.Icc 1 s, f k := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
        rw [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [Nat.add_sub_cancel, hsum]
  ring

private theorem hasSum_one_div_nat_add_one_pow {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun k : ℕ ↦ (1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ p) (riemannZeta (p : ℂ)) := by
  have hhz := SelbergClass.hasSum_hurwitzZetaNat hp (1 : ℂ)
  have hre : 1 < (p : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast hp
  have hrz : riemannZeta (p : ℂ) = SelbergClass.hurwitzZetaNat p 1 := by
    refine (zeta_eq_tsum_one_div_nat_add_one_cpow hre).trans ?_
    rw [SelbergClass.hurwitzZetaNat_def]
    refine tsum_congr fun k ↦ ?_
    rw [cpow_natCast, one_div]
  rw [hrz]
  refine hhz.congr_fun fun k ↦ ?_
  push_cast; rfl

/-! ### Theorem `\ref{Thm2.1}` (`\eqref{Thm2.1-eq}`) -/

/-- **Theorem `\ref{Thm2.1}` (`\eqref{Thm2.1-eq}`)** (series form):
For $n \in \mathbb{Z}_{\ge 0}$ and $m \in \mathbb{N}$ ($m \ge 1$),
$$\sum_{k=0}^{\infty}\frac{H_k}{(n+k+1)^{m+1}\binom{n+k}{k}} =
\frac{(-1)^n}{2}\sum_{k=1}^{n}\frac{(-1)^{k-1}}{k^m}\binom{n}{k}
\left(H_{n-k}^2+H_{n-k}^{(2)}-H_n^{(2)}-H_n^2\right)$$
$$- \frac{(-1)^{m+n}}{2\,m!}\frac{\partial^2}{\partial x^2}
\left\{\frac{\partial^m}{\partial z^m}\frac{\Gamma(x+1)\Gamma(z)}{\Gamma(z+x)}\right\}
\bigg|_{x=n,\,z=1} + \frac{(-1)^{m+n}\,H_n}{m!}
\frac{\partial}{\partial x}
\left\{\frac{\partial^m}{\partial z^m}\frac{\Gamma(x+1)\Gamma(z)}{\Gamma(z+x)}\right\}
\bigg|_{x=n,\,z=1}.$$ -/
theorem hasSum_typeOne_euler_sum (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (harmonic k : ℂ) /
        (((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ)))
      ((-1 : ℂ) ^ n / 2 *
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            ((harmonic (n - k) : ℂ) ^ 2 + genHarmonicC (n - k) 2 -
              genHarmonicC n 2 - (harmonic n : ℂ) ^ 2)) -
        (-1 : ℂ) ^ (m + n) / (2 * (m.factorial : ℂ)) * betaMixedDeriv 2 m (n : ℂ) 1 +
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / (m.factorial : ℂ) *
          betaMixedDeriv 1 m (n : ℂ) 1) := by
  have hx_re : -(m : ℝ) < ((n : ℂ)).re := by
    rw [Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ m by exact_mod_cast hm]
  have h2 := hasSum_iteratedDeriv_betaShift_binom_series (x := (n : ℂ)) 2 m hm hx_re
    (nonpole_nat_add_one n)
  have h1 := hasSum_iteratedDeriv_betaShift_binom_series (x := (n : ℂ)) 1 m hm hx_re
    (nonpole_nat_add_one n)
  have hL2 : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        (iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ) -
          2 * (harmonic n : ℂ) *
            deriv (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ)))
      ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 2 m (n : ℂ) 1 -
        2 * (harmonic n : ℂ) * ((-1 : ℂ) ^ m / (m.factorial : ℂ) *
          betaMixedDeriv 1 m (n : ℂ) 1)) := by
    refine (h2.sub (h1.mul_left (2 * (harmonic n : ℂ)))).congr_fun fun k ↦ ?_
    simp only [iteratedDeriv_one]
    ring
  have hsplit := (hasSum_nat_add_iff' n).mpr hL2
  have hhead : (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ m *
        (iteratedDeriv 2 (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ) -
          2 * (harmonic n : ℂ) *
            deriv (fun t : ℂ ↦ Complex.gammaChoose t ((k : ℂ) + 1)) (n : ℂ))) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
        ((harmonic (n - k) : ℂ) ^ 2 + genHarmonicC (n - k) 2 -
          genHarmonicC n 2 - (harmonic n : ℂ) ^ 2) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
        rw [Finset.mem_Icc] at hk; omega⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    have hk_cast : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hk_cast, L2_gammaChoose_nat_head (show k + 1 ≤ n by omega)]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hhead] at hsplit
  have hscaled := hsplit.mul_left (-((-1 : ℂ) ^ n) / 2)
  have hrhs : -((-1 : ℂ) ^ n) / 2 *
        ((-1 : ℂ) ^ m / (m.factorial : ℂ) * betaMixedDeriv 2 m (n : ℂ) 1 -
          2 * (harmonic n : ℂ) * ((-1 : ℂ) ^ m / (m.factorial : ℂ) *
            betaMixedDeriv 1 m (n : ℂ) 1) -
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            ((harmonic (n - k) : ℂ) ^ 2 + genHarmonicC (n - k) 2 -
              genHarmonicC n 2 - (harmonic n : ℂ) ^ 2)) =
      (-1 : ℂ) ^ n / 2 *
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            ((harmonic (n - k) : ℂ) ^ 2 + genHarmonicC (n - k) 2 -
              genHarmonicC n 2 - (harmonic n : ℂ) ^ 2)) -
        (-1 : ℂ) ^ (m + n) / (2 * (m.factorial : ℂ)) * betaMixedDeriv 2 m (n : ℂ) 1 +
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / (m.factorial : ℂ) *
          betaMixedDeriv 1 m (n : ℂ) 1 := by
    have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m + n) := by
      rw [← pow_add, add_comm]
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hfac_ne]
    linear_combination (-betaMixedDeriv 2 m (n : ℂ) 1 +
      2 * (harmonic n : ℂ) * betaMixedDeriv 1 m (n : ℂ) 1) * hpow
  rw [hrhs] at hscaled
  refine hscaled.congr_fun fun j ↦ ?_
  have hidx : ((j + n : ℕ) : ℂ) + 1 = ((n + 1 + j : ℕ) : ℂ) := by push_cast; ring
  rw [hidx, L2_gammaChoose_nat_tail n j]
  have hch_c : (((j + 1 : ℕ) : ℂ) * ((n + (j + 1)).choose (j + 1) : ℂ)) =
      ((n + j + 1 : ℕ) : ℂ) * ((n + j).choose j : ℂ) := by
    exact_mod_cast succ_mul_choose_add_succ n j
  rw [hch_c, show n + 1 + j = n + j + 1 by omega]
  have hsign : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (j + n) * (-1 : ℂ) ^ j) = 1 := by
    rw [← pow_add, ← pow_add, show n + (j + n + j) = 2 * (n + j) by omega, pow_mul]
    norm_num
  have hpow_eq : ((n + j + 1 : ℕ) : ℂ) ^ m * ((n + j + 1 : ℕ) : ℂ) =
      ((n + j + 1 : ℕ) : ℂ) ^ (m + 1) := by
    rw [pow_succ]
  symm
  calc -((-1 : ℂ) ^ n) / 2 *
        ((-1 : ℂ) ^ (j + n) / ((n + j + 1 : ℕ) : ℂ) ^ m *
          (-2 * (-1 : ℂ) ^ j * (harmonic j : ℂ) /
            (((n + j + 1 : ℕ) : ℂ) * ((n + j).choose j : ℂ))))
      = ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ (j + n) * (-1 : ℂ) ^ j)) * (harmonic j : ℂ) /
          ((((n + j + 1 : ℕ) : ℂ) ^ m * ((n + j + 1 : ℕ) : ℂ)) * ((n + j).choose j : ℂ)) := by
        ring
    _ = (harmonic j : ℂ) /
          (((n + j + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + j).choose j : ℂ)) := by
        rw [hsign, one_mul, hpow_eq]

/-- **Theorem `\ref{Thm2.1}` (`\eqref{Thm2.1-eq}`)** (`tsum` form). -/
theorem tsum_typeOne_euler_sum (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑' k : ℕ, (harmonic k : ℂ) /
        (((n + k + 1 : ℕ) : ℂ) ^ (m + 1) * ((n + k).choose k : ℂ))) =
      (-1 : ℂ) ^ n / 2 *
          (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) / (k : ℂ) ^ m * (n.choose k : ℂ) *
            ((harmonic (n - k) : ℂ) ^ 2 + genHarmonicC (n - k) 2 -
              genHarmonicC n 2 - (harmonic n : ℂ) ^ 2)) -
        (-1 : ℂ) ^ (m + n) / (2 * (m.factorial : ℂ)) * betaMixedDeriv 2 m (n : ℂ) 1 +
        (-1 : ℂ) ^ (m + n) * (harmonic n : ℂ) / (m.factorial : ℂ) *
          betaMixedDeriv 1 m (n : ℂ) 1 :=
  (hasSum_typeOne_euler_sum n hm).tsum_eq

/-! ### Corollary `\ref{Cor2.2}` (`\eqref{e:5}` and `\eqref{e:5-a}`) -/

private theorem betaMixedDeriv_two_zero_one {r : ℕ} (hr : 1 ≤ r) :
    -((-1 : ℂ) ^ r / (2 * (r.factorial : ℂ))) * betaMixedDeriv 2 r 0 1 =
      (((r + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (r - 1),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) / 2 := by
  have hnp0 : ∀ m : ℕ, (0 : ℂ) + 1 ≠ -(m : ℂ) := fun m ↦ by simpa using nonpole_one_nat m
  have hcomm : betaMixedDeriv 2 r 0 1 =
      iteratedDeriv r (fun w : ℂ ↦ iteratedDeriv 2 (fun t : ℂ ↦ betaShift t w) 0) 1 := by
    rw [betaMixedDeriv_def, betaShift_iteratedDeriv_comm hnp0 nonpole_one_nat 2 r]
  have hev : (fun w : ℂ ↦ iteratedDeriv 2 (fun t : ℂ ↦ betaShift t w) 0) =ᶠ[𝓝 (1 : ℂ)]
      fun w : ℂ ↦ ((Real.eulerMascheroniConstant : ℂ) ^ 2 + riemannZeta 2) +
        (2 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma w +
          Complex.digamma w * Complex.digamma w - Complex.polygamma 1 w) := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    rw [iteratedDeriv_two_betaShift_zero (nonpole_ball_one hw), quadZetaPsi_eq, sub_add_cancel]
    ring
  have hcd_dig := contDiffAt_digamma_one (r : ℕ∞)
  have hcd_pg1 := contDiffAt_polygamma_one 1 (r : ℕ∞)
  have hcd_mul : ContDiffAt ℂ (r : ℕ∞) (fun w : ℂ ↦ Complex.digamma w * Complex.digamma w) 1 :=
    hcd_dig.mul hcd_dig
  have hcd_lin : ContDiffAt ℂ (r : ℕ∞)
      (fun w : ℂ ↦ 2 * (Real.eulerMascheroniConstant : ℂ) * Complex.digamma w) 1 :=
    contDiffAt_const.mul hcd_dig
  have hderiv : betaMixedDeriv 2 r 0 1 =
      2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma r 1 +
        (∑ k ∈ Finset.range (r + 1),
          (r.choose k : ℂ) * Complex.polygamma k 1 * Complex.polygamma (r - k) 1) -
        Complex.polygamma (r + 1) 1 := by
    rw [hcomm, hev.iteratedDeriv_eq r, iteratedDeriv_const_add (by omega : 0 < r),
      iteratedDeriv_fun_sub (hcd_lin.add hcd_mul) hcd_pg1,
      iteratedDeriv_fun_add hcd_lin hcd_mul,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hcd_dig hcd_dig]
    have hdig_r : iteratedDeriv r Complex.digamma 1 = Complex.polygamma r 1 := by
      rw [Complex.polygamma_def]
    have hpg1_r : iteratedDeriv r (Complex.polygamma 1) 1 = Complex.polygamma (r + 1) 1 := by
      rw [iteratedDeriv_polygamma_eq, add_comm]
    rw [hdig_r, hpg1_r]
    simp only [← Complex.polygamma_def]
  rw [sum_range_succ_split_ends hr] at hderiv
  have h0_val : (r.choose 0 : ℂ) * Complex.polygamma 0 1 * Complex.polygamma (r - 0) 1 =
      -(Real.eulerMascheroniConstant : ℂ) * Complex.polygamma r 1 := by
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Complex.polygamma_zero,
      Complex.digamma_one]
  have hr_val : (r.choose r : ℂ) * Complex.polygamma r 1 * Complex.polygamma (r - r) 1 =
      -(Real.eulerMascheroniConstant : ℂ) * Complex.polygamma r 1 := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Complex.polygamma_zero,
      Complex.digamma_one]
    ring
  rw [h0_val, hr_val] at hderiv
  have hsum_mid : (∑ k ∈ Finset.Icc 1 (r - 1),
        (r.choose k : ℂ) * Complex.polygamma k 1 * Complex.polygamma (r - k) 1) =
      (-1 : ℂ) ^ r * (r.factorial : ℂ) * ∑ k ∈ Finset.Icc 1 (r - 1),
        riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hkr : k ≤ r := by omega
    have hrk1 : 1 ≤ r - k := by omega
    rw [polygamma_one_of_pos hk1, polygamma_one_of_pos hrk1]
    have hch_c : (r.choose k : ℂ) * (k.factorial : ℂ) * ((r - k).factorial : ℂ) =
        (r.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (r - k) = (-1 : ℂ) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le hkr]
    have hsub_eq : r - k + 1 = r + 1 - k := by omega
    rw [hsub_eq]
    calc (r.choose k : ℂ) * (-((-1 : ℂ) ^ k * (k.factorial : ℂ) *
            riemannZeta ((k + 1 : ℕ) : ℂ))) *
          (-((-1 : ℂ) ^ (r - k) * ((r - k).factorial : ℂ) *
            riemannZeta ((r + 1 - k : ℕ) : ℂ)))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (r - k)) *
            ((r.choose k : ℂ) * (k.factorial : ℂ) * ((r - k).factorial : ℂ)) *
            (riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ r * (r.factorial : ℂ) *
            (riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) := by
          rw [hpow, hch_c]
  have hpg_top : Complex.polygamma (r + 1) 1 =
      (-1 : ℂ) ^ r * ((r + 1).factorial : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ) := by
    rw [polygamma_one_of_pos (by omega : 1 ≤ r + 1), pow_succ]
    ring
  rw [hderiv, hsum_mid, hpg_top, Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcancel : 2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma r 1 +
      (-(Real.eulerMascheroniConstant : ℂ) * Complex.polygamma r 1 +
        -(Real.eulerMascheroniConstant : ℂ) * Complex.polygamma r 1 +
        (-1 : ℂ) ^ r * (r.factorial : ℂ) * ∑ k ∈ Finset.Icc 1 (r - 1),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) -
      (-1 : ℂ) ^ r * (((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ)) *
        riemannZeta ((r + 2 : ℕ) : ℂ) =
      (-1 : ℂ) ^ r * (r.factorial : ℂ) *
        ((∑ k ∈ Finset.Icc 1 (r - 1),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) -
          ((r + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ)) := by ring
  rw [hcancel]
  calc -((-1 : ℂ) ^ r / (2 * (r.factorial : ℂ))) *
        ((-1 : ℂ) ^ r * (r.factorial : ℂ) *
          ((∑ k ∈ Finset.Icc 1 (r - 1),
            riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) -
            ((r + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ)))
      = -(((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((r.factorial : ℂ) / (r.factorial : ℂ))) *
          ((∑ k ∈ Finset.Icc 1 (r - 1),
            riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) -
            ((r + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ)) / 2 := by ring
    _ = (((r + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ) -
          ∑ k ∈ Finset.Icc 1 (r - 1),
            riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) / 2 := by
        rw [hsign, div_self hfac_ne]; ring

/-- **Corollary `\ref{Cor2.2}` (`\eqref{e:5}`)** (0-indexed `HasSum` form):
For $m \in \mathbb{Z}_{\ge 2}$,
$$\sum_{k=0}^{\infty}\frac{H_k}{(k+1)^m} = \frac{1}{2}\left(m\,\zeta(m+1) -
\sum_{k=1}^{m-2}\zeta(k+1)\zeta(m-k)\right).$$ -/
theorem hasSum_euler_harmonic_shifted_zero {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun k : ℕ ↦ (harmonic k : ℂ) / ((k + 1 : ℕ) : ℂ) ^ m)
      (((m : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ)) / 2) := by
  let r : ℕ := m - 1
  have hr : 1 ≤ r := by omega
  have hrm : r + 1 = m := by omega
  have h1 := hasSum_typeOne_euler_sum 0 hr
  simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one,
    Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, pow_zero, harmonic_zero,
    Rat.cast_zero, Nat.cast_zero, add_zero] at h1
  have h1_rhs : (1 : ℂ) / 2 * 0 - (-1 : ℂ) ^ r / (2 * (r.factorial : ℂ)) *
        betaMixedDeriv 2 r 0 1 +
      (-1 : ℂ) ^ r * 0 / (r.factorial : ℂ) * betaMixedDeriv 1 r 0 1 =
      -((-1 : ℂ) ^ r / (2 * (r.factorial : ℂ))) * betaMixedDeriv 2 r 0 1 := by ring
  rw [h1_rhs, betaMixedDeriv_two_zero_one hr] at h1
  have hrm_eq : (((r + 1 : ℕ) : ℂ) * riemannZeta ((r + 2 : ℕ) : ℂ) -
      ∑ k ∈ Finset.Icc 1 (r - 1),
        riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((r + 1 - k : ℕ) : ℂ)) / 2 =
      ((m : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ)) / 2 := by
    rw [hrm, show r + 2 = m + 1 by omega, show r - 1 = m - 2 by omega]
  rw [hrm_eq] at h1
  refine h1.congr_fun fun k ↦ ?_
  rw [hrm]

/-- **Corollary `\ref{Cor2.2}` (`\eqref{e:5}`)** (0-indexed `tsum` form). -/
theorem tsum_euler_harmonic_shifted_zero {m : ℕ} (hm : 2 ≤ m) :
    2 * (∑' k : ℕ, (harmonic k : ℂ) / ((k + 1 : ℕ) : ℂ) ^ m) =
      (m : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ) := by
  rw [(hasSum_euler_harmonic_shifted_zero hm).tsum_eq]
  ring

/-- **Corollary `\ref{Cor2.2}` (`\eqref{e:5}`)** (1-indexed `HasSum` form):
For $m \in \mathbb{Z}_{\ge 2}$,
$$\sum_{k=1}^{\infty}\frac{H_k}{(k+1)^m} = \frac{1}{2}\left(m\,\zeta(m+1) -
\sum_{k=1}^{m-2}\zeta(k+1)\zeta(m-k)\right).$$ -/
theorem hasSum_euler_harmonic_shifted {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun k : ℕ ↦ (harmonic (k + 1) : ℂ) / ((k + 2 : ℕ) : ℂ) ^ m)
      (((m : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ)) / 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_euler_harmonic_shifted_zero hm)
  simp only [Finset.sum_range_one, harmonic_zero, Rat.cast_zero, zero_div, sub_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [add_comm k 1, show 1 + k + 1 = k + 2 by omega]

/-- **Corollary `\ref{Cor2.2}` (`\eqref{e:5}`)** (1-indexed `tsum` form):
$$2\sum_{k=1}^{\infty}\frac{H_k}{(k+1)^m} = m\,\zeta(m+1) -
\sum_{k=1}^{m-2}\zeta(k+1)\zeta(m-k).$$ -/
theorem tsum_euler_harmonic_shifted {m : ℕ} (hm : 2 ≤ m) :
    2 * (∑' k : ℕ, (harmonic (k + 1) : ℂ) / ((k + 2 : ℕ) : ℂ) ^ m) =
      (m : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ) := by
  rw [(hasSum_euler_harmonic_shifted hm).tsum_eq]
  ring

/-- **Euler harmonic identity `\eqref{e:5-a}`** (`HasSum` form):
For $m \in \mathbb{Z}_{\ge 2}$,
$$\sum_{k=1}^{\infty}\frac{H_k}{k^m} = \frac{1}{2}\left((m+2)\,\zeta(m+1) -
\sum_{k=1}^{m-2}\zeta(k+1)\zeta(m-k)\right).$$ -/
theorem hasSum_euler_harmonic {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun k : ℕ ↦ (harmonic (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ m)
      (((m + 2 : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ)) / 2) := by
  have h1 := hasSum_euler_harmonic_shifted_zero hm
  have h2 := hasSum_one_div_nat_add_one_pow (p := m + 1) (by omega)
  have htot := h1.add h2
  have hrhs : (((m : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
      ∑ k ∈ Finset.Icc 1 (m - 2),
        riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ)) / 2 +
      riemannZeta (((m + 1 : ℕ) : ℂ))) =
      ((m + 2 : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ)) / 2 := by
    ring
  rw [hrhs] at htot
  refine htot.congr_fun fun k ↦ ?_
  rw [harmonic_succ]
  have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [pow_succ]
  field_simp [hk_ne]

/-- **Euler harmonic identity `\eqref{e:5-a}`** (`tsum` form):
$$2\sum_{k=1}^{\infty}\frac{H_k}{k^m} = (m+2)\,\zeta(m+1) -
\sum_{k=1}^{m-2}\zeta(k+1)\zeta(m-k).$$ -/
theorem tsum_euler_harmonic {m : ℕ} (hm : 2 ≤ m) :
    2 * (∑' k : ℕ, (harmonic (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) ^ m) =
      (m + 2 : ℂ) * riemannZeta ((m + 1 : ℕ) : ℂ) -
        ∑ k ∈ Finset.Icc 1 (m - 2),
          riemannZeta ((k + 1 : ℕ) : ℂ) * riemannZeta ((m - k : ℕ) : ℂ) := by
  rw [(hasSum_euler_harmonic hm).tsum_eq]
  ring

end

end Papers.arxiv_2301_06317
