module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "Probabilistic Overview
   of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche",
   arXiv:2303.06148 (v1), https://arxiv.org/abs/2303.06148v1, DOI:
   https://doi.org/10.17721/1812-5409.2023/2.7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06148/README.md.
-/

public import PaperLib.Probability.Distributions.BetaNormal
public import Papers.arxiv_2303_06148.Distributions
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Binomial–Beta Equivalence and Vasicek–Beta-Normal Representations

Formalizes the binomial–incomplete-beta identity (Proposition 1), the independent Clopper–Pearson
default probability upper bound, the integral and quantile representations of the Vasicek–binomial
mixture distribution (Proposition 2, Note 2, and the systematic upper bound), and the joint
distributional representations via independent normal, Beta-Normal, uniform, and beta random
variables (Proposition 3) from Sections 2, 3, and 4 of Andrius Grigutis, *Probabilistic Overview
of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche*
(`arXiv:2303.06148v1`).

## Main declarations

- `Papers.arxiv_2303_06148.beta_cdf_symm`: reflection identity
  $1 - \mathcal{B}_{a, b}(p) = \mathcal{B}_{b, a}(1 - p)$ (`Proposition 1`).
- `Papers.arxiv_2303_06148.deriv_one_sub_binomCDF`,
  `Papers.arxiv_2303_06148.binomCDF_eq_regularizedIncompleteBeta`:
  telescoping derivative of $1 - \mathcal{B}in_{n,p}(k)$ and equality with
  $\mathcal{B}_{n-k, k+1}(1 - p)$ (`Proposition 1`).
- `Papers.arxiv_2303_06148.binomCDF_ge_iff`, `Papers.arxiv_2303_06148.binomCDF_zero_ge_iff`:
  Clopper–Pearson upper bound for independent obligors
  (`\eqref{bin_ineq}`, `\eqref{p_est_no_syst}`).
- `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_integral_gaussian`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_integral_unit`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_plutoTascheMixCDF`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_integral_betaNormal`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_integral_unit_betaNormal`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_ge_iff`:
  Gaussian and unit-interval representations of the Vasicek–binomial mixture (`Proposition 2`,
  `\eqref{eq:first}`, `\eqref{eq:second}`), Beta-Normal reformulations
  (`Note 2`), and systematic upper bound (`\eqref{p_est_syst}`).
- `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_prob_normal_betaNormal`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_prob_uniform_betaNormal`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF_eq_prob_uniform_beta`,
  `Papers.arxiv_2303_06148.exists_prop3_independent_witness`:
  tail probability identities for independent pairs $(X, Y)$, $(Z, Y)$, and $(Z, W)$ and
  joint-hypothesis non-vacuity witness (`Proposition 3`,
  `\eqref{n_and_bn}`, `\eqref{u_and_bn}`, `\eqref{u_and_b}`).

## Source correspondence

`elsarticle-template-harv.tex` (`arXiv:2303.06148v1`):
- Section 2.1 (`\label{sub1}`, `\eqref{bin_ineq}`, `\eqref{p_est_no_syst}`): `binomCDF_ge_iff`,
  `binomCDF_zero_ge_iff`.
- Section 2.2 (`\label{sub2}`, `\eqref{p_est_syst}`, `\eqref{cum_dist}`, `\eqref{dist_f}`):
  `vasicekBinomialCDF_eq_plutoTascheMixCDF`, `vasicekBinomialCDF_ge_iff`.
- Section 3 (`\label{sec:statements}`, `Note 2`) and Section 4: `beta_cdf_symm`,
  `deriv_one_sub_binomCDF`, `binomCDF_eq_regularizedIncompleteBeta`,
  `vasicekBinomialCDF_eq_integral_gaussian`, `vasicekBinomialCDF_eq_integral_unit`,
  `vasicekBinomialCDF_eq_integral_betaNormal`, `vasicekBinomialCDF_eq_integral_unit_betaNormal`,
  `vasicekBinomialCDF_eq_prob_normal_betaNormal`, `vasicekBinomialCDF_eq_prob_uniform_betaNormal`,
  `vasicekBinomialCDF_eq_prob_uniform_beta`, `exists_prop3_independent_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_06148

/-! ### Proposition 1: Binomial and Regularized Incomplete Beta Equivalence -/

/-- Reflection symmetry $1 - \mathcal{B}_{a, b}(p) = \mathcal{B}_{b, a}(1 - p)$ for `a > 0` and
`b > 0` (`Proposition 1`). -/
theorem beta_cdf_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    1 - TauCeti.regularizedIncompleteBeta a b p =
      TauCeti.regularizedIncompleteBeta b a (1 - p) := by
  linarith [TauCeti.regularizedIncompleteBeta_symm ha hb p]

private noncomputable def binomTailTerm (n j : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * ((n - 1).choose j : ℝ) * x ^ j * (1 - x) ^ (n - 1 - j)

private lemma nat_choose_mul_left_eq {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    n.choose i * i = n * (n - 1).choose (i - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rcases lt_or_ge m j with hlt | hle
  · simp [Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 1), Nat.choose_eq_zero_of_lt hlt]
  · have hpos : 0 < j.factorial * (m - j).factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ m + 1)
    have h2 := Nat.choose_mul_factorial_mul_factorial hle
    simp only [Nat.add_sub_add_right] at h1 ⊢
    calc
      (m + 1).choose (j + 1) * (j + 1) * (j.factorial * (m - j).factorial)
        = (m + 1).choose (j + 1) * ((j + 1) * j.factorial) * (m - j).factorial := by ring
      _ = (m + 1).choose (j + 1) * (j + 1).factorial * (m - j).factorial := by
            rw [← Nat.factorial_succ]
      _ = (m + 1).factorial := h1
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ = (m + 1) * (m.choose j * j.factorial * (m - j).factorial) := by rw [h2]
      _ = (m + 1) * m.choose j * (j.factorial * (m - j).factorial) := by ring

private lemma nat_choose_mul_sub_eq {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    n.choose i * (n - i) = n * (n - 1).choose i := by
  rcases eq_or_lt_of_le hi with h_eq | hlt
  · subst h_eq
    simp [Nat.choose_eq_zero_of_lt (by omega : i - 1 < i)]
  · have h1 : n - i = (n - 1 - i) + 1 := by omega
    have h2 : n.choose i = n.choose (n - i) := (Nat.choose_symm hi).symm
    have h3 : (n - 1).choose i = (n - 1).choose (n - 1 - i) :=
      (Nat.choose_symm (by omega : i ≤ n - 1)).symm
    rw [h2, h3, h1]
    simpa [Nat.succ_eq_add_one] using nat_choose_mul_left_eq hn (by omega : 1 ≤ (n - 1 - i) + 1)

private lemma hasDerivAt_binomPMF_telescoping {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (p : ℝ) :
    HasDerivAt (fun x ↦ binomPMF n i x) (binomTailTerm n (i - 1) p - binomTailTerm n i p) p := by
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ i) ((i : ℝ) * p ^ (i - 1)) p := by
    simpa using hasDerivAt_pow i p
  have h1p : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (n - i))
      (((n - i : ℕ) : ℝ) * (1 - p) ^ (n - i - 1) * (-1)) p := by
    simpa [Function.comp_def] using
      (hasDerivAt_pow (n - i) (1 - p)).comp p ((hasDerivAt_id p).const_sub 1)
  have hmul : HasDerivAt (fun x ↦ (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i))
      (((n.choose i : ℝ) * ((i : ℝ) * p ^ (i - 1))) * (1 - p) ^ (n - i) +
        (n.choose i : ℝ) * p ^ i * (((n - i : ℕ) : ℝ) * (1 - p) ^ (n - i - 1) * (-1))) p :=
    (hp.const_mul (n.choose i : ℝ)).mul h1p
  have hfun : (fun x ↦ binomPMF n i x) =
      fun x ↦ (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i) := by
    ext x
    simp [binomPMF_apply]
  rw [hfun]
  convert hmul using 1
  have hleft : (n.choose i : ℝ) * (i : ℝ) = (n : ℝ) * ((n - 1).choose (i - 1) : ℝ) := by
    exact_mod_cast nat_choose_mul_left_eq hn hi1
  have hright : (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose i : ℝ) := by
    exact_mod_cast nat_choose_mul_sub_eq hn hin
  have hsub1 : n - i = n - 1 - (i - 1) := by omega
  have hsub2 : n - i - 1 = n - 1 - i := by omega
  calc
    binomTailTerm n (i - 1) p - binomTailTerm n i p
      = ((n : ℝ) * ((n - 1).choose (i - 1) : ℝ)) * p ^ (i - 1) * (1 - p) ^ (n - 1 - (i - 1)) -
          ((n : ℝ) * ((n - 1).choose i : ℝ)) * p ^ i * (1 - p) ^ (n - 1 - i) := by
            simp only [binomTailTerm]
    _ = ((n.choose i : ℝ) * (i : ℝ)) * p ^ (i - 1) * (1 - p) ^ (n - i) -
          ((n.choose i : ℝ) * ((n - i : ℕ) : ℝ)) * p ^ i * (1 - p) ^ (n - i - 1) := by
            rw [← hsub1, ← hsub2, ← hleft, ← hright]
    _ = (n.choose i : ℝ) * ((i : ℝ) * p ^ (i - 1)) * (1 - p) ^ (n - i) +
          (n.choose i : ℝ) * p ^ i * (((n - i : ℕ) : ℝ) * (1 - p) ^ (n - i - 1) * (-1)) := by
            ring

private lemma one_sub_binomCDF_eq_sum_Ico {n k : ℕ} (hk : k < n) (p : ℝ) :
    1 - binomCDF n k p = ∑ i ∈ Finset.Ico (k + 1) (n + 1), binomPMF n i p := by
  have hself := binomCDF_self n p
  rw [binomCDF_apply] at hself ⊢
  rw [← hself, Finset.sum_Ico_eq_sub _ (by omega : k + 1 ≤ n + 1)]

private lemma telescoping_Ico_sum (f : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k n, (f j - f (j + 1)) = f k - f n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, ih]
    ring

private lemma hasDerivAt_one_sub_binomCDF {n k : ℕ} (hk : k < n) (p : ℝ) :
    HasDerivAt (fun x ↦ 1 - binomCDF n k x)
      ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1)) p := by
  have hfun : (fun x ↦ 1 - binomCDF n k x) =
      fun x ↦ ∑ i ∈ Finset.Ico (k + 1) (n + 1), binomPMF n i x :=
    funext (one_sub_binomCDF_eq_sum_Ico hk)
  rw [hfun]
  have hsum : HasDerivAt (fun x ↦ ∑ i ∈ Finset.Ico (k + 1) (n + 1), binomPMF n i x)
      (∑ i ∈ Finset.Ico (k + 1) (n + 1), (binomTailTerm n (i - 1) p - binomTailTerm n i p)) p := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    exact hasDerivAt_binomPMF_telescoping (by omega) (by omega) (by omega) p
  have htel :
      (∑ i ∈ Finset.Ico (k + 1) (n + 1), (binomTailTerm n (i - 1) p - binomTailTerm n i p)) =
        (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1) := by
    have hshift :
        (∑ i ∈ Finset.Ico (k + 1) (n + 1), (binomTailTerm n (i - 1) p - binomTailTerm n i p)) =
          ∑ j ∈ Finset.Ico k n, (binomTailTerm n j p - binomTailTerm n (j + 1) p) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have hi1 : i - 1 + 1 = i := by omega
        rw [hi1]
    rw [hshift, telescoping_Ico_sum (fun j ↦ binomTailTerm n j p) hk.le]
    have hzero : binomTailTerm n n p = 0 := by
      simp [binomTailTerm, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
    rw [hzero, sub_zero]
    have hcoeff : (n : ℝ) * ((n - 1).choose k : ℝ) =
        (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast (nat_choose_mul_sub_eq (by omega) hk.le).symm
    have hsub : n - 1 - k = n - k - 1 := by omega
    simp only [binomTailTerm]
    rw [hcoeff, hsub]
  rwa [htel] at hsum

/-- Derivative of $p \mapsto 1 - \mathcal{B}in_{n,p}(k)$ via the telescoping binomial identity
(`Proposition 1`, Section 4). -/
theorem deriv_one_sub_binomCDF {n k : ℕ} (hk : k < n) (p : ℝ) :
    deriv (fun x ↦ 1 - binomCDF n k x) p =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (n - k - 1) :=
  (hasDerivAt_one_sub_binomCDF hk p).deriv

private lemma binomTailTerm_eq_betaPDF {n k : ℕ} (hk : k < n) (x : ℝ) :
    binomTailTerm n k x =
      x ^ (((k : ℝ) + 1) - 1) * (1 - x) ^ (((n : ℝ) - (k : ℝ)) - 1) /
        beta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) := by
  have hb : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub hk.le).symm
  have hab : ((k : ℝ) + 1) + ((n : ℝ) - (k : ℝ)) = (n : ℝ) + 1 := by ring
  have hb_succ : n - k = (n - k - 1) + 1 := by omega
  have hb' : (n : ℝ) - (k : ℝ) = ((n - k - 1 : ℕ) : ℝ) + 1 := by
    rw [hb, hb_succ]
    push_cast
    ring
  have hbeta : beta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) =
      (k.factorial : ℝ) * ((n - k - 1).factorial : ℝ) / (n.factorial : ℝ) := by
    rw [beta, hab, hb', Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial]
  have hfact : (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) *
      ((k.factorial : ℝ) * ((n - k - 1).factorial : ℝ)) = (n.factorial : ℝ) := by
    have hnat : n.choose k * (n - k) * (k.factorial * (n - k - 1).factorial) = n.factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hk.le
      rw [hb_succ, Nat.factorial_succ] at h1
      calc
        n.choose k * (n - k) * (k.factorial * (n - k - 1).factorial)
          = n.choose k * k.factorial * ((n - k) * (n - k - 1).factorial) := by ring
        _ = n.choose k * k.factorial * ((n - k - 1 + 1) * (n - k - 1).factorial) := by
              conv_lhs => rw [hb_succ]; simp only [Nat.add_sub_cancel]
        _ = n.factorial := h1
    exact_mod_cast hnat
  have hcoeff : (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) =
      (beta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)))⁻¹ := by
    rw [hbeta, inv_div, eq_div_iff (by positivity)]
    exact hfact
  have hnat_coeff : (n : ℝ) * ((n - 1).choose k : ℝ) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast (nat_choose_mul_sub_eq (by omega) hk.le).symm
  have hpow1 : x ^ (((k : ℝ) + 1) - 1) = x ^ k := by
    have h1 : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
    rw [h1, Real.rpow_natCast]
  have hpow2 : (1 - x) ^ (((n : ℝ) - (k : ℝ)) - 1) = (1 - x) ^ (n - k - 1) := by
    have h1 : ((n : ℝ) - (k : ℝ)) - 1 = ((n - k - 1 : ℕ) : ℝ) := by
      rw [hb']
      ring
    rw [h1, Real.rpow_natCast]
  have hsub : n - 1 - k = n - k - 1 := by omega
  simp only [binomTailTerm]
  rw [hnat_coeff, hcoeff, hpow1, hpow2, hsub, div_eq_inv_mul]
  ring

private lemma one_sub_binomCDF_eq_regularizedIncompleteBeta {n k : ℕ} (hk : k < n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    1 - binomCDF n k p =
      TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) p := by
  have ha : 0 < (k : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  let f' : ℝ → ℝ := fun x ↦
    (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * x ^ k * (1 - x) ^ (n - k - 1)
  have hf'_cont : Continuous f' := by fun_prop
  have hint : IntervalIntegrable f' volume 0 p := hf'_cont.intervalIntegrable 0 p
  have h1_cont : ContinuousOn (fun x ↦ 1 - binomCDF n k x) (Icc 0 p) := by
    have hcont : Continuous (fun x ↦ 1 - binomCDF n k x) := by
      simp only [binomCDF_def, binomPMF_def]
      fun_prop
    exact hcont.continuousOn
  have h2_cont : ContinuousOn
      (fun x ↦ TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) x) (Icc 0 p) :=
    (TauCeti.continuous_regularizedIncompleteBeta ha.ne' _).continuousOn
  have h1_int : ∫ x in (0 : ℝ)..p, f' x = (1 - binomCDF n k p) - (1 - binomCDF n k 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.le h1_cont
      (fun x _ ↦ hasDerivAt_one_sub_binomCDF hk x) hint
  have h2_int : ∫ x in (0 : ℝ)..p, f' x =
      TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) p -
        TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.le h2_cont (fun x hx ↦ ?_) hint
    have hx1 : x < 1 := lt_trans hx.2 hp.2
    have hderiv := TauCeti.hasDerivAt_regularizedIncompleteBeta ha hb hx.1 hx1
    have hfeq : f' x =
        x ^ (((k : ℝ) + 1) - 1) * (1 - x) ^ (((n : ℝ) - (k : ℝ)) - 1) /
          beta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) := by
      have hnat : (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) =
          (n : ℝ) * ((n - 1).choose k : ℝ) := by
        exact_mod_cast nat_choose_mul_sub_eq (by omega) hk.le
      have hsub : n - k - 1 = n - 1 - k := by omega
      dsimp [f']
      rw [hnat, hsub]
      exact binomTailTerm_eq_betaPDF hk x
    rwa [hfeq]
  have h0_1 : 1 - binomCDF n k 0 = 0 := by
    rw [one_sub_binomCDF_eq_sum_Ico hk 0]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    simp [binomPMF_apply, zero_pow (by omega : i ≠ 0)]
  have h0_2 : TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) 0 = 0 :=
    TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ le_rfl
  linarith

/-- Proposition 1: for $n \in \mathbb{N}$, $k < n$, and $p \in (0, 1)$,
$1 - \mathcal{B}_{k+1, n-k}(p) = \mathcal{B}_{n-k, k+1}(1 - p) = \mathcal{B}in_{n, p}(k)$. -/
theorem binomCDF_eq_regularizedIncompleteBeta {n k : ℕ} (hk : k < n) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    1 - TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((n : ℝ) - (k : ℝ)) p =
      TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - p) ∧
    TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - p) =
      binomCDF n k p := by
  have ha : 0 < (k : ℝ) + 1 := by positivity
  have hb : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hsym := beta_cdf_symm ha hb p
  have hcdf := one_sub_binomCDF_eq_regularizedIncompleteBeta hk hp
  exact ⟨hsym, by linarith⟩

/-! ### Independent Binomial Clopper–Pearson Upper Bound (`\eqref{p_est_no_syst}`) -/

/-- Clopper–Pearson upper bound (`\eqref{bin_ineq}`, `\eqref{p_est_no_syst}`):
$\mathcal{B}in_{n,p}(k) \ge 1 - \gamma \iff p \le 1 - \mathcal{B}^{-1}_{n-k, k+1}(1 - \gamma)$
for $k < n$ and $p, \gamma \in (0, 1)$. -/
theorem binomCDF_ge_iff {n k : ℕ} (hk : k < n) {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 - γ ≤ binomCDF n k p ↔
      p ≤ 1 - TauCeti.inverseRegularizedIncompleteBeta
        ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) (1 - γ) := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hb : 0 < (k : ℝ) + 1 := by positivity
  rw [← (binomCDF_eq_regularizedIncompleteBeta hk ⟨hp0, hp1⟩).2,
    ← TauCeti.inverseRegularizedIncompleteBeta_le_iff ha hb (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Zero-default special case ($k = 0$, $n > 0$) of the Clopper–Pearson upper bound
(`\eqref{p_est_no_syst}`):
$\mathcal{B}in_{n,p}(0) \ge 1 - \gamma \iff p \le 1 - (1 - \gamma)^{1/n}$. -/
theorem binomCDF_zero_ge_iff {n : ℕ} (hn : 0 < n) {p γ : ℝ}
    (hp1 : p ≤ 1) (hγ1 : γ ≤ 1) :
    1 - γ ≤ binomCDF n 0 p ↔ p ≤ 1 - (1 - γ) ^ ((1 : ℝ) / (n : ℝ)) := by
  rw [binomCDF_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_eq : ((1 - γ) ^ ((1 : ℝ) / (n : ℝ))) ^ (n : ℝ) = 1 - γ := by
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hiff : (1 - γ) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 - p ↔ 1 - γ ≤ (1 - p) ^ n := by
    rw [← Real.rpow_natCast (1 - p) n]
    conv_rhs => rw [← hpow_eq]
    exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by linarith) _) (by linarith) hn_pos).symm
  constructor <;> intro h
  · have h' := hiff.mpr h
    linarith
  · exact hiff.mp (by linarith)

/-! ### Proposition 2: Vasicek–Binomial Mixture Representations and Upper Bound -/

/-- First equivalent representation (`\eqref{eq:first}`, Proposition 2 `\label{main_prop}`):
$\mathbb{P}(\mathcal{D} \le k) =
\int_{-\infty}^{\infty} \varphi(x) \mathcal{B}_{n-k, k+1}\!\left(\Phi\!\left(
\sqrt{\frac{\varrho}{1-\varrho}} x - \frac{\Phi^{-1}(p)}{\sqrt{1-\varrho}}\right)\right) dx$. -/
theorem vasicekBinomialCDF_eq_integral_gaussian {n k : ℕ} (hk : k < n)
    (p : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    vasicekBinomialCDF n k p ρ =
      ∫ x, stdNormPDF x *
        TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)
          (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ))) := by
  rw [vasicekBinomialCDF_def]
  congr 1
  ext x
  rw [vasicekBinomialCondCDF_apply]
  have hv : vasicekTransform p ρ x ∈ Ioo (0 : ℝ) 1 := by
    rw [vasicekTransform_apply]
    exact ⟨stdNormCDF_pos _, stdNormCDF_lt_one _⟩
  rw [← (binomCDF_eq_regularizedIncompleteBeta hk hv).2,
    one_sub_vasicekTransform hρ0 hρ1 p x]

private lemma integral_gaussianReal_zero_one_eq (g : ℝ → ℝ) :
    ∫ x, g x ∂(gaussianReal 0 1) = ∫ x, stdNormPDF x * g x := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ by simp only [gaussianPDF]; exact ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul,
    stdNormPDF_apply]

/-- Second equivalent representation (`\eqref{eq:second}`, Proposition 2 `\label{main_prop}`):
$\mathbb{P}(\mathcal{D} \le k) =
\int_0^1 \mathcal{B}_{n-k, k+1}\!\left(\Phi\!\left(
\sqrt{\frac{\varrho}{1-\varrho}} \Phi^{-1}(x) -
\frac{\Phi^{-1}(p)}{\sqrt{1-\varrho}}\right)\right) dx$. -/
theorem vasicekBinomialCDF_eq_integral_unit {n k : ℕ} (hk : k < n)
    (p : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    vasicekBinomialCDF n k p ρ =
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)
          (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x - stdNormInvCDF p / √(1 - ρ))) := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  let g : ℝ → ℝ := fun x ↦
    TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)
      (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)))
  have hg_cont : Continuous g :=
    (TauCeti.continuous_regularizedIncompleteBeta ha.ne' _).comp
      (continuous_stdNormCDF.comp ((continuous_const.mul continuous_id).sub continuous_const))
  rw [vasicekBinomialCDF_eq_integral_gaussian hk p hρ0 hρ1,
    ← integral_gaussianReal_zero_one_eq g]
  have hmp := (gaussianReal 0 1).measurePreserving_quantile
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_cont.aestronglyMeasurable]
  simp only [g, stdNormInvCDF_apply]

/-- Identification of the Vasicek–binomial mixture probability with `plutoTascheMixCDF`
(`\eqref{cum_dist}`):
$\mathbb{P}(\mathcal{D} \le k) = F_{n-k, k+1, \varrho}(-\Phi^{-1}(p)/\sqrt{1 - \varrho})$. -/
theorem vasicekBinomialCDF_eq_plutoTascheMixCDF {n k : ℕ} (hk : k < n)
    (p : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    vasicekBinomialCDF n k p ρ =
      plutoTascheMixCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (-stdNormInvCDF p / √(1 - ρ)) := by
  rw [vasicekBinomialCDF_eq_integral_unit hk p hρ0 hρ1, plutoTascheMixCDF_def]
  congr 1
  ext x
  ring_nf

/-- Beta-Normal representation (`Note 2` after Proposition 2): replaces
$\mathcal{B}_{n-k, k+1}(\Phi(\cdot))$ in `\eqref{eq:first}` by
$\mathrm{cdf}(\mathcal{BN}(n-k, k+1, 0, 1))(\cdot)$. -/
theorem vasicekBinomialCDF_eq_integral_betaNormal {n k : ℕ} (hk : k < n)
    (p : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    vasicekBinomialCDF n k p ρ =
      ∫ x, stdNormPDF x *
        cdf (betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1)
          (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)) := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hb : 0 < (k : ℝ) + 1 := by positivity
  rw [vasicekBinomialCDF_eq_integral_gaussian hk p hρ0 hρ1]
  congr 1
  ext x
  rw [cdf_betaNormalMeasure_eq ha hb 0 one_ne_zero, stdNormCDF_apply]

/-- Unit-interval Beta-Normal representation (`Note 2` after Proposition 2): replaces
$\mathcal{B}_{n-k, k+1}(\Phi(\cdot))$ in `\eqref{eq:second}` by
$\mathrm{cdf}(\mathcal{BN}(n-k, k+1, 0, 1))(\cdot)$. -/
theorem vasicekBinomialCDF_eq_integral_unit_betaNormal {n k : ℕ} (hk : k < n)
    (p : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    vasicekBinomialCDF n k p ρ =
      ∫ x in Ioo (0 : ℝ) 1,
        cdf (betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1)
          (√(ρ / (1 - ρ)) * stdNormInvCDF x - stdNormInvCDF p / √(1 - ρ)) := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hb : 0 < (k : ℝ) + 1 := by positivity
  rw [vasicekBinomialCDF_eq_integral_unit hk p hρ0 hρ1]
  congr 1
  ext x
  rw [cdf_betaNormalMeasure_eq ha hb 0 one_ne_zero, stdNormCDF_apply]

/-- Systematic-factor upper bound on default probability (`\eqref{dist_f}`, `\eqref{p_est_syst}`):
$\mathbb{P}(\mathcal{D} \le k) \ge 1 - \gamma
\iff \tilde{F}_{n-k, k+1, \varrho}(p) \le \gamma
\iff p \le 1 - \Phi(\sqrt{1 - \varrho} F^{-1}_{n-k, k+1, \varrho}(1 - \gamma))$. -/
theorem vasicekBinomialCDF_ge_iff {n k : ℕ} (hk : k < n) {p ρ γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (1 - γ ≤ vasicekBinomialCDF n k p ρ ↔
      plutoTaschePDCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ p ≤ γ) ∧
    (1 - γ ≤ vasicekBinomialCDF n k p ρ ↔
      p ≤ 1 - stdNormCDF
        (√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ))) := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hb : 0 < (k : ℝ) + 1 := by positivity
  have hmix := vasicekBinomialCDF_eq_plutoTascheMixCDF hk p hρ0 hρ1
  have h1 : 1 - γ ≤ vasicekBinomialCDF n k p ρ ↔
      plutoTaschePDCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ p ≤ γ := by
    rw [hmix, plutoTaschePDCDF_def]
    constructor <;> intro h <;> linarith
  have hsqrt : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (by linarith)
  have hinv := plutoTascheMixCDF_plutoTascheMixInvCDF ha hb ρ
    (u := 1 - γ) (by linarith) (by linarith)
  have h2 : 1 - γ ≤ vasicekBinomialCDF n k p ρ ↔
      p ≤ 1 - stdNormCDF
        (√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ)) := by
    rw [hmix]
    conv_lhs => rw [← hinv]
    rw [(strictMono_plutoTascheMixCDF ha hb ρ).le_iff_le, le_div_iff₀' hsqrt]
    have hneg :
        √(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ) ≤
          -stdNormInvCDF p ↔
        stdNormInvCDF p ≤
          -(√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ)) := by
      constructor <;> intro h <;> linarith
    have hstep :
        stdNormInvCDF p ≤
          -(√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ)) ↔
        stdNormCDF (stdNormInvCDF p) ≤
          stdNormCDF
            (-(√(1 - ρ) * plutoTascheMixInvCDF ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) ρ (1 - γ))) :=
      strictMono_stdNormCDF.le_iff_le.symm
    rw [hneg, hstep, stdNormCDF_stdNormInvCDF hp0 hp1, stdNormCDF_neg]
  exact ⟨h1, h2⟩

/-! ### Proposition 3: Joint Distributional Tail Representations -/

private lemma measureReal_Iio_betaNormalMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (betaNormalMeasure a b 0 1).real (Iio t) =
      TauCeti.regularizedIncompleteBeta a b (stdNormCDF t) := by
  have : IsProbabilityMeasure (betaNormalMeasure a b 0 1) :=
    isProbabilityMeasure_betaNormalMeasure ha hb 0 1
  have hcont := continuous_cdf_betaNormalMeasure ha hb 0 one_ne_zero
  have hsing : betaNormalMeasure a b 0 1 {t} = 0 :=
    (Measure.continuousAt_cdf_iff (betaNormalMeasure a b 0 1) t).mp hcont.continuousAt
  have hIic : (betaNormalMeasure a b 0 1).real (Iic t) =
      (betaNormalMeasure a b 0 1).real (Iio t) := by
    rw [← Iio_union_right, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl t))
      (measurableSet_singleton t)]
    simp only [measureReal_def, hsing, ENNReal.toReal_zero, add_zero]
  rw [← hIic, ← cdf_eq_real, cdf_betaNormalMeasure_eq ha hb 0 one_ne_zero t, stdNormCDF_apply]

/-- Proposition 3 (`\label{prop:dist_eq}`, `\eqref{n_and_bn}`): for independent
$X \sim \mathcal{N}(0, 1)$ and $Y \sim \mathcal{BN}(n-k, k+1, 0, 1)$,
$\mathbb{P}(\mathcal{D} \le k) = \mathbb{P}(\Phi(\sqrt{\varrho} X - \sqrt{1 - \varrho} Y) > p)$. -/
theorem vasicekBinomialCDF_eq_prob_normal_betaNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : k < n)
    {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1) P)
    (hXY : IndepFun X Y P) :
    vasicekBinomialCDF n k p ρ =
      P.real {ω | p < stdNormCDF (√ρ * X ω - √(1 - ρ) * Y ω)} := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hb : 0 < (k : ℝ) + 1 := by positivity
  let μ : Measure ℝ := gaussianReal 0 1
  let ν : Measure ℝ := betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_betaNormalMeasure ha hb 0 1
  let S : Set (ℝ × ℝ) := {z | p < stdNormCDF (√ρ * z.1 - √(1 - ρ) * z.2)}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_lt measurable_const ?_
    exact continuous_stdNormCDF.measurable.comp
      ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd))
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P := hXY.hasLaw_prod hX hY
  have hpre : {ω | p < stdNormCDF (√ρ * X ω - √(1 - ρ) * Y ω)} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S :=
    rfl
  have hprob : P.real {ω | p < stdNormCDF (√ρ * X ω - √(1 - ρ) * Y ω)} = (μ.prod ν).real S := by
    simp only [Measure.real, hpre, ← hprod.map_eq,
      Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable) hS_meas]
  have hint_S : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hreal_S : (μ.prod ν).real S = ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂(μ.prod ν) := by
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hsqrt : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (by linarith)
  have hfiber : ∀ x : ℝ, (Prod.mk x ⁻¹' S) =
      Iio (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)) := by
    intro x
    ext y
    simp only [S, mem_preimage, mem_ofPred_eq, mem_Iio]
    rw [← stdNormCDF_stdNormInvCDF hp0 hp1, strictMono_stdNormCDF.lt_iff_lt,
      stdNormCDF_stdNormInvCDF hp0 hp1, Real.sqrt_div hρ0]
    have hmul : √(1 - ρ) * (√ρ / √(1 - ρ) * x - stdNormInvCDF p / √(1 - ρ)) =
        √ρ * x - stdNormInvCDF p := by
      field_simp [hsqrt.ne']
    constructor <;> intro h
    · have h1 : √(1 - ρ) * y <
          √(1 - ρ) * (√ρ / √(1 - ρ) * x - stdNormInvCDF p / √(1 - ρ)) := by
        linarith
      exact lt_of_mul_lt_mul_left h1 hsqrt.le
    · have h1 := mul_lt_mul_of_pos_left h hsqrt
      linarith
  have hfubini : ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂(μ.prod ν) =
      ∫ x, TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)
        (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ))) ∂μ := by
    rw [integral_prod _ hint_S]
    congr 1
    ext x
    have hmeas_x : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS_meas
    have hind_x : (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
        (Prod.mk x ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y
      simp [Set.indicator]
    rw [hind_x, integral_indicator hmeas_x, setIntegral_const, smul_eq_mul, mul_one,
      hfiber x, measureReal_Iio_betaNormalMeasure ha hb]
  let g : ℝ → ℝ := fun x ↦
    TauCeti.regularizedIncompleteBeta ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)
      (stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)))
  rw [hprob, hreal_S, hfubini, integral_gaussianReal_zero_one_eq g,
    vasicekBinomialCDF_eq_integral_gaussian hk p hρ0 hρ1]

private lemma measurable_stdNormInvCDF : Measurable stdNormInvCDF := by
  rw [stdNormInvCDF_def]
  exact (gaussianReal 0 1).measurable_quantile

private lemma hasLaw_stdNormInvCDF_of_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ stdNormInvCDF (Z ω)) (gaussianReal 0 1) P := by
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map stdNormInvCDF = gaussianReal 0 1 := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    have hvol : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ • volume.restrict (Ioc (0 : ℝ) 1) =
        volume.restrict (Ioo (0 : ℝ) 1) := by
      simp [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [hvol, stdNormInvCDF_def]
    exact (gaussianReal 0 1).map_quantile_volume_Ioo
  rw [← hmap]
  exact (hasLaw_map measurable_stdNormInvCDF.aemeasurable).fun_comp hZ

/-- Proposition 3 (`\label{prop:dist_eq}`, `\eqref{u_and_bn}`): for independent
$Z \sim \mathcal{U}(0, 1)$ and $Y \sim \mathcal{BN}(n-k, k+1, 0, 1)$,
$\mathbb{P}(\mathcal{D} \le k) =
\mathbb{P}(\Phi(\sqrt{\varrho} \Phi^{-1}(Z) - \sqrt{1 - \varrho} Y) > p)$. -/
theorem vasicekBinomialCDF_eq_prob_uniform_betaNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : k < n)
    {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {Z Y : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY : HasLaw Y (betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1) P)
    (hZY : IndepFun Z Y P) :
    vasicekBinomialCDF n k p ρ =
      P.real {ω | p < stdNormCDF (√ρ * stdNormInvCDF (Z ω) - √(1 - ρ) * Y ω)} :=
  vasicekBinomialCDF_eq_prob_normal_betaNormal hk hp0 hp1 hρ0 hρ1
    (hasLaw_stdNormInvCDF_of_uniform hZ) hY
    (by simpa [Function.comp_def] using hZY.comp measurable_stdNormInvCDF measurable_id)

/-- Proposition 3 (`\label{prop:dist_eq}`, `\eqref{u_and_b}`): for independent
$Z \sim \mathcal{U}(0, 1)$ and $W \sim \mathcal{B}(n-k, k+1)$,
$\mathbb{P}(\mathcal{D} \le k) =
\mathbb{P}(\Phi(\sqrt{\varrho} \Phi^{-1}(Z) - \sqrt{1 - \varrho} \Phi^{-1}(W)) > p)$. -/
theorem vasicekBinomialCDF_eq_prob_uniform_beta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hk : k < n)
    {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {Z W : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.uniformMeasure 0 1) P)
    (hW : HasLaw W (betaMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)) P)
    (hZW : IndepFun Z W P) :
    vasicekBinomialCDF n k p ρ =
      P.real {ω | p < stdNormCDF (√ρ * stdNormInvCDF (Z ω) - √(1 - ρ) * stdNormInvCDF (W ω))} := by
  have hW' : HasLaw (fun ω ↦ stdNormInvCDF (W ω))
      (betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1) P := by
    simp only [stdNormInvCDF_apply]
    exact hasLaw_quantile_gaussianReal_betaMeasure hW 0 1
  exact vasicekBinomialCDF_eq_prob_normal_betaNormal hk hp0 hp1 hρ0 hρ1
    (hasLaw_stdNormInvCDF_of_uniform hZ) hW'
    (by
      simpa [Function.comp_def] using
        hZW.comp measurable_stdNormInvCDF measurable_stdNormInvCDF)

/-- Joint-hypothesis non-vacuity witness for Proposition 3: for any
`k < n`, the 4-fold product space `(ℝ × ℝ) × (ℝ × ℝ)` carries independent random variables
`X ~ N(0, 1)`, `Y ~ BN(n-k, k+1, 0, 1)`, `Z ~ U(0, 1)`, and `W ~ B(n-k, k+1)` satisfying the
pairwise independence hypotheses of Proposition 3. -/
theorem exists_prop3_independent_witness {n k : ℕ} (hk : k < n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ X Y Z W : Ω → ℝ,
        HasLaw X (gaussianReal 0 1) P ∧
        HasLaw Y (betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1) P ∧
        HasLaw Z (TauCeti.Probability.uniformMeasure 0 1) P ∧
        HasLaw W (betaMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)) P ∧
        IndepFun X Y P ∧
        IndepFun Z Y P ∧
        IndepFun Z W P := by
  have ha : 0 < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hk
    linarith
  have hb : 0 < (k : ℝ) + 1 := by positivity
  let μX : Measure ℝ := gaussianReal 0 1
  let μY : Measure ℝ := betaNormalMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1) 0 1
  let μZ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let μW : Measure ℝ := betaMeasure ((n : ℝ) - (k : ℝ)) ((k : ℝ) + 1)
  have : IsProbabilityMeasure μY := isProbabilityMeasure_betaNormalMeasure ha hb 0 1
  have : IsProbabilityMeasure μW := isProbabilityMeasureBeta ha hb
  let P₁₂ : Measure (ℝ × ℝ) := μX.prod μY
  let P₃₄ : Measure (ℝ × ℝ) := μZ.prod μW
  let P : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := P₁₂.prod P₃₄
  refine ⟨(ℝ × ℝ) × (ℝ × ℝ), inferInstance, P, inferInstance,
    fun ω ↦ ω.1.1, fun ω ↦ ω.1.2, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2, ?_⟩
  have h12 : Measure.map Prod.fst P = P₁₂ := Measure.fst_prod
  have h34 : Measure.map Prod.snd P = P₃₄ := Measure.snd_prod
  have hX : HasLaw (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.1) μX P := by
    refine ⟨by fun_prop, ?_⟩
    change Measure.map (Prod.fst ∘ Prod.fst) P = μX
    rw [← Measure.map_map measurable_fst measurable_fst, h12]
    exact Measure.fst_prod
  have hY : HasLaw (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.2) μY P := by
    refine ⟨by fun_prop, ?_⟩
    change Measure.map (Prod.snd ∘ Prod.fst) P = μY
    rw [← Measure.map_map measurable_snd measurable_fst, h12]
    exact Measure.snd_prod
  have hZ : HasLaw (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1) μZ P := by
    refine ⟨by fun_prop, ?_⟩
    change Measure.map (Prod.fst ∘ Prod.snd) P = μZ
    rw [← Measure.map_map measurable_fst measurable_snd, h34]
    exact Measure.fst_prod
  have hW : HasLaw (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.2) μW P := by
    refine ⟨by fun_prop, ?_⟩
    change Measure.map (Prod.snd ∘ Prod.snd) P = μW
    rw [← Measure.map_map measurable_snd measurable_snd, h34]
    exact Measure.snd_prod
  have hXY : IndepFun (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.1)
      (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
      hX.map_eq, hY.map_eq]
    exact h12
  have hZW : IndepFun (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1)
      (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable,
      hZ.map_eq, hW.map_eq]
    exact h34
  have h21 : IndepFun (Prod.snd : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) Prod.fst P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
        measurable_snd.aemeasurable measurable_fst.aemeasurable,
      h12, h34]
    exact Measure.prod_swap
  have hZY : IndepFun (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.2.1)
      (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦ ω.1.2) P :=
    h21.comp measurable_fst measurable_snd
  exact ⟨hX, hY, hZ, hW, hXY, hZY, hZW⟩

end Papers.arxiv_2303_06148
