module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14890.RevivalRepresentations
public import PaperLib.Analysis.Fourier.Modulus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Convolution Approach to Monomial Dispersive Revival and Sharp Regularity

Formalizes Section 3.2 ("Monomial dispersion relation --- second approach") of `arXiv:2309.14890`
(`fkoqy.tex:866-976`): Definition 3.4 (`\label{QN-Pol-Def}`),
Lemma 3.5 (`\label{QN-Poly-FC}`), Definition 3.6 (`\label{Periodic Conv Def}`), periodic extension
`periodicPolyQ` and `AddCircle.circleConv` compatibility, Lemma 3.7
(`\label{II representation lemma}`), Theorem 3.8 (`\label{thm-ge-eq 2}`), sharp
$C^{N-1}(\mathbb{R})$ regularity for $N \ge 2$, and $N = 2$ step-datum counterexamples refuting
`fkoqy.tex:879, 975`.

## Source notes

1. In Lemma 3.5 (`fkoqy.tex:905, 910`, Equation `(3.21)`), the factorial denominator is printed
   as $(N - \ell)!$ instead of $(N - \ell + 2)!$ (`(M - l + 1)!` in
   `integral_pow_mul_cexp_neg_two_pi`). We prove both the concrete counterexample
   `integral_pow_mul_cexp_printed_factorial_ne` (at $N = 1, k = 1$) and the exact identity
   `periodicFourierCoeff_polyQ`.
2. In `fkoqy.tex:879, 975`, $v$ and $\mathrm{II}(t, \cdot)$ are claimed to be $C^N(\mathbb{R})$ for
   bounded-variation $g$; for $N \ge 2$ the sharp class is $C^{N-1}(\mathbb{R})$
   (`contDiff_convProfile`, `contDiff_convMonomialII`), refuted at $N = 2$, $g = \sigma$,
   $t = \pi / 2$ (`not_contDiff_two_convProfile_stepDatum`,
   `not_contDiff_two_convMonomialII_stepDatum`). All declarations use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real NNReal

local instance instFactTwoPiPosCR : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma ae_ne (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c := ae_iff.mpr (by simp)

private lemma bv_intervalIntegrable {g : ℝ → ℂ}
    (hg : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    IntervalIntegrable g volume 0 (2 * Real.pi) :=
  hg.intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])

/-! ### 1. Lemma 3.5: Fourier Coefficients and Boundary Vanishing of $Q_N$ -/

private lemma cexp_neg_two_pi_mul_int (k : ℤ) :
    Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [show -Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private lemma hasDerivAt_cexp_div (c : ℂ) (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
  simpa [mul_one, mul_div_cancel_right₀ _ hc] using
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp.div_const c

private lemma integral_cexp_neg_two_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) = 0 := by
  have hc : -Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_cexp_div _ hc x)
    (Continuous.intervalIntegrable (by fun_prop) 0 _)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [cexp_neg_two_pi_mul_int k, sub_self]

private lemma integral_pow_succ_mul_cexp_step (m : ℕ) {k : ℤ} (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..(2 * Real.pi),
        (y : ℂ) ^ (m + 1) * Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) =
      (2 * Real.pi : ℂ) ^ (m + 1) / (-Complex.I * (k : ℂ)) -
        ((m + 1 : ℕ) : ℂ) / (-Complex.I * (k : ℂ)) *
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            (y : ℂ) ^ m * Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) := by
  let c : ℂ := -Complex.I * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m) x :=
    fun x _ ↦ by simpa using (hasDerivAt_pow (m + 1) x).ofReal_comp
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ ↦ hasDerivAt_cexp_div c hc x)
    (Continuous.intervalIntegrable (by fun_prop) 0 _)
    (Continuous.intervalIntegrable (by fun_prop) 0 _)]
  rw [show (fun y : ℝ ↦ ((m + 1 : ℕ) : ℂ) * (y : ℂ) ^ m * (Complex.exp (c * (y : ℂ)) / c)) =
      fun y : ℝ ↦ (((m + 1 : ℕ) : ℂ) / c) * ((y : ℂ) ^ m * Complex.exp (c * (y : ℂ))) from
      funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, show c * ((2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) from rfl, cexp_neg_two_pi_mul_int k]
  simp only [c, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Exact integration-by-parts formula for $\int_0^{2\pi} y^M e^{-i k y}\,dy$ ($M \ge 1$,
$k \ne 0$), proving the corrected identity of `fkoqy.tex:910` with $(M - \ell + 1)!$. -/
theorem integral_pow_mul_cexp_neg_two_pi {M : ℕ} (hM : 1 ≤ M) {k : ℤ} (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..(2 * Real.pi),
        (y : ℂ) ^ M * Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) =
      2 * (Real.pi : ℂ) * (-1 : ℂ) ^ (M - 1) * (M.factorial : ℂ) /
          ((-Complex.I) ^ M * (k : ℂ) ^ M) +
        (M.factorial : ℂ) * ∑ l ∈ Finset.Ico 1 M, ((-1 : ℂ) ^ (l - 1) / (-Complex.I) ^ l) *
          ((2 * Real.pi : ℂ) ^ (M + 1 - l) / ((M - l + 1).factorial : ℂ)) *
          (1 / (k : ℂ) ^ l) := by
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  let T : ℕ → ℕ → ℂ := fun n l ↦ ((-1 : ℂ) ^ (l - 1) / (-Complex.I) ^ l) *
    ((2 * Real.pi : ℂ) ^ (n + 1 - l) / ((n - l + 1).factorial : ℂ)) * (1 / (k : ℂ) ^ l)
  change _ = 2 * (Real.pi : ℂ) * (-1 : ℂ) ^ (M - 1) * (M.factorial : ℂ) /
    ((-Complex.I) ^ M * (k : ℂ) ^ M) + (M.factorial : ℂ) * ∑ l ∈ Finset.Ico 1 M, T M l
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  induction m with
  | zero =>
      have hs := integral_pow_succ_mul_cexp_step 0 hk
      rw [show (∫ y in (0 : ℝ)..(2 * Real.pi),
          (y : ℂ) ^ 0 * Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ))) = 0 by
          simpa using integral_cexp_neg_two_pi hk, mul_zero, sub_zero] at hs
      rw [hs]; simp [T]
  | succ m ih =>
      have hfac : ((m + 2).factorial : ℂ) = ((m + 2 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hterm1 : ((m + 2).factorial : ℂ) * T (m + 2) 1 =
          (2 * Real.pi : ℂ) ^ (m + 2) / (-Complex.I * (k : ℂ)) := by
        have hne : ((m + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp only [T, Nat.sub_self, pow_zero, pow_one, show m + 2 + 1 - 1 = m + 2 by omega,
          show m + 2 - 1 + 1 = m + 2 by omega]
        field_simp [hne, Complex.I_ne_zero, hkC]
      have hsum : -(((m + 2 : ℕ) : ℂ) / (-Complex.I * (k : ℂ))) *
          (((m + 1).factorial : ℂ) * ∑ l ∈ Finset.Ico 1 (m + 1), T (m + 1) l) =
          ((m + 2).factorial : ℂ) * ∑ l ∈ Finset.Ico 1 (m + 1), T (m + 2) (l + 1) := by
        rw [neg_mul, ← mul_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib, hfac, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl
        have hl1 : (-1 : ℂ) ^ l = -((-1 : ℂ) ^ (l - 1)) := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0); simp [pow_succ]
        simp only [T, show l + 1 - 1 = l by omega,
          show m + 2 + 1 - (l + 1) = m + 1 + 1 - l by omega,
          show m + 2 - (l + 1) + 1 = m + 1 - l + 1 by omega]
        rw [hl1, pow_succ (-Complex.I) l, pow_succ (k : ℂ) l]; field_simp [Complex.I_ne_zero, hkC]
      have hlead : -(((m + 2 : ℕ) : ℂ) / (-Complex.I * (k : ℂ))) *
          (2 * (Real.pi : ℂ) * (-1 : ℂ) ^ (m + 1 - 1) * ((m + 1).factorial : ℂ) /
            ((-Complex.I) ^ (m + 1) * (k : ℂ) ^ (m + 1))) =
          2 * (Real.pi : ℂ) * (-1 : ℂ) ^ (m + 2 - 1) * ((m + 2).factorial : ℂ) /
            ((-Complex.I) ^ (m + 2) * (k : ℂ) ^ (m + 2)) := by
        rw [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, hfac,
          pow_succ (-1 : ℂ) m, pow_succ (-Complex.I) (m + 1), pow_succ (k : ℂ) (m + 1)]
        field_simp [Complex.I_ne_zero, hkC]
      rw [integral_pow_succ_mul_cexp_step (m + 1) hk, ih (by omega),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2),
        ← Finset.sum_Ico_add' (T (m + 2)) 1 (m + 1) 1, mul_add, mul_add,
        show m + 1 + 1 = m + 2 from rfl, hterm1, ← hlead, ← hsum]
      ring

/-- Concrete counterexample refuting the literal printed `(N - l)!` factorial denominator in
`fkoqy.tex:905, 910` (Equation `(3.21)`) at $N = 1, k = 1$: the printed right-hand side evaluates
to $2\pi + 4\pi^2 i$, whereas $\int_0^{2\pi} y^2 e^{-i y}\,dy = 2\pi + 2\pi^2 i$. -/
theorem integral_pow_mul_cexp_printed_factorial_ne :
    let N : ℕ := 1
    let k : ℤ := 1
    (∫ y in (0 : ℝ)..(2 * Real.pi),
        (y : ℂ) ^ (N + 1) * Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ))) ≠
      2 * (Real.pi : ℂ) * (-1 : ℂ) ^ N * ((N + 1).factorial : ℂ) /
          ((-Complex.I) ^ (N + 1) * (k : ℂ) ^ (N + 1)) +
        ((N + 1).factorial : ℂ) * ∑ l ∈ Finset.Icc 1 N, ((-1 : ℂ) ^ (l - 1) / (-Complex.I) ^ l) *
          ((2 * Real.pi : ℂ) ^ (N + 2 - l) / ((N - l).factorial : ℂ)) * (1 / (k : ℂ) ^ l) := by
  dsimp only
  have htrue := integral_pow_mul_cexp_neg_two_pi (M := 2) (by decide) (k := 1) (by decide)
  rw [htrue]
  intro heq
  rw [Finset.sum_eq_sum_Ico_succ_bot (by decide : 1 < 2), Finset.Ico_self, Finset.sum_empty,
    add_zero, Finset.Icc_self, Finset.sum_singleton] at heq
  have hsq : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
  have hinvI : (1 : ℂ) / (-Complex.I) = Complex.I := by
    field_simp [Complex.I_ne_zero]; exact Complex.I_sq.symm
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.factorial_two, Nat.factorial_zero, Nat.cast_ofNat,
    Nat.cast_one, Int.cast_one, pow_zero, pow_one, one_pow, div_one, mul_one, hsq, hinvI] at heq
  have hlhs : 2 * (Real.pi : ℂ) * (-1 : ℂ) * 2 / (-1 : ℂ) +
      2 * (Complex.I * ((2 * (Real.pi : ℂ)) ^ 2 / 2)) =
      (4 * (Real.pi : ℂ) + 4 * (Real.pi : ℂ) ^ 2 * Complex.I) := by ring
  have hrhs : 2 * (Real.pi : ℂ) * (-1 : ℂ) * 2 / (-1 : ℂ) +
      2 * (Complex.I * (2 * (Real.pi : ℂ)) ^ 2) =
      (4 * (Real.pi : ℂ) + 8 * (Real.pi : ℂ) ^ 2 * Complex.I) := by ring
  rw [hlhs, hrhs] at heq
  have him := congrArg Complex.im heq
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
  nlinarith [Real.pi_pos]

private lemma periodicFourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun x ↦ ∑ i ∈ s, f i x) k =
      ∑ i ∈ s, periodicFourierCoeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodicFourierCoeff_eq_integral]
  | @insert a s ha ih =>
      have hf' : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi) :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
          funext fun _ ↦ Finset.sum_insert ha,
        periodicFourierCoeff_add (hf a (Finset.mem_insert_self a s))
          (hfun ▸ IntervalIntegrable.sum s hf'),
        Finset.sum_insert ha, ih hf']

/-- For $N \ge 1$ and $k \ne 0$, the $2\pi$-periodic Fourier coefficient of $Q_N$ is
$\widehat{Q_N}(k) = k^{-N}$. -/
theorem periodicFourierCoeff_polyQ {N : ℕ} (hN : 1 ≤ N) {k : ℤ} (hk : k ≠ 0) :
    periodicFourierCoeff (polyQ N) k = (k : ℂ) ^ (-(N : ℤ)) := by
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      let c : ℕ → ℂ := fun l ↦
        ((-1 : ℂ) ^ ((l : ℤ) - (N : ℤ)) / (-Complex.I) ^ ((l : ℤ) - (N : ℤ))) *
          ((2 * Real.pi : ℂ) ^ (N - l) / ((N - l + 1).factorial : ℂ))
      have hsum_eq : (fun x : ℝ ↦ ∑ l ∈ Finset.Ico 1 N, c l * polyQ l x) =
          ∑ l ∈ Finset.Ico 1 N, fun x : ℝ ↦ c l * polyQ l x := by ext x; simp
      have hsum_int : IntervalIntegrable (fun x : ℝ ↦ ∑ l ∈ Finset.Ico 1 N, c l * polyQ l x)
          volume 0 (2 * Real.pi) :=
        hsum_eq ▸ IntervalIntegrable.sum _ fun l _ ↦
          (continuous_const.mul (continuous_polyQ l)).intervalIntegrable 0 _
      rw [show polyQ N = fun x : ℝ ↦
          ((-Complex.I) ^ N / ((-1 : ℂ) ^ (N - 1) * (N.factorial : ℂ))) * (x : ℂ) ^ N -
            ∑ l ∈ Finset.Ico 1 N, c l * polyQ l x from funext fun x ↦ by
          rw [polyQ_of_pos hN x]; ring,
        periodicFourierCoeff_sub ((Continuous.intervalIntegrable (by fun_prop) 0 _).const_mul _)
          hsum_int, periodicFourierCoeff_const_mul,
        periodicFourierCoeff_finset_sum (Finset.Ico 1 N) (fun l x ↦ c l * polyQ l x)
          (fun l _ ↦ (continuous_const.mul (continuous_polyQ l)).intervalIntegrable 0 _) k]
      simp_rw [periodicFourierCoeff_const_mul]
      have hsum_match : (∑ l ∈ Finset.Ico 1 N, c l * periodicFourierCoeff (polyQ l) k) =
          ((-Complex.I) ^ N / ((-1 : ℂ) ^ (N - 1) * (N.factorial : ℂ))) *
            ((1 / (2 * Real.pi : ℂ)) * ((N.factorial : ℂ) * ∑ l ∈ Finset.Ico 1 N,
              ((-1 : ℂ) ^ (l - 1) / (-Complex.I) ^ l) *
                ((2 * Real.pi : ℂ) ^ (N + 1 - l) / ((N - l + 1).factorial : ℂ)) *
                (1 / (k : ℂ) ^ l))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Ico] at hl; rw [ih l hl.2 hl.1, zpow_neg, zpow_natCast, one_div]
        have h1 : (-1 : ℂ) ^ ((l : ℤ) - (N : ℤ)) = (-1 : ℂ) ^ (l - 1) / (-1 : ℂ) ^ (N - 1) := by
          rw [show (l : ℤ) - (N : ℤ) = ((l - 1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ) by omega,
            zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
        have hI : (-Complex.I) ^ ((l : ℤ) - (N : ℤ)) = (-Complex.I) ^ l / (-Complex.I) ^ N := by
          rw [zpow_sub₀ (neg_ne_zero.mpr Complex.I_ne_zero), zpow_natCast, zpow_natCast]
        have hpi : (2 * Real.pi : ℂ) ^ (N + 1 - l) =
            (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ (N - l) := by
          rw [show N + 1 - l = (N - l) + 1 by omega, pow_succ']
        have hf1 : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((N - l + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        dsimp only [c]; rw [h1, hI, hpi]; field_simp [hpiC, hkC, Complex.I_ne_zero, hf1, hf2]
      have hmain : ((-Complex.I) ^ N / ((-1 : ℂ) ^ (N - 1) * (N.factorial : ℂ))) *
          ((1 / (2 * Real.pi : ℂ)) * (2 * (Real.pi : ℂ) * (-1 : ℂ) ^ (N - 1) *
            (N.factorial : ℂ) / ((-Complex.I) ^ N * (k : ℂ) ^ N))) = (k : ℂ) ^ (-(N : ℤ)) := by
        have hf1 : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [zpow_neg, zpow_natCast, one_div]; field_simp [hpiC, hkC, Complex.I_ne_zero, hf1]
      rw [periodicFourierCoeff_eq_integral (fun x : ℝ ↦ (x : ℂ) ^ N),
        integral_pow_mul_cexp_neg_two_pi hN hk, mul_add, mul_add, ← hsum_match, hmain]; ring

theorem polyQ_zero_at_zero (N : ℕ) : polyQ N 0 = 0 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      rcases eq_or_ne N 0 with rfl | hN0
      · exact polyQ_zero 0
      · rw [polyQ_of_pos (Nat.pos_of_ne_zero hN0) 0, Complex.ofReal_zero, zero_pow hN0,
          mul_zero, zero_div, zero_sub]
        exact neg_eq_zero.mpr <| Finset.sum_eq_zero fun l hl ↦ by
          rw [ih l (Finset.mem_Ico.mp hl).2, mul_zero]

private lemma fourierCoeffOn_two_pi_const (c : ℂ) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ c) k = if k = 0 then c else 0 := by
  rw [← periodicFourierCoeff_eq_fourierCoeffOn, periodicFourierCoeff_eq_integral,
    intervalIntegral.integral_const_mul]
  by_cases hk : k = 0
  · subst hk; have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    simp only [ite_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hpi]
  · rw [integral_cexp_neg_two_pi hk, mul_zero, mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk]

private lemma integral_sub_periodicMean {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    ∫ y in (0 : ℝ)..(2 * Real.pi), (f y - periodicMean f) = 0 := by
  have h := periodicMean_sub_periodicMean hf
  rw [periodicMean_apply, mul_eq_zero] at h
  exact h.resolve_left (one_div_ne_zero (by exact_mod_cast Real.two_pi_pos.ne'))

/-- Integral recurrence $Q_N(x) = i \int_0^x (Q_{N-1}(y) - \langle Q_{N-1} \rangle)\,dy$ on
$[0, 2\pi]$ for every $N \ge 2$. -/
theorem polyQ_eq_I_mul_integral_sub_mean {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    polyQ N x =
      Complex.I * ∫ y in (0 : ℝ)..x, (polyQ (N - 1) y - periodicMean (polyQ (N - 1))) := by
  let M : ℕ := N - 1
  let h : ℝ → ℂ := fun y ↦ Complex.I * (polyQ M y - periodicMean (polyQ M))
  let R : ℝ → ℂ := fun t ↦ ∫ y in (0 : ℝ)..t, h y
  have hh_cont : Continuous h := continuous_const.mul ((continuous_polyQ M).sub continuous_const)
  have hR_eq (t : ℝ) : R t = Complex.I * ∫ y in (0 : ℝ)..t, (polyQ M y - periodicMean (polyQ M)) :=
    intervalIntegral.integral_const_mul _ _
  have hR2pi : R (2 * Real.pi) = 0 := by
    rw [hR_eq, integral_sub_periodicMean ((continuous_polyQ M).intervalIntegrable 0 _), mul_zero]
  have hR_deriv (t : ℝ) : HasDerivAt R (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 t)
      hh_cont.stronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
  have hR_cont : Continuous R :=
    intervalIntegral.continuous_primitive (fun a b ↦ hh_cont.intervalIntegrable a b) 0
  have heq := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq Real.two_pi_pos
    ((continuous_polyQ N).sub hR_cont).continuousOn continuousOn_const fun k ↦ by
      rw [fourierCoeffOn_two_pi_const]
      split_ifs with hk
      · subst hk; rfl
      · rw [← periodicFourierCoeff_eq_fourierCoeffOn,
          show (polyQ N - R) = fun t ↦ polyQ N t - R t from rfl, periodicFourierCoeff_sub
          ((continuous_polyQ N).intervalIntegrable 0 _) (hR_cont.intervalIntegrable 0 _),
          periodicFourierCoeff_polyQ (by omega) hk, periodicFourierCoeff_eq_fourierCoeffOn,
          fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk (fun t _ ↦ hR_deriv t)
            (hh_cont.intervalIntegrable 0 _), hR2pi, show R 0 = 0 by simp [R]]
        have hfc_h : fourierCoeffOn Real.two_pi_pos h k = Complex.I * (k : ℂ) ^ (-(M : ℤ)) := by
          rw [← periodicFourierCoeff_eq_fourierCoeffOn,
            show h = fun y ↦ Complex.I * (polyQ M y - periodicMean (polyQ M)) from rfl,
            periodicFourierCoeff_const_mul,
            periodicFourierCoeff_sub ((continuous_polyQ M).intervalIntegrable 0 _)
              intervalIntegrable_const, periodicFourierCoeff_polyQ (by omega) hk,
            periodicFourierCoeff_eq_fourierCoeffOn, fourierCoeffOn_two_pi_const,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk, sub_zero]
        have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have hz : (k : ℂ) ^ (-(N : ℤ)) = (k : ℂ)⁻¹ * (k : ℂ) ^ (-(M : ℤ)) := by
          rw [show (N : ℤ) = (M : ℤ) + 1 by omega, neg_add, zpow_add₀ hkC, zpow_neg_one]; ring
        rw [hfc_h, hz]; simp only [sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hpiC, hkC, Complex.I_ne_zero]; ring
  have hc0 : fourierCoeffOn Real.two_pi_pos (polyQ N - R) 0 = 0 := by
    simpa [polyQ_zero_at_zero N, show R 0 = 0 by simp [R]] using
      (heq (Set.left_mem_Icc.mpr Real.two_pi_pos.le)).symm
  have hdx := heq hx
  rw [hc0] at hdx
  exact (sub_eq_zero.mp hdx).trans (hR_eq x)

/-- Endpoint vanishing $Q_N(0) = Q_N(2\pi) = 0$ for every $N \ge 2$. -/
theorem polyQ_zero_at_zero_and_two_pi {N : ℕ} (hN : 2 ≤ N) :
    polyQ N 0 = 0 ∧ polyQ N (2 * Real.pi) = 0 :=
  ⟨polyQ_zero_at_zero N, by
    rw [polyQ_eq_I_mul_integral_sub_mean hN (Set.right_mem_Icc.mpr Real.two_pi_pos.le),
      integral_sub_periodicMean ((continuous_polyQ (N - 1)).intervalIntegrable 0 _), mul_zero]⟩

/-! ### 2. Periodic Extension `periodicPolyQ`, Circle Lift, and Convolution Compatibility -/

/-- $2\pi$-periodic extension of `polyQ N` from $[0, 2\pi)$ to $\mathbb{R}$. -/
def periodicPolyQ (N : ℕ) (x : ℝ) : ℂ :=
  polyQ N (x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ))

theorem periodicPolyQ_def :
    periodicPolyQ = fun (N : ℕ) (x : ℝ) ↦
      polyQ N (x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ)) := by rfl

@[simp]
theorem periodicPolyQ_apply (N : ℕ) (x : ℝ) :
    periodicPolyQ N x = polyQ N (x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ)) := by rfl

private lemma sub_floor_div_two_pi_mem_Ico (x : ℝ) :
    x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ) ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨by linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))],
   by linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))]⟩

theorem periodic_periodicPolyQ (N : ℕ) : Function.Periodic (periodicPolyQ N) (2 * Real.pi) := by
  intro x; simp only [periodicPolyQ_apply]
  have hdiv : (x + 2 * Real.pi) / (2 * Real.pi) = x / (2 * Real.pi) + 1 := by
    field_simp [Real.two_pi_pos.ne']
  rw [hdiv, Int.floor_add_one]; push_cast; ring_nf

theorem periodicPolyQ_eq_polyQ_of_mem_Ico (N : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * Real.pi)) :
    periodicPolyQ N x = polyQ N x := by
  have hfl : ⌊x / (2 * Real.pi)⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using div_nonneg hx.1 Real.two_pi_pos.le,
     by simpa using (div_lt_one Real.two_pi_pos).mpr hx.2⟩
  rw [periodicPolyQ_apply, hfl]; simp

theorem periodicPolyQ_eq_polyQ_of_mem_Icc {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) : periodicPolyQ N x = polyQ N x := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact periodicPolyQ_eq_polyQ_of_mem_Ico N ⟨hx.1, hlt⟩
  · have hper := periodic_periodicPolyQ N 0
    rw [zero_add] at hper
    rw [hper, periodicPolyQ_eq_polyQ_of_mem_Ico N ⟨le_rfl, Real.two_pi_pos⟩,
      (polyQ_zero_at_zero_and_two_pi hN).1, (polyQ_zero_at_zero_and_two_pi hN).2]

private lemma periodicPolyQ_ae_eq_polyQ (N : ℕ) :
    periodicPolyQ N =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] polyQ N :=
  (ae_restrict_iff' measurableSet_Ioc).mpr
    ((ae_ne (2 * Real.pi)).mono fun _ hx hmem ↦
      periodicPolyQ_eq_polyQ_of_mem_Ico N ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hx⟩)

theorem periodicFourierCoeff_periodicPolyQ {N : ℕ} (hN : 1 ≤ N) {k : ℤ} (hk : k ≠ 0) :
    periodicFourierCoeff (periodicPolyQ N) k = (k : ℂ) ^ (-(N : ℤ)) := by
  rw [periodicFourierCoeff_congr_ae (periodicPolyQ_ae_eq_polyQ N), periodicFourierCoeff_polyQ hN hk]

/-- For $N \ge 2$, `periodicPolyQ N` is globally Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_periodicPolyQ {N : ℕ} (hN : 2 ≤ N) :
    ∃ K : ℝ≥0, LipschitzWith K (periodicPolyQ N) := by
  let h0 : ℝ → ℂ := fun y ↦ Complex.I * (polyQ (N - 1) y - periodicMean (polyQ (N - 1)))
  have hcont0 : Continuous h0 :=
    continuous_const.mul ((continuous_polyQ (N - 1)).sub continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont0.continuousOn
  let K : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hIcc {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi)) (hb : b ∈ Set.Icc 0 (2 * Real.pi)) :
      ‖polyQ N a - polyQ N b‖ ≤ (K : ℝ) * |a - b| := by
    have hdiff : polyQ N a - polyQ N b = ∫ y in b..a, h0 y := by
      rw [polyQ_eq_I_mul_integral_sub_mean hN ha, polyQ_eq_I_mul_integral_sub_mean hN hb,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_interval_sub_left
        (hcont0.intervalIntegrable 0 a) (hcont0.intervalIntegrable 0 b)
    rw [hdiff]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      (hM y (Set.uIcc_subset_Icc hb ha (Set.uIoc_subset_uIcc hy))).trans (le_max_left M 0)
  have hbd (x : ℝ) : ‖periodicPolyQ N x‖ ≤ (K : ℝ) * (2 * Real.pi) := by
    have hr := sub_floor_div_two_pi_mem_Ico x
    simpa [periodicPolyQ_apply, polyQ_zero_at_zero N] using
      (hIcc ⟨hr.1, hr.2.le⟩ ⟨le_rfl, Real.two_pi_pos.le⟩).trans
        (mul_le_mul_of_nonneg_left
          (by rw [sub_zero, abs_of_nonneg hr.1]; exact hr.2.le) K.2)
  have hle {a b : ℝ} (hab : a ≤ b) :
      ‖periodicPolyQ N a - periodicPolyQ N b‖ ≤ (2 * (K : ℝ)) * |a - b| := by
    by_cases hgap : 2 * Real.pi ≤ b - a
    · calc
        ‖periodicPolyQ N a - periodicPolyQ N b‖
            ≤ ‖periodicPolyQ N a‖ + ‖periodicPolyQ N b‖ := norm_sub_le _ _
        _ ≤ (K : ℝ) * (2 * Real.pi) + (K : ℝ) * (2 * Real.pi) := add_le_add (hbd a) (hbd b)
        _ = 2 * ((K : ℝ) * (2 * Real.pi)) := by ring
        _ ≤ 2 * ((K : ℝ) * (b - a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap K.2) (by norm_num)
        _ = (2 * (K : ℝ)) * |a - b| := by rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · push Not at hgap
      let m : ℤ := ⌊a / (2 * Real.pi)⌋
      let a' : ℝ := a - 2 * Real.pi * (m : ℝ)
      let b' : ℝ := b - 2 * Real.pi * (m : ℝ)
      have ha' := sub_floor_div_two_pi_mem_Ico a
      have ha_eq : periodicPolyQ N a = polyQ N a' := by simp [periodicPolyQ_apply, a', m]
      have hper_b : periodicPolyQ N b = periodicPolyQ N b' := by
        have hba' : b = b' + m • (2 * Real.pi) := by dsimp [b']; rw [zsmul_eq_mul]; ring
        conv_lhs => rw [hba', (periodic_periodicPolyQ N).zsmul]
      by_cases hb' : b' < 2 * Real.pi
      · have h1 := hIcc ⟨ha'.1, ha'.2.le⟩ ⟨by linarith [ha'.1, hab], hb'.le⟩
        have hb'_eq : periodicPolyQ N b' = polyQ N b' :=
          periodicPolyQ_eq_polyQ_of_mem_Ico N ⟨by linarith [ha'.1, hab], hb'⟩
        rw [ha_eq, hper_b, hb'_eq]
        refine h1.trans ?_
        rw [show |a' - b'| = |a - b| by dsimp [a', b']; ring_nf]
        have hnn : 0 ≤ (K : ℝ) * |a - b| := mul_nonneg K.2 (abs_nonneg _)
        linarith
      · push Not at hb'
        let b'' : ℝ := b' - 2 * Real.pi
        have hb''_mem : b'' ∈ Set.Ico 0 (2 * Real.pi) :=
          ⟨by linarith, by dsimp [b'', b', a']; linarith [ha'.2, hgap]⟩
        have hb''_eq : periodicPolyQ N b' = polyQ N b'' := by
          have := periodic_periodicPolyQ N b''
          rw [show b'' + 2 * Real.pi = b' by dsimp [b'']; ring] at this
          rw [this, periodicPolyQ_eq_polyQ_of_mem_Ico N hb''_mem]
        have h1 := hIcc ⟨ha'.1, ha'.2.le⟩ ⟨Real.two_pi_pos.le, le_rfl⟩
        have h2 := hIcc ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨hb''_mem.1, hb''_mem.2.le⟩
        rw [(polyQ_zero_at_zero_and_two_pi hN).2] at h1; rw [polyQ_zero_at_zero N] at h2
        rw [ha_eq, hper_b, hb''_eq]
        calc
          ‖polyQ N a' - polyQ N b''‖ ≤ ‖polyQ N a' - 0‖ + ‖0 - polyQ N b''‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (K : ℝ) * |a' - 2 * Real.pi| + (K : ℝ) * |0 - b''| := add_le_add h1 h2
          _ = (K : ℝ) * (b - a) := by
              rw [abs_of_nonpos (by linarith [ha'.2]), abs_of_nonpos (by linarith [hb''_mem.1])]
              dsimp [a', b', b'']; ring
          _ ≤ (2 * (K : ℝ)) * |a - b| := by
              rw [abs_of_nonpos (sub_nonpos.mpr hab)]
              have hnn : 0 ≤ (K : ℝ) * (b - a) := mul_nonneg K.2 (sub_nonneg.mpr hab)
              linarith
  refine ⟨2 * K, lipschitzWith_iff_norm_sub_le.mpr fun a b ↦ ?_⟩
  rcases le_total a b with hab | hba
  · simpa [Real.norm_eq_abs] using hle hab
  · simpa [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] using hle hba

theorem continuous_periodicPolyQ {N : ℕ} (hN : 2 ≤ N) : Continuous (periodicPolyQ N) :=
  (lipschitzWith_periodicPolyQ hN).choose_spec.continuous

theorem boundedVariationOn_periodicPolyQ {N : ℕ} (hN : 2 ≤ N) :
    BoundedVariationOn (periodicPolyQ N) (Set.Icc 0 (2 * Real.pi)) :=
  (lipschitzWith_periodicPolyQ hN).choose_spec.comp_boundedVariationOn
    (BoundedVariationOn.id_Icc 0 (2 * Real.pi))

/-- Lift a function $f : \mathbb{R} \to \mathbb{C}$ to `AddCircle (2 * π)` via $[0, 2\pi)$. -/
def liftAddCircle (f : ℝ → ℂ) : AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIco (2 * Real.pi) 0 f

theorem liftAddCircle_def :
    liftAddCircle = fun (f : ℝ → ℂ) ↦ AddCircle.liftIco (2 * Real.pi) 0 f := by rfl

@[simp]
theorem liftAddCircle_apply (f : ℝ → ℂ) (z : AddCircle (2 * Real.pi)) :
    liftAddCircle f z = AddCircle.liftIco (2 * Real.pi) 0 f z := by rfl

theorem liftAddCircle_coe_of_mem_Ico (f : ℝ → ℂ) {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * Real.pi)) :
    liftAddCircle f (x : AddCircle (2 * Real.pi)) = f x :=
  AddCircle.liftIco_zero_coe_apply (by simpa using hx)

theorem liftAddCircle_coe_of_periodic {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (x : ℝ) : liftAddCircle f (x : AddCircle (2 * Real.pi)) = f x := by
  let y : ℝ := x - 2 * Real.pi * (⌊x / (2 * Real.pi)⌋ : ℝ)
  have hxy : x = y + ⌊x / (2 * Real.pi)⌋ • (2 * Real.pi) := by dsimp [y]; rw [zsmul_eq_mul]; ring
  have hper_coe : Function.Periodic (fun t : ℝ ↦ (t : AddCircle (2 * Real.pi))) (2 * Real.pi) :=
    AddCircle.coe_add_period (2 * Real.pi)
  have hcoe : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) := by
    conv_lhs => rw [hxy]; exact hper_coe.zsmul _ y
  rw [hcoe, liftAddCircle_coe_of_mem_Ico f (sub_floor_div_two_pi_mem_Ico x)]
  conv_rhs => rw [hxy, hper.zsmul]

theorem fourierCoeff_liftAddCircle (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeff (liftAddCircle f) k = periodicFourierCoeff f k := by
  rw [liftAddCircle_def, fourierCoeff_liftIco_eq, periodicFourierCoeff_eq_integral,
    fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, smul_eq_mul, one_div, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, mul_comm]; congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]; ring

theorem integrable_liftAddCircle_of_intervalIntegrable {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    Integrable (liftAddCircle f) AddCircle.haarAddCircle := by
  have hioc : IntegrableOn f (Set.Ioc 0 (0 + 2 * Real.pi)) volume := by
    simpa only [zero_add] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hf
  have hmem : MemLp (AddCircle.liftIoc (2 * Real.pi) 0 f) 1 volume :=
    (memLp_one_iff_integrable.mpr hioc).memLp_liftIoc
  have hint_haar : Integrable (AddCircle.liftIoc (2 * Real.pi) 0 f) AddCircle.haarAddCircle :=
    (integrable_smul_measure (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top).mp
      (AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi) ▸ memLp_one_iff_integrable.mp hmem)
  have h0 : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) {0} = 0 := by
    have hv : (volume : Measure (AddCircle (2 * Real.pi))) {0} = 0 := by
      rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, mul_eq_zero] at hv
    exact hv.resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  refine hint_haar.congr (ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_) h0))
  by_contra hz0; exact hz (AddCircle.liftIoc_eq_liftIco_of_ne (by simpa using hz0))

/-- `periodicConv f g` is $2\pi$-periodic whenever `f` is $2\pi$-periodic. -/
theorem periodic_periodicConv {f : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi)) (g : ℝ → ℂ) :
    Function.Periodic (periodicConv f g) (2 * Real.pi) := fun x ↦ by
  simp only [periodicConv_apply]; congr 2; ext y
  rw [show x + 2 * Real.pi - y = x - y + 2 * Real.pi by ring, hf (x - y)]

/-- **Compatibility with `AddCircle.circleConv`**: `periodicConv f g x` agrees with
`AddCircle.circleConv (liftAddCircle f) (liftAddCircle g) ↑x`. -/
theorem periodicConv_eq_circleConv {f g : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi))
    (hg : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    periodicConv f g x =
      AddCircle.circleConv (liftAddCircle f) (liftAddCircle g) (x : AddCircle (2 * Real.pi)) := by
  rw [AddCircle.circleConv_eq_swap, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add,
    Complex.real_smul, Complex.ofReal_inv, periodicConv_apply]
  have hint : (∫ y in (0 : ℝ)..(2 * Real.pi),
        liftAddCircle f ((x : AddCircle (2 * Real.pi)) - (y : AddCircle (2 * Real.pi))) •
          liftAddCircle g (y : AddCircle (2 * Real.pi))) =
      ∫ y in (0 : ℝ)..(2 * Real.pi), f (x - y) * g y :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [← AddCircle.coe_sub, liftAddCircle_coe_of_periodic hf, liftAddCircle_coe_of_periodic hg,
        smul_eq_mul]
  rw [hint]; simp only [one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Fourier multiplicativity $\widehat{f * g}(k) = \widehat{f}(k)\widehat{g}(k)$ (`fkoqy.tex:932`).
-/
theorem periodicFourierCoeff_periodicConv {f g : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi))
    (hg_int : IntervalIntegrable g volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (periodicConv f g) k =
      periodicFourierCoeff f k * periodicFourierCoeff g k := by
  let F : AddCircle (2 * Real.pi) → ℂ := AddCircle.circleConv (liftAddCircle f) (liftAddCircle g)
  have hfun : periodicConv f g = fun x : ℝ ↦ F (x : AddCircle (2 * Real.pi)) :=
    funext fun x ↦ periodicConv_eq_circleConv hf_per hg_per x
  have hlift : liftAddCircle (fun x : ℝ ↦ F (x : AddCircle (2 * Real.pi))) = F := by
    ext z; obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico (p := 2 * Real.pi) z
    exact AddCircle.liftIco_zero_coe_apply (by simpa using hy)
  rw [hfun, ← fourierCoeff_liftAddCircle, hlift,
    AddCircle.fourierCoeff_circleConv_mul (integrable_liftAddCircle_of_intervalIntegrable hf_int)
      (integrable_liftAddCircle_of_intervalIntegrable hg_int) k,
    fourierCoeff_liftAddCircle, fourierCoeff_liftAddCircle]

theorem continuous_periodicConv {f g : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) (hg_cont : Continuous g) :
    Continuous (periodicConv f g) := by
  rw [show periodicConv f g = fun x : ℝ ↦ AddCircle.circleConv (liftAddCircle f) (liftAddCircle g)
      (x : AddCircle (2 * Real.pi)) from funext fun x ↦ periodicConv_eq_circleConv hf_per hg_per x]
  exact (AddCircle.continuous_circleConv_right
    (integrable_liftAddCircle_of_intervalIntegrable hf_int)
    (AddCircle.liftIco_zero_continuous (by simpa using (hg_per 0).symm)
      hg_cont.continuousOn)).comp (AddCircle.continuous_mk' (2 * Real.pi))

/-- For $N \ge 2$, `periodicConv f (periodicPolyQ N)` has bounded variation on $[0, 2\pi]$. -/
theorem boundedVariationOn_periodicConv_periodicPolyQ {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_int : IntervalIntegrable f volume 0 (2 * Real.pi)) :
    BoundedVariationOn (periodicConv f (periodicPolyQ N)) (Set.Icc 0 (2 * Real.pi)) := by
  obtain ⟨K, hK⟩ := lipschitzWith_periodicPolyQ hN
  have hcomm (x : ℝ) : periodicConv f (periodicPolyQ N) x = periodicConv (periodicPolyQ N) f x := by
    rw [periodicConv_eq_circleConv hf_per (periodic_periodicPolyQ N), AddCircle.circleConv_comm,
      ← periodicConv_eq_circleConv (periodic_periodicPolyQ N) hf_per]
  let L : ℝ := (1 / (2 * Real.pi)) * ((K : ℝ) * ∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖)
  have hL_nn : 0 ≤ L := by
    have : 0 ≤ ∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun y _ ↦ norm_nonneg _
    positivity
  let Lnn : ℝ≥0 := ⟨L, hL_nn⟩
  have hlip : LipschitzWith Lnn (periodicConv f (periodicPolyQ N)) := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun x₁ x₂ ↦ ?_
    have hi (z : ℝ) :
        IntervalIntegrable (fun y ↦ periodicPolyQ N (z - y) * f y) volume 0 (2 * Real.pi) :=
      hf_int.continuousOn_mul ((continuous_periodicPolyQ hN).comp
        (continuous_const.sub continuous_id)).continuousOn
    rw [hcomm x₁, hcomm x₂, periodicConv_apply, periodicConv_apply, ← mul_sub,
      ← intervalIntegral.integral_sub (hi x₁) (hi x₂)]
    have hbound : ‖∫ y in (0 : ℝ)..(2 * Real.pi),
        (periodicPolyQ N (x₁ - y) * f y - periodicPolyQ N (x₂ - y) * f y)‖ ≤
        (K : ℝ) * ‖x₁ - x₂‖ * ∫ y in (0 : ℝ)..(2 * Real.pi), ‖f y‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
        (intervalIntegral.integral_mono Real.two_pi_pos.le ((hi x₁).sub (hi x₂)).norm
          (hf_int.norm.const_mul _) fun y ↦ ?_)
      rw [← sub_mul, norm_mul]
      have hlip_y := lipschitzWith_iff_norm_sub_le.mp hK (x₁ - y) (x₂ - y)
      rw [show (x₁ - y) - (x₂ - y) = x₁ - x₂ by ring] at hlip_y
      exact mul_le_mul_of_nonneg_right hlip_y (norm_nonneg _)
    have hnorm_fac : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by norm_cast; simp
    rw [norm_mul, hnorm_fac]
    have hcoe : (Lnn : ℝ) = L := rfl
    exact (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / (2 * Real.pi))).trans_eq
      (by rw [hcoe]; dsimp only [L]; ring)
  exact hlip.comp_boundedVariationOn (BoundedVariationOn.id_Icc 0 (2 * Real.pi))

/-! ### 3. Convolution Representation and Rational-Time Revival -/

/-- Auxiliary convolution profile $v(x) = ((g - \langle g \rangle) * Q_N)(x)$. -/
def convProfile (g : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  periodicConv (fun y ↦ g y - periodicMean g) (periodicPolyQ N) x

theorem convProfile_def :
    convProfile = fun (g : ℝ → ℂ) (N : ℕ) (x : ℝ) ↦
      periodicConv (fun y ↦ g y - periodicMean g) (periodicPolyQ N) x := by rfl

@[simp]
theorem convProfile_apply (g : ℝ → ℂ) (N : ℕ) (x : ℝ) :
    convProfile g N x = periodicConv (fun y ↦ g y - periodicMean g) (periodicPolyQ N) x := by rfl

theorem periodic_convProfile (g : ℝ → ℂ) (N : ℕ) (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (convProfile g N) (2 * Real.pi) :=
  periodic_periodicConv (fun y ↦ by simp [hg y]) (periodicPolyQ N)

theorem continuous_convProfile {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    Continuous (convProfile g N) :=
  continuous_periodicConv (fun y ↦ by simp [hg_per y]) (periodic_periodicPolyQ N)
    ((bv_intervalIntegrable hg_bv).sub intervalIntegrable_const) (continuous_periodicPolyQ hN)

theorem boundedVariationOn_convProfile {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    BoundedVariationOn (convProfile g N) (Set.Icc 0 (2 * Real.pi)) :=
  boundedVariationOn_periodicConv_periodicPolyQ hN (fun y ↦ by simp [hg_per y])
    ((bv_intervalIntegrable hg_bv).sub intervalIntegrable_const)

/-- Fourier coefficients of `convProfile g N`: $\widehat{v}(0) = 0$ and
$\widehat{v}(k) = \widehat{g}(k) / k^N$ for $k \ne 0$. -/
theorem periodicFourierCoeff_convProfile {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_int : IntervalIntegrable g volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (convProfile g N) k =
      if k = 0 then 0 else periodicFourierCoeff g k / (k : ℂ) ^ N := by
  have hQ_int : IntervalIntegrable (periodicPolyQ N) volume 0 (2 * Real.pi) :=
    ((continuous_polyQ N).intervalIntegrable 0 _).congr_ae
      ((Set.uIoc_of_le Real.two_pi_pos.le).symm ▸ (periodicPolyQ_ae_eq_polyQ N).symm)
  have hfn : convProfile g N = periodicConv (fun y ↦ g y - periodicMean g) (periodicPolyQ N) := rfl
  rw [hfn, periodicFourierCoeff_periodicConv (fun y ↦ by simp [hg_per y])
    (periodic_periodicPolyQ N) (hg_int.sub intervalIntegrable_const) hQ_int k]
  by_cases hk : k = 0
  · subst hk; simp [periodicFourierCoeff_zero_eq_periodicMean, periodicMean_sub_periodicMean hg_int]
  · have hconst : periodicFourierCoeff (fun _ : ℝ ↦ periodicMean g) k = 0 := by
      rw [periodicFourierCoeff_eq_fourierCoeffOn, fourierCoeffOn_two_pi_const,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      periodicFourierCoeff_sub hg_int intervalIntegrable_const, hconst, sub_zero,
      periodicFourierCoeff_periodicPolyQ hN hk, zpow_neg, zpow_natCast, ← div_eq_mul_inv]

/-- The sine-dispersive Fourier series $\mathrm{II}(t, x)$ for nonzero-mean velocity $g$. -/
def convMonomialII (N : ℕ) (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 then 0 else
    (periodicFourierCoeff g k / (k : ℂ) ^ N) *
      (Real.sin ((k : ℝ) ^ N * t) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem convMonomialII_def :
    convMonomialII = fun (N : ℕ) (g : ℝ → ℂ) (t x : ℝ) ↦
      ∑' k : ℤ, if k = 0 then 0 else
        (periodicFourierCoeff g k / (k : ℂ) ^ N) *
          (Real.sin ((k : ℝ) ^ N * t) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

@[simp]
theorem convMonomialII_apply (N : ℕ) (g : ℝ → ℂ) (t x : ℝ) :
    convMonomialII N g t x =
      ∑' k : ℤ, if k = 0 then 0 else
        (periodicFourierCoeff g k / (k : ℂ) ^ N) *
          (Real.sin ((k : ℝ) ^ N * t) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rfl

private lemma conv_norm_periodicFourierCoeff_le {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) {k : ℤ} (hk : k ≠ 0) :
    ‖periodicFourierCoeff g k‖ ≤
      ((eVariationOn g (Set.Icc 0 (2 * Real.pi))).toReal / (2 * Real.pi)) / |(k : ℝ)| := by
  rw [periodicFourierCoeff_eq_fourierCoeffOn]
  exact (MeasureTheory.norm_fourierCoeffOn_le_of_boundedVariationOn_of_eq_endpoints
    Real.two_pi_pos hg_bv (by simpa using hg_per 0) hk).trans_eq (by ring)

private lemma conv_summable_int_inv_sq (C : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else C / |(k : ℝ)| ^ 2) := by
  refine Summable.of_norm_bounded ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left |C|)
    fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_div, sq_abs,
      abs_of_nonneg (sq_nonneg (k : ℝ)), mul_one_div, le_rfl]

private lemma norm_cexp_I_mul_int (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Unconditional summability of `convMonomialII N g t x` for $N \ge 1$ and periodic BV `g`. -/
theorem summable_convMonomialII {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      (periodicFourierCoeff g k / (k : ℂ) ^ N) *
        (Real.sin ((k : ℝ) ^ N * t) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  let C : ℝ := (eVariationOn g (Set.Icc 0 (2 * Real.pi))).toReal / (2 * Real.pi)
  have hC : 0 ≤ C := by positivity
  refine Summable.of_norm_bounded (conv_summable_int_inv_sq C) fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_mul_int,
      mul_one, norm_pow, Complex.norm_intCast]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    calc
      ‖periodicFourierCoeff g k‖ / |(k : ℝ)| ^ N * |Real.sin ((k : ℝ) ^ N * t)|
          ≤ (C / |(k : ℝ)|) / |(k : ℝ)| ^ N * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right
              (conv_norm_periodicFourierCoeff_le hg_per hg_bv hk) (by positivity))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = C / |(k : ℝ)| ^ (N + 1) := by rw [mul_one, div_div, ← pow_succ']
      _ ≤ C / |(k : ℝ)| ^ 2 :=
            div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ hk1 (by omega))

/-- Unconditional convolution Fourier representation
$\mathrm{II}(t, x) = \sum_{k \in \mathbb{Z}} \widehat{v}(k) \sin(k^N t) e^{i k x}$ for $N \ge 2$. -/
theorem lemma_II_representation {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    convMonomialII N g t x =
      ∑' k : ℤ, periodicFourierCoeff (convProfile g N) k *
        (Real.sin ((k : ℝ) ^ N * t) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  refine tsum_congr fun k ↦ ?_
  rw [periodicFourierCoeff_convProfile (by omega) hg_per (bv_intervalIntegrable hg_bv) k]
  split_ifs <;> simp

theorem hasSymmFourierSum_convMonomialII {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    HasSymmFourierSum
      (fun k : ℤ ↦ periodicFourierCoeff (convProfile g N) k * (Real.sin ((k : ℝ) ^ N * t) : ℂ))
      x (convMonomialII N g t x) := by
  have hsum : Summable (fun k : ℤ ↦ periodicFourierCoeff (convProfile g N) k *
      (Real.sin ((k : ℝ) ^ N * t) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) :=
    (summable_convMonomialII (by omega : 1 ≤ N) hg_per hg_bv t x).congr fun k ↦ by
      rw [periodicFourierCoeff_convProfile (by omega : 1 ≤ N) hg_per
        (bv_intervalIntegrable hg_bv) k]
      split_ifs <;> simp
  rw [lemma_II_representation hN hg_per hg_bv t x]
  exact HasSum.hasSymmFourierSum hsum.hasSum

/-- Rational-time revival representation of $\mathrm{II}(t^*, x)$ via `convProfile g N`. -/
theorem convMonomialII_rational_time {N : ℕ} (hN : 2 ≤ N) (p : ℤ) {q : ℕ} (hq : 0 < q)
    {g : ℝ → ℂ} (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    convMonomialII N g (Real.pi * (p : ℝ) / (q : ℝ)) x =
      ∑ j ∈ Finset.range (2 * q),
        sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) p q j *
          convProfile g N (x - Real.pi * (j : ℝ) / (q : ℝ)) := by
  have h2 := lemma_revival_representations_sin_of_continuousAt (isIntegralPolynomial_X_pow N) p hq
    (periodic_convProfile g N hg_per) (boundedVariationOn_convProfile hN hg_per hg_bv) (x := x)
    (fun j _ ↦ (continuous_convProfile hN hg_per hg_bv).continuousAt)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h2
  exact (hasSymmFourierSum_convMonomialII hN hg_per hg_bv _ x).unique h2

private lemma hasSymmFourierSum_congr {c₁ c₂ : ℤ → ℂ} {x : ℝ} {S : ℂ}
    (h : ∀ k, c₁ k = c₂ k) (hs : HasSymmFourierSum c₁ x S) : HasSymmFourierSum c₂ x S := by
  rw [hasSymmFourierSum_iff] at hs ⊢
  refine hs.congr fun M ↦ ?_
  simp only [symmFourierPartialSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]

/-- Convolution revival representation at rational time $t^* = \pi p / q$. -/
theorem thm_ge_eq_two {N : ℕ} (hN : 2 ≤ N) (p : ℤ) {q : ℕ} (hq : 0 < q) {f g : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_bv : BoundedVariationOn f (Set.Icc 0 (2 * Real.pi)))
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    let tStar : ℝ := Real.pi * (p : ℝ) / (q : ℝ)
    let uI : ℂ := ∑ j ∈ Finset.range (2 * q),
      cosRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) p q j *
        dirichletMidpoint f (x - Real.pi * (j : ℝ) / (q : ℝ))
    let uII : ℂ := ∑ j ∈ Finset.range (2 * q),
      sinRevivalCoeff ((Polynomial.X : Polynomial ℝ) ^ N) p q j *
        convProfile g N (x - Real.pi * (j : ℝ) / (q : ℝ))
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k * (Real.cos ((k : ℝ) ^ N * tStar) : ℂ)) x uI ∧
    convMonomialII N g tStar x = uII ∧
    HasSymmFourierSum
      (fun k : ℤ ↦
        periodicFourierCoeff f k * (Real.cos ((k : ℝ) ^ N * tStar) : ℂ) +
          (if k = 0 then periodicMean g * (tStar : ℂ)
           else (periodicFourierCoeff g k / (k : ℂ) ^ N) *
             (Real.sin ((k : ℝ) ^ N * tStar) : ℂ)))
      x (uI + periodicMean g * (tStar : ℂ) + uII) := by
  intro tStar uI uII
  have hcos : HasSymmFourierSum
      (fun k : ℤ ↦ periodicFourierCoeff f k * (Real.cos ((k : ℝ) ^ N * tStar) : ℂ)) x uI := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
      lemma_revival_representations_cos (isIntegralPolynomial_X_pow N) p hq hf_per hf_bv x
  have hii := convMonomialII_rational_time hN p hq hg_per hg_bv x
  have hmean : HasSymmFourierSum (fun k : ℤ ↦ if k = 0 then periodicMean g * (tStar : ℂ) else 0)
      x (periodicMean g * (tStar : ℂ)) :=
    (hasSymmFourierSum_iff _ _ _).mpr <| tendsto_const_nhds.congr' <|
      eventually_atTop.mpr ⟨0, fun M _ ↦ by
        simp only [symmFourierPartialSum_apply]
        rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk])
          (fun h0 ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0)]
        simp⟩
  have hsin : HasSymmFourierSum
      (fun k : ℤ ↦ if k = 0 then 0
        else (periodicFourierCoeff g k / (k : ℂ) ^ N) * (Real.sin ((k : ℝ) ^ N * tStar) : ℂ))
      x uII := by
    refine hasSymmFourierSum_congr (fun k ↦ ?_)
      (hii ▸ hasSymmFourierSum_convMonomialII hN hg_per hg_bv tStar x)
    rw [periodicFourierCoeff_convProfile (by omega : 1 ≤ N) hg_per (bv_intervalIntegrable hg_bv) k]
    split_ifs <;> simp
  refine ⟨hcos, hii, ?_⟩
  rw [add_assoc]
  exact hasSymmFourierSum_congr (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
    (hcos.add (hmean.add hsin))

/-! ### 4. Sharp $C^{N-1}(\mathbb{R})$ Regularity and Disproof of $C^N(\mathbb{R})$ Regularity -/

private lemma contDiff_cexp_mul (k : ℤ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) :=
  (ContDiff.mul contDiff_const Complex.ofRealCLM.contDiff).cexp

private lemma iteratedDeriv_cexp_mul (k : ℤ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) x =
      (Complex.I * (k : ℂ)) ^ n * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have hderiv : deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
        ext t
        have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ))
            (Complex.I * (k : ℂ)) t := by
          simpa [mul_one] using
            (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
        simpa [mul_comm] using hd.cexp.deriv
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul _ (contDiff_cexp_mul k _).contDiffAt,
        ih, pow_succ']; ring

private lemma norm_periodicFourierCoeff_div_pow_le {N : ℕ} {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) {k : ℤ} (hk : k ≠ 0) :
    ‖periodicFourierCoeff g k‖ / |(k : ℝ)| ^ N ≤
      ((eVariationOn g (Set.Icc 0 (2 * Real.pi))).toReal / (2 * Real.pi)) /
        |(k : ℝ)| ^ (N + 1) :=
  (div_le_div_of_nonneg_right (conv_norm_periodicFourierCoeff_le hg_per hg_bv hk)
    (by positivity)).trans_eq (by rw [div_div, ← pow_succ'])

private lemma contDiff_fourierSeries {N : ℕ} (hN : 2 ≤ N) {c : ℤ → ℂ} (C : ℝ)
    (hc0 : c 0 = 0) (hc : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ C / |(k : ℝ)| ^ (N + 1)) :
    ContDiff ℝ (N - 1)
      (fun x : ℝ ↦ ∑' k : ℤ, c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  change ContDiff ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
    (fun x : ℝ ↦ ∑' k : ℤ, c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
  let v : ℕ → ℤ → ℝ := fun _ k ↦ if k = 0 then 0 else max C 0 / |(k : ℝ)| ^ 2
  refine contDiff_tsum (N := ((m + 1 : ℕ) : ℕ∞)) (v := v)
    (fun k ↦ ContDiff.mul contDiff_const (contDiff_cexp_mul k _))
    (fun r _ ↦ conv_summable_int_inv_sq (max C 0)) fun r k x hr ↦ ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hk : k = 0
  · subst hk; simp [v, hc0]
  · have hr_le : r ≤ m + 1 := by exact_mod_cast hr
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    dsimp only [v]
    rw [iteratedDeriv_const_mul _ (contDiff_cexp_mul k _).contDiffAt, iteratedDeriv_cexp_mul,
      norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      norm_cexp_I_mul_int, mul_one, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hCk : ‖c k‖ ≤ max C 0 / |(k : ℝ)| ^ (m + 3) :=
      (hc k hk).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
    calc
      ‖c k‖ * |(k : ℝ)| ^ r ≤ (max C 0 / |(k : ℝ)| ^ (m + 3)) * |(k : ℝ)| ^ r :=
          mul_le_mul_of_nonneg_right hCk (by positivity)
      _ = max C 0 / |(k : ℝ)| ^ (m + 3 - r) := by
          have hpow : |(k : ℝ)| ^ (m + 3) = |(k : ℝ)| ^ (m + 3 - r) * |(k : ℝ)| ^ r := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hpos : (|(k : ℝ)| : ℝ) ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
          rw [hpow]; field_simp [hpos]
      _ ≤ max C 0 / |(k : ℝ)| ^ 2 :=
          div_le_div_of_nonneg_left (le_max_right C 0) (by positivity)
            (pow_le_pow_right₀ hk1 (by omega : 2 ≤ m + 3 - r))

private lemma convProfile_eq_tsum_fourier {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (x : ℝ) :
    convProfile g N x =
      ∑' k : ℤ, periodicFourierCoeff (convProfile g N) k *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨liftAddCircle (convProfile g N),
    AddCircle.liftIco_zero_continuous (by simpa using (periodic_convProfile g N hg_per 0).symm)
      (continuous_convProfile hN hg_per hg_bv).continuousOn⟩
  let C : ℝ := (eVariationOn g (Set.Icc 0 (2 * Real.pi))).toReal / (2 * Real.pi)
  have hC : 0 ≤ C := by positivity
  have hsumm : Summable (fourierCoeff (⇑F)) := by
    refine Summable.of_norm_bounded (conv_summable_int_inv_sq C) fun k ↦ ?_
    change ‖fourierCoeff (liftAddCircle (convProfile g N)) k‖ ≤ _
    rw [fourierCoeff_liftAddCircle,
      periodicFourierCoeff_convProfile (by omega) hg_per (bv_intervalIntegrable hg_bv) k]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        norm_div, norm_pow, Complex.norm_intCast]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      exact (norm_periodicFourierCoeff_div_pow_le hg_per hg_bv hk).trans
        (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ hk1 (by omega)))
  have hs := has_pointwise_sum_fourier_series_of_summable hsumm (x : AddCircle (2 * Real.pi))
  rw [← liftAddCircle_coe_of_periodic (periodic_convProfile g N hg_per) x]
  change F (x : AddCircle (2 * Real.pi)) = _
  rw [← hs.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change fourierCoeff (liftAddCircle (convProfile g N)) k * fourier k (x : AddCircle _) = _
  rw [fourierCoeff_liftAddCircle, fourier_two_pi_apply]

/-- Sharp regularity: `convProfile g N` is $C^{N-1}(\mathbb{R})$ for $N \ge 2$ and periodic
BV `g`. -/
theorem contDiff_convProfile {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ContDiff ℝ (N - 1) (convProfile g N) := by
  have hg_int := bv_intervalIntegrable hg_bv
  rw [show convProfile g N = fun x : ℝ ↦ ∑' k : ℤ, periodicFourierCoeff (convProfile g N) k *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) from
    funext (convProfile_eq_tsum_fourier hN hg_per hg_bv)]
  refine contDiff_fourierSeries hN
    ((eVariationOn g (Set.Icc 0 (2 * Real.pi))).toReal / (2 * Real.pi))
    (by simp [periodicFourierCoeff_convProfile (by omega : 1 ≤ N) hg_per hg_int 0]) fun k hk ↦ ?_
  rw [periodicFourierCoeff_convProfile (by omega : 1 ≤ N) hg_per hg_int k,
    ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_div, norm_pow, Complex.norm_intCast]
  exact norm_periodicFourierCoeff_div_pow_le hg_per hg_bv hk

/-- Sharp regularity: `convMonomialII N g t` is $C^{N-1}(\mathbb{R})$ for $N \ge 2$ and BV `g`. -/
theorem contDiff_convMonomialII {N : ℕ} (hN : 2 ≤ N) {g : ℝ → ℂ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_bv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t : ℝ) :
    ContDiff ℝ (N - 1) (convMonomialII N g t) := by
  let c : ℤ → ℂ := fun k ↦
    if k = 0 then 0 else (periodicFourierCoeff g k / (k : ℂ) ^ N) * (Real.sin ((k : ℝ) ^ N * t) : ℂ)
  have hfun : convMonomialII N g t =
      fun x : ℝ ↦ ∑' k : ℤ, c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext x; exact tsum_congr fun k ↦ by dsimp [c]; split_ifs <;> simp
  rw [hfun]
  refine contDiff_fourierSeries hN
    ((eVariationOn g (Set.Icc 0 (2 * Real.pi))).toReal / (2 * Real.pi)) (by simp [c]) fun k hk ↦ ?_
  simp only [c, ite_eq_right_iff.mpr fun h ↦ absurd h hk, norm_mul, norm_div, norm_pow,
    Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    (norm_periodicFourierCoeff_div_pow_le hg_per hg_bv hk)

private lemma stepDatum_sub_pi (z : ℝ) : stepDatum (z - Real.pi) = -stepDatum z := by
  let y : ℝ := z - 2 * Real.pi * (⌊z / (2 * Real.pi)⌋ : ℝ)
  have hy := sub_floor_div_two_pi_mem_Ico z
  have hzy : z = y + ⌊z / (2 * Real.pi)⌋ • (2 * Real.pi) := by dsimp [y]; rw [zsmul_eq_mul]; ring
  have h1 : stepDatum z = stepDatum y := by conv_lhs => rw [hzy, periodic_stepDatum.zsmul]
  have h2 : stepDatum (z - Real.pi) = stepDatum (y - Real.pi) := by
    conv_lhs => rw [show z - Real.pi = (y - Real.pi) + ⌊z / (2 * Real.pi)⌋ • (2 * Real.pi) by
      linarith, periodic_stepDatum.zsmul]
  rw [h1, h2]
  rcases lt_or_ge y Real.pi with hlt | hge
  · have hshift : stepDatum (y - Real.pi) = stepDatum (y + Real.pi) := by
      simpa [show y - Real.pi + 2 * Real.pi = y + Real.pi by ring] using
        (periodic_stepDatum (y - Real.pi)).symm
    rw [hshift, stepDatum_of_mem_Ico_zero_pi ⟨hy.1, hlt⟩,
      stepDatum_of_mem_Ico_pi_two_pi ⟨by linarith [hy.1], by linarith⟩]; ring
  · rw [stepDatum_of_mem_Ico_pi_two_pi ⟨hge, hy.2⟩,
      stepDatum_of_mem_Ico_zero_pi ⟨by linarith, by linarith [hy.2]⟩]

private lemma integral_real_poly_two (a b : ℝ) :
    ∫ z in a..b, (((z ^ 2 / 2 - Real.pi * z : ℝ) : ℂ)) =
      (((b ^ 3 - a ^ 3) / 6 - Real.pi * (b ^ 2 - a ^ 2) / 2 : ℝ) : ℂ) := by
  have h : ∫ z in a..b, (z ^ 2 / 2 - Real.pi * z : ℝ) =
      (b ^ 3 - a ^ 3) / 6 - Real.pi * (b ^ 2 - a ^ 2) / 2 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a b)
        (Continuous.intervalIntegrable (by fun_prop) a b),
      intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  rw [← h, intervalIntegral.integral_ofReal]

private lemma convProfile_two_stepDatum_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    convProfile (fun y ↦ (stepDatum y : ℂ)) 2 x =
      (x : ℂ) ^ 2 / 2 - (Real.pi : ℂ) * (x : ℂ) / 2 := by
  let σ : ℝ → ℂ := fun y ↦ (stepDatum y : ℂ)
  have hσ_per : Function.Periodic σ (2 * Real.pi) := fun y ↦ by simp [σ, periodic_stepDatum y]
  have hcomm : convProfile σ 2 x = periodicConv (periodicPolyQ 2) σ x := by
    rw [convProfile_apply, show (fun y ↦ σ y - periodicMean σ) = σ by ext y; simp [σ,
        periodicMean_stepDatum], periodicConv_eq_circleConv hσ_per (periodic_periodicPolyQ 2),
      AddCircle.circleConv_comm, ← periodicConv_eq_circleConv (periodic_periodicPolyQ 2) hσ_per]
  have hu_int : IntervalIntegrable (fun y ↦ periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ))
      volume 0 (2 * Real.pi) :=
    (bv_intervalIntegrable boundedVariationOn_complex_unitStepDatum).continuousOn_mul
      ((continuous_periodicPolyQ (by decide : 2 ≤ 2)).comp
        (continuous_const.sub continuous_id)).continuousOn
  have hshift_int : IntervalIntegrable (fun y ↦ periodicPolyQ 2 (x - y)) volume 0 (2 * Real.pi) :=
    ((continuous_periodicPolyQ (by decide : 2 ≤ 2)).comp
      (continuous_const.sub continuous_id)).intervalIntegrable 0 (2 * Real.pi)
  have hsplit_int : ∫ y in (0 : ℝ)..(2 * Real.pi), periodicPolyQ 2 (x - y) * σ y =
      2 * (∫ y in (0 : ℝ)..(2 * Real.pi), periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ)) -
        ∫ y in (0 : ℝ)..(2 * Real.pi), periodicPolyQ 2 (x - y) := by
    have hrew : (fun y ↦ periodicPolyQ 2 (x - y) * σ y) =
        fun y ↦ 2 * (periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ)) -
          periodicPolyQ 2 (x - y) := by
      ext y; have := congrArg ((↑) : ℝ → ℂ) (stepDatum_eq_two_mul_unitStepDatum_sub_one y)
      simp only [σ, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_one] at this ⊢; rw [this]; ring
    rw [hrew, intervalIntegral.integral_sub (hu_int.const_mul 2) hshift_int,
      intervalIntegral.integral_const_mul]
  have hmeanQ : ∫ y in (0 : ℝ)..(2 * Real.pi), periodicPolyQ 2 (x - y) =
      -((2 * (Real.pi : ℂ) ^ 3) / 3) := by
    rw [intervalIntegral.integral_comp_sub_left (periodicPolyQ 2) x, sub_zero]
    have hperQ : ∫ z in (x - 2 * Real.pi)..x, periodicPolyQ 2 z =
        ∫ z in (0 : ℝ)..(2 * Real.pi), periodicPolyQ 2 z := by
      simpa [sub_add_cancel] using
        (periodic_periodicPolyQ 2).intervalIntegral_add_eq (x - 2 * Real.pi) 0
    have heqQ : ∫ z in (0 : ℝ)..(2 * Real.pi), periodicPolyQ 2 z =
        ∫ z in (0 : ℝ)..(2 * Real.pi), (((z ^ 2 / 2 - Real.pi * z : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [Set.uIcc_of_le Real.two_pi_pos.le] at hz
        rw [periodicPolyQ_eq_polyQ_of_mem_Icc (by decide : 2 ≤ 2) hz, polyQ_two]; push_cast; rfl
    rw [hperQ, heqQ, integral_real_poly_two]; push_cast; ring
  have hu_val : ∫ y in (0 : ℝ)..(2 * Real.pi), periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ) =
      (Real.pi : ℂ) * (x : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 * (x : ℂ) / 2 -
        (Real.pi : ℂ) ^ 3 / 3 := by
    have hi1 : IntervalIntegrable (fun y ↦ periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ))
        volume 0 Real.pi := hu_int.mono_set (by
      rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le Real.two_pi_pos.le]
      exact fun y hy ↦ ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩)
    have hi2 : IntervalIntegrable (fun y ↦ periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ))
        volume Real.pi (2 * Real.pi) := hu_int.mono_set (by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le Real.two_pi_pos.le]
      exact fun y hy ↦ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)
    have h0 : ∫ y in (0 : ℝ)..Real.pi, periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ) = 0 := by
      refine (intervalIntegral.integral_congr_ae
        ((ae_ne Real.pi).mono fun y hy_ne hy ↦ ?_)).trans intervalIntegral.integral_zero
      rw [Set.uIoc_of_le Real.pi_pos.le] at hy
      simp [unitStepDatum_of_mem_Ico_zero_pi ⟨hy.1.le, lt_of_le_of_ne hy.2 hy_ne⟩]
    have h2 : ∫ y in Real.pi..(2 * Real.pi), periodicPolyQ 2 (x - y) * (unitStepDatum y : ℂ) =
        ∫ y in Real.pi..(2 * Real.pi),
          ((((x + 2 * Real.pi - y) ^ 2 / 2 - Real.pi * (x + 2 * Real.pi - y) : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ((ae_ne (2 * Real.pi)).mono fun y hy_ne hy ↦ ?_)
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy
      have hper : periodicPolyQ 2 (x - y) = periodicPolyQ 2 (x + 2 * Real.pi - y) := by
        simpa [show x + 2 * Real.pi - y = x - y + 2 * Real.pi by ring] using
          (periodic_periodicPolyQ 2 (x - y)).symm
      rw [unitStepDatum_of_mem_Ico_pi_two_pi ⟨hy.1.le, lt_of_le_of_ne hy.2 hy_ne⟩,
        Complex.ofReal_one, mul_one, hper,
        periodicPolyQ_eq_polyQ_of_mem_Ico 2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩,
        polyQ_two]
      push_cast; rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h0, zero_add, h2,
      intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ (((t ^ 2 / 2 - Real.pi * t : ℝ) : ℂ))) (x + 2 * Real.pi),
      show x + 2 * Real.pi - 2 * Real.pi = x by ring,
      show x + 2 * Real.pi - Real.pi = x + Real.pi by ring, integral_real_poly_two]
    push_cast; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [hcomm, periodicConv_apply, hsplit_int, hu_val, hmeanQ]; field_simp [hpi]; ring

private lemma convProfile_two_stepDatum_on_Ioo_pi {x : ℝ}
    (hx : x ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    convProfile (fun y ↦ (stepDatum y : ℂ)) 2 x =
      -(((x - Real.pi : ℝ) : ℂ) ^ 2 / 2 - (Real.pi : ℂ) * ((x - Real.pi : ℝ) : ℂ) / 2) := by
  have hshift : convProfile (fun y ↦ (stepDatum y : ℂ)) 2 x =
      -convProfile (fun y ↦ (stepDatum y : ℂ)) 2 (x - Real.pi) := by
    simp only [convProfile_apply, periodicMean_stepDatum, sub_zero, periodicConv_apply]
    have hfun : (fun y : ℝ ↦ (stepDatum (x - y) : ℂ) * periodicPolyQ 2 y) =
        fun y : ℝ ↦ -((stepDatum (x - Real.pi - y) : ℂ) * periodicPolyQ 2 y) := by
      ext y; have hs := stepDatum_sub_pi (x - y)
      rw [show x - y - Real.pi = x - Real.pi - y by ring] at hs; simp [hs]
    rw [hfun, intervalIntegral.integral_neg]; ring
  rw [hshift, convProfile_two_stepDatum_on_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩]

private lemma iteratedDeriv_two_real_quad (a b z : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ (((t - a) ^ 2 / 2 - b * (t - a) : ℝ) : ℂ)) z = 1 := by
  have hd : deriv (fun t : ℝ ↦ (((t - a) ^ 2 / 2 - b * (t - a) : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((t - a - b : ℝ) : ℂ) := by
    ext t
    have ht := (hasDerivAt_id t).sub_const a
    have h := (((ht.pow 2).div_const 2).sub (ht.const_mul b)).ofReal_comp
    exact ((h.congr_deriv (by simp only [id_eq]; push_cast; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, Pi.pow_apply, id_eq])).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ ((t - a - b : ℝ) : ℂ)) 1 z := by
    simpa using (((hasDerivAt_id z).sub_const a).sub_const b).ofReal_comp
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hd, hd2.deriv]

/-- **Source note 2 (part 1)**: for $N = 2$ and $g = \sigma$, `convProfile` is not $C^2(\mathbb{R})$
(its second derivative jumps from $1$ on $(0, \pi)$ to $-1$ on $(\pi, 2\pi)$), refuting
`fkoqy.tex:879, 975`. -/
theorem not_contDiff_two_convProfile_stepDatum :
    ¬ ContDiff ℝ 2 (convProfile (fun x ↦ (stepDatum x : ℂ)) 2) := by
  intro hcd
  have hcont := hcd.continuous_iteratedDeriv 2 le_rfl
  let p1 : ℝ → ℂ := fun x ↦ (((x - 0) ^ 2 / 2 - (Real.pi / 2) * (x - 0) : ℝ) : ℂ)
  let p2 : ℝ → ℂ := fun x ↦ -((((x - Real.pi) ^ 2 / 2 - (Real.pi / 2) * (x - Real.pi) : ℝ) : ℂ))
  have hevL : ∀ᶠ z in 𝓝[<] Real.pi,
      iteratedDeriv 2 (convProfile (fun x ↦ (stepDatum x : ℂ)) 2) z = 1 := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with z hz
    have hnh : convProfile (fun x ↦ (stepDatum x : ℂ)) 2 =ᶠ[𝓝 z] p1 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun _ hw ↦ by
        rw [convProfile_two_stepDatum_on_Ioo hw]; simp only [p1]; push_cast; ring
    rw [hnh.iteratedDeriv_eq 2, iteratedDeriv_two_real_quad]
  have hevR : ∀ᶠ z in 𝓝[>] Real.pi,
      iteratedDeriv 2 (convProfile (fun x ↦ (stepDatum x : ℂ)) 2) z = -1 := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi)] with z hz
    have hnh : convProfile (fun x ↦ (stepDatum x : ℂ)) 2 =ᶠ[𝓝 z] p2 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun _ hw ↦ by
        rw [convProfile_two_stepDatum_on_Ioo_pi hw]; simp only [p2]; push_cast; ring
    rw [hnh.iteratedDeriv_eq 2, show p2 = -(fun t : ℝ ↦ (((t - Real.pi) ^ 2 / 2 -
        (Real.pi / 2) * (t - Real.pi) : ℝ) : ℂ)) from rfl,
      iteratedDeriv_neg, iteratedDeriv_two_real_quad]
  have : (𝓝[<] Real.pi).NeBot := nhdsWithin_Iio_neBot le_rfl
  have : (𝓝[>] Real.pi).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact absurd ((tendsto_nhds_unique hcont.continuousWithinAt
    (tendsto_const_nhds.congr' (hevL.mono fun _ hz ↦ hz.symm))).symm.trans
    (tendsto_nhds_unique hcont.continuousWithinAt
      (tendsto_const_nhds.congr' (hevR.mono fun _ hz ↦ hz.symm)))) (by norm_num)

/-- **Source note 2 (part 2)**: for $N = 2$, $g = \sigma$, and $t = \pi / 2$,
`convMonomialII` equals `convProfile` identically and fails to be $C^2(\mathbb{R})$, refuting
`fkoqy.tex:879, 975`. -/
theorem not_contDiff_two_convMonomialII_stepDatum :
    ¬ ContDiff ℝ 2 (convMonomialII 2 (fun x ↦ (stepDatum x : ℂ)) (Real.pi / 2)) := by
  have heq : convMonomialII 2 (fun x ↦ (stepDatum x : ℂ)) (Real.pi / 2) =
      convProfile (fun x ↦ (stepDatum x : ℂ)) 2 := by
    ext x
    have hg_per : Function.Periodic (fun y ↦ (stepDatum y : ℂ)) (2 * Real.pi) :=
      fun y ↦ by simp [periodic_stepDatum y]
    rw [convMonomialII_apply, convProfile_eq_tsum_fourier (by decide : 2 ≤ 2) hg_per
      boundedVariationOn_complex_stepDatum x]
    refine tsum_congr fun k ↦ ?_
    rw [periodicFourierCoeff_convProfile (by decide : 1 ≤ 2) hg_per
      (bv_intervalIntegrable boundedVariationOn_complex_stepDatum) k]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      by_cases hev : Even k
      · simp [periodicFourierCoeff_stepDatum k, hev]
      · obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hev
        have harg : (k : ℝ) ^ 2 * (Real.pi / 2) =
            Real.pi / 2 + ((m ^ 2 + m : ℤ) : ℝ) * (2 * Real.pi) := by
          have hkR : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
          rw [hkR]; push_cast; ring
        rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]; simp
  rw [heq]
  exact not_contDiff_two_convProfile_stepDatum

end

end Papers.arxiv_2309_14890
