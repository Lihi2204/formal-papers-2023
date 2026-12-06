module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01532.PartOneFourier
public import Papers.arxiv_2305_01532.PerturbativeFourier

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2305_01532.PartTwoTrigPoincare

/-!
# Discrete Fourier Plancherel, Two-Branch Midpoint Decrease, and Main Result (`arXiv:2305.01532`)

Discrete Fourier Transform Plancherel identities, the even-$n$ Nyquist boundary analysis, the
two-branch midpoint decrease estimate, and the Main Result of Faulhuber and Steinerberger (*Maximal
polarization for periodic configurations on the real line*, IMRN 2024, `arXiv:2305.01532`), proved
under standard Lean axioms:

1. **Discrete Fourier Transform and Plancherel**: conjugate/reflection symmetries of `dftPert`,
   the discrete Plancherel identities (`sum_range_norm_dftPert_sq`, `sum_norm_dftPert_sq_eq`), and
   existence of a large DFT mode (`exists_dftPert_ge_sqrt`).
2. **Even-$n$ Nyquist counterexample and $L^2$ control of `pertTrigG2`**: the alternating
   perturbation $\varepsilon_j = (-1)^j \delta$ on $2 m$ points where `pertTrigG1` vanishes
   identically (`pertTrigG1_even_alternating_eq_zero`, `errata_even_nyquist_pertTrigG1_l2_zero`),
   together with the $L^2$ upper bound on `pertTrigG2` (`l2_pertTrigG2_le`).
3. **Two-branch midpoint decrease**: lower bound on $\|g_1\|_{L^2}$ when a sub-Nyquist DFT mode is
   large (`l2_pertTrigG1_ge_of_dftPert`), exact alternating midpoint sum isolating the Nyquist
   mode $k = \pm r$ when $n = 2 r$, and strict decrease at an equispaced midpoint for every nonzero
   zero-sum small perturbation (`perturbedThetaSum_midpoint_lt_equispaced`).
4. **Main Result**: eventual uniqueness of equispaced configurations as maximizers of minimal
   polarization on `UnitAddCircle` (`circleThetaSum_min_maximized_eventually`) and for periodic
   configurations on $\mathbb{R}$ (`realGaussSum_min_maximized_eventually`,
   `realGaussSum_one_min_maximized_eventually`, `periodicConfig_min_maximized_eventually`,
   `periodicConfig_one_min_maximized_eventually`).

## Main declarations

* `Papers.arxiv_2305_01532.dftPert_neg`, `Papers.arxiv_2305_01532.norm_dftPert_neg`,
  `Papers.arxiv_2305_01532.dftPert_add_nat`, `Papers.arxiv_2305_01532.norm_dftPert_sub_nat`,
  `Papers.arxiv_2305_01532.sum_range_norm_dftPert_sq`,
  `Papers.arxiv_2305_01532.sum_norm_dftPert_sq_eq`,
  `Papers.arxiv_2305_01532.exists_dftPert_ge_sqrt`.
* `Papers.arxiv_2305_01532.pertTrigG1_even_alternating_eq_zero`,
  `Papers.arxiv_2305_01532.errata_even_nyquist_pertTrigG1_l2_zero`,
  `Papers.arxiv_2305_01532.l2_pertTrigG2_le`,
  `Papers.arxiv_2305_01532.l2_pertTrigG1_ge_of_dftPert`,
  `Papers.arxiv_2305_01532.perturbedThetaSum_midpoint_lt_equispaced`.
* `Papers.arxiv_2305_01532.circleThetaSum_min_maximized_eventually`,
  `Papers.arxiv_2305_01532.realGaussSum_min_maximized_eventually`,
  `Papers.arxiv_2305_01532.realGaussSum_one_min_maximized_eventually`,
  `Papers.arxiv_2305_01532.periodicConfig_min_maximized_eventually`,
  `Papers.arxiv_2305_01532.periodicConfig_one_min_maximized_eventually`.

## Source correspondence

* `polarization_final_arxiv.tex`:
  * Section 1 (`polarization_final_arxiv.tex:130-142`):
    `periodicConfig_one_min_maximized_eventually`, `periodicConfig_min_maximized_eventually`,
    `realGaussSum_one_min_maximized_eventually`, `realGaussSum_min_maximized_eventually`,
    `circleThetaSum_min_maximized_eventually`.
  * Section 5.8 (`polarization_final_arxiv.tex:837-864`): `dftPert_neg`, `norm_dftPert_neg`,
    `dftPert_add_nat`, `norm_dftPert_sub_nat`, `sum_range_norm_dftPert_sq`,
    `sum_norm_dftPert_sq_eq`, `exists_dftPert_ge_sqrt`.
  * Section 5.9 (`polarization_final_arxiv.tex:865-930`): `l2_pertTrigG1_ge_of_dftPert`,
    `l2_pertTrigG2_le`, `pertTrigG1_even_alternating_eq_zero`,
    `errata_even_nyquist_pertTrigG1_l2_zero`, `perturbedThetaSum_midpoint_lt_equispaced`.

## Formalization Notes

* In Section 5.9 (`polarization_final_arxiv.tex:885`), the uniform lower bound on
  $\|g_1\|_{L^2}$ assumes the maximizing DFT mode in $1 \le k \le n - 1$ reflects into the
  frequency support $1 \le |k| \le (n - 1) / 2$ of $g_1$. When $n = 2 m$ is even, the Nyquist
  mode $k = m$ lies in $g_2$ rather than $g_1$: for the alternating perturbation
  $\varepsilon_j = (-1)^j \delta$ ($\delta \ne 0$), `pertTrigG1_even_alternating_eq_zero` and
  `errata_even_nyquist_pertTrigG1_l2_zero` show $g_1 \equiv 0$ and $\|g_1\|_{L^2} = 0$ under all
  standing assumptions. Splitting into Branch 1 (some mode in $1 \le k \le (n - 1) / 2$ has DFT
  norm at least $\frac{1}{2}(\sum_j \varepsilon_j^2)^{1/2}$, giving `l2_pertTrigG1_ge_of_dftPert`)
  and Branch 2 (even $n = 2 r$ with DFT mass concentrated at $k = r$, where an alternating midpoint
  sum isolates the $k = \pm r$ modes of $g_1 + g_2$) establishes strict midpoint decrease in all
  cases.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_01532

open Complex MeasureTheory Real

/-! ### 1. Discrete Fourier Transform Symmetries and Plancherel Identity -/

private lemma cexp_gauss_eq (α : ℝ) (k : ℤ) :
    Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring

private lemma not_dvd_of_ne_zero_lt {n : ℕ} {k : ℤ} (hk0 : k ≠ 0) (hlt : k.natAbs < n) :
    ¬ (n : ℤ) ∣ k := fun hdvd ↦
  (Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.natAbs_dvd_natAbs.mpr hdvd)).not_gt hlt

private lemma sum_cexp_roots_local {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) =
      if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hterm : ∀ j : Fin n,
        Complex.exp (-2 * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * ((j : ℝ) / n)) = 1 := by
      intro j
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * ((j : ℝ) / n) =
          ((-(m * (j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
  · let ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * k / n)
    have hpow : ∀ j : ℕ, ω ^ j = Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) := by
      intro j; dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hωn : ω ^ n = 1 := by
      rw [hpow n]
      have hnn : (((n : ℝ) : ℂ) / (n : ℂ)) = 1 := by simpa using div_self hn_ne
      rw [hnn, mul_one, show -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hω1 : ω ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (-k : ℂ) * (2 * Real.pi * Complex.I) =
          (((n : ℤ) * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hm' := (div_eq_iff hn_ne).mp hm; push_cast; linear_combination hm'
      have hint : -k = (n : ℤ) * m := by exact_mod_cast mul_right_cancel₀ h2pi_ne hmul
      exact hdvd ⟨-m, by linarith⟩
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ Complex.exp (-2 * Real.pi * Complex.I * k * ((i : ℝ) / n)))]
    simp_rw [← hpow]
    have hgeom := geom_sum_mul ω n
    rw [hωn, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω1)

/-- Conjugate symmetry `dftPert n ε (-k) = conj (dftPert n ε k)` of the discrete Fourier transform
of a real perturbation vector. -/
theorem dftPert_neg (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    dftPert n ε (-k) = starRingEnd ℂ (dftPert n ε k) := by
  rw [dftPert_def, dftPert_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [map_ofNat]

/-- Evenness `‖dftPert n ε (-k)‖ = ‖dftPert n ε k‖` of the DFT norm for real perturbations. -/
@[simp]
theorem norm_dftPert_neg (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    ‖dftPert n ε (-k)‖ = ‖dftPert n ε k‖ := by
  rw [dftPert_neg, RingHomIsometric.norm_map]

/-- Periodicity `dftPert n ε (k + n) = dftPert n ε k` of `dftPert` in frequency `k`. -/
theorem dftPert_add_nat (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    dftPert n ε (k + (n : ℤ)) = dftPert n ε k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dftPert_def]
  · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [dftPert_def, dftPert_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((k + (n : ℤ) : ℤ) : ℂ) * ((j : ℝ) / n) =
        -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((j : ℝ) / n) +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hn_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Reflection symmetry `‖dftPert n ε (n - k)‖ = ‖dftPert n ε k‖` of the discrete Fourier
transform of a real vector. -/
theorem norm_dftPert_sub_nat (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    ‖dftPert n ε ((n : ℤ) - k)‖ = ‖dftPert n ε k‖ := by
  rw [show (n : ℤ) - k = -k + (n : ℤ) by ring, dftPert_add_nat, norm_dftPert_neg]

/-- Discrete Plancherel identity over all `n` modes:
$\sum_{k=0}^{n-1} |\widehat{\varepsilon}(k)|^2 = n \sum_{j=0}^{n-1} \varepsilon_j^2$. -/
theorem sum_range_norm_dftPert_sq (n : ℕ) (ε : Fin n → ℝ) :
    ∑ k ∈ Finset.range n, ‖dftPert n ε k‖ ^ 2 = (n : ℝ) * ∑ j : Fin n, ε j ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    have hterm : ∀ k : ℕ, ((‖dftPert n ε k‖ ^ 2 : ℝ) : ℂ) =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, (ε j₁ : ℂ) * (ε j₂ : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℂ) *
            ((k : ℝ) / n)) := by
      intro k
      rw [Complex.ofReal_pow, ← Complex.mul_conj' (dftPert n ε k), dftPert_def, map_sum,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        map_natCast, map_div₀]
      push_cast; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range n)]
    have horth : ∀ j₁ j₂ : Fin n,
        (∑ k ∈ Finset.range n, (ε j₁ : ℂ) * (ε j₂ : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℂ) *
            ((k : ℝ) / n))) =
          if j₁ = j₂ then (n : ℂ) * ((ε j₁ ^ 2 : ℝ) : ℂ) else 0 := by
      intro j₁ j₂
      rw [← Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℂ) *
            ((k : ℝ) / n))),
        sum_cexp_roots_local hn ((j₁ : ℤ) - (j₂ : ℤ))]
      by_cases h12 : j₁ = j₂
      · subst h12; simp only [sub_self, dvd_zero, ↓reduceIte, Complex.ofReal_pow]; ring
      · have hne : ((j₁ : ℤ) - (j₂ : ℤ)) ≠ 0 := fun h0 ↦ h12 (Fin.ext (by omega))
        have hndvd := not_dvd_of_ne_zero_lt hne (by omega : ((j₁ : ℤ) - (j₂ : ℤ)).natAbs < n)
        simp only [h12, hndvd, ↓reduceIte, mul_zero]
    simp_rw [horth]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₁ _ ↦ by simp

/-- Zero-sum discrete Plancherel identity over nonzero modes $1 \le k \le n - 1$: when
$\sum_j \varepsilon_j = 0$,
$\sum_{k=1}^{n-1} |\widehat{\varepsilon}(k)|^2 = n \sum_j \varepsilon_j^2$. -/
theorem sum_norm_dftPert_sq_eq {n : ℕ} (hn : 0 < n) {ε : Fin n → ℝ}
    (hsum : ∑ j : Fin n, ε j = 0) :
    ∑ k ∈ Finset.Ico 1 n, ‖dftPert n ε k‖ ^ 2 = (n : ℝ) * ∑ j : Fin n, ε j ^ 2 := by
  have hk0 : dftPert n ε 0 = 0 := by
    rw [dftPert_def]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_sum,
      hsum, Complex.ofReal_zero]
  rw [← sum_range_norm_dftPert_sq, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hn (fun k ↦ ‖dftPert n ε k‖ ^ 2),
    Nat.cast_zero, hk0, norm_zero, sq, zero_mul, zero_add]

/-- Existence of a nonzero DFT mode $1 \le k \le n - 1$ with norm at least
$(\sum_j \varepsilon_j^2)^{1/2}$ whenever $\sum_j \varepsilon_j = 0$ and $\varepsilon \ne 0$. -/
theorem exists_dftPert_ge_sqrt {n : ℕ} {ε : Fin n → ℝ}
    (hsum : ∑ j : Fin n, ε j = 0) (hne : ∃ j : Fin n, ε j ≠ 0) :
    ∃ k ∈ Finset.Ico 1 n, Real.sqrt (∑ j : Fin n, ε j ^ 2) ≤ ‖dftPert n ε k‖ := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hn_pos : 0 < n := j₀.pos
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hj0_eq : j₀ = 0 := Subsingleton.elim j₀ 0
    subst hj0_eq; simp only [Fin.sum_univ_one] at hsum; exact hj₀ hsum
  set E2 : ℝ := ∑ j : Fin n, ε j ^ 2
  have hE2_pos : 0 < E2 := (sq_pos_of_ne_zero hj₀).trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (ε j)) (Finset.mem_univ j₀))
  by_contra! hsmall
  have hsq_le : ∀ k ∈ Finset.Ico 1 n, ‖dftPert n ε k‖ ^ 2 ≤ E2 := fun k hk ↦ by
    have hsq := sq_le_sq' (by linarith [norm_nonneg (dftPert n ε k), Real.sqrt_nonneg E2])
      (hsmall k hk).le
    rwa [Real.sq_sqrt hE2_pos.le] at hsq
  have hsum_le : ∑ k ∈ Finset.Ico 1 n, ‖dftPert n ε k‖ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * E2 :=
    (Finset.sum_le_sum hsq_le).trans_eq (by simp [Nat.card_Ico])
  have hplanch := sum_norm_dftPert_sq_eq hn_pos hsum
  have hlt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
  nlinarith

/-! ### 2. Trigonometric Parseval Helper, Even-`n` Nyquist Counterexample, and `g_2` $L^2$ Bound -/

private lemma continuous_finset_sum_cexp {s : Finset ℤ} {g : ℤ → ℝ → ℂ}
    (hg : ∀ j ∈ s, Continuous (g j)) : Continuous (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_cexp {s : Finset ℤ} {g : ℤ → ℝ → ℂ}
    (hg : ∀ j ∈ s, Continuous (g j)) :
    ∫ x in (0 : ℝ)..1, ∑ j ∈ s, g j x = ∑ j ∈ s, ∫ x in (0 : ℝ)..1, g j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hcont_s := continuous_finset_sum_cexp fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add ((hg j (Finset.mem_insert_self j s)).intervalIntegrable 0 1)
      (hcont_s.intervalIntegrable 0 1), ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_cexp_two_pi_I_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * x) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · let c : ℂ := 2 * Real.pi * Complex.I * m
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    let G : ℝ → ℂ := fun x ↦ Complex.exp (c * x) / c
    have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (Complex.exp (2 * Real.pi * Complex.I * m * x)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (hasDerivAt_id x).ofReal_comp.const_mul c
      exact (hlin.cexp.div_const c).congr_deriv (mul_div_cancel_right₀ _ hc)
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x)) volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    have h1 : Complex.exp (c * 1) = 1 := by
      rw [show c * 1 = (m : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [c]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [G, Complex.ofReal_one, Complex.ofReal_zero, h1, mul_zero, Complex.exp_zero, sub_self]

private lemma trigPoly_parseval_local {s : Finset ℤ} {a : ℤ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    ∫ x in (0 : ℝ)..1, f x ^ 2 = ∑ j ∈ s, ‖a j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hsq : (fun x : ℝ ↦ ((f x ^ 2 : ℝ) : ℂ)) =
      fun x : ℝ ↦ ∑ j ∈ s, ∑ k ∈ s, (a j * starRingEnd ℂ (a k)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (x : ℂ)) := by
    ext x
    rw [show ((f x ^ 2 : ℝ) : ℂ) = (f x : ℂ) * starRingEnd ℂ (f x : ℂ) by
      rw [Complex.conj_ofReal, Complex.ofReal_pow, sq], hf x, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) := by simp [map_ofNat]
    rw [hconj, mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hsq, intervalIntegral_finset_sum_cexp]
  · push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral_finset_sum_cexp]
    · have hterm : ∀ k ∈ s, ∫ x in (0 : ℝ)..1, (a j * starRingEnd ℂ (a k)) *
            Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (x : ℂ)) =
          if k = j then (‖a j‖ ^ 2 : ℂ) else 0 := fun k _ ↦ by
        have hsub : ((j : ℂ) - (k : ℂ)) = ((j - k : ℤ) : ℂ) := (Int.cast_sub j k).symm
        rw [intervalIntegral.integral_const_mul]
        simp_rw [hsub]
        rw [intervalIntegral_cexp_two_pi_I_int (j - k)]
        by_cases hkj : k = j
        · subst hkj; simp [Complex.mul_conj']
        · simp [hkj, sub_ne_zero.mpr (Ne.symm hkj)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    · exact fun _ _ ↦ continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  · exact fun _ _ ↦ continuous_finset_sum_cexp fun _ _ ↦ continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.range (2 * m), g j = ∑ q ∈ Finset.range m, (g (2 * q) + g (2 * q + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma sum_fin_alternating_eq_zero (m : ℕ) :
    ∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range, sum_range_two_mul]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [pow_add, pow_mul]; norm_num

/-- For even grid size $n = 2 m$ and the alternating perturbation
$\varepsilon_j = (-1)^j \delta$, the low-frequency trigonometric polynomial `pertTrigG1` vanishes
identically for every $x \in \mathbb{R}$. -/
theorem pertTrigG1_even_alternating_eq_zero (α : ℝ) (m : ℕ) (δ x : ℝ) :
    pertTrigG1 α (fun j : Fin (2 * m) ↦ (-1 : ℝ) ^ (j : ℕ) * δ) x = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pertTrigG1_def]
  · rw [pertTrigG1_def]
    have hsum0 : (∑ k ∈ (Finset.Icc (-(((2 * m - 1) / 2 : ℕ) : ℤ))
        (((2 * m - 1) / 2 : ℕ) : ℤ)).erase 0,
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) *
          pertCoeff (2 * m) (fun j : Fin (2 * m) ↦ (-1 : ℝ) ^ (j : ℕ) * δ) k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_Icc] at hk
      have hndvd := not_dvd_of_ne_zero_lt hk.1 (by omega : k.natAbs < m)
      have hp0 : pertCoeff (2 * m) (fun j : Fin (2 * m) ↦ (-1 : ℝ) ^ (j : ℕ) * δ) k = 0 := by
        rw [pertCoeff_def, Fin.sum_univ_eq_sum_range
          (fun j : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * k * (((-1 : ℝ) ^ j * δ : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / (2 * m : ℕ)))),
          sum_range_two_mul]
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        let C : ℂ := Complex.exp (2 * Real.pi * Complex.I * k * (δ : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * k * ((-δ : ℝ) : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * (k : ℂ) / m)
        have hpair : ∀ q : ℕ,
            Complex.exp (2 * Real.pi * Complex.I * k * (((-1 : ℝ) ^ (2 * q) * δ : ℝ) : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * k * (((2 * q : ℕ) : ℝ) / (2 * m : ℕ))) +
              Complex.exp (2 * Real.pi * Complex.I * k * (((-1 : ℝ) ^ (2 * q + 1) * δ : ℝ) : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * k *
                  (((2 * q + 1 : ℕ) : ℝ) / (2 * m : ℕ))) =
              C * Complex.exp (-2 * Real.pi * Complex.I * k * ((q : ℝ) / m)) := fun q ↦ by
          have heven : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
          have hodd : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          rw [heven, one_mul, hodd, neg_one_mul]
          have h1 : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((((2 * q : ℕ) : ℝ) : ℂ) / ((2 * m : ℕ) : ℂ)) =
              -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((q : ℝ) / m) := by
            push_cast; field_simp [hm_ne]
          have h2 : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((((2 * q + 1 : ℕ) : ℝ) : ℂ) / ((2 * m : ℕ) : ℂ)) =
              -(Real.pi : ℂ) * Complex.I * (k : ℂ) / m +
                (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((q : ℝ) / m)) := by
            push_cast; field_simp [hm_ne]; ring
          rw [h1, h2, Complex.exp_add]; dsimp only [C]; ring
        simp_rw [hpair]
        rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
          (fun q : ℕ ↦ Complex.exp (-2 * Real.pi * Complex.I * k * ((q : ℝ) / m))),
          sum_cexp_roots_local hm k]
        simp only [hndvd, ↓reduceIte, mul_zero]
      rw [hp0, mul_zero, zero_mul]
    rw [hsum0, Complex.zero_re]

/-- Genuine-carrier counterexample to the unsplit lower bound on $\|g_1\|_{L^2}$ for even grid
sizes $n = 2 m$ ($m \ge 1$, $\alpha > 0$): there exists a nonzero zero-sum perturbation
$\varepsilon$ satisfying both exponential and polynomial smallness bounds for which `pertTrigG1`
has zero $L^2$ norm on $[0, 1]$ and drops out of `realThetaSum`. -/
theorem errata_even_nyquist_pertTrigG1_l2_zero {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ε : Fin (2 * m) → ℝ,
      (∑ j : Fin (2 * m), ε j = 0) ∧
      (0 < ∑ j : Fin (2 * m), ε j ^ 2) ∧
      (∀ j : Fin (2 * m),
        |ε j| ≤ 2000 * ((2 * m : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * α * (2 * ((2 * m : ℕ) : ℝ) - 1))) ∧
      (∀ j : Fin (2 * m), |ε j| ≤ 1 / (1000 * ((2 * m : ℕ) : ℝ) ^ 4)) ∧
      (∫ x in (0 : ℝ)..1, (pertTrigG1 α ε x) ^ 2 = 0) ∧
      (∀ x : ℝ, realThetaSum α (fun j : Fin (2 * m) ↦ (j : ℝ) / (2 * m : ℕ) - ε j) x =
        pertTermA α ε x + pertTrigG2 α ε x + pertTailH α ε x) := by
  have hn_pos : 0 < 2 * m := by omega
  let δ₁ : ℝ := 2000 * ((2 * m : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * α * (2 * ((2 * m : ℕ) : ℝ) - 1))
  let δ₂ : ℝ := 1 / (1000 * ((2 * m : ℕ) : ℝ) ^ 4)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min (by dsimp only [δ₁]; positivity) (by dsimp only [δ₂]; positivity)
  let ε : Fin (2 * m) → ℝ := fun j ↦ (-1 : ℝ) ^ (j : ℕ) * δ
  have habs_ε : ∀ j : Fin (2 * m), |ε j| = δ := fun j ↦ by
    dsimp only [ε]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hδ_pos]
  refine ⟨ε, ?_, ?_, fun j ↦ (habs_ε j).trans_le (min_le_left _ _),
    fun j ↦ (habs_ε j).trans_le (min_le_right _ _), ?_, ?_⟩
  · dsimp only [ε]; rw [← Finset.sum_mul, sum_fin_alternating_eq_zero, zero_mul]
  · have hsq : ∀ j : Fin (2 * m), ε j ^ 2 = δ ^ 2 := fun j ↦ by rw [← sq_abs, habs_ε]
    simp_rw [hsq]; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; positivity
  · dsimp only [ε]; simp [pertTrigG1_even_alternating_eq_zero]
  · intro x
    rw [perturbedThetaSum_eq_add_four hα hn_pos ε x]
    dsimp only [ε]; rw [pertTrigG1_even_alternating_eq_zero, add_zero]

/-- $L^2$ upper bound on the intermediate-frequency trigonometric polynomial `pertTrigG2` via
discrete Plancherel for $0 \le \alpha$, $0 < n$, and
$(\sum_j \varepsilon_j^2)^{1/2} \le (4 \pi^2 n^2)^{-1}$. -/
theorem l2_pertTrigG2_le {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 0 < n) {ε : Fin n → ℝ}
    (hε : Real.sqrt (∑ j : Fin n, ε j ^ 2) ≤ 1 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 2)) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (pertTrigG2 α ε x) ^ 2) ≤
      20 * (n : ℝ) * Real.sqrt n * Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) *
        Real.sqrt (∑ j : Fin n, ε j ^ 2) := by
  let SG2 : Finset ℤ := (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
    (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs)
  set E : ℝ := Real.sqrt (∑ j : Fin n, ε j ^ 2)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hE_sq : E ^ 2 = ∑ j : Fin n, ε j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let W : ℝ := Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2)
  have hpars := trigPoly_parseval_local (coe_pertTrigG2_eq_sum α ε)
  have hmode : ∀ k ∈ SG2,
      ‖Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k‖ ^ 2 ≤
        W ^ 2 * (8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ‖dftPert n ε k‖ ^ 2 + 2 * E ^ 2) := by
    intro k hk
    simp only [SG2, Finset.mem_filter, Finset.mem_Icc] at hk
    have hndvd := not_dvd_of_ne_zero_lt (by omega : k ≠ 0) (by omega : k.natAbs < n)
    have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hk_ge_half : (n : ℝ) / 2 ≤ |(k : ℝ)| := by
      have hreal : (n : ℝ) ≤ 2 * (k.natAbs : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k.natAbs)
      linarith
    have hksq : ((n : ℝ) / 2) ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [← sq_abs (k : ℝ)]; exact pow_le_pow_left₀ (by positivity) hk_ge_half 2
    have hexp_le : Real.exp (-Real.pi * α * (k : ℝ) ^ 2) ≤ W := by
      dsimp only [W]; refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hksq (by positivity : 0 ≤ Real.pi * α)
      linarith
    have hk_le_n : |(k : ℝ)| ≤ n := by rw [hka]; exact_mod_cast (by omega : k.natAbs ≤ n)
    have hksq_le_n : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs (k : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hk_le_n 2
    have hlin := norm_pertCoeff_sub_dftPert_le hn ε hndvd
    rw [← hE_sq] at hlin
    have htri := norm_add_le (2 * Real.pi * Complex.I * (k : ℂ) * dftPert n ε k)
      (pertCoeff n ε k - 2 * Real.pi * Complex.I * (k : ℂ) * dftPert n ε k)
    rw [add_sub_cancel] at htri
    have hmain_le : ‖2 * Real.pi * Complex.I * (k : ℂ) * dftPert n ε k‖ ≤
        2 * Real.pi * (n : ℝ) * ‖dftPert n ε k‖ := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) =
          Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le_n (by positivity)) (norm_nonneg _)
    have hE1 : 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * E ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < 4 * Real.pi ^ 2 * (n : ℝ) ^ 2)).mp hε
    have herr_le : 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * E ^ 2 ≤ E := by
      have h1 : 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * E ^ 2 ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * E ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hksq_le_n (by positivity : 0 ≤ 4 * Real.pi ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_right hE1 hE]
    have hp_le : ‖pertCoeff n ε k‖ ≤ 2 * Real.pi * (n : ℝ) * ‖dftPert n ε k‖ + E := by
      linarith
    have hp_sq : ‖pertCoeff n ε k‖ ^ 2 ≤
        8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ‖dftPert n ε k‖ ^ 2 + 2 * E ^ 2 := by
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hp_le 2
      nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) * ‖dftPert n ε k‖ - E)]
    rw [norm_mul, cexp_gauss_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) hp_sq
      (sq_nonneg _) (sq_nonneg W)
  have hdft_sum : ∑ k ∈ SG2, ‖dftPert n ε k‖ ^ 2 ≤ 2 * (n : ℝ) * E ^ 2 := by
    let Spos : Finset ℤ := Finset.Icc 1 ((n : ℤ) - 1)
    let Sneg : Finset ℤ := Finset.Icc (-((n : ℤ) - 1)) (-1)
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Spos, Sneg, Finset.mem_Icc] at hk1 hk2; omega
    have hsub : SG2 ⊆ Spos ∪ Sneg := fun k hk ↦ by
      simp only [SG2, Spos, Sneg, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc] at hk ⊢
      omega
    have hico_le : ∑ m ∈ Finset.Ico 1 n, ‖dftPert n ε m‖ ^ 2 ≤ (n : ℝ) * E ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
        (fun _ _ _ ↦ sq_nonneg _)).trans_eq (by rw [sum_range_norm_dftPert_sq, hE_sq])
    have hpos_eq : ∑ k ∈ Spos, ‖dftPert n ε k‖ ^ 2 = ∑ m ∈ Finset.Ico 1 n, ‖dftPert n ε m‖ ^ 2 :=
      (Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ))
        (fun m hm ↦ by simp only [Spos, Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ Int.ofNat_injective h)
        (fun k hk ↦ by
          simp only [Spos, Finset.mem_Icc] at hk
          exact ⟨k.natAbs, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)).symm
    have hneg_eq : ∑ k ∈ Sneg, ‖dftPert n ε k‖ ^ 2 = ∑ m ∈ Finset.Ico 1 n, ‖dftPert n ε m‖ ^ 2 :=
      (Finset.sum_bij (fun (m : ℕ) _ ↦ -(m : ℤ))
        (fun m hm ↦ by simp only [Sneg, Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ Int.ofNat_injective (neg_inj.mp h))
        (fun k hk ↦ by
          simp only [Sneg, Finset.mem_Icc] at hk
          exact ⟨k.natAbs, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun m _ ↦ by rw [norm_dftPert_neg])).symm
    have hunion := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ ↦ sq_nonneg ‖dftPert n ε k‖)).trans_eq (Finset.sum_union hdisj)
    linarith
  have hcard : (SG2.card : ℝ) ≤ 2 * (n : ℝ) := by
    have hle : SG2.card ≤ (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).card :=
      Finset.card_filter_le (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1))
        (fun k : ℤ ↦ ((n - 1) / 2 : ℕ) < k.natAbs)
    rw [Int.card_Icc] at hle; exact_mod_cast (by omega : SG2.card ≤ 2 * n)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [hpars]
  have hsum_le : ∑ k ∈ SG2, ‖Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k‖ ^ 2 ≤
      W ^ 2 * (8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (2 * (n : ℝ) * E ^ 2) +
        (2 * (n : ℝ)) * (2 * E ^ 2)) := by
    refine (Finset.sum_le_sum hmode).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hdft_sum (by positivity))
      (mul_le_mul_of_nonneg_right hcard (by positivity))) (sq_nonneg W)
  refine hsum_le.trans ?_
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_le_cube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hrhs : (20 * (n : ℝ) * Real.sqrt n * W * E) ^ 2 = 400 * (n : ℝ) ^ 3 * W ^ 2 * E ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  rw [hrhs]
  have h164 : 16 * Real.pi ^ 2 * (n : ℝ) ^ 3 + 4 * (n : ℝ) ≤ 400 * (n : ℝ) ^ 3 := by
    have hc0 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hm := mul_le_mul_of_nonneg_right h164 (by positivity : 0 ≤ W ^ 2 * E ^ 2)
  linarith [show W ^ 2 * (8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (2 * (n : ℝ) * E ^ 2) +
      2 * (n : ℝ) * (2 * E ^ 2)) =
    (16 * Real.pi ^ 2 * (n : ℝ) ^ 3 + 4 * (n : ℝ)) * (W ^ 2 * E ^ 2) by ring,
    show 400 * (n : ℝ) ^ 3 * (W ^ 2 * E ^ 2) = 400 * (n : ℝ) ^ 3 * W ^ 2 * E ^ 2 by ring]

/-! ### 3. Two-Branch Midpoint Decrease for Small Nonzero Perturbations -/

/-- Branch 1 $L^2$ lower bound on `pertTrigG1`: whenever $0 \le \alpha$,
$(\sum_j \varepsilon_j^2)^{1/2} \le (8 \pi n^2)^{-1}$, and some sub-Nyquist frequency
$1 \le k \le (n - 1) / 2$ satisfies
$|\widehat{\varepsilon}(k)| \ge \frac{1}{2}(\sum_j \varepsilon_j^2)^{1/2}$, one has
$\|g_1\|_{L^2([0,1])} \ge \frac{1}{2} e^{-\pi \alpha ((n-1)/2)^2}
  (\sum_j \varepsilon_j^2)^{1/2}$. -/
theorem l2_pertTrigG1_ge_of_dftPert {α : ℝ} (hα : 0 ≤ α) {n : ℕ} {ε : Fin n → ℝ}
    (hε : Real.sqrt (∑ j : Fin n, ε j ^ 2) ≤ 1 / (8 * Real.pi * (n : ℝ) ^ 2))
    (hk : ∃ k ∈ Finset.Icc (1 : ℤ) (((n - 1) / 2 : ℕ) : ℤ),
      Real.sqrt (∑ j : Fin n, ε j ^ 2) / 2 ≤ ‖dftPert n ε k‖) :
    (1 / 2) * Real.exp (-Real.pi * α * (((n : ℝ) - 1) / 2) ^ 2) *
        Real.sqrt (∑ j : Fin n, ε j ^ 2) ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, (pertTrigG1 α ε x) ^ 2) := by
  obtain ⟨k₀, hk₀_mem, hk₀_ge⟩ := hk
  simp only [Finset.mem_Icc] at hk₀_mem
  have hn_pos : 0 < n := by omega
  set E : ℝ := Real.sqrt (∑ j : Fin n, ε j ^ 2)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hE_sq : E ^ 2 = ∑ j : Fin n, ε j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hk₀_ne : k₀ ≠ 0 := by omega
  have hndvd := not_dvd_of_ne_zero_lt hk₀_ne (by omega : k₀.natAbs < n)
  have hlin := norm_pertCoeff_sub_dftPert_le hn_pos ε hndvd
  have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_mem.1
  have hk₀_le_half : (k₀ : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
    have h2r : 2 * (k₀ : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : (2 * k₀ : ℤ) ≤ n - 1)
    linarith
  have hmain_norm : ‖2 * Real.pi * Complex.I * (k₀ : ℂ) * dftPert n ε k₀‖ =
      2 * Real.pi * (k₀ : ℝ) * ‖dftPert n ε k₀‖ := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (k₀ : ℂ) =
        Complex.I * ((2 * Real.pi * (k₀ : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have herr_le : 4 * Real.pi ^ 2 * (k₀ : ℝ) ^ 2 * E ^ 2 ≤ (Real.pi / 2) * (k₀ : ℝ) * E := by
    have hE1 : 8 * Real.pi * (n : ℝ) ^ 2 * E ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < 8 * Real.pi * (n : ℝ) ^ 2)).mp hε
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
    have hkn : (k₀ : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc 4 * Real.pi ^ 2 * (k₀ : ℝ) ^ 2 * E ^ 2
        = (Real.pi / 2) * (k₀ : ℝ) * E * (8 * Real.pi * (k₀ : ℝ) * E) := by ring
      _ ≤ (Real.pi / 2) * (k₀ : ℝ) * E * (8 * Real.pi * (n : ℝ) ^ 2 * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hkn (by positivity)) hE) (by positivity)
      _ ≤ (Real.pi / 2) * (k₀ : ℝ) * E * 1 := mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = (Real.pi / 2) * (k₀ : ℝ) * E := mul_one _
  have hp_ge : E / 2 ≤ ‖pertCoeff n ε k₀‖ := by
    have htri := norm_add_le (pertCoeff n ε k₀)
      (2 * Real.pi * Complex.I * (k₀ : ℂ) * dftPert n ε k₀ - pertCoeff n ε k₀)
    rw [add_sub_cancel, norm_sub_rev] at htri
    rw [← hE_sq] at hlin
    have hmain_ge : Real.pi * (k₀ : ℝ) * E ≤
        ‖2 * Real.pi * Complex.I * (k₀ : ℂ) * dftPert n ε k₀‖ := by
      rw [hmain_norm]
      linarith [mul_le_mul_of_nonneg_left hk₀_ge (by positivity : 0 ≤ 2 * Real.pi * (k₀ : ℝ))]
    have hkE : E ≤ (k₀ : ℝ) * E := le_mul_of_one_le_left hE hk₀_ge1
    nlinarith [Real.pi_gt_three, mul_nonneg (by positivity : (0 : ℝ) ≤ k₀) hE]
  let SG1 : Finset ℤ := (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0
  have hk₀_SG1 : k₀ ∈ SG1 :=
    Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_Icc.mpr ⟨by omega, hk₀_mem.2⟩⟩
  have hpars := trigPoly_parseval_local (coe_pertTrigG1_eq_sum α ε)
  have hsingle := Finset.single_le_sum
    (f := fun k : ℤ ↦ ‖Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) hk₀_SG1
  have hexp_ge : Real.exp (-Real.pi * α * (((n : ℝ) - 1) / 2) ^ 2) ≤
      Real.exp (-Real.pi * α * (k₀ : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hksq := pow_le_pow_left₀ (by positivity) hk₀_le_half 2
    nlinarith [mul_le_mul_of_nonneg_left hksq (by positivity : 0 ≤ Real.pi * α)]
  have hterm_ge : ((1 / 2) * Real.exp (-Real.pi * α * (((n : ℝ) - 1) / 2) ^ 2) * E) ^ 2 ≤
      ‖Complex.exp (-Real.pi * α * (k₀ : ℂ) ^ 2) * pertCoeff n ε k₀‖ ^ 2 := by
    rw [norm_mul, cexp_gauss_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hprod : (1 / 2) * Real.exp (-Real.pi * α * (((n : ℝ) - 1) / 2) ^ 2) * E ≤
        Real.exp (-Real.pi * α * (k₀ : ℝ) ^ 2) * ‖pertCoeff n ε k₀‖ := by
      rw [show (1 / 2) * Real.exp (-Real.pi * α * (((n : ℝ) - 1) / 2) ^ 2) * E =
        Real.exp (-Real.pi * α * (((n : ℝ) - 1) / 2) ^ 2) * (E / 2) by ring]
      exact mul_le_mul hexp_ge hp_ge (by positivity) (Real.exp_pos _).le
    exact pow_le_pow_left₀ (by positivity) hprod 2
  rw [← hpars] at hsingle
  exact Real.le_sqrt_of_sq_le (hterm_ge.trans hsingle)

private lemma branch2_even_nyquist_dftPert {n : ℕ} {ε : Fin n → ℝ}
    (hsum : ∑ j : Fin n, ε j = 0) (hne : ∃ j : Fin n, ε j ≠ 0)
    (hsmall : ∀ k ∈ Finset.Icc (1 : ℤ) (((n - 1) / 2 : ℕ) : ℤ),
      ‖dftPert n ε k‖ < Real.sqrt (∑ j : Fin n, ε j ^ 2) / 2) :
    ∃ r : ℕ, 1 ≤ r ∧ n = 2 * r ∧
      Real.sqrt (∑ j : Fin n, ε j ^ 2) ≤ ‖dftPert n ε (r : ℤ)‖ := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hn_pos : 0 < n := j₀.pos
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1; have hj0_eq : j₀ = 0 := Subsingleton.elim j₀ 0
    subst hj0_eq; simp only [Fin.sum_univ_one] at hsum; exact hj₀ hsum
  set E : ℝ := Real.sqrt (∑ j : Fin n, ε j ^ 2)
  have hE2_pos : 0 < ∑ j : Fin n, ε j ^ 2 := (sq_pos_of_ne_zero hj₀).trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (ε j)) (Finset.mem_univ j₀))
  have hE_pos : 0 < E := Real.sqrt_pos.mpr hE2_pos
  have hE_sq : E ^ 2 = ∑ j : Fin n, ε j ^ 2 := Real.sq_sqrt hE2_pos.le
  have hplanch := sum_norm_dftPert_sq_eq hn_pos hsum
  rw [← hE_sq] at hplanch
  have hmode_lt : ∀ m ∈ Finset.Ico 1 n, 2 * m ≠ n → ‖dftPert n ε m‖ ^ 2 ≤ E ^ 2 / 4 := by
    intro m hm hne_mid
    rw [Finset.mem_Ico] at hm
    by_cases hle : m ≤ (n - 1) / 2
    · have hlt := hsmall (m : ℤ)
        (Finset.mem_Icc.mpr ⟨by exact_mod_cast hm.1, by exact_mod_cast hle⟩)
      have hsq := sq_le_sq' (by linarith [norm_nonneg (dftPert n ε m)]) hlt.le
      linarith
    · let m' : ℕ := n - m
      have hlt := hsmall (m' : ℤ) (Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (by omega : 1 ≤ m'), by exact_mod_cast (by omega : m' ≤ (n - 1) / 2)⟩)
      rw [show (m : ℤ) = (n : ℤ) - (m' : ℤ) by omega, norm_dftPert_sub_nat]
      have hsq := sq_le_sq' (by linarith [norm_nonneg (dftPert n ε m')]) hlt.le
      linarith
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · let r : ℕ := n / 2
    have hn_eq : n = 2 * r := by omega
    have hr1 : 1 ≤ r := by omega
    refine ⟨r, hr1, hn_eq, ?_⟩
    have hr_mem : r ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hr1, by omega⟩
    have hsplit := Finset.add_sum_erase (Finset.Ico 1 n) (fun m ↦ ‖dftPert n ε m‖ ^ 2) hr_mem
    have herase_le : ∑ m ∈ (Finset.Ico 1 n).erase r, ‖dftPert n ε m‖ ^ 2 ≤
        ((n - 2 : ℕ) : ℝ) * (E ^ 2 / 4) := by
      have h1 : ∀ m ∈ (Finset.Ico 1 n).erase r, ‖dftPert n ε m‖ ^ 2 ≤ E ^ 2 / 4 := fun m hm ↦
        hmode_lt m (Finset.mem_erase.mp hm).2 (by have := (Finset.mem_erase.mp hm).1; omega)
      refine (Finset.sum_le_sum h1).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_erase_of_mem hr_mem, Nat.card_Ico, nsmul_eq_mul]
      rw [show n - 1 - 1 = n - 2 by omega]
    have hn_ge2 : ((n - 2 : ℕ) : ℝ) + 2 = n := by exact_mod_cast (by omega : n - 2 + 2 = n)
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    exact le_of_sq_le_sq (by nlinarith [hplanch, hsplit, herase_le]) (norm_nonneg _)
  · exfalso
    have hsum_le : ∑ m ∈ Finset.Ico 1 n, ‖dftPert n ε m‖ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * (E ^ 2 / 4) :=
      (Finset.sum_le_sum fun m hm ↦ hmode_lt m hm (by omega)).trans_eq (by simp [Nat.card_Ico])
    have hlt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
    nlinarith

private lemma branch2_midpoint_sum_identities (α : ℝ) {r : ℕ} (hr : 1 ≤ r)
    (ε : Fin (2 * r) → ℝ) :
    let F : ℝ → ℝ := fun x ↦ pertTrigG1 α ε x + pertTrigG2 α ε x
    let x_mid : Fin (2 * r) → ℝ := fun ℓ ↦ ((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ)
    (∑ ℓ : Fin (2 * r), F (x_mid ℓ) = 0) ∧
    (∑ ℓ : Fin (2 * r), (-1 : ℝ) ^ (ℓ : ℕ) * F (x_mid ℓ) =
      -4 * (r : ℝ) * Real.exp (-Real.pi * α * (r : ℝ) ^ 2) *
        (pertCoeff (2 * r) ε (r : ℤ)).im) := by
  intro F x_mid
  have hn_pos : 0 < 2 * r := by omega
  have hn_ne : ((2 * r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset ℤ := (Finset.Icc (-(((2 * r : ℕ) : ℤ) - 1)) (((2 * r : ℕ) : ℤ) - 1)).erase 0
  let c : ℤ → ℂ := fun k ↦ Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff (2 * r) ε k
  have hF_coe : ∀ x : ℝ, (F x : ℂ) =
      ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * k * x) :=
    coe_pertTrigG1_add_pertTrigG2_eq_sum α hn_pos ε
  constructor
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    simp_rw [hF_coe]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [← Finset.mul_sum]
    simp only [S, Finset.mem_erase, Finset.mem_Icc] at hk
    have hndvd : ¬ ((2 * r : ℕ) : ℤ) ∣ (-k) := by
      rw [dvd_neg]; exact not_dvd_of_ne_zero_lt hk.1 (by omega)
    have hsplit : ∀ ℓ : Fin (2 * r),
        Complex.exp (2 * Real.pi * Complex.I * k * (x_mid ℓ)) =
          Complex.exp (Real.pi * Complex.I * k / (2 * r : ℕ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (-k : ℤ) * ((ℓ : ℝ) / (2 * r : ℕ))) := by
      intro ℓ; dsimp only [x_mid]; rw [← Complex.exp_add]
      congr 1; push_cast; field_simp [hn_ne]; ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, sum_cexp_roots_local hn_pos (-k)]
    simp only [hndvd, ↓reduceIte, mul_zero]
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    have hterm_coe : ∀ ℓ : Fin (2 * r),
        (((-1 : ℝ) ^ (ℓ : ℕ) * F (x_mid ℓ) : ℝ) : ℂ) =
          (-1 : ℂ) ^ (ℓ : ℕ) * (F (x_mid ℓ) : ℂ) := fun _ ↦ by push_cast; rfl
    simp_rw [hterm_coe, hF_coe, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hneg1_pow : ∀ ℓ : Fin (2 * r),
        (-1 : ℂ) ^ (ℓ : ℕ) =
          Complex.exp (2 * Real.pi * Complex.I * (r : ℤ) * ((ℓ : ℝ) / (2 * r : ℕ))) := fun ℓ ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) * ((ℓ : ℝ) / (2 * r : ℕ)) =
        ((ℓ : ℕ) : ℂ) * (Real.pi * Complex.I) by push_cast; field_simp [hr_ne],
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hinner : ∀ k ∈ S,
        (∑ ℓ : Fin (2 * r),
          (-1 : ℂ) ^ (ℓ : ℕ) * (c k * Complex.exp (2 * Real.pi * Complex.I * k * x_mid ℓ))) =
          if k = (r : ℤ) then c (r : ℤ) * (Complex.I * (2 * r : ℕ))
          else if k = -(r : ℤ) then c (-(r : ℤ)) * (-Complex.I * (2 * r : ℕ))
          else 0 := by
      intro k hk
      simp only [S, Finset.mem_erase, Finset.mem_Icc] at hk
      have hfac : ∀ ℓ : Fin (2 * r),
          (-1 : ℂ) ^ (ℓ : ℕ) * (c k * Complex.exp (2 * Real.pi * Complex.I * k * x_mid ℓ)) =
            c k * Complex.exp (Real.pi * Complex.I * k / (2 * r : ℕ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (-(k + r) : ℤ) *
                ((ℓ : ℝ) / (2 * r : ℕ))) := fun ℓ ↦ by
        dsimp only [x_mid]
        rw [hneg1_pow ℓ, show Complex.exp (2 * Real.pi * Complex.I * (r : ℤ) *
              ((ℓ : ℝ) / (2 * r : ℕ))) *
            (c k * Complex.exp (2 * Real.pi * Complex.I * k *
              ((((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ) : ℝ) : ℂ))) =
          c k * (Complex.exp (2 * Real.pi * Complex.I * (r : ℤ) * ((ℓ : ℝ) / (2 * r : ℕ))) *
            Complex.exp (2 * Real.pi * Complex.I * k *
              ((((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ) : ℝ) : ℂ))) by ring,
          ← Complex.exp_add]
        have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) * ((ℓ : ℝ) / (2 * r : ℕ)) +
            2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
              ((((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ) : ℝ) : ℂ) =
            (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * r : ℕ) +
              (-2 * (Real.pi : ℂ) * Complex.I * ((-(k + r) : ℤ) : ℂ) *
                ((ℓ : ℝ) / (2 * r : ℕ))) := by push_cast; field_simp [hn_ne]; ring
        rw [hexp, Complex.exp_add]; ring
      simp_rw [hfac]
      rw [← Finset.mul_sum, sum_cexp_roots_local hn_pos (-(k + r))]
      by_cases hkr : k = (r : ℤ)
      · subst hkr
        have hdvd : ((2 * r : ℕ) : ℤ) ∣ -(((r : ℤ) + (r : ℤ))) := ⟨-1, by push_cast; ring⟩
        simp only [↓reduceIte, hdvd]
        have hexp_I : Complex.exp (Real.pi * Complex.I * (r : ℤ) / (2 * r : ℕ)) = Complex.I := by
          rw [show (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) / ((2 * r : ℕ) : ℂ) =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hr_ne],
            Complex.exp_mul_I]; simp
        rw [hexp_I]; ring
      · by_cases hknr : k = -(r : ℤ)
        · subst hknr
          have hr_ne_neg : (-(r : ℤ) : ℤ) ≠ (r : ℤ) := by omega
          have hdvd : ((2 * r : ℕ) : ℤ) ∣ -((-(r : ℤ) + (r : ℤ))) := by simp
          simp only [hr_ne_neg, ↓reduceIte, hdvd]
          have hexp_negI :
              Complex.exp (Real.pi * Complex.I * (-(r : ℤ) : ℤ) / (2 * r : ℕ)) = -Complex.I := by
            rw [show (Real.pi : ℂ) * Complex.I * ((-(r : ℤ) : ℤ) : ℂ) / ((2 * r : ℕ) : ℂ) =
              ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hr_ne],
              Complex.exp_mul_I]; simp
          rw [hexp_negI]; ring
        · have hndvd : ¬ ((2 * r : ℕ) : ℤ) ∣ -(k + r) := by
            rw [dvd_neg]
            by_cases hlt : k < (r : ℤ)
            · exact not_dvd_of_ne_zero_lt (by omega) (by omega)
            · intro hdvd
              have hdvd' : ((2 * r : ℕ) : ℤ) ∣ (k - (r : ℤ)) := by
                have h1 : k + (r : ℤ) - ((2 * r : ℕ) : ℤ) = k - (r : ℤ) := by omega
                rw [← h1]; exact dvd_sub hdvd (dvd_refl _)
              exact not_dvd_of_ne_zero_lt (by omega) (by omega) hdvd'
          simp only [hkr, hknr, hndvd, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    have hr_mem : (r : ℤ) ∈ S :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hnr_ne : (-(r : ℤ) : ℤ) ≠ (r : ℤ) := by omega
    have hnr_mem : -(r : ℤ) ∈ S.erase (r : ℤ) :=
      Finset.mem_erase.mpr ⟨hnr_ne,
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    rw [← Finset.add_sum_erase S _ hr_mem, ← Finset.add_sum_erase (S.erase (r : ℤ)) _ hnr_mem]
    simp only [↓reduceIte, hnr_ne]
    have hrest : ∑ x ∈ (S.erase (r : ℤ)).erase (-(r : ℤ)),
        (if x = (r : ℤ) then c (r : ℤ) * (Complex.I * (2 * r : ℕ))
        else if x = -(r : ℤ) then c (-(r : ℤ)) * (-Complex.I * (2 * r : ℕ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := Finset.mem_erase.mp hk
      have hk2 := Finset.mem_erase.mp hk1.2
      simp only [hk2.1, hk1.1, ↓reduceIte]
    rw [hrest, add_zero]
    have hp_neg : pertCoeff (2 * r) ε (-(r : ℤ)) =
        starRingEnd ℂ (pertCoeff (2 * r) ε (r : ℤ)) := by
      rw [pertCoeff_def, pertCoeff_def, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
      congr 1 <;> simp [map_ofNat]
    dsimp only [c]
    rw [cexp_gauss_eq α (r : ℤ), cexp_gauss_eq α (-(r : ℤ)), Int.cast_neg, neg_sq, hp_neg]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    · simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma branch2_midpoint_min_le (α : ℝ) {r : ℕ} (hr : 1 ≤ r) {ε : Fin (2 * r) → ℝ}
    (hε : Real.sqrt (∑ j : Fin (2 * r), ε j ^ 2) ≤
      1 / (8 * Real.pi * ((2 * r : ℕ) : ℝ) ^ 2))
    (hdft : Real.sqrt (∑ j : Fin (2 * r), ε j ^ 2) ≤ ‖dftPert (2 * r) ε (r : ℤ)‖) :
    ∃ ℓ : Fin (2 * r),
      pertTrigG1 α ε (((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ)) +
          pertTrigG2 α ε (((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ)) ≤
        -2 * Real.exp (-Real.pi * α * (((2 * r : ℕ) : ℝ) / 2) ^ 2) *
          Real.sqrt (∑ j : Fin (2 * r), ε j ^ 2) := by
  set E : ℝ := Real.sqrt (∑ j : Fin (2 * r), ε j ^ 2)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hE_sq : E ^ 2 = ∑ j : Fin (2 * r), ε j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hn_pos : 0 < 2 * r := by omega
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D : ℝ := ∑ j : Fin (2 * r), (-1 : ℝ) ^ (j : ℕ) * ε j
  have hdft_eq : dftPert (2 * r) ε (r : ℤ) = (D : ℂ) := by
    rw [dftPert_def]; dsimp only [D]; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) * ((j : ℝ) / (2 * r : ℕ)) =
        ((j : ℕ) : ℂ) * (-(Real.pi * Complex.I)) := by push_cast; field_simp [hr_ne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    push_cast; ring
  have hD_ge : E ≤ |D| := by rwa [hdft_eq, Complex.norm_real, Real.norm_eq_abs] at hdft
  have hndvd := not_dvd_of_ne_zero_lt (by omega : (r : ℤ) ≠ 0) (by omega : (r : ℤ).natAbs < 2 * r)
  have hlin := norm_pertCoeff_sub_dftPert_le hn_pos ε hndvd
  have him_diff : |(pertCoeff (2 * r) ε (r : ℤ)).im - 2 * Real.pi * (r : ℝ) * D| ≤
      4 * Real.pi ^ 2 * (r : ℝ) ^ 2 * E ^ 2 := by
    have him_eq : (pertCoeff (2 * r) ε (r : ℤ) -
        2 * Real.pi * Complex.I * (r : ℤ) * dftPert (2 * r) ε (r : ℤ)).im =
        (pertCoeff (2 * r) ε (r : ℤ)).im - 2 * Real.pi * (r : ℝ) * D := by
      rw [hdft_eq]; simp [Complex.mul_im]
    rw [← him_eq, hE_sq]
    exact (Complex.abs_im_le_norm _).trans (by simpa using hlin)
  have herr_le : 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 * E ^ 2 ≤ (Real.pi / 2) * (r : ℝ) * E := by
    have hE1 : 8 * Real.pi * ((2 * r : ℕ) : ℝ) ^ 2 * E ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < 8 * Real.pi * ((2 * r : ℕ) : ℝ) ^ 2)).mp hε
    have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    have hr_le : (r : ℝ) ≤ ((2 * r : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    calc 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 * E ^ 2
        = (Real.pi / 2) * (r : ℝ) * E * (8 * Real.pi * (r : ℝ) * E) := by ring
      _ ≤ (Real.pi / 2) * (r : ℝ) * E * (8 * Real.pi * ((2 * r : ℕ) : ℝ) ^ 2 * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr_le (by positivity)) hE) (by positivity)
      _ ≤ (Real.pi / 2) * (r : ℝ) * E * 1 := mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = (Real.pi / 2) * (r : ℝ) * E := mul_one _
  have him_ge : E ≤ |(pertCoeff (2 * r) ε (r : ℤ)).im| := by
    have h1 := abs_sub_abs_le_abs_sub (2 * Real.pi * (r : ℝ) * D) (pertCoeff (2 * r) ε (r : ℤ)).im
    rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * (r : ℝ))] at h1
    have h2 := mul_le_mul_of_nonneg_left hD_ge (by positivity : 0 ≤ 2 * Real.pi * (r : ℝ))
    have hrE : E ≤ (r : ℝ) * E := le_mul_of_one_le_left hE (Nat.one_le_cast.mpr hr)
    nlinarith [Real.pi_gt_three, mul_nonneg (by positivity : (0 : ℝ) ≤ r) hE]
  obtain ⟨hplain, halt⟩ := branch2_midpoint_sum_identities α hr ε
  let F : ℝ → ℝ := fun x ↦ pertTrigG1 α ε x + pertTrigG2 α ε x
  let x_mid : Fin (2 * r) → ℝ := fun ℓ ↦ ((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ)
  let P_im : ℝ := (pertCoeff (2 * r) ε (r : ℤ)).im
  let B : ℝ := 2 * Real.exp (-Real.pi * α * (r : ℝ) ^ 2) * |P_im|
  have hex_B : ∃ ℓ : Fin (2 * r), F (x_mid ℓ) ≤ -B := by
    by_contra! hgt
    let s : ℝ := if 0 ≤ P_im then 1 else -1
    let idx : Fin (2 * r) := if 0 ≤ P_im then ⟨0, hn_pos⟩ else ⟨1, by omega⟩
    let w : Fin (2 * r) → ℝ := fun ℓ ↦ (1 + s * (-1 : ℝ) ^ (ℓ : ℕ)) / 2
    have hs_abs : s * P_im = |P_im| := by
      dsimp only [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    have hw_nn : ∀ ℓ : Fin (2 * r), 0 ≤ w ℓ := fun ℓ ↦ by
      dsimp only [w, s]
      split_ifs <;> (rcases neg_one_pow_eq_or ℝ (ℓ : ℕ) with h1 | h1 <;> rw [h1] <;> norm_num)
    have hw_idx : w idx = 1 := by dsimp only [w, s, idx]; split_ifs <;> norm_num
    have hlt_idx : w idx * (-B) < w idx * F (x_mid idx) := by
      rw [hw_idx, one_mul, one_mul]; exact hgt idx
    have hsum_lt : ∑ ℓ : Fin (2 * r), w ℓ * (-B) < ∑ ℓ : Fin (2 * r), w ℓ * F (x_mid ℓ) :=
      Finset.sum_lt_sum (fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hgt ℓ).le (hw_nn ℓ))
        ⟨idx, Finset.mem_univ _, hlt_idx⟩
    have hw_sum : ∑ ℓ : Fin (2 * r), w ℓ = (r : ℝ) := by
      have hrew : w = fun ℓ : Fin (2 * r) ↦ (1 / 2 : ℝ) + (s / 2) * (-1 : ℝ) ^ (ℓ : ℕ) := by
        ext ℓ; dsimp only [w]; ring
      rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fin_alternating_eq_zero, mul_zero,
        add_zero]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hrhs : ∑ ℓ : Fin (2 * r), w ℓ * F (x_mid ℓ) =
        (1 / 2) * (∑ ℓ : Fin (2 * r), F (x_mid ℓ)) +
          (s / 2) * ∑ ℓ : Fin (2 * r), (-1 : ℝ) ^ (ℓ : ℕ) * F (x_mid ℓ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [w]; ring
    rw [← Finset.sum_mul, hw_sum, hrhs, hplain, halt] at hsum_lt
    have heq_rhs : (1 / 2 : ℝ) * 0 +
        (s / 2) * (-4 * (r : ℝ) * Real.exp (-Real.pi * α * (r : ℝ) ^ 2) * P_im) =
        -(r : ℝ) * B := by
      dsimp only [B]; rw [← hs_abs]; ring
    linarith
  obtain ⟨ℓ, hℓ⟩ := hex_B
  refine ⟨ℓ, ?_⟩
  rw [show (((2 * r : ℕ) : ℝ) / 2) = (r : ℝ) by push_cast; ring]
  have hB_ge : 2 * Real.exp (-Real.pi * α * (r : ℝ) ^ 2) * E ≤ B :=
    mul_le_mul_of_nonneg_left him_ge (by positivity)
  linarith

private lemma exists_nat_pow_mul_exp_quarter_lt {α : ℝ} (hα : 0 < α) (p : ℕ) {c : ℝ}
    (hc : 0 < c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      (n : ℝ) ^ p * Real.exp (-Real.pi * α * (n : ℝ) / 4) < c := by
  let a : ℝ := Real.pi * α / 4
  have ha : 0 < a := by positivity
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (a * (n : ℝ)) ^ p * Real.exp (-(a * (n : ℝ))))
      Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
      (Filter.Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-Real.pi * α * (n : ℝ) / 4))
      Filter.atTop (nhds 0) := by
    have hconst := hbase.const_mul (1 / a ^ p)
    rw [mul_zero] at hconst
    refine hconst.congr fun n ↦ ?_
    have hmul_pow : (a * (n : ℝ)) ^ p / a ^ p = (n : ℝ) ^ p := by
      rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero p ha.ne')]
    rw [show -(a * (n : ℝ)) = -Real.pi * α * (n : ℝ) / 4 by dsimp only [a]; ring]
    calc 1 / a ^ p * ((a * (n : ℝ)) ^ p * Real.exp (-Real.pi * α * (n : ℝ) / 4))
        = ((a * (n : ℝ)) ^ p / a ^ p) * Real.exp (-Real.pi * α * (n : ℝ) / 4) := by ring
      _ = (n : ℝ) ^ p * Real.exp (-Real.pi * α * (n : ℝ) / 4) := by rw [hmul_pow]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hc))
  exact ⟨max 2 N₀, le_max_left _ _, fun n hn ↦ hN₀ n ((le_max_right 2 N₀).trans hn)⟩

/-- **Two-branch midpoint decrease**: for every $\alpha > 0$, there exists $N \ge 2$ such that for
all $n \ge N$ and every nonzero perturbation $\varepsilon : \mathrm{Fin}\,n \to \mathbb{R}$ with
$\sum_j \varepsilon_j = 0$ and $|\varepsilon_j| \le (1000 n^4)^{-1}$, the perturbed theta sum at
some equispaced midpoint $(\ell + 1/2)/n$ is strictly smaller than the equispaced minimum. -/
theorem perturbedThetaSum_midpoint_lt_equispaced {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ ε : Fin n → ℝ,
      (∑ j : Fin n, ε j = 0) →
      (∀ j : Fin n, |ε j| ≤ 1 / (1000 * (n : ℝ) ^ 4)) →
      (∃ j : Fin n, ε j ≠ 0) →
      ∃ ℓ : Fin n,
        realThetaSum α (fun j : Fin n ↦ (j : ℝ) / n - ε j) (((ℓ : ℝ) + 1 / 2) / n) <
          minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) := by
  let d₀ : ℝ := 1 - Real.exp (-3 * Real.pi * α)
  have hd₀_pos : 0 < d₀ :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  let C_α : ℝ := 96 * Real.pi ^ 2 / d₀ ^ 3 + 24 * Real.pi + 48 * Real.pi / d₀ ^ 2
  have hC_pos : 0 < C_α := by positivity
  obtain ⟨N, hN2, hN⟩ := exists_nat_pow_mul_exp_quarter_lt hα 5
    (div_pos (by norm_num : (0 : ℝ) < 1 / 6) hC_pos)
  refine ⟨N, hN2, fun n hn ε hsum hε4 hne ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (hN2.trans hn)
  have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
  obtain ⟨j₀, hj₀⟩ := hne
  set E : ℝ := Real.sqrt (∑ j : Fin n, ε j ^ 2)
  have hE2_pos : 0 < ∑ j : Fin n, ε j ^ 2 := (sq_pos_of_ne_zero hj₀).trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (ε j)) (Finset.mem_univ j₀))
  have hE_pos : 0 < E := Real.sqrt_pos.mpr hE2_pos
  have hE_sq : E ^ 2 = ∑ j : Fin n, ε j ^ 2 := Real.sq_sqrt hE2_pos.le
  have hE_small : E ≤ 1 / (8 * Real.pi * (n : ℝ) ^ 2) := by
    have hterm : ∀ j : Fin n, ε j ^ 2 ≤ (1 / (1000 * (n : ℝ) ^ 4)) ^ 2 := fun j ↦ by
      rw [← sq_abs (ε j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hε4 j) 2
    have hsum_le : ∑ j : Fin n, ε j ^ 2 ≤ (n : ℝ) * (1 / (1000 * (n : ℝ) ^ 4)) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hsum_le.trans ?_⟩
    rw [div_pow, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : (8 * Real.pi) ^ 2 ≤ 1024 := by
      have h1 : 8 * Real.pi ≤ 32 := by linarith [Real.pi_lt_d2]
      nlinarith [Real.pi_pos]
    have hpow : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn1_r (by omega)
    nlinarith
  have hE_le_one : E ≤ 1 := hE_small.trans
    ((div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
  have hd_le : d₀ ≤ 1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2) := by
    refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
    have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hpa : 0 < 3 * Real.pi * α := by positivity
    nlinarith
  let R : ℝ := Real.exp (-Real.pi * α * (n : ℝ) / 4)
  let W₁ : ℝ := Real.exp (-Real.pi * α * (((n : ℝ) - 1) / 2) ^ 2)
  let W₂ : ℝ := Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2)
  have hR_pos : 0 < R := Real.exp_pos _
  have hW₁_pos : 0 < W₁ := Real.exp_pos _
  have hW₂_pos : 0 < W₂ := Real.exp_pos _
  have hW₂_le_RW₁ : W₂ ≤ R * W₁ := by
    dsimp only [R, W₁, W₂]; rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (((n : ℝ) - 1) / 2) ^ 2 + (n : ℝ) / 4 ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi * α)]
  have hW₂_le_W₁ : W₂ ≤ W₁ := by
    dsimp only [W₁, W₂]; refine Real.exp_le_exp.mpr ?_
    have hsq : (((n : ℝ) - 1) / 2) ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi * α)]
  have hexp_A_W₂ : Real.exp (-Real.pi * α * (n : ℝ) ^ 2) ≤ R * W₂ := by
    dsimp only [R, W₂]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : ((n : ℝ) / 2) ^ 2 + (n : ℝ) / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi * α)]
  have hexp_H_W₂ : Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) ≤ R * W₂ := by
    dsimp only [R, W₂]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : ((n : ℝ) / 2) ^ 2 + (n : ℝ) / 4 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi * α)]
  have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have herr_A : ∀ x : ℝ, |pertTermA α ε x - realThetaSum α (realGrid n) x| ≤
      (16 * Real.pi ^ 2 / d₀ ^ 3) * ((n : ℝ) ^ 2 * R * W₂ * E) := fun x ↦ by
    refine (abs_pertTermA_sub_equispaced_le hα hn_pos hsum x).trans ?_
    rw [← hE_sq]
    have hdiv_le : 1 / (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ^ 3 ≤ 1 / d₀ ^ 3 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd₀_pos.le hd_le 3)
    have hE2_le : E ^ 2 ≤ E := by nlinarith
    have hm1 := mul_le_mul hdiv_le hexp_A_W₂ (Real.exp_pos _).le (by positivity)
    have hm2 := mul_le_mul hm1 hE2_le (sq_nonneg E) (by positivity)
    have hm3 := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 16 * Real.pi ^ 2 * (n : ℝ) ^ 2)
    linarith [show 16 * Real.pi ^ 2 * (n : ℝ) ^ 2 *
        (1 / (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ^ 3 *
          Real.exp (-Real.pi * α * (n : ℝ) ^ 2) * E ^ 2) =
      16 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
        (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ^ 3 * E ^ 2 by ring,
      show 16 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (1 / d₀ ^ 3 * (R * W₂) * E) =
        (16 * Real.pi ^ 2 / d₀ ^ 3) * ((n : ℝ) ^ 2 * R * W₂ * E) by ring]
  have herr_H : ∀ x : ℝ, |pertTailH α ε x| ≤
      (8 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 2 * R * W₂ * E) := fun x ↦ by
    refine (abs_pertTailH_le hα hn_pos ε x).trans ?_
    have hprod : ((n : ℝ) + 1) * Real.sqrt n ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      exact (mul_le_mul h1 hsqrt_le_n (Real.sqrt_nonneg n) (by positivity)).trans_eq (by ring)
    have hm1 := mul_le_mul hprod hexp_H_W₂ (Real.exp_pos _).le (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 4 * Real.pi / d₀ ^ 2 * E)
    linarith [show 4 * Real.pi / d₀ ^ 2 * E *
        (((n : ℝ) + 1) * Real.sqrt n * Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2)) =
      4 * Real.pi * ((n : ℝ) + 1) * Real.sqrt n *
        Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) / d₀ ^ 2 * E by ring,
      show 4 * Real.pi / d₀ ^ 2 * E * (2 * (n : ℝ) ^ 2 * (R * W₂)) =
        (8 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 2 * R * W₂ * E) by ring]
  have hdecay_small : C_α * ((n : ℝ) ^ 5 * R) < 1 / 6 := (lt_div_iff₀' hC_pos).mp (hN n hn)
  by_cases hbranch : ∃ k ∈ Finset.Icc (1 : ℤ) (((n - 1) / 2 : ℕ) : ℤ),
      E / 2 ≤ ‖dftPert n ε k‖
  · have hl2 := l2_pertTrigG1_ge_of_dftPert hα.le hE_small hbranch
    obtain ⟨ℓ, hℓ⟩ := trigPoly_midpoint_min_le hn_pos
      (fun k ↦ Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k)
      (pertTrigG1 α ε) (coe_pertTrigG1_eq_sum α ε)
    refine ⟨ℓ, ?_⟩
    set x_ℓ : ℝ := ((ℓ : ℝ) + 1 / 2) / n
    have hg1_le : pertTrigG1 α ε x_ℓ ≤ -(W₁ * E / (6 * (n : ℝ) ^ 2)) := by
      have hdiv := div_le_div_of_nonneg_right hl2 (by positivity : 0 ≤ 3 * (n : ℝ) ^ 2)
      have hrw : (1 / 2) * W₁ * E / (3 * (n : ℝ) ^ 2) = W₁ * E / (6 * (n : ℝ) ^ 2) := by ring
      have hrw2 : -Real.sqrt (∫ x in (0 : ℝ)..1, (pertTrigG1 α ε x) ^ 2) / (3 * (n : ℝ) ^ 2) =
          -(Real.sqrt (∫ x in (0 : ℝ)..1, (pertTrigG1 α ε x) ^ 2) / (3 * (n : ℝ) ^ 2)) := by ring
      linarith
    have hg2_le : |pertTrigG2 α ε x_ℓ| ≤ 4 * Real.pi * ((n : ℝ) ^ 3 * R * W₁ * E) := by
      refine (abs_pertTrigG2_le hα.le hn_pos ε x_ℓ).trans ?_
      have h1 : (n : ℝ) ^ 2 * Real.sqrt n ≤ (n : ℝ) ^ 3 :=
        (mul_le_mul_of_nonneg_left hsqrt_le_n (by positivity)).trans_eq (by ring)
      have hm1 := mul_le_mul h1 hW₂_le_RW₁ hW₂_pos.le (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 4 * Real.pi * E)
      linarith [show 4 * Real.pi * E * ((n : ℝ) ^ 2 * Real.sqrt n * W₂) =
          4 * Real.pi * (n : ℝ) ^ 2 * Real.sqrt n * W₂ * E by ring,
        show 4 * Real.pi * E * ((n : ℝ) ^ 3 * (R * W₁)) =
          4 * Real.pi * ((n : ℝ) ^ 3 * R * W₁ * E) by ring]
    have h45 : (n : ℝ) ^ 4 * R * W₁ * E ≤ (n : ℝ) ^ 5 * R * W₁ * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1_r (by omega)) hR_pos.le)
          hW₁_pos.le) hE_pos.le
    have hW21 : (n : ℝ) ^ 2 * R * W₂ * E ≤ (n : ℝ) ^ 2 * R * W₁ * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW₂_le_W₁ (by positivity)) hE_pos.le
    have hA6 : 6 * (n : ℝ) ^ 2 * |pertTermA α ε x_ℓ - realThetaSum α (realGrid n) x_ℓ| ≤
        (96 * Real.pi ^ 2 / d₀ ^ 3) * ((n : ℝ) ^ 5 * R * W₁ * E) := by
      have h1 := mul_le_mul_of_nonneg_left ((herr_A x_ℓ).trans
        (mul_le_mul_of_nonneg_left hW21 (by positivity))) (by positivity : 0 ≤ 6 * (n : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left h45 (by positivity : 0 ≤ 96 * Real.pi ^ 2 / d₀ ^ 3)
      linarith [show 6 * (n : ℝ) ^ 2 * ((16 * Real.pi ^ 2 / d₀ ^ 3) * ((n : ℝ) ^ 2 * R * W₁ * E)) =
        (96 * Real.pi ^ 2 / d₀ ^ 3) * ((n : ℝ) ^ 4 * R * W₁ * E) by ring]
    have hG26 : 6 * (n : ℝ) ^ 2 * |pertTrigG2 α ε x_ℓ| ≤
        (24 * Real.pi) * ((n : ℝ) ^ 5 * R * W₁ * E) := by
      have h1 := mul_le_mul_of_nonneg_left hg2_le (by positivity : 0 ≤ 6 * (n : ℝ) ^ 2)
      linarith [show 6 * (n : ℝ) ^ 2 * (4 * Real.pi * ((n : ℝ) ^ 3 * R * W₁ * E)) =
        (24 * Real.pi) * ((n : ℝ) ^ 5 * R * W₁ * E) by ring]
    have hH6 : 6 * (n : ℝ) ^ 2 * |pertTailH α ε x_ℓ| ≤
        (48 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 5 * R * W₁ * E) := by
      have h1 := mul_le_mul_of_nonneg_left ((herr_H x_ℓ).trans
        (mul_le_mul_of_nonneg_left hW21 (by positivity))) (by positivity : 0 ≤ 6 * (n : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left h45 (by positivity : 0 ≤ 48 * Real.pi / d₀ ^ 2)
      linarith [show 6 * (n : ℝ) ^ 2 * ((8 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 2 * R * W₁ * E)) =
        (48 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 4 * R * W₁ * E) by ring]
    have hsum_err :
        |pertTermA α ε x_ℓ - realThetaSum α (realGrid n) x_ℓ| + |pertTrigG2 α ε x_ℓ| +
            |pertTailH α ε x_ℓ| <
          W₁ * E / (6 * (n : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have htot : (|pertTermA α ε x_ℓ - realThetaSum α (realGrid n) x_ℓ| + |pertTrigG2 α ε x_ℓ| +
            |pertTailH α ε x_ℓ|) * (6 * (n : ℝ) ^ 2) ≤
          (C_α * ((n : ℝ) ^ 5 * R)) * (W₁ * E) := by
        dsimp only [C_α]
        linarith [hA6, hG26, hH6, show (96 * Real.pi ^ 2 / d₀ ^ 3 + 24 * Real.pi +
            48 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 5 * R) * (W₁ * E) =
          (96 * Real.pi ^ 2 / d₀ ^ 3) * ((n : ℝ) ^ 5 * R * W₁ * E) +
            (24 * Real.pi) * ((n : ℝ) ^ 5 * R * W₁ * E) +
            (48 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 5 * R * W₁ * E) by ring]
      have hWE1_pos : 0 < W₁ * E := mul_pos hW₁_pos hE_pos
      have hlt_WE := mul_lt_mul_of_pos_right hdecay_small hWE1_pos
      linarith
    have hmin_eq : realThetaSum α (realGrid n) x_ℓ =
        minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) := by
      rw [← circleThetaSum_coe, ← minCircleThetaSum_equispaced_eq_midpoint hα hn_pos ℓ]
    rw [perturbedThetaSum_eq_add_four hα hn_pos ε x_ℓ, ← hmin_eq]
    linarith [le_abs_self (pertTermA α ε x_ℓ - realThetaSum α (realGrid n) x_ℓ),
      le_abs_self (pertTrigG2 α ε x_ℓ), le_abs_self (pertTailH α ε x_ℓ)]
  · push Not at hbranch
    have h25 : (n : ℝ) ^ 2 * R * W₂ * E ≤ (n : ℝ) ^ 5 * R * W₂ * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1_r (by omega)) hR_pos.le)
          hW₂_pos.le) hE_pos.le
    have hAH_lt : ∀ x : ℝ,
        |pertTermA α ε x - realThetaSum α (realGrid n) x| + |pertTailH α ε x| < 2 * W₂ * E := by
      intro x
      have h1 := add_le_add (herr_A x) (herr_H x)
      have hcoeff : 16 * Real.pi ^ 2 / d₀ ^ 3 + 8 * Real.pi / d₀ ^ 2 ≤ C_α := by
        have hdiff : C_α - (16 * Real.pi ^ 2 / d₀ ^ 3 + 8 * Real.pi / d₀ ^ 2) =
            80 * Real.pi ^ 2 / d₀ ^ 3 + 24 * Real.pi + 40 * Real.pi / d₀ ^ 2 := by
          dsimp only [C_α]; ring
        have hnn : 0 ≤ 80 * Real.pi ^ 2 / d₀ ^ 3 + 24 * Real.pi + 40 * Real.pi / d₀ ^ 2 := by
          positivity
        linarith
      have h2 := mul_le_mul hcoeff h25 (by positivity) hC_pos.le
      have hWE2_pos : 0 < W₂ * E := mul_pos hW₂_pos hE_pos
      have hlt_WE := mul_lt_mul_of_pos_right hdecay_small hWE2_pos
      linarith [show C_α * ((n : ℝ) ^ 5 * R * W₂ * E) =
          (C_α * ((n : ℝ) ^ 5 * R)) * (W₂ * E) by ring,
        show (16 * Real.pi ^ 2 / d₀ ^ 3) * ((n : ℝ) ^ 2 * R * W₂ * E) +
            (8 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 2 * R * W₂ * E) =
          (16 * Real.pi ^ 2 / d₀ ^ 3 + 8 * Real.pi / d₀ ^ 2) * ((n : ℝ) ^ 2 * R * W₂ * E) by ring]
    obtain ⟨r, hr, rfl, hdft_r⟩ := branch2_even_nyquist_dftPert hsum ⟨j₀, hj₀⟩ hbranch
    obtain ⟨ℓ, hℓ⟩ := branch2_midpoint_min_le α hr hE_small hdft_r
    refine ⟨ℓ, ?_⟩
    set x_ℓ : ℝ := ((ℓ : ℝ) + 1 / 2) / (2 * r : ℕ)
    have hmin_eq : realThetaSum α (realGrid (2 * r)) x_ℓ =
        minCircleThetaSum α (fun j : Fin (2 * r) ↦ (realGrid (2 * r) j : UnitAddCircle)) := by
      rw [← circleThetaSum_coe, ← minCircleThetaSum_equispaced_eq_midpoint hα hn_pos ℓ]
    rw [perturbedThetaSum_eq_add_four hα hn_pos ε x_ℓ, ← hmin_eq]
    have herr_x := hAH_lt x_ℓ
    dsimp only [W₂] at herr_x
    linarith [le_abs_self (pertTermA α ε x_ℓ - realThetaSum α (realGrid (2 * r)) x_ℓ),
      le_abs_self (pertTailH α ε x_ℓ)]

/-! ### 4. Main Result: Eventual Maximization of Minimal Polarization -/

private lemma minCircleThetaSum_eq_of_isEquispaced (α : ℝ) {n : ℕ} {x : Fin n → UnitAddCircle}
    (hx : AddCircle.IsEquispaced x) :
    minCircleThetaSum α x =
      minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) := by
  rw [AddCircle.isEquispaced_def] at hx
  obtain ⟨perm, z, hperm⟩ := hx
  have hfun : x ∘ perm = fun j : Fin n ↦ (realGrid n j : UnitAddCircle) + z := by
    ext j; simpa only [Function.comp_apply, realGrid_def] using hperm j
  rw [← minCircleThetaSum_comp_equiv α x perm, hfun, minCircleThetaSum_add_const]

/-- **Main Result on `UnitAddCircle`**: for every $\alpha > 0$, there exists $N \ge 2$ depending
only on $\alpha$ such that for all $n \ge N$, among all $n$-point configurations on
`UnitAddCircle`, `minCircleThetaSum α x` is maximized if and only if `x` is equispaced. -/
theorem circleThetaSum_min_maximized_eventually {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → UnitAddCircle,
      minCircleThetaSum α x ≤
        minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ∧
      (minCircleThetaSum α x =
          minCircleThetaSum α (fun j : Fin n ↦ (realGrid n j : UnitAddCircle)) ↔
        AddCircle.IsEquispaced x) := by
  obtain ⟨N₁, hN₁_ge, hN₁⟩ := optimal_config_exp_close_to_equispaced hα
  obtain ⟨N₂, _, hN₂⟩ := perturbedThetaSum_midpoint_lt_equispaced hα
  refine ⟨max N₁ N₂, hN₁_ge.trans (le_max_left _ _), fun n hn x ↦ ?_⟩
  let grid : Fin n → UnitAddCircle := fun j ↦ (realGrid n j : UnitAddCircle)
  by_cases hge : minCircleThetaSum α grid ≤ minCircleThetaSum α x
  · obtain ⟨perm, z, η, hsum_η, _, hη4, hx_eq⟩ :=
      hN₁ n ((le_max_left N₁ N₂).trans hn) x hge
    have hη_zero : ∀ j : Fin n, η j = 0 := by
      by_contra! hne_η
      let ε : Fin n → ℝ := fun j ↦ -η j
      have hsum_ε : ∑ j : Fin n, ε j = 0 := by
        dsimp only [ε]; rw [Finset.sum_neg_distrib, hsum_η, neg_zero]
      have hε4 : ∀ j : Fin n, |ε j| ≤ 1 / (1000 * (n : ℝ) ^ 4) := fun j ↦ by
        dsimp only [ε]; rw [abs_neg]; exact hη4 j
      obtain ⟨j₀, hj₀⟩ := hne_η
      obtain ⟨ℓ, hℓ_lt⟩ := hN₂ n ((le_max_right N₁ N₂).trans hn) ε hsum_ε hε4
        ⟨j₀, neg_ne_zero.mpr hj₀⟩
      have hcomp : x ∘ perm =
          fun j : Fin n ↦ (((j : ℝ) / n - ε j : ℝ) : UnitAddCircle) + (z : UnitAddCircle) := by
        ext j; dsimp only [Function.comp_apply, ε]; rw [hx_eq j, ← AddCircle.coe_add]; congr 1; ring
      have hmin_eq : minCircleThetaSum α x =
          minCircleThetaSum α (fun j : Fin n ↦ (((j : ℝ) / n - ε j : ℝ) : UnitAddCircle)) := by
        rw [← minCircleThetaSum_comp_equiv α x perm, hcomp, minCircleThetaSum_add_const]
      have hle_mid := minCircleThetaSum_le hα
        (fun j : Fin n ↦ (((j : ℝ) / n - ε j : ℝ) : UnitAddCircle))
        ((((ℓ : ℝ) + 1 / 2) / n : ℝ) : UnitAddCircle)
      rw [circleThetaSum_coe, ← hmin_eq] at hle_mid
      linarith
    have hequisp : AddCircle.IsEquispaced x := by
      rw [AddCircle.isEquispaced_def]
      refine ⟨perm, (z : UnitAddCircle), fun j ↦ ?_⟩
      rw [hx_eq j, hη_zero j, add_zero, AddCircle.coe_add]
    have heq_min := minCircleThetaSum_eq_of_isEquispaced α hequisp
    exact ⟨heq_min.le, ⟨fun _ ↦ hequisp, fun _ ↦ heq_min⟩⟩
  · push Not at hge
    refine ⟨hge.le, ⟨fun heq ↦ absurd heq hge.ne, fun hequisp ↦ ?_⟩⟩
    exact absurd (minCircleThetaSum_eq_of_isEquispaced α hequisp) hge.ne

/-- **Main Result for `realGaussSum` at arbitrary period $P > 0$**: for every $P > 0$ and
$\alpha > 0$, there exists $N \ge 2$ depending only on $P$ and $\alpha$ such that for all
$n \ge N$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$, `minRealGaussSum P α (fun j ↦ P * x j)` is
maximized if and only if `x` projects to an equispaced configuration on `UnitAddCircle`. -/
theorem realGaussSum_min_maximized_eventually {P α : ℝ} (hP : 0 < P) (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → ℝ,
      minRealGaussSum P α (fun j ↦ P * x j) ≤ minRealGaussSum P α (fun j ↦ P * realGrid n j) ∧
      (minRealGaussSum P α (fun j ↦ P * x j) = minRealGaussSum P α (fun j ↦ P * realGrid n j) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  have hα' : 0 < 1 / (α * P ^ 2) := by positivity
  obtain ⟨N, hN2, hN⟩ := circleThetaSum_min_maximized_eventually hα'
  refine ⟨N, hN2, fun n hn x ↦ ?_⟩
  obtain ⟨hle, hiff⟩ := hN n hn (fun j ↦ (x j : UnitAddCircle))
  have hc_pos : 0 < 1 / (P * Real.sqrt α) := by positivity
  have hdiv_x : (fun j : Fin n ↦ ((P * x j) / P : UnitAddCircle)) =
      fun j : Fin n ↦ (x j : UnitAddCircle) := by ext j; rw [mul_div_cancel_left₀ _ hP.ne']
  have hdiv_g : (fun j : Fin n ↦ ((P * realGrid n j) / P : UnitAddCircle)) =
      fun j : Fin n ↦ (realGrid n j : UnitAddCircle) := by ext j; rw [mul_div_cancel_left₀ _ hP.ne']
  rw [minRealGaussSum_eq_mul_minCircleThetaSum hP hα,
    minRealGaussSum_eq_mul_minCircleThetaSum hP hα, hdiv_x, hdiv_g]
  exact ⟨mul_le_mul_of_nonneg_left hle hc_pos.le, (mul_right_inj' hc_pos.ne').trans hiff⟩

/-- **Main Result for unit-period `realGaussSum 1 α`**: for every $\alpha > 0$, there exists
$N \ge 2$ depending only on $\alpha$ such that for all $n \ge N$ and
$x : \mathrm{Fin}\,n \to \mathbb{R}$, `minRealGaussSum 1 α x` is maximized if and only if `x`
projects to an equispaced configuration on `UnitAddCircle`. -/
theorem realGaussSum_one_min_maximized_eventually {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → ℝ,
      minRealGaussSum 1 α x ≤ minRealGaussSum 1 α (realGrid n) ∧
      (minRealGaussSum 1 α x = minRealGaussSum 1 α (realGrid n) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  obtain ⟨N, hN2, hN⟩ := realGaussSum_min_maximized_eventually one_pos hα
  exact ⟨N, hN2, fun n hn x ↦ by simpa only [one_mul] using hN n hn x⟩

/-- **Main Result for $P$-periodic real-line configurations `periodicConfig P x`**: for every
$P > 0$ and $\alpha > 0$, there exists $N \ge 2$ depending only on $P$ and $\alpha$ such that for
all $n \ge N$ and every injective configuration $x : \mathrm{Fin}\,n \to [0, 1)$, the minimum
Gaussian polarization
$\inf_{y \in \mathbb{R}} \sum_{\gamma \in \Gamma} e^{-\pi \alpha (y - \gamma)^2}$ is maximized if
and only if `x` is periodically equispaced. -/
theorem periodicConfig_min_maximized_eventually {P α : ℝ} (hP : 0 < P) (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → ℝ,
      (∀ j, x j ∈ Set.Ico (0 : ℝ) 1) → Function.Injective x →
      sInf (Set.range fun y ↦ ∑' γ : periodicConfig P x, phiGauss α (y - γ)) ≤
        sInf (Set.range fun y ↦ ∑' γ : periodicConfig P (realGrid n), phiGauss α (y - γ)) ∧
      (sInf (Set.range fun y ↦ ∑' γ : periodicConfig P x, phiGauss α (y - γ)) =
          sInf (Set.range fun y ↦ ∑' γ : periodicConfig P (realGrid n), phiGauss α (y - γ)) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) := by
  obtain ⟨N, hN2, hN⟩ := realGaussSum_min_maximized_eventually hP hα
  refine ⟨N, hN2, fun n hn x hx_mem hx_inj ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (hN2.trans hn)
  have hfun_x : (fun y : ℝ ↦ ∑' γ : periodicConfig P x, phiGauss α (y - γ)) =
      realGaussSum P α (fun j ↦ P * x j) :=
    funext (tsum_periodicConfig_eq_realGaussSum hP hα hx_mem hx_inj)
  have hfun_g : (fun y : ℝ ↦ ∑' γ : periodicConfig P (realGrid n), phiGauss α (y - γ)) =
      realGaussSum P α (fun j ↦ P * realGrid n j) :=
    funext (tsum_periodicConfig_eq_realGaussSum hP hα (realGrid_mem_Ico hn_pos)
      (realGrid_injective n))
  rw [hfun_x, hfun_g, ← minRealGaussSum_def, ← minRealGaussSum_def]
  exact hN n hn x

/-- **Main Result for $1$-periodic configurations of density $n$ on $\mathbb{R}$**: for every
$\alpha > 0$, there exists $N \ge 2$ depending only on $\alpha$ such that for all $n \ge N$ and
every injective configuration $x : \mathrm{Fin}\,n \to [0, 1)$, among all $1$-periodic
configurations $\Gamma = \bigcup_{j=0}^{n-1} (\mathbb{Z} + x_j)$, the minimum Gaussian sum
$\inf_{y \in \mathbb{R}} \sum_{\gamma \in \Gamma} e^{-\pi \alpha (y - \gamma)^2}$ is maximized if
and only if `x` is periodically equispaced. -/
theorem periodicConfig_one_min_maximized_eventually {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ x : Fin n → ℝ,
      (∀ j, x j ∈ Set.Ico (0 : ℝ) 1) → Function.Injective x →
      sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 x, phiGauss α (y - γ)) ≤
        sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y - γ)) ∧
      (sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 x, phiGauss α (y - γ)) =
          sInf (Set.range fun y ↦ ∑' γ : periodicConfig 1 (realGrid n), phiGauss α (y - γ)) ↔
        AddCircle.IsEquispaced (fun j ↦ (x j : UnitAddCircle))) :=
  periodicConfig_min_maximized_eventually one_pos hα

end Papers.arxiv_2305_01532

end
