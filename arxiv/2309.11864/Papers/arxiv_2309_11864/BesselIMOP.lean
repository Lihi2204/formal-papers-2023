module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "A Golub-Welsch version
   for simultaneous Gaussian quadrature", arXiv:2309.11864v1, https://arxiv.org/abs/2309.11864,
   DOI: https://doi.org/10.1007/s11075-024-01767-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11864.BesselIWeights
public import Papers.arxiv_2309_11864.GeneralTheory

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Modified Bessel `(I_ν, I_{ν+1})` Type II Multiple Orthogonal Polynomials and Recurrences

Formalization of the Type II theory in Section 2.3 (derivative-induction stepline normality for
all `N : ℕ`, `Property 3` raising relation `(P_n^ν)' = n P_{n-1}^{ν+1}`, explicit stepline
polynomials `P_n^ν`, and `Property 4` four-term recurrences) of Walter Van Assche,
*A Golub-Welsch version for simultaneous Gaussian quadrature* (`arXiv:2309.11864v1`), proved under
standard Lean axioms. Type I raising-lowering identities and Section 6.2 Golub–Welsch witnesses
are formalized in `Papers.arxiv_2309_11864.BesselIGolubWelsch`.

## Main declarations

* `Papers.arxiv_2309_11864.isNormalMultiIndex_besselIPair_stepline`,
  `Papers.arxiv_2309_11864.derivative_typeIIMOP_besselIPair`:
  stepline normality for all `N` (`-1 < ν`, `0 < c`) and `Property 3` for Type II polynomials
  `P_n^ν`.
* `Papers.arxiv_2309_11864.besselIRecB` (`_def`), `Papers.arxiv_2309_11864.besselIRecC`
  (`_def`, `_zero`), `Papers.arxiv_2309_11864.besselIRecD` (`_def`, `_zero`, `_one`),
  `Papers.arxiv_2309_11864.besselISteplinePoly` (`_zero`, `_succ`, `_recurrence`, `monic_`,
  `natDegree_`, `_sub_shift`, `derivative_`):
  explicit four-term stepline polynomials `P_n^ν` and parameter-shift / derivative identities.
* `Papers.arxiv_2309_11864.integral_sq_besselIMeasure`,
  `Papers.arxiv_2309_11864.typeIIMOP_besselIPair_stepline`,
  `Papers.arxiv_2309_11864.isTypeIIMOP_besselISteplinePoly`,
  `Papers.arxiv_2309_11864.typeIIMOP_besselIPair_recurrence`,
  `Papers.arxiv_2309_11864.steplineRecCoeff_besselIPair_zero`,
  `Papers.arxiv_2309_11864.steplineRecCoeff_besselIPair_one`,
  `Papers.arxiv_2309_11864.steplineRecCoeff_besselIPair_two`:
  second moment evaluation, identification of canonical `typeIIMOP` with `besselISteplinePoly`,
  and `Property 4` four-term stepline recurrence.

## Source correspondence

`main.tex` (`arXiv:2309.11864v1`, Section 2.3):
* Stepline normality and `Property 3` for `P_n^ν`:
  `isNormalMultiIndex_besselIPair_stepline`, `derivative_typeIIMOP_besselIPair`,
  `derivative_besselISteplinePoly`.
* `Property 4` four-term recurrence for `P_n^ν`:
  `besselIRecB`, `besselIRecC`, `besselIRecD`, `typeIIMOP_besselIPair_stepline`,
  `typeIIMOP_besselIPair_recurrence`, `steplineRecCoeff_besselIPair_zero`/`_one`/`_two`.

## Formalization Notes

None for the Type II statements in this file (see `BesselIGolubWelsch` and
`README.md#formalization-notes` for the
Type I `Property 3` factor `-n`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11864

open Filter MeasureTheory Polynomial Set
open scoped Matrix Topology

/-! ### Section 1: Stepline Normality and Property 3 for `P_n^ν` (`-1 < ν`, `0 < c`) -/

private lemma hasFiniteMoments_besselIPair {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (j : Fin 2) :
    HasFiniteMoments (besselIPair ν c j) := by
  fin_cases j
  · simpa using hasFiniteMoments_besselIMeasure hν hc
  · simpa using hasFiniteMoments_besselIMeasure (by linarith : -1 < ν + 1) hc

private lemma steplineIndex_two_fst_succ (N : ℕ) :
    steplineIndex 2 (N + 1) 0 = steplineIndex 2 N 1 + 1 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;>
    simp [steplineIndex_two_odd, steplineIndex_two_even, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma steplineIndex_two_snd_succ (N : ℕ) :
    steplineIndex 2 (N + 1) 1 = steplineIndex 2 N 0 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;>
    simp [steplineIndex_two_odd, steplineIndex_two_even, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]

private lemma steplineIndex_two_snd_le_fst (N : ℕ) :
    steplineIndex 2 N 1 ≤ steplineIndex 2 N 0 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩ <;>
    simp [steplineIndex_two_even, steplineIndex_two_odd]

private lemma steplineIndex_two_fst_ge (N : ℕ) : N ≤ 2 * steplineIndex 2 N 0 := by
  have := Nat.div_add_mod N 2; have := Nat.mod_lt N two_pos
  simp only [steplineIndex_def, Fin.val_zero]; split_ifs <;> omega

private lemma derivative_mem_degreeLT {N : ℕ} {P : ℝ[X]} (hP : P ∈ degreeLT ℝ (N + 1)) :
    P.derivative ∈ degreeLT ℝ N := by
  rw [mem_degreeLT] at hP ⊢; rcases eq_or_ne P.derivative 0 with h0 | hne
  · simp [h0]
  · have hPne : P ≠ 0 := fun h ↦ hne (by simp [h])
    have hP_lt : P.natDegree < N + 1 := by rwa [degree_eq_natDegree hPne, Nat.cast_lt] at hP
    have hd_lt := degree_derivative_lt hPne
    rw [degree_eq_natDegree hne, degree_eq_natDegree hPne, Nat.cast_lt] at hd_lt
    rw [degree_eq_natDegree hne, Nat.cast_lt]; omega

private lemma integrableOn_eval_mul_besselIWeight {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (q : ℝ[X]) : IntegrableOn (fun x : ℝ ↦ q.eval x * besselIWeight ν c x) (Ioi 0) :=
  (integrable_besselIMeasure_iff hν c q.eval).mp
    (integrable_eval_of_hasFiniteMoments (hasFiniteMoments_besselIMeasure hν hc) q)

private lemma integrableOn_eval_pow_besselIWeight {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c)
    (p : ℝ[X]) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ p.eval x * x ^ k * besselIWeight μ c x) (Ioi 0) :=
  (integrableOn_eval_mul_besselIWeight hμ hc (p * X ^ k)).congr_fun
    (fun x _ ↦ by simp [eval_mul, eval_pow, eval_X, mul_assoc]) measurableSet_Ioi

private lemma integrableOn_cmul_eval_pow_besselIWeight {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c)
    (a : ℝ) (p : ℝ[X]) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ a * (p.eval x * x ^ k * besselIWeight μ c x)) (Ioi 0) :=
  (integrableOn_eval_mul_besselIWeight hμ hc (C a * (p * X ^ k))).congr_fun
    (fun x _ ↦ by simp [eval_mul, eval_C, eval_pow, eval_X]; ring) measurableSet_Ioi

private lemma tendsto_eval_mul_besselIWeight_atTop {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (q : ℝ[X]) : Tendsto (fun x : ℝ ↦ q.eval x * besselIWeight ν c x) atTop (𝓝 0) := by
  rw [show (fun x : ℝ ↦ q.eval x * besselIWeight ν c x) = fun x ↦
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (x ^ k * besselIWeight ν c x) by
    ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]; classical
  have hfin (s : Finset ℕ) : Tendsto (fun x : ℝ ↦
      ∑ k ∈ s, q.coeff k * (x ^ k * besselIWeight ν c x)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      simpa using ((tendsto_pow_mul_besselIWeight_atTop hν hc k).const_mul (q.coeff k)).add ih
  exact hfin (Finset.range (q.natDegree + 1))

private lemma tendsto_eval_mul_pow_besselIWeight_add_one_nhdsGT_zero {μ c : ℝ} (hμ : -1 < μ)
    (q : ℝ[X]) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ q.eval x * x ^ k * besselIWeight (μ + 1) c x) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_assoc] using (((q.continuous.mul (continuous_pow k)).tendsto 0).mono_left
    nhdsWithin_le_nhds).mul (tendsto_besselIWeight_add_one_nhdsGT_zero hμ c)

private lemma integral_Ioi_deriv_eq_zero_of_zero {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hgt : Tendsto f (𝓝[>] 0) (𝓝 0)) (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' (Ioi 0)) (htop : Tendsto f atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), f' x = 0 := by
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, hf0, show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext; simp [le_iff_lt_or_eq],
      nhdsWithin_insert]
    exact Filter.Tendsto.sup (by simpa [hf0] using tendsto_pure_nhds f 0) hgt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop, hf0, sub_zero]

private lemma integral_Ioi_besselIWeight_one {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), besselIWeight μ c x = c ^ (-(μ + 1)) * Real.exp (1 / c) := by
  simpa using (integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ c
    (fun _ ↦ (1 : ℝ))).trans (integral_besselIMeasure_one hμ hc)

private lemma integral_Ioi_ibp_besselIWeight {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c)
    (P : ℝ[X]) (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), P.derivative.eval x * x ^ k * besselIWeight (μ + 1) c x) +
        (if k = 0 then (0 : ℝ) else (k : ℝ) * ∫ x in Ioi (0 : ℝ),
          P.eval x * x ^ (k - 1) * besselIWeight (μ + 1) c x) +
        (∫ x in Ioi (0 : ℝ), P.eval x * x ^ k * besselIWeight μ c x) -
        c * ∫ x in Ioi (0 : ℝ), P.eval x * x ^ k * besselIWeight (μ + 1) c x = 0 := by
  let f : ℝ → ℝ := fun x ↦ P.eval x * x ^ k * besselIWeight (μ + 1) c x
  let g1 : ℝ → ℝ := fun x ↦ P.derivative.eval x * x ^ k * besselIWeight (μ + 1) c x
  let g2 : ℝ → ℝ := fun x ↦
    if k = 0 then 0 else (k : ℝ) * (P.eval x * x ^ (k - 1) * besselIWeight (μ + 1) c x)
  let g3 : ℝ → ℝ := fun x ↦ P.eval x * x ^ k * besselIWeight μ c x
  let g4 : ℝ → ℝ := fun x ↦ c * (P.eval x * x ^ k * besselIWeight (μ + 1) c x)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (g1 x + g2 x + g3 x - g4 x) x := fun x hx ↦ by
    refine (((P.hasDerivAt x).mul (hasDerivAt_pow k x)).mul
      (hasDerivAt_besselIWeight_add_one μ c (mem_Ioi.mp hx))).congr_deriv ?_
    rcases k with _ | k'
    · simp [g1, g2, g3, g4]; ring
    · simp only [g1, g2, g3, g4, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Pi.mul_apply, Nat.cast_add, Nat.cast_one]; ring
  have hμ1 : -1 < μ + 1 := by linarith
  have h1 := integrableOn_eval_pow_besselIWeight hμ1 hc P.derivative k
  have h2 : IntegrableOn g2 (Ioi 0) := by
    rcases k with _ | k'
    · simp [g2]
    · simpa [g2] using integrableOn_cmul_eval_pow_besselIWeight hμ1 hc (k' + 1 : ℝ) P k'
  have h3 := integrableOn_eval_pow_besselIWeight hμ hc P k
  have h4 := integrableOn_cmul_eval_pow_besselIWeight hμ1 hc c P k
  have hftc := integral_Ioi_deriv_eq_zero_of_zero
    (by simp [f, besselIWeight_of_nonpos] : f 0 = 0)
    (tendsto_eval_mul_pow_besselIWeight_add_one_nhdsGT_zero hμ P k) hderiv
    (((h1.add h2).add h3).sub h4)
    ((tendsto_eval_mul_besselIWeight_atTop hμ1 hc (P * X ^ k)).congr fun x ↦ by simp [f, mul_assoc])
  have h12 := integral_add h1 h2; have h123 := integral_add (h1.add h2) h3
  have h1234 := integral_sub ((h1.add h2).add h3) h4
  dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234; rw [h1234, h123, h12] at hftc
  have hg2 : (∫ x in Ioi (0 : ℝ), g2 x) = if k = 0 then (0 : ℝ) else (k : ℝ) *
      ∫ x in Ioi (0 : ℝ), P.eval x * x ^ (k - 1) * besselIWeight (μ + 1) c x := by
    rcases k with _ | k'
    · simp [g2]
    · simp only [g2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, integral_const_mul]
  rwa [hg2, show (∫ x in Ioi (0 : ℝ), g4 x) = c * ∫ x in Ioi (0 : ℝ),
    P.eval x * x ^ k * besselIWeight (μ + 1) c x by dsimp [g4]; rw [integral_const_mul]]
    at hftc

private lemma isTypeIIMOP_derivative_besselIPair {N : ℕ} {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    {P : ℝ[X]} (hP : IsTypeIIMOP (besselIPair ν c) (steplineIndex 2 (N + 1)) P) :
    IsTypeIIMOP (besselIPair (ν + 1) c) (steplineIndex 2 N) P.derivative := by
  have hμ1 : -1 < ν + 1 := by linarith
  have hμ2 : -1 < ν + 2 := by linarith
  rw [isTypeIIMOP_iff_of_hasFiniteMoments (hasFiniteMoments_besselIPair hμ1 hc)]
  refine ⟨mem_degreeLE.mpr ?_, fun j k hk ↦ ?_⟩
  · have hPle := mem_degreeLE.mp hP.mem_degreeLE
    rw [multiIndexNorm_steplineIndex (by omega)] at hPle ⊢
    rcases eq_or_ne P.derivative 0 with h0 | hne
    · simp [h0]
    · have hPne : P ≠ 0 := fun h ↦ hne (by simp [h])
      have hP_le : P.natDegree ≤ N + 1 := by rwa [degree_eq_natDegree hPne, Nat.cast_le] at hPle
      have hd_lt := degree_derivative_lt hPne
      rw [degree_eq_natDegree hne, degree_eq_natDegree hPne, Nat.cast_lt] at hd_lt
      rw [degree_eq_natDegree hne, Nat.cast_le]; omega
  · have hP0 (m : ℕ) (hm : m < steplineIndex 2 (N + 1) 0) :
        ∫ x in Ioi (0 : ℝ), P.eval x * x ^ m * besselIWeight ν c x = 0 := by
      rw [integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hν c]
      simpa [besselIPair_zero] using hP.integral_mul_pow (j := 0) hm
    have hP1 (m : ℕ) (hm : m < steplineIndex 2 (N + 1) 1) :
        ∫ x in Ioi (0 : ℝ), P.eval x * x ^ m * besselIWeight (ν + 1) c x = 0 := by
      rw [integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ1 c]
      simpa [besselIPair_one] using hP.integral_mul_pow (j := 1) hm
    fin_cases j
    · have hk1 : k < steplineIndex 2 (N + 1) 1 := by simpa [steplineIndex_two_snd_succ N] using hk
      have hk0 := lt_of_lt_of_le hk1 (steplineIndex_two_snd_le_fst (N + 1))
      have hibp := integral_Ioi_ibp_besselIWeight hν hc P k
      have hi2 : (if k = 0 then (0 : ℝ) else (k : ℝ) * ∫ x in Ioi (0 : ℝ),
          P.eval x * x ^ (k - 1) * besselIWeight (ν + 1) c x) = 0 := by
        rcases k with _ | k'
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hP1 k' (by omega), mul_zero]
      rw [hi2, add_zero, hP0 k hk0, add_zero, hP1 k hk1, mul_zero, sub_zero] at hibp
      simpa [besselIPair_zero, ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ1 c]
        using hibp
    · have hk0 : k + 1 < steplineIndex 2 (N + 1) 0 := by
        have := steplineIndex_two_fst_succ N; dsimp at hk; omega
      have hk1 : k < steplineIndex 2 (N + 1) 1 := lt_of_lt_of_le (by dsimp at hk; exact hk)
        (by rw [steplineIndex_two_snd_succ N]; exact steplineIndex_two_snd_le_fst N)
      have hP2 (m : ℕ) (hm : m ≤ k) :
          ∫ x in Ioi (0 : ℝ), P.eval x * x ^ m * besselIWeight (ν + 2) c x = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦
          P.eval x * x ^ (m + 1) * besselIWeight ν c x -
            (ν + 1) * (P.eval x * x ^ m * besselIWeight (ν + 1) c x)) fun x hx ↦ by
              dsimp only; rw [besselIWeight_add_two ν c (mem_Ioi.mp hx), pow_succ]; ring,
          integral_sub (integrableOn_eval_pow_besselIWeight hν hc P (m + 1))
            (integrableOn_cmul_eval_pow_besselIWeight hμ1 hc (ν + 1) P m),
          integral_const_mul, hP0 (m + 1) (by omega), hP1 m (by omega), mul_zero, sub_zero]
      have hibp := integral_Ioi_ibp_besselIWeight hμ1 hc P k
      rw [show ν + 1 + 1 = ν + 2 by ring] at hibp
      have hi2 : (if k = 0 then (0 : ℝ) else (k : ℝ) * ∫ x in Ioi (0 : ℝ),
          P.eval x * x ^ (k - 1) * besselIWeight (ν + 2) c x) = 0 := by
        rcases k with _ | k'
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hP2 k' (Nat.le_succ k'), mul_zero]
      rw [hi2, add_zero, hP1 k hk1, add_zero, hP2 k le_rfl, mul_zero, sub_zero] at hibp
      simpa [besselIPair_one, show ν + 1 + 1 = ν + 2 by ring,
        ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ2 c] using hibp

private lemma poly_eq_C_of_derivative_eq_zero {P : ℝ[X]} (h : P.derivative = 0) :
    P = C (P.coeff 0) := by
  rcases eq_or_ne P 0 with rfl | hPne
  · simp
  · have hnd : P.natDegree = 0 := by
      by_contra hpos; have h1 : 1 ≤ P.natDegree := Nat.pos_of_ne_zero hpos
      have hc_top : P.derivative.coeff (P.natDegree - 1) =
          P.coeff P.natDegree * (P.natDegree : ℝ) := by
        rw [coeff_derivative, Nat.sub_add_cancel h1, ← Nat.cast_succ]; congr 2; omega
      rw [h, coeff_zero] at hc_top
      exact absurd hc_top.symm
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hPne) (Nat.cast_ne_zero.mpr hpos))
    exact eq_C_of_natDegree_eq_zero hnd

/-- Stepline normality of `besselIPair ν c` for all `N : ℕ`, `-1 < ν`, and `0 < c`. -/
theorem isNormalMultiIndex_besselIPair_stepline {c : ℝ} (hc : 0 < c) :
    ∀ (N : ℕ) {ν : ℝ}, -1 < ν → IsNormalMultiIndex (besselIPair ν c) (steplineIndex 2 N)
  | 0, ν, hν => by
    simpa [steplineIndex_zero] using isNormalMultiIndex_zero (hasFiniteMoments_besselIPair hν hc)
  | N + 1, ν, hν => by
    have hmom := hasFiniteMoments_besselIPair hν hc; rw [isNormalMultiIndex_iff]
    refine ⟨hmom, ((isNormalMultiIndex_tfae hmom (steplineIndex 2 (N + 1))).out 1 3).mpr
      fun P hP hPdeg ↦ ?_⟩
    rw [multiIndexNorm_steplineIndex (by omega)] at hPdeg
    have ih := isNormalMultiIndex_besselIPair_stepline hc N (by linarith : -1 < ν + 1)
    have ih' := isNormalMultiIndex_iff.mp ih
    have h13 := (isNormalMultiIndex_tfae ih'.1 (steplineIndex 2 N)).out 1 3
    have hderiv0 : P.derivative = 0 := h13.mp ih'.2 P.derivative
      (isTypeIIMOP_derivative_besselIPair hν hc hP)
      (by rw [multiIndexNorm_steplineIndex (by omega)]; exact derivative_mem_degreeLT hPdeg)
    have hPC := poly_eq_C_of_derivative_eq_zero hderiv0
    have hk0 : 0 < steplineIndex 2 (N + 1) 0 := by rw [steplineIndex_two_fst_succ N]; omega
    have hint0 := hP.integral_mul_pow (j := 0) hk0; rw [hPC] at hint0
    simp only [eval_C, pow_zero, mul_one, besselIPair_zero] at hint0
    rw [show (fun _ : ℝ ↦ P.coeff 0) = fun _ ↦ P.coeff 0 * (1 : ℝ) by ext; ring,
      integral_const_mul] at hint0
    have hpos : 0 < ∫ _ : ℝ, (1 : ℝ) ∂besselIMeasure ν c := by
      rw [integral_besselIMeasure_one hν hc]; positivity
    rw [hPC, (mul_eq_zero.mp hint0).resolve_right hpos.ne', map_zero]

/-- **Property 3** for Type II multiple orthogonal polynomials `P_n^ν`:
`derivative (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)) =
  C N * typeIIMOP (besselIPair (ν + 1) c) (steplineIndex 2 (N - 1))`. -/
theorem derivative_typeIIMOP_besselIPair {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    ∀ N : ℕ, (typeIIMOP (besselIPair ν c) (steplineIndex 2 N)).derivative =
      C (N : ℝ) * typeIIMOP (besselIPair (ν + 1) c) (steplineIndex 2 (N - 1))
  | 0 => by simp [steplineIndex_zero]
  | n + 1 => by
    have hμ1 : -1 < ν + 1 := by linarith
    let P := typeIIMOP (besselIPair ν c) (steplineIndex 2 (n + 1))
    have hPm : P.Monic := monic_typeIIMOP _ _
    have hPd : P.natDegree = n + 1 := by
      rw [natDegree_typeIIMOP, multiIndexNorm_steplineIndex (by omega)]
    have hd_orth := isTypeIIMOP_derivative_besselIPair hν hc
      (isTypeIIMOP_typeIIMOP (isNormalMultiIndex_besselIPair_stepline hc (n + 1) hν))
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hlead : P.derivative.coeff n = (n + 1 : ℝ) := by
      have hc' : P.derivative.coeff n = P.coeff (n + 1) * ((n : ℝ) + 1) := by rw [coeff_derivative]
      rw [hc', show P.coeff (n + 1) = 1 by simpa [hPd] using hPm.coeff_natDegree, one_mul]
    have hd_deg_le : P.derivative.degree ≤ (n : WithBot ℕ) := by
      have hmem := mem_degreeLE.mp hd_orth.mem_degreeLE
      rwa [multiIndexNorm_steplineIndex (by omega)] at hmem
    have hne : P.derivative ≠ 0 := fun h0 ↦ by rw [h0, coeff_zero] at hlead; exact hn1 hlead.symm
    have hd_nd : P.derivative.natDegree = n := by
      have h1 : P.derivative.natDegree ≤ n := by
        rwa [degree_eq_natDegree hne, Nat.cast_le] at hd_deg_le
      have h2 := le_natDegree_of_ne_zero (by rw [hlead]; exact hn1); omega
    have hmonic : (C (n + 1 : ℝ)⁻¹ * P.derivative).Monic := by
      rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hn1), hd_nd, coeff_C_mul, hlead,
        inv_mul_cancel₀ hn1]
    have heq := eq_typeIIMOP_of_isTypeIIMOP (isNormalMultiIndex_besselIPair_stepline hc n hμ1)
      hmonic (by rw [← smul_eq_C_mul]; exact hd_orth.smul _)
    have hmul := congrArg (C (n + 1 : ℝ) * ·) heq
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hn1, map_one, one_mul] at hmul; simpa [P] using hmul

/-! ### Section 2: Explicit Type II Stepline Polynomials and Property 4 -/

/-- Diagonal stepline recurrence coefficient `b_n = (1 + c * (ν + 2 * n + 1)) / c ^ 2`. -/
def besselIRecB (ν c : ℝ) (n : ℕ) : ℝ := (1 + c * (ν + 2 * (n : ℝ) + 1)) / c ^ 2

/-- Definitional unfolding of `Polynomial.besselIRecB`. -/
lemma besselIRecB_def (ν c : ℝ) (n : ℕ) :
    besselIRecB ν c n = (1 + c * (ν + 2 * (n : ℝ) + 1)) / c ^ 2 := by rw [besselIRecB]

/-- First subdiagonal stepline recurrence coefficient `c_n = n * (2 + c * (ν + n)) / c ^ 3`. -/
def besselIRecC (ν c : ℝ) (n : ℕ) : ℝ := (n : ℝ) * (2 + c * (ν + (n : ℝ))) / c ^ 3

/-- Definitional unfolding of `Polynomial.besselIRecC`. -/
lemma besselIRecC_def (ν c : ℝ) (n : ℕ) :
    besselIRecC ν c n = (n : ℝ) * (2 + c * (ν + (n : ℝ))) / c ^ 3 := by rw [besselIRecC]

/-- Second subdiagonal stepline recurrence coefficient `d_n = n * (n - 1) / c ^ 4`. -/
def besselIRecD (c : ℝ) (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) / c ^ 4

/-- Definitional unfolding of `Polynomial.besselIRecD`. -/
lemma besselIRecD_def (c : ℝ) (n : ℕ) :
    besselIRecD c n = (n : ℝ) * ((n : ℝ) - 1) / c ^ 4 := by rw [besselIRecD]

@[simp, grind =] lemma besselIRecC_zero (ν c : ℝ) : besselIRecC ν c 0 = 0 := by
  simp [besselIRecC_def]
@[simp, grind =] lemma besselIRecD_zero (c : ℝ) : besselIRecD c 0 = 0 := by simp [besselIRecD_def]
@[simp, grind =] lemma besselIRecD_one (c : ℝ) : besselIRecD c 1 = 0 := by simp [besselIRecD_def]

/-- Explicit stepline Type II multiple orthogonal polynomials `P_n^ν` for `(I_ν, I_{ν+1})`,
defined recursively by the four-term stepline recurrence. -/
def besselISteplinePoly (ν c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    (X - C (besselIRecB ν c n)) * besselISteplinePoly ν c n -
      C (besselIRecC ν c n) * besselISteplinePoly ν c (n - 1) -
      C (besselIRecD c n) * besselISteplinePoly ν c (n - 2)

@[simp, grind =] lemma besselISteplinePoly_zero (ν c : ℝ) : besselISteplinePoly ν c 0 = 1 := by
  rw [besselISteplinePoly]

lemma besselISteplinePoly_succ (ν c : ℝ) (n : ℕ) :
    besselISteplinePoly ν c (n + 1) = (X - C (besselIRecB ν c n)) * besselISteplinePoly ν c n -
      C (besselIRecC ν c n) * besselISteplinePoly ν c (n - 1) -
      C (besselIRecD c n) * besselISteplinePoly ν c (n - 2) := by rw [besselISteplinePoly]

/-- Four-term recurrence satisfied by `besselISteplinePoly ν c`. -/
theorem besselISteplinePoly_recurrence (ν c : ℝ) (n : ℕ) :
    X * besselISteplinePoly ν c n =
      besselISteplinePoly ν c (n + 1) +
        C (besselIRecB ν c n) * besselISteplinePoly ν c n +
        C (besselIRecC ν c n) * besselISteplinePoly ν c (n - 1) +
        C (besselIRecD c n) * besselISteplinePoly ν c (n - 2) := by
  rw [besselISteplinePoly_succ]; ring

private lemma besselISteplinePoly_monic_natDegree (ν c : ℝ) :
    ∀ n : ℕ, (besselISteplinePoly ν c n).Monic ∧ (besselISteplinePoly ν c n).natDegree = n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have ihn := ih n (by omega); have ih1 := ih (n - 1) (by omega)
      have ih2 := ih (n - 2) (by omega)
      have hlead : ((X - C (besselIRecB ν c n)) * besselISteplinePoly ν c n).Monic :=
        (monic_X_sub_C _).mul ihn.1
      have hlead_deg :
          ((X - C (besselIRecB ν c n)) * besselISteplinePoly ν c n).natDegree = n + 1 := by
        rw [natDegree_mul (monic_X_sub_C _).ne_zero ihn.1.ne_zero, natDegree_X_sub_C, ihn.2]; ring
      have hC_lt (a : ℝ) {p : ℝ[X]} (hp : p.natDegree < n + 1) :
          (C a * p).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
        rcases eq_or_ne (C a * p) 0 with h0 | hne
        · simp [h0]
        · rw [degree_eq_natDegree hne, Nat.cast_lt]; exact (natDegree_C_mul_le a p).trans_lt hp
      have hdeg1 := hC_lt (besselIRecC ν c n) (by rw [ih1.2]; omega)
      have hdeg2 := hC_lt (besselIRecD c n) (by rw [ih2.2]; omega)
      have hdeg_lead : ((X - C (besselIRecB ν c n)) * besselISteplinePoly ν c n).degree =
          ((n + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hlead.ne_zero, hlead_deg]
      have hd1 : ((X - C (besselIRecB ν c n)) * besselISteplinePoly ν c n -
          C (besselIRecC ν c n) * besselISteplinePoly ν c (n - 1)).degree =
            ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_sub_eq_left_of_degree_lt (hdeg1.trans_eq hdeg_lead.symm), hdeg_lead]
      have hm2 : (besselISteplinePoly ν c (n + 1)).Monic := by
        rw [besselISteplinePoly_succ]
        exact (hlead.sub_of_left (hdeg1.trans_eq hdeg_lead.symm)).sub_of_left
          (hdeg2.trans_eq hd1.symm)
      refine ⟨hm2, ?_⟩
      rw [besselISteplinePoly_succ, ← Nat.cast_inj (R := WithBot ℕ),
        ← degree_eq_natDegree (by rw [← besselISteplinePoly_succ]; exact hm2.ne_zero),
        degree_sub_eq_left_of_degree_lt (hdeg2.trans_eq hd1.symm), hd1]

/-- Monicity of `besselISteplinePoly ν c n`. -/
theorem monic_besselISteplinePoly (ν c : ℝ) (n : ℕ) : (besselISteplinePoly ν c n).Monic :=
  (besselISteplinePoly_monic_natDegree ν c n).1

/-- Exact degree `natDegree (besselISteplinePoly ν c n) = n`. -/
@[simp, grind =]
theorem natDegree_besselISteplinePoly (ν c : ℝ) (n : ℕ) :
    (besselISteplinePoly ν c n).natDegree = n := (besselISteplinePoly_monic_natDegree ν c n).2

private lemma besselISteplinePoly_shift_and_deriv (ν : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∀ N : ℕ,
      (besselISteplinePoly ν c N - besselISteplinePoly (ν + 1) c N =
        C ((N : ℝ) / c) * besselISteplinePoly (ν + 1) c (N - 1)) ∧
      ((besselISteplinePoly ν c N).derivative =
        C (N : ℝ) * besselISteplinePoly (ν + 1) c (N - 1)) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | k
    · simp
    · have hb : besselIRecB (ν + 1) c 0 - besselIRecB ν c 0 = 1 / c := by
        rw [besselIRecB_def, besselIRecB_def]; field_simp [hc]; ring
      rw [besselISteplinePoly_succ, besselISteplinePoly_succ]
      simp only [besselISteplinePoly_zero, besselIRecC_zero, besselIRecD_zero, map_zero, zero_mul,
        sub_zero, mul_one, Nat.add_sub_cancel]
      refine ⟨?_, by simp⟩
      have hC : C (besselIRecB (ν + 1) c 0) - C (besselIRecB ν c 0) = C (1 / c) := by
        rw [← map_sub, hb]
      rw [show C ((1 : ℕ) / c) = C (1 / c) by simp]; linear_combination hC
    · let P := besselISteplinePoly ν c; let Q := besselISteplinePoly (ν + 1) c
      have ih1 := ih (k + 1) (by omega); have ihk := ih k (by omega)
      have ihkm := ih (k - 1) (by omega); have hP_rec := besselISteplinePoly_succ ν c (k + 1)
      have hQ_rec := besselISteplinePoly_succ (ν + 1) c (k + 1)
      have hXQ := besselISteplinePoly_recurrence (ν + 1) c k
      have hP1 : P (k + 1) = Q (k + 1) + C (((k : ℝ) + 1) / c) * Q k := by
        simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
          eq_add_of_sub_eq' ih1.1
      have hPk : P k = Q k + C ((k : ℝ) / c) * Q (k - 1) := by linear_combination ihk.1
      have hPkm : P (k - 1) = Q (k - 1) + C (((k - 1 : ℕ) : ℝ) / c) * Q (k - 2) := by
        linear_combination ihkm.1
      have hC0 (a : ℝ) (ha : a = 0) : C a = 0 := by rw [ha, map_zero]
      have h3 : C ((k : ℝ) + 1) * C (besselIRecC (ν + 1) c k) -
          C (besselIRecC ν c (k + 1)) * C (k : ℝ) = 0 := by
        rw [← C_mul, ← C_mul, ← map_sub]; refine hC0 _ ?_
        simp [besselIRecC_def]; field_simp [hc]; ring
      have h4 : C ((k : ℝ) + 1) * C (besselIRecD c k) -
          C (besselIRecD c (k + 1)) * C ((k - 1 : ℕ) : ℝ) = 0 := by
        rw [← C_mul, ← C_mul, ← map_sub]; refine hC0 _ ?_
        rcases k with _ | k' <;> simp [besselIRecD_def]; field_simp [hc]; ring
      change (P (k + 2) - Q (k + 2) = C (((k + 2 : ℕ) : ℝ) / c) * Q (k + 1)) ∧
        ((P (k + 2)).derivative = C ((k + 2 : ℕ) : ℝ) * Q (k + 1))
      refine ⟨?_, ?_⟩
      · have h1 : C (besselIRecB (ν + 1) c (k + 1)) - C (besselIRecB ν c (k + 1)) -
            C (1 / c) = 0 := by
          rw [← map_sub, ← map_sub]; refine hC0 _ ?_; simp [besselIRecB_def]; field_simp [hc]; ring
        have h2 : C (1 / c) * C ((k : ℝ) + 1) * (C (besselIRecB (ν + 1) c k) -
            C (besselIRecB ν c (k + 1))) + (C (besselIRecC (ν + 1) c (k + 1)) -
            C (besselIRecC ν c (k + 1))) = 0 := by
          rw [← map_sub, ← map_sub, ← C_mul, ← C_mul, ← map_add]; refine hC0 _ ?_
          simp [besselIRecB_def, besselIRecC_def]; field_simp [hc]; ring
        have h3d : C (1 / c) * C ((k : ℝ) + 1) * C (besselIRecC (ν + 1) c k) -
            C (1 / c) * C (besselIRecC ν c (k + 1)) * C (k : ℝ) = 0 := by
          simpa [mul_assoc, mul_sub] using congrArg (C (1 / c) * ·) h3
        have h4d : C (1 / c) * C ((k : ℝ) + 1) * C (besselIRecD c k) -
            C (1 / c) * C (besselIRecD c (k + 1)) * C ((k - 1 : ℕ) : ℝ) = 0 := by
          simpa [mul_assoc, mul_sub] using congrArg (C (1 / c) * ·) h4
        dsimp only [P, Q] at hP1 hPk hPkm hP_rec hQ_rec ih1 ihk ihkm ⊢
        rw [hP_rec, hQ_rec, Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega, hP1, hPk, hPkm,
          show C (((k + 2 : ℕ) : ℝ) / c) = C (1 / c) + C (((k : ℝ) + 1) / c) by
            rw [← map_add]; congr 1; push_cast; field_simp [hc]; ring]
        simp only [show ((k : ℝ) + 1) / c = 1 / c * ((k : ℝ) + 1) by ring,
          show (k : ℝ) / c = 1 / c * (k : ℝ) by ring,
          show ((k - 1 : ℕ) : ℝ) / c = 1 / c * ((k - 1 : ℕ) : ℝ) by ring, C_mul]
        linear_combination C (1 / c) * C ((k : ℝ) + 1) * hXQ + Q (k + 1) * h1 +
          Q k * h2 + Q (k - 1) * h3d + Q (k - 2) * h4d
      · have hd1 : (P (k + 1)).derivative = C ((k : ℝ) + 1) * Q k := by
          simpa [Nat.add_sub_cancel] using ih1.2
        have hdkm : (P (k - 1)).derivative = C ((k - 1 : ℕ) : ℝ) * Q (k - 2) := ihkm.2
        dsimp only [P, Q] at hP1 hd1 ihk hdkm ⊢
        rw [hP_rec, Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega]
        simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, sub_zero, one_mul,
          zero_mul]
        rw [hd1, ihk.2, hdkm, hP1]
        have h1 : C ((k + 2 : ℕ) : ℝ) - 1 - C ((k : ℝ) + 1) = 0 := by
          rw [← C.map_one, ← map_sub, ← map_sub]; exact hC0 _ (by push_cast; ring)
        have h2 : C (((k : ℝ) + 1) / c) + C ((k : ℝ) + 1) *
            (C (besselIRecB (ν + 1) c k) - C (besselIRecB ν c (k + 1))) = 0 := by
          rw [← map_sub, ← C_mul, ← map_add]; refine hC0 _ ?_
          simp [besselIRecB_def]; field_simp [hc]; ring
        linear_combination C ((k : ℝ) + 1) * hXQ - Q (k + 1) * h1 +
          Q k * h2 + Q (k - 1) * h3 + Q (k - 2) * h4

/-- Parameter-shift identity for `besselISteplinePoly`:
`P_N^ν - P_N^{ν+1} = (N / c) * P_{N-1}^{ν+1}` (`c ≠ 0`). -/
theorem besselISteplinePoly_sub_shift (ν : ℝ) {c : ℝ} (hc : c ≠ 0) (N : ℕ) :
    besselISteplinePoly ν c N - besselISteplinePoly (ν + 1) c N =
      C ((N : ℝ) / c) * besselISteplinePoly (ν + 1) c (N - 1) :=
  (besselISteplinePoly_shift_and_deriv ν hc N).1

/-- Derivative raising identity (Property 3) for `besselISteplinePoly`:
`(P_N^ν)' = N * P_{N-1}^{ν+1}` (`c ≠ 0`). -/
theorem derivative_besselISteplinePoly (ν : ℝ) {c : ℝ} (hc : c ≠ 0) (N : ℕ) :
    (besselISteplinePoly ν c N).derivative =
      C (N : ℝ) * besselISteplinePoly (ν + 1) c (N - 1) :=
  (besselISteplinePoly_shift_and_deriv ν hc N).2

private lemma integral_Ioi_mul_besselIWeight_fst_ibp {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (P : ℝ[X]) :
    (∫ x in Ioi (0 : ℝ), P.derivative.eval x * x * besselIWeight ν c x) +
        (ν + 1) * (∫ x in Ioi (0 : ℝ), P.eval x * besselIWeight ν c x) -
        c * (∫ x in Ioi (0 : ℝ), P.eval x * x * besselIWeight ν c x) +
        ∫ x in Ioi (0 : ℝ), P.eval x * besselIWeight (ν + 1) c x = 0 := by
  let f : ℝ → ℝ := fun x ↦ P.eval x * (x * besselIWeight ν c x)
  have hgt : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hP0 : Tendsto (fun x : ℝ ↦ P.eval x) (𝓝[>] 0) (𝓝 (P.eval 0)) :=
      P.continuous.continuousWithinAt
    have hw0 : Tendsto (fun x : ℝ ↦ x * besselIWeight ν c x) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_pow_mul_besselIWeight_nhdsGT_zero hν c (k := 1) le_rfl).congr fun x ↦ by simp
    simpa [f] using hP0.mul hw0
  let g1 : ℝ → ℝ := fun x ↦ P.derivative.eval x * x * besselIWeight ν c x
  let g2 : ℝ → ℝ := fun x ↦ (ν + 1) * (P.eval x * besselIWeight ν c x)
  let g3 : ℝ → ℝ := fun x ↦ c * (P.eval x * x * besselIWeight ν c x)
  let g4 : ℝ → ℝ := fun x ↦ P.eval x * besselIWeight (ν + 1) c x
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (g1 x + g2 x - g3 x + g4 x) x := fun x hx ↦ by
    refine ((P.hasDerivAt x).mul (hasDerivAt_mul_besselIWeight_fst ν c
      (mem_Ioi.mp hx))).congr_deriv ?_; simp [g1, g2, g3, g4]; ring
  have h1 : IntegrableOn g1 (Ioi 0) := by
    simpa [g1] using integrableOn_eval_pow_besselIWeight hν hc P.derivative 1
  have h2 : IntegrableOn g2 (Ioi 0) := by
    simpa [g2] using integrableOn_cmul_eval_pow_besselIWeight hν hc (ν + 1) P 0
  have h3 : IntegrableOn g3 (Ioi 0) := by
    simpa [g3, mul_assoc] using integrableOn_cmul_eval_pow_besselIWeight hν hc c P 1
  have h4 : IntegrableOn g4 (Ioi 0) := integrableOn_eval_mul_besselIWeight (by linarith) hc P
  have hftc := integral_Ioi_deriv_eq_zero_of_zero (by simp [f]) hgt hderiv
    (((h1.add h2).sub h3).add h4)
    ((tendsto_eval_mul_besselIWeight_atTop hν hc (P * X)).congr fun x ↦ by simp [f, mul_assoc])
  have h12 := integral_add h1 h2; have h123 := integral_sub (h1.add h2) h3
  have h1234 := integral_add ((h1.add h2).sub h3) h4
  dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234
  rwa [h1234, h123, h12,
    show ∫ x in Ioi (0 : ℝ), g2 x = (ν + 1) * ∫ x in Ioi (0 : ℝ),
      P.eval x * besselIWeight ν c x by dsimp [g2]; rw [integral_const_mul],
    show ∫ x in Ioi (0 : ℝ), g3 x = c * ∫ x in Ioi (0 : ℝ),
      P.eval x * x * besselIWeight ν c x by dsimp [g3]; rw [integral_const_mul]] at hftc

private lemma integral_Ioi_X_sq_besselIWeight {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight μ c x =
      c ^ (-(μ + 5)) * (c ^ 2 * (μ + 1) * (μ + 2) + 2 * c * (μ + 2) + 1) *
        Real.exp (1 / c) := by
  have hμ1 : -1 < μ + 1 := by linarith
  have hibp := integral_Ioi_mul_besselIWeight_fst_ibp hμ hc X
  have hm1 (r : ℝ) (hr : -1 < r) : ∫ x in Ioi (0 : ℝ), x * besselIWeight r c x =
      c ^ (-(r + 3)) * (1 + c * (r + 1)) * Real.exp (1 / c) := by
    rw [integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hr c,
      integral_id_besselIMeasure hr hc]
  simp only [derivative_X, eval_one, one_mul, eval_X] at hibp
  rw [hm1 μ hμ, hm1 (μ + 1) hμ1, show (fun x : ℝ ↦ x * x * besselIWeight μ c x) =
    fun x ↦ x ^ 2 * besselIWeight μ c x by ext x; ring] at hibp
  have hstep (r : ℝ) : c ^ (-(r + 1)) = c * c ^ (-(r + 2)) := by
    rw [show c * c ^ (-(r + 2)) = c ^ (1 : ℝ) * c ^ (-(r + 2)) by rw [Real.rpow_one],
      ← Real.rpow_add hc]; congr 1; ring
  have h1 : c ^ (-(μ + 3)) = c * c ^ (-(μ + 4)) := by
    simpa [show μ + 2 + 1 = μ + 3 by ring, show μ + 2 + 2 = μ + 4 by ring] using hstep (μ + 2)
  have h2 : c ^ (-(μ + 4)) = c * c ^ (-(μ + 5)) := by
    simpa [show μ + 3 + 1 = μ + 4 by ring, show μ + 3 + 2 = μ + 5 by ring] using hstep (μ + 3)
  rw [show μ + 1 + 3 = μ + 4 by ring,
    show c ^ (-(μ + 3)) = c ^ 2 * c ^ (-(μ + 5)) by rw [h1, h2]; ring, h2] at hibp
  exact mul_left_cancel₀ hc.ne' (show c * ∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight μ c x =
    c * (c ^ (-(μ + 5)) * (c ^ 2 * (μ + 1) * (μ + 2) + 2 * c * (μ + 2) + 1) *
      Real.exp (1 / c)) by linarith)

/-- Second moment of `besselIMeasure μ c` for `-1 < μ` and `0 < c`. -/
theorem integral_sq_besselIMeasure {μ c : ℝ} (hμ : -1 < μ) (hc : 0 < c) :
    ∫ x : ℝ, x ^ 2 ∂(besselIMeasure μ c) =
      c ^ (-(μ + 5)) * (c ^ 2 * (μ + 1) * (μ + 2) + 2 * c * (μ + 2) + 1) *
        Real.exp (1 / c) := by
  rw [← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hμ c (fun x ↦ x ^ 2)]
  exact integral_Ioi_X_sq_besselIWeight hμ hc

private lemma integral_Ioi_X_cube_besselIWeight {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    c * ∫ x in Ioi (0 : ℝ), x ^ 3 * besselIWeight ν c x =
      (ν + 3) * (∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight ν c x) +
        ∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight (ν + 1) c x := by
  have hibp := integral_Ioi_mul_besselIWeight_fst_ibp hν hc (X ^ 2)
  have hder : (X ^ 2 : ℝ[X]).derivative = 2 * X := by simp; ring
  simp only [hder, eval_mul, eval_ofNat, eval_X, eval_pow] at hibp
  rw [show ∫ x in Ioi (0 : ℝ), 2 * x * x * besselIWeight ν c x =
      2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight ν c x by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring,
    show (fun x : ℝ ↦ x ^ 2 * x * besselIWeight ν c x) =
      fun x ↦ x ^ 3 * besselIWeight ν c x by ext x; ring] at hibp; linarith

private lemma integral_Ioi_poly3_mul_besselIWeight {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (a₃ a₂ a₁ a₀ : ℝ) :
    ∫ x in Ioi (0 : ℝ), (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).eval x *
        besselIWeight ν c x =
      a₃ * (∫ x in Ioi (0 : ℝ), x ^ 3 * besselIWeight ν c x) +
        a₂ * (∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight ν c x) +
        a₁ * (∫ x in Ioi (0 : ℝ), x * besselIWeight ν c x) +
        a₀ * ∫ x in Ioi (0 : ℝ), besselIWeight ν c x := by
  have h3 := integrableOn_cmul_eval_pow_besselIWeight hν hc a₃ 1 3
  have h2 := integrableOn_cmul_eval_pow_besselIWeight hν hc a₂ 1 2
  have h1 := integrableOn_cmul_eval_pow_besselIWeight hν hc a₁ 1 1
  have h0 := integrableOn_cmul_eval_pow_besselIWeight hν hc a₀ 1 0
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦
    a₃ * (1 * x ^ 3 * besselIWeight ν c x) + a₂ * (1 * x ^ 2 * besselIWeight ν c x) +
      a₁ * (1 * x ^ 1 * besselIWeight ν c x) + a₀ * (1 * x ^ 0 * besselIWeight ν c x))
    fun x _ ↦ by simp; ring]
  have ha := integral_add ((h3.add h2).add h1) h0; have hb := integral_add (h3.add h2) h1
  have hc' := integral_add h3 h2
  dsimp only [Pi.add_apply] at ha hb hc'; simp only [eval_one] at ha hb hc' ⊢
  rw [ha, hb, hc', integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp

private lemma integral_besselISteplinePoly_small {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    (∫ x in Ioi (0 : ℝ), (besselISteplinePoly ν c 1).eval x * besselIWeight ν c x = 0) ∧
    (∫ x in Ioi (0 : ℝ), (besselISteplinePoly ν c 2).eval x * besselIWeight ν c x = 0) ∧
    (∫ x in Ioi (0 : ℝ), (besselISteplinePoly ν c 3).eval x * besselIWeight ν c x = 0) := by
  have hμ1 : -1 < ν + 1 := by linarith
  have hm0 := integral_Ioi_besselIWeight_one hν hc
  have hm1 : ∫ x in Ioi (0 : ℝ), x * besselIWeight ν c x =
      c ^ (-(ν + 3)) * (1 + c * (ν + 1)) * Real.exp (1 / c) := by
    rw [integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hν c,
      integral_id_besselIMeasure hν hc]
  have hm2 := integral_Ioi_X_sq_besselIWeight hν hc
  have hm2' := integral_Ioi_X_sq_besselIWeight hμ1 hc
  have hm3 := integral_Ioi_X_cube_besselIWeight hν hc
  have hpow (k : ℕ) (r : ℝ) (hr : ν + 1 + k = r) : c ^ (-(ν + 1)) = c ^ k * c ^ (-r) := by
    rw [← hr, ← Real.rpow_natCast c k, ← Real.rpow_add hc]; congr 1; ring
  have hp2 := hpow 2 (ν + 3) (by push_cast; ring); have hp4 := hpow 4 (ν + 5) (by push_cast; ring)
  have hp5 := hpow 5 (ν + 6) (by push_cast; ring)
  have h53 : c ^ (-(ν + 3)) = c ^ 2 * c ^ (-(ν + 5)) := by
    have : c ^ 4 * c ^ (-(ν + 5)) = c ^ 2 * c ^ (-(ν + 3)) := by rw [← hp4, ← hp2]
    field_simp [hc.ne'] at this ⊢; linarith
  have h65 : c ^ (-(ν + 5)) = c * c ^ (-(ν + 6)) := by
    have : c ^ 5 * c ^ (-(ν + 6)) = c ^ 4 * c ^ (-(ν + 5)) := by rw [← hp5, ← hp4]
    field_simp [hc.ne'] at this ⊢; linarith
  have h63 : c ^ (-(ν + 3)) = c ^ 3 * c ^ (-(ν + 6)) := by rw [h53, h65]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [show besselISteplinePoly ν c 1 = C 0 * X ^ 3 + C 0 * X ^ 2 + C 1 * X +
      C (-besselIRecB ν c 0) by
        rw [besselISteplinePoly_succ, besselISteplinePoly_zero, besselIRecC_zero, besselIRecD_zero]
        simp; ring,
      integral_Ioi_poly3_mul_besselIWeight hν hc, hm1, hm0, besselIRecB_def, hp2]
    push_cast; field_simp [hc.ne']; ring
  · rw [show besselISteplinePoly ν c 2 = C 0 * X ^ 3 + C 1 * X ^ 2 +
      C (-(besselIRecB ν c 0 + besselIRecB ν c 1)) * X +
      C (besselIRecB ν c 0 * besselIRecB ν c 1 - besselIRecC ν c 1) by
        rw [besselISteplinePoly_succ, besselISteplinePoly_succ, besselISteplinePoly_zero,
          besselIRecC_zero, besselIRecD_zero, besselIRecD_one]
        simp only [map_zero, zero_mul, sub_zero, mul_one, map_add, map_sub, map_mul, map_neg,
          map_one, zero_add, one_mul]; ring,
      integral_Ioi_poly3_mul_besselIWeight hν hc, hm2, hm1, hm0,
      besselIRecB_def, besselIRecB_def, besselIRecC_def, hp4, h53]
    push_cast; field_simp [hc.ne']; ring
  · rw [show besselISteplinePoly ν c 3 = C 1 * X ^ 3 +
      C (-(besselIRecB ν c 0 + besselIRecB ν c 1 + besselIRecB ν c 2)) * X ^ 2 +
      C (besselIRecB ν c 0 * besselIRecB ν c 1 + besselIRecB ν c 0 * besselIRecB ν c 2 +
        besselIRecB ν c 1 * besselIRecB ν c 2 - besselIRecC ν c 1 - besselIRecC ν c 2) * X +
      C (-(besselIRecB ν c 0 * besselIRecB ν c 1 * besselIRecB ν c 2) +
        besselIRecC ν c 1 * besselIRecB ν c 2 + besselIRecC ν c 2 * besselIRecB ν c 0 -
        besselIRecD c 2) by
        rw [besselISteplinePoly_succ, besselISteplinePoly_succ, besselISteplinePoly_succ,
          besselISteplinePoly_zero, besselIRecC_zero, besselIRecD_zero, besselIRecD_one]
        simp only [map_zero, sub_zero, mul_one, map_add, map_sub, map_mul, map_neg, map_one,
          one_mul]; ring,
      integral_Ioi_poly3_mul_besselIWeight hν hc,
      show ∫ x in Ioi (0 : ℝ), x ^ 3 * besselIWeight ν c x =
        ((ν + 3) * (∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight ν c x) +
          ∫ x in Ioi (0 : ℝ), x ^ 2 * besselIWeight (ν + 1) c x) / c by
        field_simp [hc.ne']; linarith [hm3],
      hm2, hm2', hm1, hm0, besselIRecB_def, besselIRecB_def, besselIRecB_def,
      besselIRecC_def, besselIRecC_def, besselIRecD_def, show ν + 1 + 5 = ν + 6 by ring,
      h65, h63, hp5]
    push_cast; field_simp [hc.ne']; ring

private lemma integral_Ioi_rec_step_mul_besselIWeight {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (b c₁ d₁ : ℝ) (p q r : ℝ[X]) :
    ∫ x in Ioi (0 : ℝ), ((X - C b) * p - C c₁ * q - C d₁ * r).eval x *
        besselIWeight ν c x =
      (∫ x in Ioi (0 : ℝ), p.eval x * x ^ 1 * besselIWeight ν c x) -
        b * (∫ x in Ioi (0 : ℝ), p.eval x * x ^ 0 * besselIWeight ν c x) -
        c₁ * (∫ x in Ioi (0 : ℝ), q.eval x * x ^ 0 * besselIWeight ν c x) -
        d₁ * ∫ x in Ioi (0 : ℝ), r.eval x * x ^ 0 * besselIWeight ν c x := by
  have ha := integrableOn_eval_pow_besselIWeight hν hc p 1
  have hb := integrableOn_cmul_eval_pow_besselIWeight hν hc b p 0
  have hc' := integrableOn_cmul_eval_pow_besselIWeight hν hc c₁ q 0
  have hd' := integrableOn_cmul_eval_pow_besselIWeight hν hc d₁ r 0
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦
    p.eval x * x ^ 1 * besselIWeight ν c x -
      b * (p.eval x * x ^ 0 * besselIWeight ν c x) -
      c₁ * (q.eval x * x ^ 0 * besselIWeight ν c x) -
      d₁ * (r.eval x * x ^ 0 * besselIWeight ν c x)) fun x _ ↦ by
    simp only [eval_sub, eval_mul, eval_X, eval_C, pow_one, pow_zero, mul_one]; ring]
  have h12 := integral_sub ha hb; have h123 := integral_sub (ha.sub hb) hc'
  have h1234 := integral_sub ((ha.sub hb).sub hc') hd'; dsimp only [Pi.sub_apply] at h12 h123 h1234
  rw [h1234, h123, h12, integral_const_mul, integral_const_mul, integral_const_mul]

/-- Canonical `typeIIMOP (besselIPair ν c) (steplineIndex 2 N)` equals
`besselISteplinePoly ν c N`. -/
theorem typeIIMOP_besselIPair_stepline {c : ℝ} (hc : 0 < c) :
    ∀ (N : ℕ) {ν : ℝ}, -1 < ν →
      typeIIMOP (besselIPair ν c) (steplineIndex 2 N) = besselISteplinePoly ν c N := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro ν hν; cases N with
    | zero => rw [steplineIndex_zero, typeIIMOP_zero, besselISteplinePoly_zero]
    | succ n =>
      have hμ1 : -1 < ν + 1 := by linarith
      let Q := typeIIMOP (besselIPair ν c) (steplineIndex 2 (n + 1))
      let P := besselISteplinePoly ν c (n + 1)
      have hQ_orth := isTypeIIMOP_typeIIMOP (isNormalMultiIndex_besselIPair_stepline hc (n + 1) hν)
      have hQ_der : Q.derivative = C ((n : ℝ) + 1) * besselISteplinePoly (ν + 1) c n := by
        simpa [Q, Nat.add_sub_cancel, ih n (by omega) hμ1] using
          derivative_typeIIMOP_besselIPair hν hc (n + 1)
      have hP_der : P.derivative = C ((n : ℝ) + 1) * besselISteplinePoly (ν + 1) c n := by
        simpa [P, Nat.add_sub_cancel] using derivative_besselISteplinePoly ν hc.ne' (n + 1)
      have hQP_C : Q - P = C ((Q - P).coeff 0) :=
        poly_eq_C_of_derivative_eq_zero (by rw [derivative_sub, hQ_der, hP_der, sub_self])
      have hQ_int0 : ∫ x in Ioi (0 : ℝ), Q.eval x * besselIWeight ν c x = 0 := by
        have hk0 : 0 < steplineIndex 2 (n + 1) 0 := by rw [steplineIndex_two_fst_succ n]; omega
        simpa [besselIPair_zero, ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hν c]
          using hQ_orth.integral_mul_pow (j := 0) hk0
      have hw0_pos : 0 < ∫ x in Ioi (0 : ℝ), besselIWeight ν c x := by
        rw [integral_Ioi_besselIWeight_one hν hc]; positivity
      have hP_int0 : ∫ x in Ioi (0 : ℝ), P.eval x * besselIWeight ν c x = 0 := by
        rcases n with _ | _ | _ | k'
        · exact (integral_besselISteplinePoly_small hν hc).1
        · exact (integral_besselISteplinePoly_small hν hc).2.1
        · exact (integral_besselISteplinePoly_small hν hc).2.2
        · let m := k' + 3
          have hmem (q_idx : ℕ) (hq : q_idx ≤ m) {k : ℕ} (hk : k < steplineIndex 2 q_idx 0) :
              ∫ x in Ioi (0 : ℝ),
                (besselISteplinePoly ν c q_idx).eval x * x ^ k * besselIWeight ν c x = 0 := by
            have ho := isTypeIIMOP_typeIIMOP (isNormalMultiIndex_besselIPair_stepline hc q_idx hν)
            rw [ih q_idx (by omega) hν] at ho; have h0 := ho.integral_mul_pow (j := 0) hk
            rwa [besselIPair_zero,
              ← integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hν c] at h0
          have hm3 := steplineIndex_two_fst_ge m; have hm1 := steplineIndex_two_fst_ge (m - 1)
          have hm2 := steplineIndex_two_fst_ge (m - 2)
          rw [show P = (X - C (besselIRecB ν c m)) * besselISteplinePoly ν c m -
              C (besselIRecC ν c m) * besselISteplinePoly ν c (m - 1) -
              C (besselIRecD c m) * besselISteplinePoly ν c (m - 2) from
              besselISteplinePoly_succ ν c m,
            integral_Ioi_rec_step_mul_besselIWeight hν hc,
            hmem m le_rfl (by dsimp [m] at hm3 ⊢; omega),
            hmem m le_rfl (by dsimp [m] at hm3 ⊢; omega),
            hmem (m - 1) (by omega) (by dsimp [m] at hm1 ⊢; omega),
            hmem (m - 2) (by omega) (by dsimp [m] at hm2 ⊢; omega)]
          simp only [mul_zero, sub_zero]
      have hdiff0 : ∫ x in Ioi (0 : ℝ), (Q - P).eval x * besselIWeight ν c x = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦
          Q.eval x * besselIWeight ν c x - P.eval x * besselIWeight ν c x)
            (fun x _ ↦ by simp [sub_mul]),
          integral_sub (integrableOn_eval_mul_besselIWeight hν hc Q)
            (integrableOn_eval_mul_besselIWeight hν hc P), hQ_int0, hP_int0, sub_zero]
      rw [hQP_C] at hdiff0
      have hmul : (Q - P).coeff 0 * ∫ x in Ioi (0 : ℝ), besselIWeight ν c x = 0 := by
        simpa [eval_C, integral_const_mul] using hdiff0
      rw [(mul_eq_zero.mp hmul).resolve_right hw0_pos.ne', map_zero] at hQP_C
      exact sub_eq_zero.mp hQP_C

/-- Explicit Type II multiple orthogonality of `besselISteplinePoly ν c N` along the stepline for
all `N : ℕ`, `-1 < ν`, and `0 < c`. -/
theorem isTypeIIMOP_besselISteplinePoly {c : ℝ} (hc : 0 < c) (N : ℕ) {ν : ℝ} (hν : -1 < ν) :
    IsTypeIIMOP (besselIPair ν c) (steplineIndex 2 N) (besselISteplinePoly ν c N) := by
  rw [← typeIIMOP_besselIPair_stepline hc N hν]
  exact isTypeIIMOP_typeIIMOP (isNormalMultiIndex_besselIPair_stepline hc N hν)

/-- **Property 4** four-term recurrence for Type II stepline polynomials `P_n^ν`. -/
theorem typeIIMOP_besselIPair_recurrence {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (n : ℕ) :
    X * typeIIMOP (besselIPair ν c) (steplineIndex 2 n) =
      typeIIMOP (besselIPair ν c) (steplineIndex 2 (n + 1)) +
        C (besselIRecB ν c n) * typeIIMOP (besselIPair ν c) (steplineIndex 2 n) +
        C (besselIRecC ν c n) * typeIIMOP (besselIPair ν c) (steplineIndex 2 (n - 1)) +
        C (besselIRecD c n) * typeIIMOP (besselIPair ν c) (steplineIndex 2 (n - 2)) := by
  rw [typeIIMOP_besselIPair_stepline hc n hν, typeIIMOP_besselIPair_stepline hc (n + 1) hν,
    typeIIMOP_besselIPair_stepline hc (n - 1) hν, typeIIMOP_besselIPair_stepline hc (n - 2) hν]
  exact besselISteplinePoly_recurrence ν c n

private lemma steplineRecCoeff_besselIPair_eq {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (n j : ℕ)
    (hj : j ≤ 2) :
    steplineRecCoeff (besselIPair ν c) n j =
      if j = 0 then besselIRecB ν c n
      else if j = 1 then besselIRecC ν c n else besselIRecD c n := by
  have hn := fun m (_ : m ≤ n + 1) ↦ isNormalMultiIndex_besselIPair_stepline hc m hν
  by_cases hjn : j ≤ n
  · have hrec := stepline_recurrence_typeII (r := 2) (by omega) n hn
    rw [typeIIMOP_besselIPair_recurrence hν hc n, show (2 + 1 : ℕ) = 3 by rfl] at hrec
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
      at hrec
    let A_t := typeIMOP (besselIPair ν c) (steplineIndex 2 (n - j + 1))
    have hpair := congrArg (fun q : ℝ[X] ↦ typeIPairing (besselIPair ν c) A_t q.eval) (show
      C (steplineRecCoeff (besselIPair ν c) n 0 - besselIRecB ν c n) *
        typeIIMOP (besselIPair ν c) (steplineIndex 2 n) +
      C (steplineRecCoeff (besselIPair ν c) n 1 - besselIRecC ν c n) *
        typeIIMOP (besselIPair ν c) (steplineIndex 2 (n - 1)) +
      C (steplineRecCoeff (besselIPair ν c) n 2 - besselIRecD c n) *
        typeIIMOP (besselIPair ν c) (steplineIndex 2 (n - 2)) = 0 by
      simp only [map_sub]; linear_combination -hrec)
    simp only [typeIPairing_right_add_eval (hasFiniteMoments_besselIPair hν hc),
      typeIPairing_right_C_mul_eval] at hpair
    rw [show (0 : ℝ[X]).eval = 0 by ext; simp, typeIPairing_zero_right] at hpair
    have hp (m : ℕ) : typeIPairing (besselIPair ν c) A_t
        (typeIIMOP (besselIPair ν c) (steplineIndex 2 m)).eval =
        if n - j + 1 = m + 1 then 1 else 0 :=
      typeIPairing_stepline (by omega : 1 ≤ 2) (by omega)
        (isNormalMultiIndex_besselIPair_stepline hc m hν)
        (isNormalMultiIndex_besselIPair_stepline hc (n - j + 1) hν)
    rw [hp n, hp (n - 1), hp (n - 2)] at hpair
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · obtain rfl : j = 0 := by omega
      rw [steplineRecCoeff_of_lt _ (by omega : 0 < 1), steplineRecCoeff_of_lt _ (by omega : 0 < 2)]
        at hpair
      simp only [besselIRecC_zero, besselIRecD_zero, sub_self, ↓reduceIte, mul_one, add_zero]
        at hpair; simp [sub_eq_zero.mp hpair]
    · rw [steplineRecCoeff_of_lt _ (by omega : 1 < 2), besselIRecD_one, sub_self, zero_mul,
        add_zero] at hpair
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        [rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(1 - 0 + 1 = 1 - 1 + 1))] at hpair;
         rw [ite_eq_right (by omega : ¬(1 - 1 + 1 = 1 + 1)), ite_eq_left rfl] at hpair] <;>
        simp_all [sub_eq_zero]
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rw [ite_eq_left (by omega : n - 0 + 1 = n + 1), ite_eq_right (by omega : ¬(n - 0 + 1 =
          n - 1 + 1)), ite_eq_right (by omega : ¬(n - 0 + 1 = n - 2 + 1))] at hpair
        simp only [mul_one, mul_zero, add_zero] at hpair; simp [sub_eq_zero.mp hpair]
      · rw [ite_eq_right (by omega : ¬(n - 1 + 1 = n + 1)), ite_eq_left rfl,
          ite_eq_right (by omega : ¬(n - 1 + 1 = n - 2 + 1))] at hpair
        simp only [mul_one, mul_zero, zero_add, add_zero] at hpair; simp [sub_eq_zero.mp hpair]
      · rw [ite_eq_right (by omega : ¬(n - 2 + 1 = n + 1)), ite_eq_right (by omega : ¬(n - 2 + 1 =
          n - 1 + 1)), ite_eq_left rfl] at hpair
        simp only [mul_one, mul_zero, zero_add] at hpair; simp [sub_eq_zero.mp hpair]
  · rw [steplineRecCoeff_of_lt (besselIPair ν c) (Nat.lt_of_not_ge hjn)]
    rcases (by omega : (n = 0 ∧ j = 1) ∨ (n = 0 ∧ j = 2) ∨ (n = 1 ∧ j = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Diagonal stepline recurrence coefficient `steplineRecCoeff (besselIPair ν c) n 0 = b_n`. -/
@[simp, grind =] theorem steplineRecCoeff_besselIPair_zero {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (n : ℕ) : steplineRecCoeff (besselIPair ν c) n 0 = besselIRecB ν c n := by
  simpa using steplineRecCoeff_besselIPair_eq hν hc n 0 (by omega)

/-- First subdiagonal stepline recurrence coefficient
`steplineRecCoeff (besselIPair ν c) n 1 = c_n`. -/
@[simp, grind =] theorem steplineRecCoeff_besselIPair_one {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (n : ℕ) : steplineRecCoeff (besselIPair ν c) n 1 = besselIRecC ν c n := by
  simpa using steplineRecCoeff_besselIPair_eq hν hc n 1 (by omega)

/-- Second subdiagonal stepline recurrence coefficient
`steplineRecCoeff (besselIPair ν c) n 2 = d_n`. -/
@[simp, grind =] theorem steplineRecCoeff_besselIPair_two {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (n : ℕ) : steplineRecCoeff (besselIPair ν c) n 2 = besselIRecD c n := by
  simpa using steplineRecCoeff_besselIPair_eq hν hc n 2 le_rfl

end Papers.arxiv_2309_11864

end
