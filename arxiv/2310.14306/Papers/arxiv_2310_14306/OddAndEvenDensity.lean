module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Yang and Zhengtao Gui,
   "An introduction on the multivariate normal-ratio distribution", arXiv:2310.14306,
   https://arxiv.org/abs/2310.14306. Original paper copyright (c) 2023 Sheng Yang and
   Zhengtao Gui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14306.Defs

import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Odd- and Even-Dimension Normal-Ratio Density Formulas (`arXiv:2310.14306`)

Closed-form and incomplete-Gamma density formulas for the multivariate normal-ratio distribution
in odd (`p = 2m + 1`) and even (`p = 2m + 2`) dimensions, together with Section 2.2 errata
counterexamples and non-degenerate finite-dimensional witnesses, formalized from Sections 2.1–2.2
of *An introduction on the multivariate normal-ratio distribution* by Sheng Yang and Zhengtao Gui
(`main.tex`, `arXiv:2310.14306`).

## Main declarations

- **Gaussian polynomial and incomplete-Gamma integrals (Sections 2.1–2.2)**:
  `integrable_exp_neg_mul_sq_mul_pow`, `integral_exp_neg_mul_sq_mul_pow_odd_eq_zero`,
  `integral_exp_neg_sq_mul_pow_two_mul`, `integral_exp_neg_mul_sq_mul_pow_two_mul`,
  `integral_Ioi_zero_exp_neg_mul_sq_mul_pow_odd`,
  `integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_sub`,
  `integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_gamma`,
  `integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_sum`,
  `integral_zero_to_exp_neg_mul_sq`, `integral_zero_to_exp_neg_mul_sq_mul_pow_two_mul`,
  `integral_zero_to_exp_neg_mul_sq_mul_pow_two_mul_eq_gamma`,
  `lowerIncompleteGamma_half_add_recurrence`.
- **Integrability, positivity, and odd-dimension density theorem (Section 2.1)**:
  `normalRatioPDFReal_pos`, `normalRatioPDFReal_eq_subst_odd`, `normalRatioPDFReal_eq_odd`.
- **Even-dimension reflection lemmas and density theorems (Section 2.2)**:
  `integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_odd`,
  `integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_even`,
  `integral_Icc_neg_exp_neg_mul_sq_mul_pow_odd_eq_zero`,
  `integral_Icc_neg_exp_neg_mul_sq_mul_pow_even`,
  `normalRatioPDFReal_eq_even`, `normalRatioPDFReal_eq_even_pos`,
  `normalRatioPDFReal_eq_even_neg`, `normalRatioPDFReal_eq_even_zero`,
  `normalRatioPDFReal_eq_even_evaluated`.
- **Section 2.2 errata counterexamples and non-degenerate witnesses**:
  `normalRatioPDFEvenNegLit_lt_zero_witness`, `normalRatioPDFEvenPos_zero_witness`,
  `odd_nontrivial_witness`, `even_nontrivial_pos_witness`, `even_nontrivial_neg_witness`.

## Source correspondence

- **Section 2.1**: quadratic substitution `normalRatioPDFReal_eq_subst_odd`, odd/even Gaussian
  polynomial integrals `integral_exp_neg_mul_sq_mul_pow_odd_eq_zero`,
  `integral_exp_neg_sq_mul_pow_two_mul`, `integral_exp_neg_mul_sq_mul_pow_two_mul`, and the main
  odd-dimension theorem `normalRatioPDFReal_eq_odd`.
- **Section 2.2**: tail and symmetric-interval reflection identities, the unified even-dimension
  theorem `normalRatioPDFReal_eq_even`, sign-regime specializations
  `normalRatioPDFReal_eq_even_pos`, `normalRatioPDFReal_eq_even_neg`,
  `normalRatioPDFReal_eq_even_zero`, incomplete-Gamma evaluation
  `normalRatioPDFReal_eq_even_evaluated`, and integration-by-parts recurrence
  `lowerIncompleteGamma_half_add_recurrence`.
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_14306

/-! ### 1. Gaussian Polynomial and Incomplete-Gamma Integrals -/

section GaussianPolynomialIntegrals

/-- For `0 < c` and every `k : ℕ`, `u ↦ exp (-c * u ^ 2) * u ^ k` is integrable on `ℝ`. -/
theorem integrable_exp_neg_mul_sq_mul_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * u ^ k) := by
  have hk0 : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * u ^ k) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hc hk0).congr_fun (fun u _ ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, mul_comm]
  have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * u ^ k) (Iic 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding, neg_preimage, neg_Iic, neg_zero,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine (hIoi.const_mul ((-1 : ℝ) ^ k)).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_def]
    rw [neg_sq, neg_eq_neg_one_mul u, mul_pow]; ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- For `0 < c` and odd `k`, the full-line Gaussian odd-moment integral vanishes. -/
theorem integral_exp_neg_mul_sq_mul_pow_odd_eq_zero {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : Odd k) :
    ∫ u : ℝ, Real.exp (-c * u ^ 2) * u ^ k = 0 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-c * u ^ 2) * u ^ k
  have hf : Integrable f := integrable_exp_neg_mul_sq_mul_pow hc k
  have hsplit : ∫ u : ℝ, f u = (∫ u in Iic (0 : ℝ), f u) + ∫ u in Ioi (0 : ℝ), f u := by
    simpa only [compl_Ioi] using
      (integral_add_compl measurableSet_Ioi hf).symm.trans (add_comm _ _)
  have hIic : ∫ u in Iic (0 : ℝ), f u = -∫ u in Ioi (0 : ℝ), f u := by
    rw [← neg_zero, ← integral_comp_neg_Ioi (0 : ℝ) f, neg_zero, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [f, neg_sq, hk.neg_pow]
    ring
  rw [hsplit, hIic, neg_add_cancel]

/-- For `0 < c` and `j : ℕ`,
`∫ u : ℝ, exp (-c * u ^ 2) * u ^ (2 * j) = c ^ (-(1/2 + j)) * Γ(j + 1/2)`. -/
theorem integral_exp_neg_mul_sq_mul_pow_two_mul {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ∫ u : ℝ, Real.exp (-c * u ^ 2) * u ^ (2 * j) =
      c ^ (-((1 / 2 : ℝ) + (j : ℝ))) * Real.Gamma ((j : ℝ) + 1 / 2) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-c * u ^ 2) * u ^ (2 * j)
  have hf : Integrable f := integrable_exp_neg_mul_sq_mul_pow hc (2 * j)
  have heven : Even (2 * j) := even_two_mul j
  have hsplit : ∫ u : ℝ, f u = 2 * ∫ u in Ioi (0 : ℝ), f u := by
    have hadd : ∫ u : ℝ, f u = (∫ u in Iic (0 : ℝ), f u) + ∫ u in Ioi (0 : ℝ), f u := by
      simpa only [compl_Ioi] using
        (integral_add_compl measurableSet_Ioi hf).symm.trans (add_comm _ _)
    have hIic : ∫ u in Iic (0 : ℝ), f u = ∫ u in Ioi (0 : ℝ), f u := by
      rw [← neg_zero, ← integral_comp_neg_Ioi (0 : ℝ) f, neg_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [f, heven.neg_pow]
    rw [hadd, hIic, two_mul]
  have hq : (-1 : ℝ) < ((2 * j : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]
  have hIoi : ∫ u in Ioi (0 : ℝ), f u =
      c ^ (-((1 / 2 : ℝ) + (j : ℝ))) * (1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2) := by
    have hcongr : ∫ u in Ioi (0 : ℝ), f u =
        ∫ u in Ioi (0 : ℝ), u ^ ((2 * j : ℕ) : ℝ) * Real.exp (-c * u ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [f]
      rw [Real.rpow_natCast, Real.rpow_two, mul_comm]
    rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow two_pos hq hc]
    have hexp : -(((2 * j : ℕ) : ℝ) + 1) / 2 = -((1 / 2 : ℝ) + (j : ℝ)) := by
      push_cast; ring
    have hgam : (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [hexp, hgam]
  rw [hsplit, hIoi]
  ring

/-- Standard Gaussian even-moment integral
`∫ t : ℝ, exp (-t ^ 2) * t ^ (2 * j) = Γ(j + 1/2)`. -/
theorem integral_exp_neg_sq_mul_pow_two_mul (j : ℕ) :
    ∫ t : ℝ, Real.exp (-t ^ 2) * t ^ (2 * j) = Real.Gamma ((j : ℝ) + 1 / 2) := by
  simpa using integral_exp_neg_mul_sq_mul_pow_two_mul one_pos j

/-- Half-line odd-power Gaussian integral
`∫ u in Ioi 0, exp (-c * u ^ 2) * u ^ (2 * i - 1) = c ^ (-i) * (1/2) * Γ(i)`
for `0 < c` and `1 ≤ i`. -/
theorem integral_Ioi_zero_exp_neg_mul_sq_mul_pow_odd {c : ℝ} (hc : 0 < c) {i : ℕ}
    (hi : 1 ≤ i) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) =
      c ^ (-(i : ℝ)) * (1 / 2) * Real.Gamma (i : ℝ) := by
  have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) =
      ∫ u in Ioi (0 : ℝ), u ^ ((2 * i - 1 : ℕ) : ℝ) * Real.exp (-c * u ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_two, mul_comm]
  have hq : (-1 : ℝ) < ((2 * i - 1 : ℕ) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (2 * i - 1)]
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow two_pos hq hc]
  have hcast : ((2 * i - 1 : ℕ) : ℝ) + 1 = 2 * (i : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : -(2 * (i : ℝ)) / 2 = -(i : ℝ) := by ring
  have hgam : 2 * (i : ℝ) / 2 = (i : ℝ) := by ring
  rw [hcast, hexp, hgam]

/-- Splitting the tail odd-power Gaussian integral over `Ioi A` (`0 ≤ A`) as the `Ioi 0` integral
minus the `0..A` integral. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_sub {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (i : ℕ) :
    ∫ u in Ioi A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) =
      (∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ 2) * u ^ (2 * i - 1)) -
        ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) := by
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * u ^ (2 * i - 1)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq_mul_pow hc (2 * i - 1)).integrableOn
  have hunion : Ioc (0 : ℝ) A ∪ Ioi A = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hA
  have hdisj : Disjoint (Ioc (0 : ℝ) A) (Ioi A) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ hx1.2.not_gt hx2
  have hadd : ∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) =
      (∫ u in Ioc (0 : ℝ) A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1)) +
        ∫ u in Ioi A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right))
  rw [← intervalIntegral.integral_of_le hA] at hadd
  linarith

/-- Evaluation of the tail odd-power Gaussian integral over `Ioi A` in terms of `Real.Gamma` and
`TauCeti.lowerIncompleteGamma` for `0 < c`, `0 ≤ A`, and `1 ≤ i`. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_gamma {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    {i : ℕ} (hi : 1 ≤ i) :
    ∫ u in Ioi A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) =
      c ^ (-(i : ℝ)) * (1 / 2) *
        (Real.Gamma (i : ℝ) - TauCeti.lowerIncompleteGamma (i : ℝ) (c * A ^ 2)) := by
  rw [integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_sub hc hA i,
    integral_Ioi_zero_exp_neg_mul_sq_mul_pow_odd hc hi]
  have hfin : ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) =
      c ^ (-(i : ℝ)) * (1 / 2) * TauCeti.lowerIncompleteGamma (i : ℝ) (c * A ^ 2) := by
    let g : ℝ → ℝ := fun u ↦ c * u ^ 2
    let g' : ℝ → ℝ := fun u ↦ 2 * c * u
    let h : ℝ → ℝ := fun z ↦ c ^ (-(i : ℝ)) * (1 / 2) * z ^ (i - 1) * Real.exp (-z)
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) A, HasDerivAt g (g' u) u := fun u _ ↦ by
      simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using
        ((hasDerivAt_pow 2 u).const_mul c)
    have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) A) := by fun_prop
    have hh_cont : Continuous h := by fun_prop
    have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv hg'_cont hh_cont
    have hlhs : (∫ u in (0 : ℝ)..A, (h ∘ g) u * g' u) =
        ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [Function.comp_apply, h, g, g']
      have hc_pow : c ^ (-(i : ℝ)) * c ^ (i - 1) * c = 1 := by
        rw [Real.rpow_neg hc.le, Real.rpow_natCast, mul_assoc, ← pow_succ,
          show i - 1 + 1 = i by omega, inv_mul_cancel₀ (pow_ne_zero i hc.ne')]
      have hu_pow : (u ^ 2) ^ (i - 1) * u = u ^ (2 * i - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1; omega
      calc c ^ (-(i : ℝ)) * (1 / 2) * (c * u ^ 2) ^ (i - 1) * Real.exp (-(c * u ^ 2)) *
            (2 * c * u)
          = (c ^ (-(i : ℝ)) * c ^ (i - 1) * c) * Real.exp (-c * u ^ 2) *
              ((u ^ 2) ^ (i - 1) * u) := by rw [mul_pow, ← neg_mul]; ring
        _ = Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) := by rw [hc_pow, hu_pow, one_mul]
    have hrhs : (∫ z in g 0..g A, h z) =
        c ^ (-(i : ℝ)) * (1 / 2) * TauCeti.lowerIncompleteGamma (i : ℝ) (c * A ^ 2) := by
      rw [show g 0 = 0 by simp [g], show g A = c * A ^ 2 from rfl,
        TauCeti.lowerIncompleteGamma_eq_integral (by positivity),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have hsub : ((i : ℝ) - 1) = ((i - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hi, Nat.cast_one]
      simp only [h, hsub, Real.rpow_natCast]; ring
    rw [← hlhs, hcomp, hrhs]
  rw [hfin]; ring

/-- Erlang finite-sum evaluation of the tail odd-power Gaussian integral over `Ioi A` for `0 < c`,
`0 ≤ A`, and `1 ≤ i`. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_sum {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    {i : ℕ} (hi : 1 ≤ i) :
    ∫ u in Ioi A, Real.exp (-c * u ^ 2) * u ^ (2 * i - 1) =
      c ^ (-(i : ℝ)) * (1 / 2) * Real.Gamma (i : ℝ) * Real.exp (-(c * A ^ 2)) *
        ∑ j ∈ Finset.range i, (c * A ^ 2) ^ j / (j.factorial : ℝ) := by
  rw [integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_gamma hc hA hi]
  have hreg := TauCeti.regularizedGamma_natCast (n := i) (by omega) (by positivity : 0 ≤ c * A ^ 2)
  rw [TauCeti.regularizedGamma_eq_div] at hreg
  have hGamma : Real.Gamma (i : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hlow : TauCeti.lowerIncompleteGamma (i : ℝ) (c * A ^ 2) =
      Real.Gamma (i : ℝ) * (1 - Real.exp (-(c * A ^ 2)) *
        ∑ j ∈ Finset.range i, (c * A ^ 2) ^ j / (j.factorial : ℝ)) := by
    rw [← hreg, mul_div_cancel₀ _ hGamma]
  rw [hlow]
  ring

/-- Rescaling `∫ u in 0..A, exp (-c * u ^ 2)` to
`c ^ (-1/2) * ∫ t in 0..(A * √c), exp (-t ^ 2)`. -/
theorem integral_zero_to_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) =
      c ^ (-(1 / 2 : ℝ)) * ∫ t in (0 : ℝ)..(A * √c), Real.exp (-t ^ 2) := by
  have hsqrt : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hcongr : ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) =
      ∫ u in (0 : ℝ)..A, Real.exp (-(u * √c) ^ 2) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hc.le, mul_comm (u ^ 2) c, neg_mul]
  rw [hcongr, intervalIntegral.integral_comp_mul_right (fun t ↦ Real.exp (-t ^ 2)) hsqrt,
    zero_mul, smul_eq_mul, Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le]

/-- Change of variables `z = c * u ^ 2` for `∫ u in 0..A, exp (-c * u ^ 2) * u ^ (2 * i)` when
`0 < c`, `0 ≤ A`, and `1 ≤ i`. -/
theorem integral_zero_to_exp_neg_mul_sq_mul_pow_two_mul {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    {i : ℕ} (hi : 1 ≤ i) :
    ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) * u ^ (2 * i) =
      c ^ (-((1 / 2 : ℝ) + (i : ℝ))) * (1 / 2) *
        ∫ z in (0 : ℝ)..(c * A ^ 2), Real.exp (-z) * z ^ ((i : ℝ) - 1 / 2) := by
  let g : ℝ → ℝ := fun u ↦ c * u ^ 2
  let g' : ℝ → ℝ := fun u ↦ 2 * c * u
  let h : ℝ → ℝ :=
    fun z ↦ c ^ (-((1 / 2 : ℝ) + (i : ℝ))) * (1 / 2) * Real.exp (-z) * z ^ ((i : ℝ) - 1 / 2)
  have hp : (0 : ℝ) ≤ (i : ℝ) - 1 / 2 := by
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) A, HasDerivAt g (g' u) u := fun u _ ↦ by
    simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using ((hasDerivAt_pow 2 u).const_mul c)
  have hh_cont : Continuous h :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hp)
  have hcomp := intervalIntegral.integral_comp_mul_deriv hderiv (by fun_prop) hh_cont
  have hlhs : (∫ u in (0 : ℝ)..A, (h ∘ g) u * g' u) =
      ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) * u ^ (2 * i) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hA] at hu; simp only [Function.comp_apply, h, g, g']
    rcases hu.1.eq_or_lt with rfl | hu_pos
    · have hi2 : 2 * i ≠ 0 := by omega
      simp [hi2]
    · have hmul : (c * u ^ 2) ^ ((i : ℝ) - 1 / 2) =
          c ^ ((i : ℝ) - 1 / 2) * (u ^ 2) ^ ((i : ℝ) - 1 / 2) :=
        Real.mul_rpow hc.le (sq_nonneg u)
      have hu_rpow : (u ^ 2) ^ ((i : ℝ) - 1 / 2) * u = u ^ (2 * i) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hu_pos.le,
          show (2 : ℝ) * ((i : ℝ) - 1 / 2) = ((2 * i - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring,
          Real.rpow_natCast, ← pow_succ]
        congr 1; omega
      have hc_rpow : c ^ (-((1 / 2 : ℝ) + (i : ℝ))) * c ^ ((i : ℝ) - 1 / 2) * c = 1 := by
        conv_lhs => rhs; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc, ← Real.rpow_add hc,
          show -((1 / 2 : ℝ) + (i : ℝ)) + ((i : ℝ) - 1 / 2) + 1 = 0 by ring, Real.rpow_zero]
      calc c ^ (-((1 / 2 : ℝ) + (i : ℝ))) * (1 / 2) * Real.exp (-(c * u ^ 2)) *
            (c * u ^ 2) ^ ((i : ℝ) - 1 / 2) * (2 * c * u)
          = (c ^ (-((1 / 2 : ℝ) + (i : ℝ))) * c ^ ((i : ℝ) - 1 / 2) * c) *
              Real.exp (-c * u ^ 2) * ((u ^ 2) ^ ((i : ℝ) - 1 / 2) * u) := by
            rw [hmul, ← neg_mul]; ring
        _ = Real.exp (-c * u ^ 2) * u ^ (2 * i) := by rw [hc_rpow, hu_rpow, one_mul]
  have hrhs : (∫ z in g 0..g A, h z) = c ^ (-((1 / 2 : ℝ) + (i : ℝ))) * (1 / 2) *
      ∫ z in (0 : ℝ)..(c * A ^ 2), Real.exp (-z) * z ^ ((i : ℝ) - 1 / 2) := by
    rw [show g 0 = 0 by simp [g], show g A = c * A ^ 2 from rfl,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_; simp only [h]; ring
  rw [← hlhs, hcomp, hrhs]

/-- Incomplete-Gamma evaluation of `∫ u in 0..A, exp (-c * u ^ 2) * u ^ (2 * i)` for `0 < c`,
`0 ≤ A`, and `1 ≤ i`. -/
theorem integral_zero_to_exp_neg_mul_sq_mul_pow_two_mul_eq_gamma {c A : ℝ} (hc : 0 < c)
    (hA : 0 ≤ A) {i : ℕ} (hi : 1 ≤ i) :
    ∫ u in (0 : ℝ)..A, Real.exp (-c * u ^ 2) * u ^ (2 * i) =
      c ^ (-((1 / 2 : ℝ) + (i : ℝ))) * (1 / 2) *
        TauCeti.lowerIncompleteGamma ((i : ℝ) + 1 / 2) (c * A ^ 2) := by
  rw [integral_zero_to_exp_neg_mul_sq_mul_pow_two_mul hc hA hi,
    TauCeti.lowerIncompleteGamma_eq_integral (by positivity)]
  congr 1
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [show (i : ℝ) + 1 / 2 - 1 = (i : ℝ) - 1 / 2 by ring, mul_comm]

/-- Integration-by-parts recurrence for `TauCeti.lowerIncompleteGamma ((i : ℝ) + 1 / 2 + 1) c`
at `0 ≤ c`. -/
theorem lowerIncompleteGamma_half_add_recurrence (i : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.lowerIncompleteGamma ((i : ℝ) + 1 / 2 + 1) c =
      ((i : ℝ) + 1 / 2) * TauCeti.lowerIncompleteGamma ((i : ℝ) + 1 / 2) c -
        c ^ ((i : ℝ) + 1 / 2) * Real.exp (-c) :=
  TauCeti.lowerIncompleteGamma_add_one (by positivity) hc

end GaussianPolynomialIntegrals

/-! ### 2. Integrability, Positivity, and Odd-Dimension Density Theorem (Section 2.1) -/

section OddDensity

private lemma integral_affine_subst (F : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ z : ℝ, F z = a * ∫ u : ℝ, F (a * u + b) := by
  rw [Measure.integral_comp_mul_left (fun z ↦ F (z + b)) a, smul_eq_mul,
    integral_add_right_eq_self F b, abs_of_pos (inv_pos.mpr ha), ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

private lemma integrable_exp_neg_mul_sq_mul_pow_abs {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * |u| ^ k) := by
  refine (integrable_exp_neg_mul_sq_mul_pow hc k).norm.congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]

private lemma integrable_jointRatioPDFReal_oddEven {d : ℕ} (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : ℝ ↦ jointRatioPDFReal μ S z y) := by
  let M := ratioQuadM S y
  let b := ratioShiftB μ S y
  let a := ratioDiscrA μ S y
  have hM : 0 < M := ratioQuadM_pos hS y
  have hc : 0 < (1 / 2 : ℝ) * M := by positivity
  let K : ℝ := normalRatioNormConst S * Real.exp (-(1 / 2 : ℝ) * M * a + 1 / 2)
  let dom : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.range (d + 1),
    (K * (Nat.choose d k : ℝ) * |b| ^ (d - k)) * (Real.exp (-((1 / 2 : ℝ) * M) * u ^ 2) * |u| ^ k)
  have hdom : Integrable dom :=
    integrable_finsetSum _ fun k _ ↦ (integrable_exp_neg_mul_sq_mul_pow_abs hc k).const_mul _
  have hshift : Integrable (fun u : ℝ ↦ jointRatioPDFReal μ S (u + b) y) := by
    refine hdom.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
    · exact ((continuous_jointRatioPDFReal μ S).comp
        ((continuous_id.add continuous_const).prodMk continuous_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (jointRatioPDFReal_nonneg μ S (u + b) y),
        jointRatioPDFReal_def, inner_inv_ratioTransform_sub μ hS (u + b) y]
      have hexp : -(M * ((u + b - b) ^ 2 + a) - 1) / 2 =
          -(1 / 2 : ℝ) * M * a + 1 / 2 + -((1 / 2 : ℝ) * M) * u ^ 2 := by ring
      rw [hexp, Real.exp_add]
      have hK : 0 ≤ K := mul_nonneg (normalRatioNormConst_nonneg S) (Real.exp_pos _).le
      have hpow : |u + b| ^ d ≤ (|u| + |b|) ^ d :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_add_le u b) d
      calc normalRatioNormConst S * (Real.exp (-(1 / 2 : ℝ) * M * a + 1 / 2) *
              Real.exp (-((1 / 2 : ℝ) * M) * u ^ 2)) * |u + b| ^ d
          = K * Real.exp (-((1 / 2 : ℝ) * M) * u ^ 2) * |u + b| ^ d := by ring
        _ ≤ K * Real.exp (-((1 / 2 : ℝ) * M) * u ^ 2) * (|u| + |b|) ^ d :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hK (Real.exp_pos _).le)
        _ = dom u := by
            rw [add_pow, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
  simpa only [sub_add_cancel] using hshift.comp_sub_right b

/-- When `S` is positive definite, `normalRatioPDFReal μ S y` is strictly positive for every `y`.
-/
theorem normalRatioPDFReal_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin (d + 1)))
    {S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin d)) :
    0 < normalRatioPDFReal μ S y := by
  rw [normalRatioPDFReal_def]
  let f : ℝ → ℝ := fun z ↦ jointRatioPDFReal μ S z y
  have hf_int : Integrable f := integrable_jointRatioPDFReal_oddEven μ hS y
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦ jointRatioPDFReal_nonneg μ S z y
  have hf_cont : Continuous f :=
    (continuous_jointRatioPDFReal μ S).comp (continuous_id.prodMk continuous_const)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMinOn ⟨(1 : ℝ), by norm_num⟩
      hf_cont.continuousOn
  have hz₀_pos : 0 < f z₀ := by
    dsimp only [f]
    rw [jointRatioPDFReal_def]
    have hnorm : 0 < normalRatioNormConst S := normalRatioNormConst_pos hS.det_pos
    have hz₀_ne : z₀ ≠ 0 := by linarith [hz₀_mem.1]
    positivity
  have hle_univ : ∫ z in Ioc (1 : ℝ) 2, f z ≤ ∫ z : ℝ, f z :=
    setIntegral_le_integral hf_int (Eventually.of_forall hf_nonneg)
  have hle_sub : ∫ z in Ioc (1 : ℝ) 2, f z₀ ≤ ∫ z in Ioc (1 : ℝ) 2, f z :=
    setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn measurableSet_Ioc
      fun z hz ↦ hz₀_min (Ioc_subset_Icc_self hz)
  have hconst : ∫ _ in Ioc (1 : ℝ) 2, f z₀ = f z₀ := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    ring
  linarith

variable {m : ℕ}

/-- Quadratic substitution `z = a * u + b` in odd dimension `p = 2m + 1` (Section 2.1). -/
theorem normalRatioPDFReal_eq_subst_odd (μ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    {S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin (2 * m))) :
    normalRatioPDFReal μ S y =
      normalRatioNormConst S * ratioDiscrA μ S y *
        Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y + 1 / 2) *
        ∫ u : ℝ,
          Real.exp (-(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2) *
            ∑ i ∈ Finset.range (2 * m + 1),
              (Nat.choose (2 * m) i : ℝ) * (ratioDiscrA μ S y * u) ^ (2 * m - i) *
                ratioShiftB μ S y ^ i := by
  let M := ratioQuadM S y
  let b := ratioShiftB μ S y
  let a := ratioDiscrA μ S y
  have ha : 0 < a := ratioDiscrA_pos μ hS y
  rw [normalRatioPDFReal_def, integral_affine_subst _ ha b]
  have hcongr : (∫ u : ℝ, jointRatioPDFReal μ S (a * u + b) y) =
      normalRatioNormConst S * Real.exp (-(1 / 2 : ℝ) * M * a + 1 / 2) *
        ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) *
          ∑ i ∈ Finset.range (2 * m + 1),
            (Nat.choose (2 * m) i : ℝ) * (a * u) ^ (2 * m - i) * b ^ i := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [jointRatioPDFReal_def, inner_inv_ratioTransform_sub μ hS (a * u + b) y]
    have hexp : -(M * ((a * u + b - b) ^ 2 + a) - 1) / 2 =
        -(1 / 2 : ℝ) * M * a + 1 / 2 + -(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2 := by ring
    have habs : |a * u + b| ^ (2 * m) = (a * u + b) ^ (2 * m) := by
      rw [pow_mul, pow_mul, sq_abs]
    have hbin : (a * u + b) ^ (2 * m) = ∑ i ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) i : ℝ) * (a * u) ^ (2 * m - i) * b ^ i := by
      rw [add_comm (a * u) b, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, Real.exp_add, habs, hbin]
    ring
  rw [hcongr]
  ring

/-- **Section 2.1 Main Theorem (`p = 2m + 1` odd)**: `normalRatioPDFReal` equals the explicit
closed-form odd-dimension density `normalRatioPDFOdd`. -/
theorem normalRatioPDFReal_eq_odd (μ : EuclideanSpace ℝ (Fin (2 * m + 1)))
    {S : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin (2 * m))) :
    normalRatioPDFReal μ S y = normalRatioPDFOdd μ S y := by
  rw [normalRatioPDFReal_eq_subst_odd μ hS y, normalRatioPDFOdd_def]
  let M := ratioQuadM S y
  let b := ratioShiftB μ S y
  let a := ratioDiscrA μ S y
  let c := (1 / 2 : ℝ) * M * a ^ 2
  have hM : 0 < M := ratioQuadM_pos hS y
  have ha : 0 < a := ratioDiscrA_pos μ hS y
  have hc : 0 < c := by positivity
  congr 1
  have hrew : (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * ∑ i ∈ Finset.range (2 * m + 1),
        (Nat.choose (2 * m) i : ℝ) * (ratioDiscrA μ S y * u) ^ (2 * m - i) *
          ratioShiftB μ S y ^ i) =
      fun u : ℝ ↦ ∑ i ∈ Finset.range (2 * m + 1),
        ((Nat.choose (2 * m) i : ℝ) * a ^ (2 * m - i) * b ^ i) *
          (Real.exp (-c * u ^ 2) * u ^ (2 * m - i)) := by
    ext u; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a, b]; rw [mul_pow]; ring
  have hexp_c : ∀ u : ℝ,
      -(1 / 2 : ℝ) * ratioQuadM S y * ratioDiscrA μ S y ^ 2 * u ^ 2 = -c * u ^ 2 := fun u ↦ by
    dsimp only [c, M, a]; ring
  have hint : ∀ i ∈ Finset.range (2 * m + 1),
      Integrable (fun u : ℝ ↦ ((Nat.choose (2 * m) i : ℝ) * a ^ (2 * m - i) * b ^ i) *
        (Real.exp (-c * u ^ 2) * u ^ (2 * m - i))) := fun i _ ↦
    (integrable_exp_neg_mul_sq_mul_pow hc (2 * m - i)).const_mul _
  simp_rw [hexp_c]
  rw [hrew, integral_finsetSum _ hint]
  simp_rw [integral_const_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1)) Even]
  have hodd : ∑ i ∈ (Finset.range (2 * m + 1)).filter (fun i ↦ ¬Even i),
      ((Nat.choose (2 * m) i : ℝ) * a ^ (2 * m - i) * b ^ i) *
        ∫ u : ℝ, Real.exp (-c * u ^ 2) * u ^ (2 * m - i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range, Nat.not_even_iff_odd] at hi
    have hsub_odd : Odd (2 * m - i) := by
      rcases hi.2 with ⟨k, rfl⟩
      refine ⟨m - k - 1, by omega⟩
    rw [integral_exp_neg_mul_sq_mul_pow_odd_eq_zero hc hsub_odd, mul_zero]
  rw [hodd, add_zero]
  refine Finset.sum_bij (fun i _ ↦ m - i / 2) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    rcases hi₁.2 with ⟨k₁, rfl⟩; rcases hi₂.2 with ⟨k₂, rfl⟩; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨2 * m - 2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨m - j, by omega⟩⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi.2 with ⟨k, rfl⟩
    have hdiv2 : (k + k) / 2 = k := by omega
    have hsub1 : 2 * m - (k + k) = 2 * (m - k) := by omega
    rw [hdiv2, hsub1, integral_exp_neg_mul_sq_mul_pow_two_mul hc (m - k)]
    have hsub2 : 2 * m - 2 * (m - k) = k + k := by omega
    rw [hsub2]
    dsimp only [M, b, a, c]; ring

end OddDensity

/-! ### 3. Section 2.2 Reflection Lemmas and Even-Dimension Density Theorems -/

section EvenDensity

/-- Reflection identity on tails `(r, ∞)` and `(-∞, -r]` for odd monomials (Section 2.2). -/
theorem integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_odd (c : ℝ) {k : ℕ}
    (hk : Odd k) (r : ℝ) :
    (∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k) -
        (∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k) =
      2 * ∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-c * u ^ 2) * u ^ k
  have hIic : ∫ u in Iic (-r), f u = -∫ u in Ioi r, f u := by
    rw [← integral_comp_neg_Ioi r f, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [f, neg_sq, hk.neg_pow]; ring
  change (∫ u in Ioi r, f u) - (∫ u in Iic (-r), f u) = 2 * ∫ u in Ioi r, f u
  rw [hIic]; ring

/-- Reflection identity on tails `(r, ∞)` and `(-∞, -r]` for even monomials (Section 2.2). -/
theorem integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_even (c : ℝ) {k : ℕ}
    (hk : Even k) (r : ℝ) :
    (∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k) -
        (∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k) = 0 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-c * u ^ 2) * u ^ k
  have hIic : ∫ u in Iic (-r), f u = ∫ u in Ioi r, f u := by
    rw [← integral_comp_neg_Ioi r f]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [f, neg_sq, hk.neg_pow]
  change (∫ u in Ioi r, f u) - (∫ u in Iic (-r), f u) = 0
  rw [hIic, sub_self]

/-- Symmetric-interval cancellation on `[-r, r]` for odd monomials (Section 2.2). -/
theorem integral_Icc_neg_exp_neg_mul_sq_mul_pow_odd_eq_zero (c : ℝ) {k : ℕ} (hk : Odd k)
    (r : ℝ) :
    ∫ u in Icc (-r) r, Real.exp (-c * u ^ 2) * u ^ k = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Icc_eq_empty (by linarith), setIntegral_empty]
  · let f : ℝ → ℝ := fun u ↦ Real.exp (-c * u ^ 2) * u ^ k
    have hf_cont : Continuous f := by fun_prop
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-r) 0) (hf_cont.intervalIntegrable 0 r)]
    have hleft : ∫ u in (-r)..(0 : ℝ), f u = -∫ u in (0 : ℝ)..r, f u := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r) f
      rw [neg_zero] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [f, neg_sq, hk.neg_pow]; ring
    rw [hleft, neg_add_cancel]

/-- Symmetric-interval doubling on `[-r, r]` for even monomials when `0 ≤ r` (Section 2.2). -/
theorem integral_Icc_neg_exp_neg_mul_sq_mul_pow_even (c : ℝ) {k : ℕ} (hk : Even k)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in Icc (-r) r, Real.exp (-c * u ^ 2) * u ^ k =
      2 * ∫ u in (0 : ℝ)..r, Real.exp (-c * u ^ 2) * u ^ k := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-c * u ^ 2) * u ^ k
  have hf_cont : Continuous f := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-r) 0) (hf_cont.intervalIntegrable 0 r)]
  have hleft : ∫ u in (-r)..(0 : ℝ), f u = ∫ u in (0 : ℝ)..r, f u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r) f
    rw [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [f, neg_sq, hk.neg_pow]
  rw [hleft, two_mul]

private lemma integrable_exp_neg_mul_sq_mul_abs_affine {c : ℝ} (hc : 0 < c) (a b : ℝ) (n : ℕ) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * |a * u + b| ^ n) := by
  let dom : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.range (n + 1),
    ((Nat.choose n k : ℝ) * |a| ^ k * |b| ^ (n - k)) * (Real.exp (-c * u ^ 2) * |u| ^ k)
  have hdom : Integrable dom :=
    integrable_finsetSum _ fun k _ ↦ (integrable_exp_neg_mul_sq_mul_pow_abs hc k).const_mul _
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, abs_abs]
  have hle : |a * u + b| ^ n ≤ (|a| * |u| + |b|) ^ n := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
    simpa only [abs_mul] using abs_add_le (a * u) b
  calc Real.exp (-c * u ^ 2) * |a * u + b| ^ n
      ≤ Real.exp (-c * u ^ 2) * (|a| * |u| + |b|) ^ n :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = dom u := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow]; ring

private lemma integral_exp_neg_mul_sq_mul_abs_affine_eq_sub {c a B : ℝ} (hc : 0 < c) (ha : 0 < a)
    (m : ℕ) :
    (∫ u : ℝ, Real.exp (-c * u ^ 2) * |a * u + B| ^ (2 * m + 1)) =
      (∫ u in Ioi (-(B / a)), Real.exp (-c * u ^ 2) * (a * u + B) ^ (2 * m + 1)) -
        ∫ u in Iic (-(B / a)), Real.exp (-c * u ^ 2) * (a * u + B) ^ (2 * m + 1) := by
  have hint := integrable_exp_neg_mul_sq_mul_abs_affine hc a B (2 * m + 1)
  have hadd : (∫ u : ℝ, Real.exp (-c * u ^ 2) * |a * u + B| ^ (2 * m + 1)) =
      (∫ u in Ioi (-(B / a)), Real.exp (-c * u ^ 2) * |a * u + B| ^ (2 * m + 1)) +
        ∫ u in Iic (-(B / a)), Real.exp (-c * u ^ 2) * |a * u + B| ^ (2 * m + 1) := by
    simpa only [compl_Ioi] using (integral_add_compl measurableSet_Ioi hint).symm
  have hIoi : ∫ u in Ioi (-(B / a)), Real.exp (-c * u ^ 2) * |a * u + B| ^ (2 * m + 1) =
      ∫ u in Ioi (-(B / a)), Real.exp (-c * u ^ 2) * (a * u + B) ^ (2 * m + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hmul := mul_lt_mul_of_pos_left (hu : -(B / a) < u) ha
    rw [mul_neg, mul_div_cancel₀ _ ha.ne'] at hmul
    rw [abs_of_nonneg (by linarith)]
  have hIic : ∫ u in Iic (-(B / a)), Real.exp (-c * u ^ 2) * |a * u + B| ^ (2 * m + 1) =
      -∫ u in Iic (-(B / a)), Real.exp (-c * u ^ 2) * (a * u + B) ^ (2 * m + 1) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hu : u ≤ -(B / a)) ha.le
    rw [mul_neg, mul_div_cancel₀ _ ha.ne'] at hmul
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [abs_of_nonpos (by linarith), hodd.neg_pow]
    ring
  rw [hadd, hIoi, hIic, sub_eq_add_neg]

private lemma integral_set_exp_neg_mul_sq_mul_affine_pow {c a B : ℝ} (hc : 0 < c) (n : ℕ)
    (s : Set ℝ) :
    ∫ u in s, Real.exp (-c * u ^ 2) * (a * u + B) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n (n - k) : ℝ) * a ^ k * B ^ (n - k)) *
          ∫ u in s, Real.exp (-c * u ^ 2) * u ^ k := by
  have hbin : ∀ u : ℝ, Real.exp (-c * u ^ 2) * (a * u + B) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n (n - k) : ℝ) * a ^ k * B ^ (n - k)) *
          (Real.exp (-c * u ^ 2) * u ^ k) := fun u ↦ by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_pow]; ring
  have hint_k : ∀ k ∈ Finset.range (n + 1), IntegrableOn (fun u : ℝ ↦
      ((Nat.choose n (n - k) : ℝ) * a ^ k * B ^ (n - k)) *
        (Real.exp (-c * u ^ 2) * u ^ k)) s := fun k _ ↦
    ((integrable_exp_neg_mul_sq_mul_pow hc k).const_mul _).integrableOn
  simp_rw [hbin]
  rw [integral_finsetSum _ hint_k]
  refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

private lemma integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_split {c r : ℝ} (hc : 0 < c)
    (hr : 0 ≤ r) (k : ℕ) :
    (∫ u in Ioi (-r), Real.exp (-c * u ^ 2) * u ^ k) -
        (∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k) =
      (∫ u in Icc (-r) r, Real.exp (-c * u ^ 2) * u ^ k) +
        ((∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k) -
          ∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k) := by
  have hint_k : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * u ^ k) (Ioi (-r)) :=
    (integrable_exp_neg_mul_sq_mul_pow hc k).integrableOn
  have hunion : Ioc (-r) r ∪ Ioi r = Ioi (-r) := Set.Ioc_union_Ioi_eq_Ioi (by linarith)
  have hdisj : Disjoint (Ioc (-r) r) (Ioi r) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ hx1.2.not_gt hx2
  have hadd : ∫ u in Ioi (-r), Real.exp (-c * u ^ 2) * u ^ k =
      (∫ u in Ioc (-r) r, Real.exp (-c * u ^ 2) * u ^ k) +
        ∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hint_k.mono_set (hunion ▸ Set.subset_union_left))
      (hint_k.mono_set (hunion ▸ Set.subset_union_right))
  rw [hadd, integral_Icc_eq_integral_Ioc]
  ring

variable {m : ℕ}

/-- **Section 2.2 Unified Main Theorem (`p = 2m + 2` even)**: for all `μ`, `y` (whether
`ratioShiftB μ S y` is positive, negative, or zero), `normalRatioPDFReal μ S y` equals
`normalRatioPDFEven μ S y`. -/
theorem normalRatioPDFReal_eq_even (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFReal μ S y = normalRatioPDFEven μ S y := by
  let M := ratioQuadM S y
  let b := ratioShiftB μ S y
  let a := ratioDiscrA μ S y
  let B := |b|
  let c := (1 / 2 : ℝ) * M * a ^ 2
  let r := B / a
  have hM : 0 < M := ratioQuadM_pos hS y
  have ha : 0 < a := ratioDiscrA_pos μ hS y
  have hc : 0 < c := by positivity
  have hr : 0 ≤ r := div_nonneg (abs_nonneg b) ha.le
  rw [normalRatioPDFReal_def, integral_affine_subst _ ha b, normalRatioPDFEven_def]
  have hsubst : (∫ u : ℝ, jointRatioPDFReal μ S (a * u + b) y) =
      normalRatioNormConst S * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
        ∫ u : ℝ, Real.exp (-c * u ^ 2) * |a * u + B| ^ (2 * m + 1) := by
    have hexpand : (∫ u : ℝ, jointRatioPDFReal μ S (a * u + b) y) =
        normalRatioNormConst S * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
          ∫ u : ℝ, Real.exp (-c * u ^ 2) * |a * u + b| ^ (2 * m + 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [jointRatioPDFReal_def, inner_inv_ratioTransform_sub μ hS (a * u + b) y]
      have hexp : -(M * ((a * u + b - b) ^ 2 + a) - 1) / 2 =
          (1 / 2 - (1 / 2 : ℝ) * M * a) + -c * u ^ 2 := by dsimp only [c]; ring
      rw [hexp, Real.exp_add]; ring
    rw [hexpand]; congr 1
    rcases le_or_gt 0 b with hb | hb
    · simp only [B, abs_of_nonneg hb]
    · rw [← integral_neg_eq_self (fun u : ℝ ↦ Real.exp (-c * u ^ 2) * |a * u + b| ^ (2 * m + 1))]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hab : |a * (-u) + b| = |a * u + B| := by
        rw [show B = -b from abs_of_neg hb, ← abs_neg (a * u + -b)]; congr 1; ring
      simp only [neg_sq, hab]
  rw [hsubst, integral_exp_neg_mul_sq_mul_abs_affine_eq_sub hc ha m,
    integral_set_exp_neg_mul_sq_mul_affine_pow hc (2 * m + 1) (Ioi (-r)),
    integral_set_exp_neg_mul_sq_mul_affine_pow hc (2 * m + 1) (Iic (-r)),
    ← Finset.sum_sub_distrib]
  have hcomb : ∀ k : ℕ,
        ((Nat.choose (2 * m + 1) (2 * m + 1 - k) : ℝ) * a ^ k * B ^ (2 * m + 1 - k) *
            (∫ u in Ioi (-r), Real.exp (-c * u ^ 2) * u ^ k) -
          (Nat.choose (2 * m + 1) (2 * m + 1 - k) : ℝ) * a ^ k * B ^ (2 * m + 1 - k) *
            ∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k) =
        ((Nat.choose (2 * m + 1) (2 * m + 1 - k) : ℝ) * a ^ k * B ^ (2 * m + 1 - k)) *
          ((∫ u in Icc (-r) r, Real.exp (-c * u ^ 2) * u ^ k) +
            ((∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k) -
              ∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k)) := fun k ↦ by
    rw [← mul_sub, integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_split hc hr k]
  simp_rw [hcomb]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 2)) Odd]
  have hexp_c : ∀ u : ℝ, -c * u ^ 2 = -(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2 := fun u ↦ by
    dsimp only [c]; ring
  have hodd_sum : ∑ k ∈ (Finset.range (2 * m + 2)).filter Odd,
      ((Nat.choose (2 * m + 1) (2 * m + 1 - k) : ℝ) * a ^ k * B ^ (2 * m + 1 - k)) *
        ((∫ u in Icc (-r) r, Real.exp (-c * u ^ 2) * u ^ k) +
          ((∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k) -
            ∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k)) =
      2 * ∑ i ∈ Finset.Icc 1 (m + 1),
        (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * a ^ (2 * i - 1) *
          B ^ (2 * m + 2 - 2 * i) *
          ∫ u in Ioi r, Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (k + 1) / 2) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨j, rfl⟩; rw [Finset.mem_Icc]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_filter] at hk₁ hk₂
      rcases hk₁.2 with ⟨j₁, rfl⟩; rcases hk₂.2 with ⟨j₂, rfl⟩; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨2 * i - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨i - 1, by omega⟩⟩, by omega⟩
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [integral_Icc_neg_exp_neg_mul_sq_mul_pow_odd_eq_zero c hk.2 r, zero_add,
        integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_odd c hk.2 r]
      simp_rw [hexp_c]; rcases hk.2 with ⟨j, rfl⟩
      rw [show 2 * ((2 * j + 1 + 1) / 2) - 1 = 2 * j + 1 by omega,
        show 2 * m + 2 - 2 * ((2 * j + 1 + 1) / 2) = 2 * m + 1 - (2 * j + 1) by omega]; ring
  have heven_sum : ∑ k ∈ (Finset.range (2 * m + 2)).filter (fun k ↦ ¬Odd k),
      ((Nat.choose (2 * m + 1) (2 * m + 1 - k) : ℝ) * a ^ k * B ^ (2 * m + 1 - k)) *
        ((∫ u in Icc (-r) r, Real.exp (-c * u ^ 2) * u ^ k) +
          ((∫ u in Ioi r, Real.exp (-c * u ^ 2) * u ^ k) -
            ∫ u in Iic (-r), Real.exp (-c * u ^ 2) * u ^ k)) =
      2 * ∑ i ∈ Finset.range (m + 1),
        (Nat.choose (2 * m + 1) (2 * m + 1 - 2 * i) : ℝ) * a ^ (2 * i) *
          B ^ (2 * m + 1 - 2 * i) *
          ∫ u in (0 : ℝ)..r, Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range, Nat.not_odd_iff_even] at hk
      rcases hk.2 with ⟨j, rfl⟩; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_filter, Nat.not_odd_iff_even] at hk₁ hk₂
      rcases hk₁.2 with ⟨j₁, rfl⟩; rcases hk₂.2 with ⟨j₂, rfl⟩; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨2 * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [Nat.not_odd_iff_even]; exact ⟨i, by omega⟩⟩, by omega⟩
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range, Nat.not_odd_iff_even] at hk
      rw [integral_Icc_neg_exp_neg_mul_sq_mul_pow_even c hk.2 hr,
        integral_Ioi_sub_Iic_exp_neg_mul_sq_mul_pow_even c hk.2 r, add_zero]
      simp_rw [hexp_c]; rcases hk.2 with ⟨j, rfl⟩
      rw [show 2 * ((j + j) / 2) = j + j by omega]; ring
  rw [hodd_sum, heven_sum]
  dsimp only [M, b, a, B, r]
  ring

/-- **Section 2.2 Theorem (`b > 0` regime)**: when `0 < ratioShiftB μ S y`, `normalRatioPDFReal`
equals `normalRatioPDFEvenPos`. -/
theorem normalRatioPDFReal_eq_even_pos (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ} (hS : S.PosDef)
    {y : EuclideanSpace ℝ (Fin (2 * m + 1))} (hb : 0 < ratioShiftB μ S y) :
    normalRatioPDFReal μ S y = normalRatioPDFEvenPos μ S y :=
  (normalRatioPDFReal_eq_even μ hS y).trans
    (normalRatioPDFEvenPos_eq_normalRatioPDFEven μ S hb).symm

/-- **Section 2.2 Theorem (repaired `b < 0` regime)**: when `ratioShiftB μ S y < 0`,
`normalRatioPDFReal` equals `normalRatioPDFEvenNegRepaired`. -/
theorem normalRatioPDFReal_eq_even_neg (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ} (hS : S.PosDef)
    {y : EuclideanSpace ℝ (Fin (2 * m + 1))} (hb : ratioShiftB μ S y < 0) :
    normalRatioPDFReal μ S y = normalRatioPDFEvenNegRepaired μ S y :=
  (normalRatioPDFReal_eq_even μ hS y).trans
    (normalRatioPDFEvenNegRepaired_eq_normalRatioPDFEven μ S hb).symm

/-- **Section 2.2 Boundary Theorem (`b = 0` regime)**: when `ratioShiftB μ S y = 0`,
`normalRatioPDFReal` equals `normalRatioPDFEvenZero`. -/
theorem normalRatioPDFReal_eq_even_zero (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ} (hS : S.PosDef)
    {y : EuclideanSpace ℝ (Fin (2 * m + 1))} (hb : ratioShiftB μ S y = 0) :
    normalRatioPDFReal μ S y = normalRatioPDFEvenZero μ S y := by
  rw [normalRatioPDFReal_eq_even μ hS y, normalRatioPDFEven_def, normalRatioPDFEvenZero_def, hb]
  let M := ratioQuadM S y
  let a := ratioDiscrA μ S y
  have hM : 0 < M := ratioQuadM_pos hS y
  have ha : 0 < a := ratioDiscrA_pos μ hS y
  have hc : 0 < (1 / 2 : ℝ) * M * a ^ 2 := by positivity
  simp only [abs_zero, zero_div, intervalIntegral.integral_same, mul_zero,
    Finset.sum_const_zero, add_zero]
  have hfirst : ∑ i ∈ Finset.Icc 1 (m + 1),
      (Nat.choose (2 * m + 1) (2 * m + 2 - 2 * i) : ℝ) * a ^ (2 * i - 1) *
        (0 : ℝ) ^ (2 * m + 2 - 2 * i) *
        ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * M * a ^ 2 * u ^ 2) * u ^ (2 * i - 1) =
      a ^ (2 * m + 1) * (((1 / 2 : ℝ) * M * a ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) *
        (1 / 2) * Real.Gamma ((m + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_eq_single (m + 1)]
    · have hsub1 : 2 * m + 2 - 2 * (m + 1) = 0 := by omega
      have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub1, hsub2, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one]
      have hint0 := integral_Ioi_zero_exp_neg_mul_sq_mul_pow_odd hc (by omega : 1 ≤ m + 1)
      simp_rw [← neg_mul, hsub2] at hint0
      rw [hint0]
    · intro i hi _
      have hi2 : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2
      rw [zero_pow (by omega : 2 * m + 2 - 2 * i ≠ 0)]; ring
    · intro hmem; exfalso; exact hmem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [hfirst]
  have hsplit_rpow : ((1 / 2 : ℝ) * M * a ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) =
      ((1 / 2 : ℝ) * M) ^ (-((m + 1 : ℕ) : ℝ)) * (a ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) :=
    Real.mul_rpow (by positivity) (sq_nonneg a)
  have ha_rpow : a * a ^ (2 * m + 1) * (a ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_two a, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a (2 * m + 1)]
    conv_lhs => left; left; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha, ← Real.rpow_add ha]
    rw [show (1 : ℝ) + ((2 * m + 1 : ℕ) : ℝ) + 2 * -((m + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
      Real.rpow_zero]
  rw [hsplit_rpow]
  calc 2 * normalRatioNormConst S * a * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
        (a ^ (2 * m + 1) * (((1 / 2 : ℝ) * M) ^ (-((m + 1 : ℕ) : ℝ)) *
          (a ^ 2) ^ (-((m + 1 : ℕ) : ℝ)) * (1 / 2) * Real.Gamma ↑(m + 1)))
      = normalRatioNormConst S * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
          ((1 / 2 : ℝ) * M) ^ (-((m + 1 : ℕ) : ℝ)) * Real.Gamma (m + 1) *
          (a * a ^ (2 * m + 1) * (a ^ 2) ^ (-((m + 1 : ℕ) : ℝ))) := by push_cast; ring
    _ = normalRatioNormConst S * Real.exp (1 / 2 - (1 / 2 : ℝ) * M * a) *
          ((1 / 2 : ℝ) * M) ^ (-((m + 1 : ℕ) : ℝ)) * Real.Gamma (m + 1) := by rw [ha_rpow, mul_one]

/-- **Section 2.2 Evaluated Density Theorem**: `normalRatioPDFReal` equals the incomplete-Gamma
closed form `normalRatioPDFEvenEvaluated`. -/
theorem normalRatioPDFReal_eq_even_evaluated (μ : EuclideanSpace ℝ (Fin (2 * m + 2)))
    {S : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    normalRatioPDFReal μ S y = normalRatioPDFEvenEvaluated μ S y := by
  rw [normalRatioPDFReal_eq_even μ hS y, normalRatioPDFEven_def, normalRatioPDFEvenEvaluated_def]
  let M := ratioQuadM S y
  let b := ratioShiftB μ S y
  let a := ratioDiscrA μ S y
  let c := (1 / 2 : ℝ) * M * a ^ 2
  let A := |b| / a
  have hM : 0 < M := ratioQuadM_pos hS y
  have ha : 0 < a := ratioDiscrA_pos μ hS y
  have hc : 0 < c := by positivity
  have hA : 0 ≤ A := div_nonneg (abs_nonneg b) ha.le
  have hsq : (A * √c) ^ 2 = c * A ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le, mul_comm]
  congr 2
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have htail := integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_gamma hc hA (Finset.mem_Icc.mp hi).1
    simp_rw [c, ← neg_mul] at htail
    rw [htail, hsq]
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    congr 1
    · simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one]
      have h0 := integral_zero_to_exp_neg_mul_sq hc A
      simp_rw [c, ← neg_mul] at h0; rw [h0]
    · rw [← Finset.Ico_succ_right_eq_Icc 1 m]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hgam := integral_zero_to_exp_neg_mul_sq_mul_pow_two_mul_eq_gamma hc hA
        (Finset.mem_Ico.mp hi).1
      simp_rw [c, ← neg_mul] at hgam
      rw [hgam, hsq]

end EvenDensity

/-! ### 4. Section 2.2 Errata Counterexamples -/

section ErrataCounterexamples

private lemma inner_toEuclideanLin_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, A.toEuclideanLin v⟫ =
      u 0 * (A 0 0 * v 0 + A 0 1 * v 1) + u 1 * (A 1 0 * v 0 + A 1 1 * v 1) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (A 0 0 * v 0 + A 0 1 * v 1) * u 0 + (A 1 0 * v 0 + A 1 1 * v 1) * u 1 = _
  ring

private lemma inner_toEuclideanLin_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, A.toEuclideanLin v⟫ =
      u 0 * (A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2) +
      u 1 * (A 1 0 * v 0 + A 1 1 * v 1 + A 1 2 * v 2) +
      u 2 * (A 2 0 * v 0 + A 2 1 * v 1 + A 2 2 * v 2) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change (A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2) * u 0 +
      (A 1 0 * v 0 + A 1 1 * v 1 + A 1 2 * v 2) * u 1 +
      (A 2 0 * v 0 + A 2 1 * v 1 + A 2 2 * v 2) * u 2 = _
  ring

private lemma ratioDirection_fin2_one (y : EuclideanSpace ℝ (Fin 1)) :
    ratioDirection y 1 = y 0 := ratioDirection_succ y 0
private lemma fin3_one_eq : (1 : Fin 3) = Fin.succ 0 := rfl
private lemma fin3_two_eq : (2 : Fin 3) = Fin.succ 1 := rfl

/-- **Section 2.2 `b < 0` Sign Erratum Counterexample**:
At `m = 0` (`p = 2`), `μ = WithLp.toLp 2 ![-2, 0]`, `S = 1`, `y = 0`, we have
`ratioShiftB μ S y = -2 < 0` and the literal source formula `normalRatioPDFEvenNegLit μ S y < 0`,
whereas `0 < normalRatioPDFReal μ S y` and
`normalRatioPDFReal μ S y = normalRatioPDFEvenNegRepaired μ S y`. -/
theorem normalRatioPDFEvenNegLit_lt_zero_witness :
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    ratioShiftB μ S y = -2 ∧
      ratioShiftB μ S y < 0 ∧
      normalRatioPDFEvenNegLit (m := 0) μ S y < 0 ∧
      0 < normalRatioPDFReal μ S y ∧
      normalRatioPDFReal μ S y = normalRatioPDFEvenNegRepaired (m := 0) μ S y := by
  intro μ S y
  have hS : S.PosDef := Matrix.PosDef.one
  have hM : ratioQuadM S y = 1 := by
    rw [ratioQuadM_def, inner_toEuclideanLin_fin2, ratioDirection_zero, ratioDirection_fin2_one]
    simp [S, y]
  have hK : ratioQuadK μ S y = 4 := by
    rw [ratioQuadK_def, inner_toEuclideanLin_fin2, ratioDirection_zero, ratioDirection_fin2_one]
    simp only [μ, S, y, PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero]
    norm_num
  have hL : ratioQuadL μ S = 5 := by
    rw [ratioQuadL_def, inner_toEuclideanLin_fin2]
    simp only [μ, S, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hb : ratioShiftB μ S y = -2 := by rw [ratioShiftB_def, hK, hM]; norm_num
  have ha : ratioDiscrA μ S y = 1 := by rw [ratioDiscrA_def, hL, hM, hK]; norm_num
  have hlt : normalRatioPDFEvenNegLit (m := 0) μ S y < 0 := by
    rw [normalRatioPDFEvenNegLit_def (m := 0) μ S y, hM, hb, ha]
    simp only [Nat.mul_zero, Nat.zero_add, Finset.Icc_self, Finset.sum_singleton,
      Finset.range_one, pow_zero, Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul,
      one_pow]
    rw [show -(-2 : ℝ) / 1 = 2 by norm_num, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
      Real.exp_zero, mul_one, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, pow_one,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    have htail : ∫ u in Ioi (2 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) * u ^ 1 = Real.exp (-2) := by
      have hcongr : (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) * u ^ 1) =
          fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) * u ^ (2 * 1 - 1) := rfl
      rw [hcongr, integral_Ioi_exp_neg_mul_sq_mul_pow_odd_eq_gamma (c := 1 / 2) (A := 2)
        (by norm_num) (by norm_num) le_rfl, Nat.cast_one, Real.Gamma_one,
        show (1 / 2 : ℝ) * (2 : ℝ) ^ 2 = 2 by norm_num, TauCeti.lowerIncompleteGamma_one
        (by norm_num)]
      norm_num
    have hfin : Real.exp (-(1 / 2 : ℝ)) ≤
        ∫ u in (0 : ℝ)..2, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
      have hcont : Continuous (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by fun_prop
      have hsplit : (∫ u in (0 : ℝ)..1, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
            (∫ u in (1 : ℝ)..2, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) =
          ∫ u in (0 : ℝ)..2, Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)
      have h12 : 0 ≤ ∫ u in (1 : ℝ)..2, Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
        intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ (Real.exp_pos _).le
      have h01 : Real.exp (-(1 / 2 : ℝ)) ≤
          ∫ u in (0 : ℝ)..1, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        rw [show Real.exp (-(1 / 2 : ℝ)) = ((1 : ℝ) - 0) • Real.exp (-(1 / 2 : ℝ)) by norm_num,
          ← intervalIntegral.integral_const (a := (0 : ℝ)) (b := 1)]
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (hcont.intervalIntegrable 0 1) fun u hu ↦ Real.exp_le_exp.mpr ?_
        have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        nlinarith
      linarith
    have hexp_cmp : Real.exp (-2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_lt_exp.mpr (by norm_num)
    have hinner : 0 < (-2 : ℝ)⁻¹ * Real.exp (-2) +
        ∫ u in (0 : ℝ)..2, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by linarith [Real.exp_pos (-2 : ℝ)]
    rw [htail, inv_one, one_mul]
    have hnorm : 0 < normalRatioNormConst S := normalRatioNormConst_pos hS.det_pos
    exact mul_neg_of_neg_of_pos (by linarith) hinner
  exact ⟨hb, by linarith, hlt, normalRatioPDFReal_pos μ hS y,
    normalRatioPDFReal_eq_even_neg (m := 0) μ hS (by linarith)⟩

/-- **Section 2.2 Boundary `b = 0` Erratum Witness**:
At `m = 0` (`p = 2`), `μ = 0`, `S = 1`, `y = 0`, we have `ratioShiftB 0 1 0 = 0`, so both
`normalRatioPDFEvenPos 0 1 0 = 0` and `normalRatioPDFEvenNegLit 0 1 0 = 0`, whereas
`normalRatioPDFReal 0 1 0 = normalRatioPDFEvenZero 0 1 0 = Real.pi⁻¹`. -/
theorem normalRatioPDFEvenPos_zero_witness :
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    ratioShiftB μ S y = 0 ∧
      normalRatioPDFEvenPos (m := 0) μ S y = 0 ∧
      normalRatioPDFEvenNegLit (m := 0) μ S y = 0 ∧
      normalRatioPDFReal μ S y = normalRatioPDFEvenZero (m := 0) μ S y ∧
      normalRatioPDFEvenZero (m := 0) μ S y = Real.pi⁻¹ := by
  intro μ S y
  have hS : S.PosDef := Matrix.PosDef.one
  have hb : ratioShiftB μ S y = 0 := by rw [ratioShiftB_eq_div]; simp [μ]
  have hM : ratioQuadM S y = 1 := by
    rw [ratioQuadM_def, inner_toEuclideanLin_fin2, ratioDirection_zero, ratioDirection_fin2_one]
    simp [S, y]
  have hK : ratioQuadK μ S y = 0 := by rw [ratioQuadK_def]; simp [μ]
  have hL : ratioQuadL μ S = 1 := by rw [ratioQuadL_def]; simp [μ]
  have ha : ratioDiscrA μ S y = 1 := by rw [ratioDiscrA_def, hL, hM, hK]; norm_num
  have hpos0 : normalRatioPDFEvenPos (m := 0) μ S y = 0 := by
    rw [normalRatioPDFEvenPos_def (m := 0) μ S y, hb]; simp
  have hneg0 : normalRatioPDFEvenNegLit (m := 0) μ S y = 0 := by
    rw [normalRatioPDFEvenNegLit_def (m := 0) μ S y, hb]; simp
  have hzero_val : normalRatioPDFEvenZero (m := 0) μ S y = Real.pi⁻¹ := by
    rw [normalRatioPDFEvenZero_def (m := 0) μ S y, normalRatioNormConst_def, hM, ha,
      Matrix.det_one, Real.one_rpow, mul_one,
      show (2 * Real.pi) ^ (-((1 + 1 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ by
        rw [show (-((1 + 1 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one],
      show ((1 / 2 : ℝ) * 1) ^ (-((0 + 1 : ℕ) : ℝ)) = 2 by
        rw [mul_one, show (-((0 + 1 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num,
      show (1 / 2 : ℝ) - 1 / 2 * 1 * 1 = 0 by norm_num, Real.exp_zero, mul_one,
      Nat.cast_zero, zero_add, Real.Gamma_one, mul_one]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi0]
  exact ⟨hb, hpos0, hneg0, normalRatioPDFReal_eq_even_zero (m := 0) μ hS hb, hzero_val⟩

end ErrataCounterexamples

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- **Odd-dimension `p = 3` non-degenerate witness**: using the non-diagonal positive-definite
covariance `exampleCov3`, nonzero mean `exampleMean3`, and threshold vector `exampleThreshold2`,
we have `M = 10`, `b = -1`, `a = 141 / 10`, and
`0 < normalRatioPDFReal = normalRatioPDFOdd`. -/
theorem odd_nontrivial_witness :
    ratioQuadM exampleCov3 exampleThreshold2 = 10 ∧
      ratioShiftB exampleMean3 exampleCov3 exampleThreshold2 = -1 ∧
      ratioDiscrA exampleMean3 exampleCov3 exampleThreshold2 = 141 / 10 ∧
      0 < normalRatioPDFReal exampleMean3 exampleCov3 exampleThreshold2 ∧
      normalRatioPDFReal exampleMean3 exampleCov3 exampleThreshold2 =
        normalRatioPDFOdd (m := 1) exampleMean3 exampleCov3 exampleThreshold2 := by
  let Sinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![3 / 2, -1 / 2, -1 / 2], ![-1 / 2, 3 / 2, -1 / 2], ![-1 / 2, -1 / 2, 3 / 2]]
  have hmul : exampleCov3 * Sinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Sinv, Matrix.mul_apply, Fin.sum_univ_three, exampleCov3_apply, Matrix.one_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  have hinv : exampleCov3⁻¹ = Sinv := Matrix.inv_eq_right_inv hmul
  have hM : ratioQuadM exampleCov3 exampleThreshold2 = 10 := by
    rw [ratioQuadM_def, hinv, inner_toEuclideanLin_fin3, fin3_one_eq, fin3_two_eq]
    simp only [Sinv, ratioDirection_zero, ratioDirection_succ, exampleThreshold2_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hK : ratioQuadK exampleMean3 exampleCov3 exampleThreshold2 = 20 := by
    rw [ratioQuadK_def, hinv, inner_toEuclideanLin_fin3, fin3_one_eq, fin3_two_eq]
    simp only [Sinv, ratioDirection_zero, ratioDirection_succ, exampleThreshold2_apply,
      exampleMean3_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hL : ratioQuadL exampleMean3 exampleCov3 = 151 := by
    rw [ratioQuadL_def, hinv, inner_toEuclideanLin_fin3]
    simp only [Sinv, exampleMean3_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    norm_num
  have hb : ratioShiftB exampleMean3 exampleCov3 exampleThreshold2 = -1 := by
    rw [ratioShiftB_def, hK, hM]; norm_num
  have ha : ratioDiscrA exampleMean3 exampleCov3 exampleThreshold2 = 141 / 10 := by
    rw [ratioDiscrA_def, hL, hM, hK]; norm_num
  exact ⟨hM, hb, ha, normalRatioPDFReal_pos exampleMean3 exampleCov3_posDef exampleThreshold2,
    normalRatioPDFReal_eq_odd (m := 1) exampleMean3 exampleCov3_posDef exampleThreshold2⟩

private lemma exampleOutCov2_inv_eq :
    exampleOutCov2⁻¹ = Matrix.of ![![7 / 5, -4 / 5], ![-4 / 5, 3 / 5]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, exampleOutCov2_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte] <;>
    norm_num

/-- **Even-dimension `p = 2` non-degenerate witness (`0 < ratioShiftB` regime)**: using the
non-diagonal positive-definite covariance `exampleOutCov2` and nonzero mean `exampleOutMean2` at
`y = WithLp.toLp 2 ![-3]`, we have `ratioShiftB > 0`, `0 < normalRatioPDFReal`, and
`normalRatioPDFReal = normalRatioPDFEvenPos`. -/
theorem even_nontrivial_pos_witness :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-3]
    ratioShiftB exampleOutMean2 exampleOutCov2 y = 5 / 29 ∧
      0 < ratioShiftB exampleOutMean2 exampleOutCov2 y ∧
      0 < normalRatioPDFReal exampleOutMean2 exampleOutCov2 y ∧
      normalRatioPDFReal exampleOutMean2 exampleOutCov2 y =
        normalRatioPDFEvenPos (m := 0) exampleOutMean2 exampleOutCov2 y := by
  intro y
  have hM : ratioQuadM exampleOutCov2 y = 58 / 5 := by
    rw [ratioQuadM_def, exampleOutCov2_inv_eq, inner_toEuclideanLin_fin2, ratioDirection_zero,
      ratioDirection_fin2_one]
    simp only [y, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
    norm_num
  have hK : ratioQuadK exampleOutMean2 exampleOutCov2 y = -4 := by
    rw [ratioQuadK_def, exampleOutCov2_inv_eq, inner_toEuclideanLin_fin2, ratioDirection_zero,
      ratioDirection_fin2_one]
    simp only [y, exampleOutMean2_apply, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
    norm_num
  have hb : ratioShiftB exampleOutMean2 exampleOutCov2 y = 5 / 29 := by
    rw [ratioShiftB_def, hK, hM]; norm_num
  exact ⟨hb, by linarith, normalRatioPDFReal_pos exampleOutMean2 exampleOutCov2_posDef y,
    normalRatioPDFReal_eq_even_pos (m := 0) exampleOutMean2 exampleOutCov2_posDef (by linarith)⟩

/-- **Even-dimension `p = 2` non-degenerate witness (`ratioShiftB < 0` regime)**: using the
non-diagonal positive-definite covariance `exampleOutCov2` and nonzero mean `exampleOutMean2` at
`y = 0`, we have `ratioShiftB < 0`, `0 < normalRatioPDFReal`, and
`normalRatioPDFReal = normalRatioPDFEvenNegRepaired`. -/
theorem even_nontrivial_neg_witness :
    let y : EuclideanSpace ℝ (Fin 1) := 0
    ratioShiftB exampleOutMean2 exampleOutCov2 y = -20 / 7 ∧
      ratioShiftB exampleOutMean2 exampleOutCov2 y < 0 ∧
      0 < normalRatioPDFReal exampleOutMean2 exampleOutCov2 y ∧
      normalRatioPDFReal exampleOutMean2 exampleOutCov2 y =
        normalRatioPDFEvenNegRepaired (m := 0) exampleOutMean2 exampleOutCov2 y := by
  intro y
  have hM : ratioQuadM exampleOutCov2 y = 7 / 5 := by
    rw [ratioQuadM_def, exampleOutCov2_inv_eq, inner_toEuclideanLin_fin2, ratioDirection_zero,
      ratioDirection_fin2_one]
    simp [y]
  have hK : ratioQuadK exampleOutMean2 exampleOutCov2 y = 8 := by
    rw [ratioQuadK_def, exampleOutCov2_inv_eq, inner_toEuclideanLin_fin2, ratioDirection_zero,
      ratioDirection_fin2_one]
    simp only [y, exampleOutMean2_apply, Matrix.of_apply, Matrix.cons_val_zero, PiLp.zero_apply,
      Fin.isValue]
    norm_num
  have hb : ratioShiftB exampleOutMean2 exampleOutCov2 y = -20 / 7 := by
    rw [ratioShiftB_def, hK, hM]; norm_num
  exact ⟨hb, by linarith, normalRatioPDFReal_pos exampleOutMean2 exampleOutCov2_posDef y,
    normalRatioPDFReal_eq_even_neg (m := 0) exampleOutMean2 exampleOutCov2_posDef (by linarith)⟩

end ConcreteWitnesses

end Papers.arxiv_2310_14306

end
