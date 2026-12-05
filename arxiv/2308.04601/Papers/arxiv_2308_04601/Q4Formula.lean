module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2308_04601.Q4Aux

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Generalized Mahler Measure of $Q_4(x, y) = x + x^{-1} + y + y^{-1} + 4$

This module completes the proof of Theorem 1.4 of the paper, giving an explicit
evaluation of the generalized Mahler measure $\mathrm{m}_{a, b}(Q_4)$ for all $a, b > 0$ via the
Bloch–Wigner antiderivative on the arc $\gamma_{> d}$ and case analysis on
$\mathcal{A}_{c, d}$.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Antiderivative identity on $\gamma_{> d}$ (Section 6, L866–933): `q4Antideriv`,
    `hasDerivAt_q4Antideriv`.
  - Theorem 1.4 (`\label{k=4*}`, L228–234, L866–933): `theorem_k4`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus TauCeti.Polylog
open scoped ComplexConjugate

/-! ### Antiderivative Identity -/

/-- Unified antiderivative of $\theta \mapsto \log |z(c e^{i\theta})|$ along $|w| = c$:
$G_c(\theta) = -D(-i c e^{i\theta}) + D(i c e^{i\theta}) -
\log c \cdot \arctan\!\left(\frac{2\cos\theta}{c - c^{-1}}\right)$. -/
def q4Antideriv (c θ : ℝ) : ℝ :=
  -blochWigner (-Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) +
    blochWigner (Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) -
    Real.log c * Real.arctan (2 * Real.cos θ / (c - c⁻¹))

theorem q4Antideriv_def (c θ : ℝ) :
    q4Antideriv c θ =
      -blochWigner (-Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) +
        blochWigner (Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) -
        Real.log c * Real.arctan (2 * Real.cos θ / (c - c⁻¹)) := by rfl

private lemma continuous_q4Antideriv (c : ℝ) : Continuous (q4Antideriv c) := by
  have heq : q4Antideriv c = fun θ : ℝ ↦
      -blochWigner (-Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) +
        blochWigner (Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) -
        Real.log c * Real.arctan (2 * Real.cos θ / (c - c⁻¹)) := by
    ext θ; exact q4Antideriv_def c θ
  rw [heq]
  have h1 : Continuous (fun θ : ℝ ↦
      blochWigner (-Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)))) :=
    continuous_blochWigner.comp (by fun_prop)
  have h2 : Continuous (fun θ : ℝ ↦
      blochWigner (Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)))) :=
    continuous_blochWigner.comp (by fun_prop)
  have h3 : Continuous (fun θ : ℝ ↦
      Real.log c * Real.arctan (2 * Real.cos θ / (c - c⁻¹))) :=
    continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))
  exact (h1.neg.add h2).sub h3

/-- Pointwise derivative identity on $\gamma_{> d}$:
$\frac{d}{d\theta} G_c(\theta) = \log |z(c e^{i\theta})|$ whenever
$1 + i c e^{i\theta} \neq 0$ and $i + c e^{i\theta} \neq 0$. -/
theorem hasDerivAt_q4Antideriv {c : ℝ} (hc : 0 < c) (θ : ℝ)
    (h1p : 1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0)
    (hden : Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) ≠ 0) :
    HasDerivAt (q4Antideriv c)
      (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) θ := by
  set γ : ℝ → ℂ := fun t ↦ (c : ℂ) * Complex.exp (t * Complex.I)
  set w : ℂ := γ θ
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.exp_ne_zero _)
  have h1m : 1 - Complex.I * w ≠ 0 := by
    have hfac : 1 - Complex.I * w = -Complex.I * (Complex.I + w) := by
      ring_nf; simp [Complex.I_sq]; ring
    rw [hfac]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hden
  have hγ_diff : DifferentiableAt ℝ γ θ := (hasDerivAt_circle_w c θ).differentiableAt
  have hd1 : HasDerivAt (fun s ↦ blochWigner (-Complex.I * γ s))
      (etaPullback (fun u ↦ -Complex.I * u) (fun u ↦ 1 + Complex.I * u) γ θ) θ := by
    have h := hasDerivAt_blochWigner_comp_etaPullback (f := fun u : ℂ ↦ -Complex.I * u)
      (γ := γ) (t := θ) (by fun_prop) hγ_diff
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw0)
      (fun heq ↦ h1p (by linear_combination -heq))
    have hfun : (fun u : ℂ ↦ 1 - -Complex.I * u) = fun u ↦ 1 + Complex.I * u := by ext u; ring
    rwa [hfun] at h
  have hd2 : HasDerivAt (fun s ↦ blochWigner (Complex.I * γ s))
      (etaPullback (fun u ↦ Complex.I * u) (fun u ↦ 1 - Complex.I * u) γ θ) θ :=
    hasDerivAt_blochWigner_comp_etaPullback (f := fun u ↦ Complex.I * u)
      (γ := γ) (t := θ) (by fun_prop) hγ_diff
      (mul_ne_zero Complex.I_ne_zero hw0)
      (fun heq ↦ h1m (sub_eq_zero.mpr heq.symm))
  have hbw_deriv : HasDerivAt
      (fun s ↦ -blochWigner (-Complex.I * γ s) + blochWigner (Complex.I * γ s))
      (Real.log ‖zRoot w‖ - Real.log c * dArgPullback zRoot γ θ) θ := by
    refine (hd1.neg.add hd2).congr_deriv ?_
    have hlem := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (deriv γ θ)) (lemma_eta_zRoot hw0 h1p hden)
    simp only [FunLike.coe_sub, Pi.sub_apply] at hlem
    have hγ_eq : γ = circleMap 0 c := by ext t; exact (circleMap_zero_eq_mul_exp c t).symm
    have hdarg_id : dArgPullback id γ θ = 1 := by
      rw [hγ_eq]; exact dArgPullback_id_circleMap hc θ
    have hnorm_w : ‖w‖ = c := by
      rw [show w = circleMap 0 c θ by rw [circleMap_zero_eq_mul_exp], norm_circleMap_zero,
        abs_of_pos hc]
    have heta_exp : etaForm id zRoot w (deriv γ θ) =
        Real.log c * dArgPullback zRoot γ θ - Real.log ‖zRoot w‖ := by
      rw [etaForm_def]
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        id_eq, hnorm_w]
      rw [← dArgPullback_def zRoot γ θ, ← dArgPullback_def id γ θ, hdarg_id, mul_one]
    rw [etaPullback_def, etaPullback_def]
    linarith
  have hd3 : HasDerivAt (fun s ↦ -(Real.log c * Real.arctan (2 * Real.cos s / (c - c⁻¹))))
      (Real.log c * dArgPullback zRoot γ θ) θ := by
    by_cases hc1 : c = 1
    · subst hc1
      simp only [Real.log_one, zero_mul, neg_zero]
      exact hasDerivAt_const θ (0 : ℝ)
    · have hz_cay : zRoot = fun u ↦ Complex.I * ((1 + Complex.I * u) / (1 - Complex.I * u)) := by
        ext u
        rw [zRoot_def]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        by_cases hu : Complex.I + u = 0
        · have hu' : 1 - Complex.I * u = 0 := by
            have : u = -Complex.I := eq_neg_of_add_eq_zero_right hu
            rw [this]; simp
          simp [hu, hu']
        · have hu' : 1 - Complex.I * u ≠ 0 := by
            have hfac : 1 - Complex.I * u = -Complex.I * (Complex.I + u) := by
              ring_nf; simp [Complex.I_sq]; ring
            rw [hfac]
            exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu
          field_simp [hu, hu']
          linear_combination -(1 + Complex.I * u) * hI
      have hdarg_eq : dArgPullback zRoot γ θ =
          dArgPullback (fun u ↦ (1 + Complex.I * u) / (1 - Complex.I * u)) γ θ := by
        rw [dArgPullback_def, dArgPullback_def, hz_cay,
          dArgForm_mul (differentiableAt_const Complex.I) (hasDerivAt_cayley h1m).differentiableAt
            Complex.I_ne_zero (div_ne_zero h1p h1m),
          dArgForm_const, zero_add]
      rw [hdarg_eq, lemma_dArg_cayley hc θ h1p h1m]
      have h := (hasDerivAt_neg_arctan_cayley hc hc1 θ).const_mul (Real.log c)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by ring)
  have hsum := hbw_deriv.fun_add hd3
  have hfun : (fun s ↦ -blochWigner (-Complex.I * γ s) + blochWigner (Complex.I * γ s) +
      -(Real.log c * Real.arctan (2 * Real.cos s / (c - c⁻¹)))) = q4Antideriv c := by
    ext s; rw [q4Antideriv_def]; ring
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_; ring

/-! ### Integrability & Evaluation of the Main Integral -/

private lemma intervalIntegrable_log_norm_linear (c : ℝ) (a b : ℂ) (ha : a ≠ 0) (α β : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦
      Real.log ‖a * ((c : ℂ) * Complex.exp (θ * Complex.I)) + b‖) volume α β := by
  have hper : Function.Periodic
      (fun θ : ℝ ↦ Real.log ‖a * ((c : ℂ) * Complex.exp (θ * Complex.I)) + b‖) (2 * Real.pi) := by
    have h := periodic_two_pi_circleMap c (fun w ↦ Real.log ‖a * w + b‖)
    simpa only [circleMap_zero_eq_mul_exp] using h
  have hbase : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖a * ((c : ℂ) * Complex.exp (θ * Complex.I)) + b‖)
      volume 0 (2 * Real.pi) := by
    by_cases hc0 : c = 0
    · subst hc0; simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_add]
      exact intervalIntegrable_const
    · have hp : (Polynomial.C a * Polynomial.X + Polynomial.C b).comp
          (Polynomial.C (c : ℂ) * Polynomial.X) ≠ 0 := by
        intro h0
        have hc1 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) h0
        simp [Polynomial.mul_comp, Polynomial.add_comp, ha, hc0] at hc1
      have h1 := Polynomial.intervalIntegrable_mahlerMeasure
        (p := (Polynomial.C a * Polynomial.X + Polynomial.C b).comp
          (Polynomial.C (c : ℂ) * Polynomial.X))
      simpa [circleMap_zero_eq_mul_exp, Polynomial.eval_comp] using h1
  -- Cover `[min α β, max α β]` by finitely many `2π`-shifts of `[0, 2π]`
  have hshift : ∀ k : ℤ, IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖a * ((c : ℂ) * Complex.exp (θ * Complex.I)) + b‖)
      volume ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
    intro k
    have h1 := hbase.comp_sub_right ((k : ℝ) * (2 * Real.pi))
    have h2 : (fun θ : ℝ ↦
        Real.log ‖a * ((c : ℂ) * Complex.exp (↑(θ - (k : ℝ) * (2 * Real.pi)) * Complex.I)) + b‖) =
        fun θ : ℝ ↦ Real.log ‖a * ((c : ℂ) * Complex.exp (θ * Complex.I)) + b‖ := by
      ext θ
      have := hper.int_mul (-k) θ
      simpa [sub_eq_add_neg, neg_mul] using this
    rw [h2] at h1
    convert h1 using 1
    · ring
    · push_cast; ring
  have hrange : ∀ (k : ℤ) (n : ℕ), IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖a * ((c : ℂ) * Complex.exp (θ * Complex.I)) + b‖)
      volume ((k : ℝ) * (2 * Real.pi)) (((k + n : ℤ) : ℝ) * (2 * Real.pi)) := by
    intro k n
    induction n with
    | zero => simp
    | succ m ih =>
      have hnext := hshift (k + m)
      have hcast : (((k + (m + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi)) =
          ((((k + m) + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by push_cast; ring
      rw [hcast]
      exact ih.trans hnext
  set lo := min α β
  set hi := max α β
  set k : ℤ := ⌊lo / (2 * Real.pi)⌋
  set m : ℤ := ⌈hi / (2 * Real.pi)⌉
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo : (k : ℝ) * (2 * Real.pi) ≤ lo := by
    exact (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : hi ≤ (m : ℝ) * (2 * Real.pi) := by
    exact (div_le_iff₀ h2pi).mp (Int.le_ceil _)
  have hkm : k ≤ m := by
    by_contra hlt
    push Not at hlt
    have : (m : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right (Int.cast_lt.mpr hlt) h2pi
    linarith [min_le_max (a := α) (b := β)]
  have hbig : IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖a * ((c : ℂ) * Complex.exp (θ * Complex.I)) + b‖)
      volume ((k : ℝ) * (2 * Real.pi)) ((m : ℝ) * (2 * Real.pi)) := by
    have hmn : m = k + (m - k).toNat := by omega
    rw [hmn]
    exact hrange k (m - k).toNat
  refine hbig.mono_set ?_
  rw [Set.uIcc_of_le (le_trans hlo (le_trans (min_le_max (a := α) (b := β)) hhi))]
  intro x hx
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_trans hlo (le_trans (min_le_left α β) h1),
      le_trans h2 (le_trans (le_max_right α β) hhi)⟩
  · exact ⟨le_trans hlo (le_trans (min_le_right α β) h1),
      le_trans h2 (le_trans (le_max_left α β) hhi)⟩

private lemma ae_avoid_zRoot_sing {c : ℝ} (hc : 0 < c) :
    ∀ᵐ θ : ℝ,
      1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 ∧
        Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := by
  have hct1 :
      {θ : ℝ | 1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) = 0}.Countable := by
    have hsub : {θ : ℝ | 1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) = 0} ⊆
        Set.range (fun k : ℤ ↦ Real.pi / 2 + k * (2 * Real.pi)) := by
      intro θ hθ
      have heq : (c : ℂ) * Complex.exp (θ * Complex.I) = Complex.I := by
        have h' : Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) = -1 :=
          eq_neg_of_add_eq_zero_right hθ
        have h'' := congrArg (fun z ↦ -Complex.I * z) h'
        simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_neg,
          mul_one] at h''
        exact h''
      have hc1 : c = 1 := by
        have hnorm := congrArg norm heq
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I] at hnorm
        exact hnorm
      rw [hc1, Complex.ofReal_one, one_mul] at heq
      have hexp : Complex.exp (θ * Complex.I) = Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
        rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      refine ⟨k, ?_⟩
      have hI : ((θ : ℂ) - ((Real.pi / 2 + k * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
        push_cast at hk ⊢; linear_combination hk
      have hC : (θ : ℂ) = ((Real.pi / 2 + k * (2 * Real.pi) : ℝ) : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_right Complex.I_ne_zero)
      exact (Complex.ofReal_injective hC).symm
    exact (Set.countable_range _).mono hsub
  have hct2 : {θ : ℝ | Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) = 0}.Countable := by
    have hsub : {θ : ℝ | Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) = 0} ⊆
        Set.range (fun k : ℤ ↦ -Real.pi / 2 + k * (2 * Real.pi)) := by
      intro θ hθ
      have heq : (c : ℂ) * Complex.exp (θ * Complex.I) = -Complex.I :=
        eq_neg_of_add_eq_zero_right hθ
      have hc1 : c = 1 := by
        have hnorm := congrArg norm heq
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, Complex.norm_I] at hnorm
        exact hnorm
      rw [hc1, Complex.ofReal_one, one_mul] at heq
      have hexp : Complex.exp (θ * Complex.I) = Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I) := by
        rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp [neg_div]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      refine ⟨k, ?_⟩
      have hI : ((θ : ℂ) - ((-Real.pi / 2 + k * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
        push_cast at hk ⊢; linear_combination hk
      have hC : (θ : ℂ) = ((-Real.pi / 2 + k * (2 * Real.pi) : ℝ) : ℂ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_right Complex.I_ne_zero)
      exact (Complex.ofReal_injective hC).symm
    exact (Set.countable_range _).mono hsub
  filter_upwards [compl_mem_ae_iff.mpr (hct1.measure_zero _),
    compl_mem_ae_iff.mpr (hct2.measure_zero _)] with θ h1' h2'
  exact ⟨h1', h2'⟩

private lemma intervalIntegrable_log_norm_zRoot {c : ℝ} (hc : 0 < c) (α β : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦
      Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) volume α β := by
  have h1 := intervalIntegrable_log_norm_linear c Complex.I 1 Complex.I_ne_zero α β
  have h2 := intervalIntegrable_log_norm_linear c 1 Complex.I one_ne_zero α β
  refine (h1.sub h2).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_avoid_zRoot_sing hc] with θ ⟨h1', h2'⟩ _
  rw [zRoot_def, neg_div, norm_neg, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr h1') (norm_ne_zero_iff.mpr h2')]
  simp [add_comm]

private lemma intervalIntegrable_max_log_norm_zRoot {c : ℝ} (hc : 0 < c) (d α β : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦
      max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d))
      volume α β := by
  have h1 := intervalIntegrable_log_norm_zRoot hc α β
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ Real.log d) volume α β := intervalIntegrable_const
  exact ⟨h1.1.sup h2.1, h1.2.sup h2.2⟩

private lemma integral_log_norm_zRoot_arc {c : ℝ} (hc : 0 < c) {μ : ℝ}
    (hμ1 : -(Real.pi / 2) < μ) (hμ2 : μ < Real.pi / 2) :
    ∫ θ in (-Real.pi - μ)..μ, Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ =
      q4Antideriv c μ - q4Antideriv c (-Real.pi - μ) := by
  have hmid1 : -Real.pi - μ ≤ -(Real.pi / 2) := by linarith
  have hmid2 : -(Real.pi / 2) ≤ μ := hμ1.le
  have hno_sing : ∀ θ : ℝ, -Real.pi - μ < θ → θ < μ → θ ≠ -(Real.pi / 2) →
      1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 ∧
        Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := by
    intro θ hlo hhi hne
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq := congrArg Complex.normSq h
      rw [normSq_one_add_I_mul_circle, Complex.normSq_zero] at hsq
      have hsin1 : Real.sin θ = 1 := by
        have hle := Real.sin_le_one θ
        nlinarith [sq_nonneg (c - 1)]
      have hsin_lt : Real.sin θ < 1 := by
        by_cases hθ : θ ≤ -(Real.pi / 2)
        · have hθ_lt : θ < -(Real.pi / 2) := lt_of_le_of_ne hθ hne
          rw [show Real.sin θ = Real.sin (-Real.pi - θ) by
            rw [show θ = -Real.pi - (-Real.pi - θ) by ring, Real.sin_sub, Real.sin_neg,
              Real.sin_pi, Real.cos_neg, Real.cos_pi]; ring]
          calc Real.sin (-Real.pi - θ) < Real.sin (Real.pi / 2) :=
                Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
            _ = 1 := Real.sin_pi_div_two
        · push Not at hθ
          calc Real.sin θ < Real.sin (Real.pi / 2) :=
                Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
            _ = 1 := Real.sin_pi_div_two
      linarith
    · have hsq := congrArg Complex.normSq h
      rw [normSq_I_add_circle, Complex.normSq_zero] at hsq
      have hsin_neg1 : Real.sin θ = -1 := by
        have hge := Real.neg_one_le_sin θ
        nlinarith [sq_nonneg (c - 1)]
      have hsin_gt : -1 < Real.sin θ := by
        by_cases hθ : θ < -(Real.pi / 2)
        · rw [show Real.sin θ = Real.sin (-Real.pi - θ) by
            rw [show θ = -Real.pi - (-Real.pi - θ) by ring, Real.sin_sub, Real.sin_neg,
              Real.sin_pi, Real.cos_neg, Real.cos_pi]; ring]
          calc -1 = Real.sin (-(Real.pi / 2)) := by simp
            _ < Real.sin (-Real.pi - θ) :=
                Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl (by linarith) (by linarith)
        · have hθ' : -(Real.pi / 2) < θ := lt_of_le_of_ne (not_lt.mp hθ) hne.symm
          calc -1 = Real.sin (-(Real.pi / 2)) := by simp
            _ < Real.sin θ :=
                Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl (by linarith) hθ'
      linarith
  have hint1 := intervalIntegrable_log_norm_zRoot hc (-Real.pi - μ) (-(Real.pi / 2))
  have hint2 := intervalIntegrable_log_norm_zRoot hc (-(Real.pi / 2)) μ
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ θ in (-Real.pi - μ)..(-(Real.pi / 2)),
      Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ =
      q4Antideriv c (-(Real.pi / 2)) - q4Antideriv c (-Real.pi - μ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmid1
      (continuous_q4Antideriv c).continuousOn (fun θ hθ ↦ ?_) hint1
    obtain ⟨h1p, hden⟩ := hno_sing θ hθ.1 (lt_trans hθ.2 hμ1) (ne_of_lt hθ.2)
    exact hasDerivAt_q4Antideriv hc θ h1p hden
  have hI2 : ∫ θ in (-(Real.pi / 2))..μ,
      Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ =
      q4Antideriv c μ - q4Antideriv c (-(Real.pi / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmid2
      (continuous_q4Antideriv c).continuousOn (fun θ hθ ↦ ?_) hint2
    obtain ⟨h1p, hden⟩ := hno_sing θ (lt_of_le_of_lt hmid1 hθ.1) hθ.2 (ne_of_gt hθ.1)
    exact hasDerivAt_q4Antideriv hc θ h1p hden
  rw [hI1, hI2]
  ring

private lemma q4Antideriv_sub_eval (c μ : ℝ) :
    q4Antideriv c μ - q4Antideriv c (-Real.pi - μ) =
      2 * (blochWigner (Complex.I * (c : ℂ) * Complex.exp (-μ * Complex.I)) +
        blochWigner (Complex.I * (c : ℂ) * Complex.exp (μ * Complex.I))) -
        2 * Real.log c * Real.arctan (2 * Real.cos μ / (c - c⁻¹)) := by
  rw [q4Antideriv_def, q4Antideriv_def]
  have h1 : -Complex.I * ((c : ℂ) * Complex.exp (μ * Complex.I)) =
      starRingEnd ℂ (Complex.I * (c : ℂ) * Complex.exp (-μ * Complex.I)) := by
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [mul_assoc]
  have h2 : Complex.I * ((c : ℂ) * Complex.exp (μ * Complex.I)) =
      Complex.I * (c : ℂ) * Complex.exp (μ * Complex.I) := by ring
  have hexp_shift : Complex.exp (((-Real.pi - μ : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (-μ * Complex.I) := by
    rw [show ((-Real.pi - μ : ℝ) : ℂ) * Complex.I =
        -((Real.pi : ℂ) * Complex.I) + (-μ * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have h3 : -Complex.I * ((c : ℂ) * Complex.exp (((-Real.pi - μ : ℝ) : ℂ) * Complex.I)) =
      Complex.I * (c : ℂ) * Complex.exp (-μ * Complex.I) := by
    rw [hexp_shift]; ring
  have h4 : Complex.I * ((c : ℂ) * Complex.exp (((-Real.pi - μ : ℝ) : ℂ) * Complex.I)) =
      starRingEnd ℂ (Complex.I * (c : ℂ) * Complex.exp (μ * Complex.I)) := by
    rw [hexp_shift, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [mul_assoc]
  have hcos : Real.cos (-Real.pi - μ) = -Real.cos μ := by
    rw [show -Real.pi - μ = -(μ + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi]
  rw [h1, h2, h3, h4, blochWigner_conj, blochWigner_conj, hcos, mul_neg, neg_div, Real.arctan_neg]
  ring

private lemma log_c_arctan_combine {c μ : ℝ} (hc : 0 < c) (hcos : 0 < Real.cos μ) :
    max (Real.log c) (-Real.log c) -
        (2 / Real.pi) * (Real.log c * Real.arctan (2 * Real.cos μ / (c - c⁻¹))) =
      (2 / Real.pi) * (Real.log c * Real.arctan ((c - c⁻¹) / (2 * Real.cos μ))) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rcases lt_trichotomy c 1 with hlt | rfl | hgt
  · have hlog : Real.log c < 0 := Real.log_neg hc hlt
    have hdiff : c - c⁻¹ < 0 := by
      have : 1 < c⁻¹ := one_lt_inv₀ hc |>.mpr hlt
      linarith
    have hx : 2 * Real.cos μ / (c - c⁻¹) < 0 := div_neg_of_pos_of_neg (by positivity) hdiff
    have harc := Real.arctan_inv_of_neg hx
    rw [inv_div] at harc
    rw [max_eq_right (by linarith : Real.log c ≤ -Real.log c), harc]
    field_simp [hpi]
  · simp
  · have hlog : 0 < Real.log c := Real.log_pos hgt
    have hdiff : 0 < c - c⁻¹ := by
      have : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      linarith
    have hx : 0 < 2 * Real.cos μ / (c - c⁻¹) := div_pos (by positivity) hdiff
    have harc := Real.arctan_inv_of_pos hx
    rw [inv_div] at harc
    rw [max_eq_left (by linarith : -Real.log c ≤ Real.log c), harc]
    field_simp [hpi]

private lemma abs_A_cd_lt_one_of_eq_one {d : ℝ} (hd : 0 < d) : |A_cd 1 d| < 1 := by
  rw [A_cd_def]
  have h1 : ((1 + (1 : ℝ) ^ 2) / (2 * 1)) = 1 := by norm_num
  rw [h1, mul_one, abs_lt]
  have hden : 0 < 1 + d ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith [sq_pos_of_pos hd]

private lemma sin_lt_of_mem_arc {μ θ : ℝ} (hμ2 : μ < Real.pi / 2)
    (hθ1 : -Real.pi - μ < θ) (hθ2 : θ < μ) : Real.sin θ < Real.sin μ := by
  by_cases hθ : -(Real.pi / 2) ≤ θ
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hθ hμ2.le hθ2
  · push Not at hθ
    rw [show Real.sin θ = Real.sin (-Real.pi - θ) by
      rw [show θ = -Real.pi - (-Real.pi - θ) by ring, Real.sin_sub, Real.sin_neg,
        Real.sin_pi, Real.cos_neg, Real.cos_pi]; ring]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hμ2.le (by linarith)

private lemma sin_gt_of_mem_comp_arc {μ θ : ℝ} (hμ1 : -(Real.pi / 2) < μ)
    (hθ1 : μ - 2 * Real.pi < θ) (hθ2 : θ < -Real.pi - μ) : Real.sin μ < Real.sin θ := by
  set ψ := θ + 2 * Real.pi
  have hsin : Real.sin θ = Real.sin ψ := by
    simp [ψ, Real.sin_add_two_pi]
  rw [hsin]
  by_cases hψ : ψ ≤ Real.pi / 2
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hμ1.le hψ (by linarith)
  · push Not at hψ
    rw [show Real.sin ψ = Real.sin (Real.pi - ψ) by rw [Real.sin_pi_sub]]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hμ1.le (by linarith) (by linarith)

/-! ### Main Theorem 1.4 -/

/-- **Theorem 1.4** (`\label{k=4*}`, L228–234, L866–933): explicit evaluation of the generalized
Mahler measure $\mathrm{m}_{a, b}(Q_4)$ for all $a, b > 0$ in terms of the Bloch–Wigner
dilogarithm $D(z)$ and elementary functions. -/
theorem theorem_k4 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let c := Real.sqrt (a * b)
    let d := Real.sqrt (b / a)
    let A := A_cd c d
    generalizedMahlerMeasure2 a b Q4 =
      if 1 ≤ |A| then
        max (Real.log c) (-Real.log c) + max (Real.log d) (-Real.log d)
      else
        let μ := Real.arcsin A
        (2 / Real.pi) *
          (TauCeti.Polylog.blochWigner (Complex.I * (c : ℂ) * Complex.exp (-μ * Complex.I)) +
           TauCeti.Polylog.blochWigner (Complex.I * (c : ℂ) * Complex.exp (μ * Complex.I)) -
           μ * Real.log d +
           Real.log c * Real.arctan ((c - c⁻¹) / (2 * Real.cos μ))) := by
  dsimp only
  set c := Real.sqrt (a * b)
  set d := Real.sqrt (b / a)
  set A := A_cd c d
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hb ha)
  have hcd_mul : c * d = b := by
    rw [← Real.sqrt_mul (mul_pos ha hb).le, show a * b * (b / a) = b ^ 2 by field_simp [ha.ne'],
      Real.sqrt_sq hb.le]
  have hlogb : Real.log b = Real.log c + Real.log d := by
    rw [← hcd_mul, Real.log_mul hc.ne' hd.ne']
  have hbase : generalizedMahlerMeasure2 a b Q4 =
      max (Real.log c) (-Real.log c) - Real.log d +
        (Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) := by
    rw [generalizedMahlerMeasure2_Q4_eq ha hb, generalizedMahlerMeasure2_R4_eq hc hd, hlogb]
    have hmaxc : -(Real.log c + Real.log d) + 2 * max (Real.log c) 0 =
        max (Real.log c) (-Real.log c) - Real.log d := by
      by_cases h : 0 ≤ Real.log c
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
      · push Not at h
        rw [max_eq_right h.le, max_eq_right (by linarith)]; ring
    have hnorm_eq : ∀ θ : ℝ,
        ‖(1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))) /
          (Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I))‖ =
          ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ := fun θ ↦ by
      rw [zRoot_def, neg_div, norm_neg]
    simp_rw [hnorm_eq]
    set Ival := ∫ θ in (-Real.pi)..Real.pi,
        max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d)
    have h2pi : 2 * ((2 * Real.pi)⁻¹ * Ival) = (Real.pi)⁻¹ * Ival := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    linarith [hmaxc, h2pi]
  rw [hbase]
  split_ifs with hA
  · -- Cases 1 and 2: |A| ≥ 1 (which forces c ≠ 1)
    have hc1 : c ≠ 1 := by
      intro hceq
      have hlt : |A| < 1 := by simpa [A, hceq] using abs_A_cd_lt_one_of_eq_one hd
      exact not_lt_of_ge hA hlt
    have havoid : ∀ θ : ℝ,
        1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) ≠ 0 ∧
          Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := fun θ ↦ by
      obtain ⟨h1p, h1m⟩ := cayley_ne_zero_of_ne_one hc hc1 θ
      refine ⟨h1p, fun h0 ↦ h1m ?_⟩
      have hfac : 1 - Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I)) =
          -Complex.I * (Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I)) := by
        ring_nf; simp [Complex.I_sq]; ring
      rw [hfac, h0, mul_zero]
    rcases le_abs.mp hA with hA_ge | hA_le
    · -- Case 2: A ≥ 1
      have hd_lt : d < 1 := by
        have hpos : 0 < A_cd c d := by linarith
        rw [A_cd_def] at hpos
        have hf2 : 0 < (1 + c ^ 2) / (2 * c) := by positivity
        have hf1 : 0 < (1 - d ^ 2) / (1 + d ^ 2) := (mul_pos_iff_of_pos_right hf2).mp hpos
        have hnum : 0 < 1 - d ^ 2 := (div_pos_iff_of_pos_right (by positivity)).mp hf1
        nlinarith
      have hlogd_neg : Real.log d < 0 := Real.log_neg hd hd_lt
      have hcongr : ∀ θ : ℝ,
          max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) =
            Real.log ‖1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))‖ -
              Real.log ‖Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I)‖ := by
        intro θ
        obtain ⟨h1p, hden⟩ := havoid θ
        have hge : d ≤ ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ :=
          (norm_zRoot_ge_iff hc hd θ hden).mpr (le_trans (Real.sin_le_one θ) hA_ge)
        rw [max_eq_left (Real.log_le_log hd hge), zRoot_def, neg_div, norm_neg, norm_div,
          Real.log_div (norm_ne_zero_iff.mpr h1p) (norm_ne_zero_iff.mpr hden)]
      simp_rw [hcongr]
      have hi1 :=
        intervalIntegrable_log_norm_linear c Complex.I 1 Complex.I_ne_zero (-Real.pi) Real.pi
      have hi2 := intervalIntegrable_log_norm_linear c 1 Complex.I one_ne_zero (-Real.pi) Real.pi
      have hi1' : IntervalIntegrable (fun θ : ℝ ↦
          Real.log ‖1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))‖)
          volume (-Real.pi) Real.pi := by
        refine hi1.congr (fun θ _ ↦ ?_); simp [add_comm]
      have hi2' : IntervalIntegrable (fun θ : ℝ ↦
          Real.log ‖Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I)‖)
          volume (-Real.pi) Real.pi := by
        refine hi2.congr (fun θ _ ↦ ?_); simp [add_comm]
      rw [intervalIntegral.integral_sub hi1' hi2']
      have hI1 : ∫ θ in (-Real.pi)..Real.pi,
          Real.log ‖1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))‖ =
          2 * Real.pi * Real.log (max 1 c) := by
        have hper := periodic_two_pi_circleMap c (fun w ↦ Real.log ‖1 + Complex.I * w‖)
        have hsh := hper.intervalIntegral_add_eq (-Real.pi) 0
        simp only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
        rw [show (∫ θ in (-Real.pi)..Real.pi,
            Real.log ‖1 + Complex.I * ((c : ℂ) * Complex.exp (θ * Complex.I))‖) =
            ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖1 + Complex.I * circleMap 0 c θ‖ by
          rw [← hsh]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [circleMap_zero_eq_mul_exp]]
        have hj := jensen_circleAverage_sub_radius hc Complex.I
        rw [Real.circleAverage_def, smul_eq_mul, Complex.norm_I] at hj
        have h2pi : (2 * Real.pi) ≠ 0 := by positivity
        have hfac : ∀ θ : ℝ, Real.log ‖1 + Complex.I * circleMap 0 c θ‖ =
            Real.log ‖circleMap 0 c θ - Complex.I‖ := fun θ ↦ by
          have : 1 + Complex.I * circleMap 0 c θ = Complex.I * (circleMap 0 c θ - Complex.I) := by
            ring_nf; simp [Complex.I_sq]; ring
          rw [this, norm_mul, Complex.norm_I, one_mul]
        simp_rw [hfac]
        have := congrArg (fun x ↦ (2 * Real.pi) * x) hj
        field_simp [h2pi] at this
        linarith
      have hI2 : ∫ θ in (-Real.pi)..Real.pi,
          Real.log ‖Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I)‖ =
          2 * Real.pi * Real.log (max 1 c) := by
        have hper := periodic_two_pi_circleMap c (fun w ↦ Real.log ‖w + Complex.I‖)
        have hsh := hper.intervalIntegral_add_eq (-Real.pi) 0
        simp only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hsh
        rw [show (∫ θ in (-Real.pi)..Real.pi,
            Real.log ‖Complex.I + (c : ℂ) * Complex.exp (θ * Complex.I)‖) =
            ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖circleMap 0 c θ + Complex.I‖ by
          rw [← hsh]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [circleMap_zero_eq_mul_exp, add_comm]]
        have hj := jensen_circleAverage_add_radius hc Complex.I
        rw [Real.circleAverage_def, smul_eq_mul, Complex.norm_I] at hj
        have h2pi : (2 * Real.pi) ≠ 0 := by positivity
        have := congrArg (fun x ↦ (2 * Real.pi) * x) hj
        field_simp [h2pi] at this
        linarith
      have hmaxd : max (Real.log d) (-Real.log d) = -Real.log d :=
        max_eq_right (by linarith)
      rw [hI1, hI2, sub_self, mul_zero, add_zero, hmaxd]
      ring
    · -- Case 1: A ≤ -1
      have hA_neg1 : A ≤ -1 := by linarith
      have hd_gt : 1 < d := by
        have hneg : A_cd c d < 0 := by linarith
        rw [A_cd_def] at hneg
        have hf2 : 0 < (1 + c ^ 2) / (2 * c) := by positivity
        have hf1 : (1 - d ^ 2) / (1 + d ^ 2) < 0 :=
          (mul_neg_iff.mp hneg).resolve_left (fun h ↦ not_lt.mpr hf2.le h.2) |>.1
        have hden_pos : (0 : ℝ) ≤ 1 + d ^ 2 := by positivity
        have hnum : 1 - d ^ 2 < 0 :=
          (div_neg_iff.mp hf1).resolve_left (fun h ↦ not_lt.mpr hden_pos h.2) |>.1
        nlinarith
      have hlogd_pos : 0 < Real.log d := Real.log_pos hd_gt
      have hcongr : ∀ θ : ℝ,
          max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) =
            Real.log d := by
        intro θ
        obtain ⟨h1p, hden⟩ := havoid θ
        have hle : ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ d := by
          by_contra hgt
          push Not at hgt
          have hsin := (norm_zRoot_gt_iff hc hd θ hden).mp hgt
          linarith [Real.neg_one_le_sin θ]
        have hz_pos : 0 < ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ := by
          rw [zRoot_def, neg_div, norm_neg, norm_div]
          exact div_pos (norm_pos_iff.mpr h1p) (norm_pos_iff.mpr hden)
        exact max_eq_right (Real.log_le_log hz_pos hle)
      simp_rw [hcongr]
      have hmaxd : max (Real.log d) (-Real.log d) = Real.log d :=
        max_eq_left (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, hmaxd]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
      ring
  · -- Case 3: |A| < 1 (unified across -1 < A < 0, A = 0, 0 < A < 1)
    push Not at hA
    obtain ⟨hA_lo, hA_hi⟩ := abs_lt.mp hA
    set μ := Real.arcsin A
    have hμ1 : -(Real.pi / 2) < μ := by
      have h1 : -(Real.pi / 2) ≤ μ := Real.neg_pi_div_two_le_arcsin A
      refine lt_of_le_of_ne h1 fun heq ↦ ?_
      have := congrArg Real.sin heq
      rw [Real.sin_neg, Real.sin_pi_div_two, Real.sin_arcsin hA_lo.le hA_hi.le] at this
      linarith
    have hμ2 : μ < Real.pi / 2 := by
      have h1 : μ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two A
      refine lt_of_le_of_ne h1 fun heq ↦ ?_
      have := congrArg Real.sin heq
      rw [Real.sin_pi_div_two, Real.sin_arcsin hA_lo.le hA_hi.le] at this
      linarith
    have hsinμ : Real.sin μ = A := Real.sin_arcsin hA_lo.le hA_hi.le
    have hcosμ : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨hμ1, hμ2⟩
    -- Shift integration window from [-π, π] to [μ - 2π, μ]
    have hper : Function.Periodic (fun θ : ℝ ↦
        max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d))
        (2 * Real.pi) := by
      have h := periodic_two_pi_circleMap c (fun w ↦ max (Real.log ‖zRoot w‖) (Real.log d))
      simpa only [circleMap_zero_eq_mul_exp] using h
    have hshift : (∫ θ in (-Real.pi)..Real.pi,
        max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d)) =
        ∫ θ in (μ - 2 * Real.pi)..μ,
          max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) := by
      have h := hper.intervalIntegral_add_eq (-Real.pi) (μ - 2 * Real.pi)
      simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring,
        show μ - 2 * Real.pi + 2 * Real.pi = μ by ring] using h
    rw [hshift]
    -- Split [μ - 2π, μ] at -π - μ
    have hlo1 : μ - 2 * Real.pi ≤ -Real.pi - μ := by linarith
    have hlo2 : -Real.pi - μ ≤ μ := by linarith
    have hpiece1 : ∫ θ in (μ - 2 * Real.pi)..(-Real.pi - μ),
        max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) =
        (Real.pi - 2 * μ) * Real.log d := by
      have hcongr : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (μ - 2 * Real.pi) (-Real.pi - μ) →
          max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) =
            Real.log d := by
        have hne_end : ∀ᵐ θ : ℝ, θ ≠ -Real.pi - μ :=
          compl_mem_ae_iff.mpr ((Set.countable_singleton (-Real.pi - μ)).measure_zero _)
        filter_upwards [ae_avoid_zRoot_sing hc, hne_end] with θ ⟨h1p, hden⟩ hne hθ
        rw [Set.uIoc_of_le hlo1] at hθ
        have hθ_lt : θ < -Real.pi - μ := lt_of_le_of_ne hθ.2 hne
        have hsin_gt : A < Real.sin θ := by
          rw [← hsinμ]
          exact sin_gt_of_mem_comp_arc hμ1 hθ.1 hθ_lt
        have hle : ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ d := by
          by_contra hgt
          push Not at hgt
          exact not_lt_of_gt hsin_gt ((norm_zRoot_gt_iff hc hd θ hden).mp hgt)
        have hz_pos : 0 < ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ := by
          rw [zRoot_def, neg_div, norm_neg, norm_div]
          exact div_pos (norm_pos_iff.mpr h1p) (norm_pos_iff.mpr hden)
        exact max_eq_right (Real.log_le_log hz_pos hle)
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hpiece2 : ∫ θ in (-Real.pi - μ)..μ,
        max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) =
        2 * (blochWigner (Complex.I * (c : ℂ) * Complex.exp (-μ * Complex.I)) +
          blochWigner (Complex.I * (c : ℂ) * Complex.exp (μ * Complex.I))) -
          2 * Real.log c * Real.arctan (2 * Real.cos μ / (c - c⁻¹)) := by
      have hcongr : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi - μ) μ →
          max (Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖) (Real.log d) =
            Real.log ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ := by
        have hne_end : ∀ᵐ θ : ℝ, θ ≠ μ :=
          compl_mem_ae_iff.mpr ((Set.countable_singleton μ).measure_zero _)
        filter_upwards [ae_avoid_zRoot_sing hc, hne_end] with θ ⟨_, hden⟩ hne hθ
        rw [Set.uIoc_of_le hlo2] at hθ
        have hθ_lt : θ < μ := lt_of_le_of_ne hθ.2 hne
        have hsin_lt : Real.sin θ < A := by
          rw [← hsinμ]
          exact sin_lt_of_mem_arc hμ2 hθ.1 hθ_lt
        have hgt : d < ‖zRoot ((c : ℂ) * Complex.exp (θ * Complex.I))‖ :=
          (norm_zRoot_gt_iff hc hd θ hden).mpr hsin_lt
        exact max_eq_left (Real.log_le_log hd hgt.le)
      rw [intervalIntegral.integral_congr_ae hcongr, integral_log_norm_zRoot_arc hc hμ1 hμ2,
        q4Antideriv_sub_eval c μ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_max_log_norm_zRoot hc d (μ - 2 * Real.pi) (-Real.pi - μ))
        (intervalIntegrable_max_log_norm_zRoot hc d (-Real.pi - μ) μ),
      hpiece1, hpiece2]
    have hcomb := log_c_arctan_combine hc hcosμ
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hstep : max (Real.log c) (-Real.log c) - Real.log d +
        Real.pi⁻¹ * ((Real.pi - 2 * μ) * Real.log d +
          (2 * (blochWigner (Complex.I * (c : ℂ) * Complex.exp (-μ * Complex.I)) +
            blochWigner (Complex.I * (c : ℂ) * Complex.exp (μ * Complex.I))) -
            2 * Real.log c * Real.arctan (2 * Real.cos μ / (c - c⁻¹)))) =
        (2 / Real.pi) *
          (blochWigner (Complex.I * (c : ℂ) * Complex.exp (-μ * Complex.I)) +
            blochWigner (Complex.I * (c : ℂ) * Complex.exp (μ * Complex.I)) -
            μ * Real.log d) +
          (max (Real.log c) (-Real.log c) -
            (2 / Real.pi) * (Real.log c * Real.arctan (2 * Real.cos μ / (c - c⁻¹)))) := by
      field_simp [hpi]
      ring
    rw [hstep, hcomb]
    ring

end Papers.arxiv_2308_04601
