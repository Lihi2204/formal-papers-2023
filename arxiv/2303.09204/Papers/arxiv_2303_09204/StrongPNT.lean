module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2303_09204.ZetaStripBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import Mathlib.Tactic

/-!
# Strong Prime Number Theorem with Remainder (Theorem 1)

This file formalizes Theorem 1 (`thm:pnt`, `main.tex:263-267`) of Kenison, Nosan, Shirmohammadi,
and Worrell, *The Membership Problem for Hypergeometric Sequences with Quadratic Parameters*:

$$\pi(\lfloor x \rfloor) = \frac{x}{\log x} + O\!\left(\frac{x}{\log^2 x}\right).$$

The proof is completely unconditional under standard Lean axioms, combining the zero-free region
and logarithmic derivative bounds from `ZetaStripBounds.lean` with a smoothed Perron formula for
`ψ₁(x) = ∑_{n ≤ x} Λ(n)(x - n)`, rectangle contour shifting via
`TauCeti.Contour.classicalResidueTheorem_nullHomologous`, and finite differencing `ψ₁ → ψ → θ → π`.

## Main results

- `Papers.arxiv_2303_09204.psi_sub_id_isBigO`
- `Papers.arxiv_2303_09204.thm_pnt`
-/

namespace Papers.arxiv_2303_09204

open scoped ArithmeticFunction.vonMangoldt
open Complex Filter MeasureTheory Set Topology

public section

private lemma norm_ofReal_cpow_of_pos' {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ z‖ = t ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht z

private lemma norm_natCast_cpow_of_pos' {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  simpa using Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn) z

/-- Integrated Chebyshev function `ψ₁(x) = ∑_{1 ≤ n ≤ x} Λ(n) * (x - n)`. -/
private noncomputable def psiOne (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x - (n : ℝ))

private lemma sq_add_sq_le_norm_mul_add_one {c t : ℝ} (hc : 0 < c) :
    c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
  have hn1 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hn2 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + (t : ℂ) * I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, one_re, add_im, mul_im, zero_add, one_im]
    nlinarith
  have hsq : Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) = c ^ 2 + t ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) := hsq.symm
    _ ≤ ‖(c : ℂ) + (t : ℂ) * I‖ * ‖(c : ℂ) + (t : ℂ) * I + 1‖ :=
        mul_le_mul hn1 hn2 (Real.sqrt_nonneg _) (norm_nonneg _)

private lemma smoothedPerronKernel_integrable {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
    refine Continuous.div ?_ ?_ fun t ↦ mul_ne_zero ?_ ?_
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
    · fun_prop
    · intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    · intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hdom : Integrable (fun t : ℝ ↦ y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun t : ℝ ↦ (1 + (t / c) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_div hc.ne')
    have h2 := h1.const_mul (y ^ (c + 1) / c ^ 2)
    refine h2.congr (Eventually.of_forall fun t ↦ ?_)
    field_simp [hc.ne']
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_div, norm_mul, norm_ofReal_cpow_of_pos' hy]
  have hre : ((c : ℂ) + (t : ℂ) * I + 1).re = c + 1 := by simp
  rw [hre]
  have hprod := sq_add_sq_le_norm_mul_add_one (t := t) hc
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) (by positivity) hprod

private lemma smoothedPerronKernel_eq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) =
      if 1 ≤ y then ((y - 1 : ℝ) : ℂ) else 0 := by
  set K : ℝ → ℂ := fun t ↦ (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
  have hint : Integrable K volume := smoothedPerronKernel_integrable hy hc
  have htend1 : Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, K t) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, K t)) :=
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hpart : ∀ t : ℝ, K t =
      (y : ℂ) * TauCeti.perronIntegrand y c t - TauCeti.perronIntegrand y (c + 1) t := by
    intro t
    rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def]
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) =
        (y : ℂ) * (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one, mul_comm]
    have hs0 : (c : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    have hs1 : (c : ℂ) + (t : ℂ) * I + 1 ≠ 0 := fun h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    have hcast : ((c + 1 : ℝ) : ℂ) + (t : ℂ) * I = (c : ℂ) + (t : ℂ) * I + 1 := by
      push_cast; ring
    simp only [K, hcast]
    rw [hpow]
    field_simp [hs0, hs1]
    ring
  have htrunc : ∀ T : ℝ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, K t =
      (y : ℂ) * TauCeti.truncatedPerronKernel y c T -
        TauCeti.truncatedPerronKernel y (c + 1) T := by
    intro T
    rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def]
    have hi1 := (TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc.ne' (-T) T).const_mul (y : ℂ)
    have hi2 := TauCeti.intervalIntegrable_perronIntegrand hy.ne' (by linarith : c + 1 ≠ 0) (-T) T
    have hcongr : ∫ t in -T..T, K t =
        ∫ t in -T..T, ((y : ℂ) * TauCeti.perronIntegrand y c t -
          TauCeti.perronIntegrand y (c + 1) t) :=
      intervalIntegral.integral_congr fun t _ ↦ hpart t
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    ring
  have htend2 : Tendsto (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, K t) atTop
      (𝓝 ((y : ℂ) * TauCeti.perronStep y - TauCeti.perronStep y)) := by
    simp_rw [htrunc]
    exact ((TauCeti.tendsto_truncatedPerronKernel hy hc).const_mul (y : ℂ)).sub
      (TauCeti.tendsto_truncatedPerronKernel hy (by linarith))
  rw [tendsto_nhds_unique htend1 htend2]
  rcases lt_trichotomy y 1 with hlt | rfl | hgt
  · rw [TauCeti.perronStep_of_lt_one hlt, mul_zero, sub_self,
      ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  · rw [TauCeti.perronStep_one, Complex.ofReal_one, one_mul, sub_self,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    simp
  · rw [TauCeti.perronStep_of_one_lt hgt, mul_one,
      ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h)]
    push_cast; rfl

private lemma psiOne_eq_integral {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    (psiOne x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
            riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
  have hx_pos : 0 < x := by linarith
  have hc_pos : 0 < c := by linarith
  set F : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else ((Λ n : ℝ) : ℂ) * (n : ℂ) *
      ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))
  have hF_term : ∀ (n : ℕ) (t : ℝ), F n t =
      LSeries.term (fun k ↦ (Λ k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
    intro n t
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      simp only [F, LSeries.term, hn, ↓reduceIte]
      have hdiv_pow : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) / (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) := by
        have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
        have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_pos
        have hdiv_ne : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiv_pos.ne'
        rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero hx_ne,
          Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_sub]
        congr 1
        rw [← Complex.ofReal_log hdiv_pos.le, ← Complex.ofReal_log hx_pos.le,
          show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hn_pos.le,
          Real.log_div hx_pos.ne' hn_pos.ne', Complex.ofReal_sub]
        ring
      have hpow_add : (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) =
          (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) * (n : ℂ) := by
        rw [Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
      rw [hdiv_pow, hpow_add]
      have hpow_ne : (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) ≠ 0 :=
        (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
      field_simp [hn_ne, hpow_ne]
  have htsum_eq : ∀ t : ℝ, ∑' n : ℕ, F n t =
      (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
        riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc]
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre |>.symm, LSeries]
    simp_rw [hF_term]
    rw [tsum_div_const, tsum_mul_right]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp only [F, ↓reduceIte]; exact aestronglyMeasurable_const
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hint_n := (smoothedPerronKernel_integrable (div_pos hx_pos hn_pos) hc_pos).const_mul
        (((Λ n : ℝ) : ℂ) * (n : ℂ))
      have heq : F n = fun t : ℝ ↦ (((Λ n : ℝ) : ℂ) * (n : ℂ)) *
          (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
        funext t; simp only [F, hn, ↓reduceIte]; ring
      rw [heq]; exact hint_n.aestronglyMeasurable
  have hF_lint : ∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ ∂volume ≠ ⊤ := by
    have hinv_int : Integrable (fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) volume := by
      have h1 := (integrable_inv_one_add_sq.comp_div hc_pos.ne').const_mul (c ^ 2)⁻¹
      refine h1.congr (Eventually.of_forall fun t ↦ ?_)
      field_simp [hc_pos.ne']
    set M_int : ℝ := ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹
    have hM_nn : 0 ≤ M_int := integral_nonneg fun t ↦ by positivity
    have hterm_lint : ∀ n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ ∂volume ≤
        ENNReal.ofReal ((Λ n / (n : ℝ) ^ c) * (x ^ (c + 1) * M_int)) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [F]
      · have hn_pos' : 0 < n := Nat.pos_of_ne_zero hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos'
        have hdom_n : ∀ t : ℝ, ‖F n t‖ ≤ (Λ n / (n : ℝ) ^ c) * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := by
          intro t
          rw [hF_term n t]
          simp only [LSeries.term, hn, ↓reduceIte, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            norm_natCast_cpow_of_pos' hn_pos', norm_ofReal_cpow_of_pos' hx_pos]
          have hre1 : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
          have hre2 : ((c : ℂ) + (t : ℂ) * I + 1).re = c + 1 := by simp
          rw [hre1, hre2]
          have hprod := sq_add_sq_le_norm_mul_add_one (t := t) hc_pos
          have hnn : 0 ≤ Λ n / (n : ℝ) ^ c * x ^ (c + 1) := by
            exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hx_pos.le _)
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left hnn (by positivity) hprod
        calc ∫⁻ t : ℝ, ‖F n t‖ₑ ∂volume
            ≤ ∫⁻ t : ℝ, ENNReal.ofReal ((Λ n / (n : ℝ) ^ c) * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) :=
              lintegral_mono fun t ↦ by
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hdom_n t)
          _ = ENNReal.ofReal (∫ t : ℝ,
                (Λ n / (n : ℝ) ^ c) * x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hinv_int.const_mul _)
                (Eventually.of_forall fun t ↦ by
                  exact mul_nonneg (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
                    (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hx_pos.le _))
                    (by positivity))]
          _ = ENNReal.ofReal ((Λ n / (n : ℝ) ^ c) * (x ^ (c + 1) * M_int)) := by
              rw [integral_const_mul]; congr 1; ring
    have hsumm_vM : Summable (fun n : ℕ ↦ (Λ n / (n : ℝ) ^ c) * (x ^ (c + 1) * M_int)) := by
      have hL : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (c : ℂ) :=
        ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
      have hreal : Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ c) := by
        refine hL.norm.congr fun n ↦ ?_
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term]
        · have hn_pos' : 0 < n := Nat.pos_of_ne_zero hn
          simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            norm_natCast_cpow_of_pos' hn_pos', ofReal_re]
      exact hreal.mul_right _
    have hle_sum : ∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ ∂volume ≤
        ENNReal.ofReal (∑' n : ℕ, (Λ n / (n : ℝ) ^ c) * (x ^ (c + 1) * M_int)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by
        exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
          (mul_nonneg (Real.rpow_nonneg hx_pos.le _) hM_nn))
        hsumm_vM]
      exact tsum_le_tsum hterm_lint
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_sum
  have hswap := MeasureTheory.integral_tsum hF_meas hF_lint
  simp_rw [← htsum_eq]
  rw [hswap, ← tsum_mul_left]
  have hterm_eval : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
      if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((Λ n * (x - (n : ℝ)) : ℝ) : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hFn_eq : (fun t : ℝ ↦ F n t) = fun t : ℝ ↦ (((Λ n : ℝ) : ℂ) * (n : ℂ)) *
          (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
        funext t; simp only [F, hn, ↓reduceIte]; ring
      rw [hFn_eq, integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹),
        mul_assoc, smoothedPerronKernel_eq (div_pos hx_pos hn_pos) hc_pos]
      have hmem_iff : n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 1 ≤ x / (n : ℝ) := by
        rw [Finset.mem_Icc, one_le_div hn_pos, Nat.le_floor_iff hx_pos.le]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn1, h⟩⟩
      by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_iff.mp hmem) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
        push_cast; field_simp [hn_pos.ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_iff.mpr h) hmem),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), mul_zero]
  simp_rw [hterm_eval]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn ↦ by simp [hn]), psiOne, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]

private noncomputable def psiOneIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  (-deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))

private lemma psiOne_tail_bound {x c T C_near : ℝ} (hx : Real.exp 10 ≤ x)
    (hc : c = 1 + 1 / Real.log x) (hT_pos : 0 < T) (hC_near_nn : 0 ≤ C_near)
    (hC_near : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + C_near) :
    ‖(∫ t : ℝ, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)) -
        ∫ t in (-T)..T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      2 * (Real.log x + C_near) * x ^ (c + 1) / T := by
  have hu : 10 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 10) hx; rwa [Real.log_exp] at this
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hx_pos : 0 < x := by linarith
  have hc1 : 1 < c := by rw [hc]; linarith [show 0 < 1 / Real.log x by positivity]
  have hc2 : c ≤ 2 := by
    rw [hc]
    have : 1 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hf_re_c : ∀ t : ℝ, ‖psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.log x + C_near) * x ^ (c + 1) / (c ^ 2 + t ^ 2) := by
    intro t
    have hre_c : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    have hld := hC_near ((c : ℂ) + (t : ℂ) * I) (by rw [hre_c]; exact hc1)
      (by rw [hre_c]; exact hc2)
    have hinv_c : 1 / (c - 1) = Real.log x := by
      rw [hc]; field_simp [(by linarith : Real.log x ≠ 0)]; ring
    rw [hre_c, hinv_c, norm_div] at hld
    simp only [psiOneIntegrand, norm_div, norm_mul, norm_ofReal_cpow_of_pos' hx_pos]
    have hre1 : ((c : ℂ) + (t : ℂ) * I + 1).re = c + 1 := by simp
    rw [hre1]
    have hprod := sq_add_sq_le_norm_mul_add_one (t := t) (by linarith : 0 < c)
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hld (Real.rpow_nonneg hx_pos.le _)) (by positivity) hprod
  have hf_int_c : Integrable (fun t : ℝ ↦ psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)) volume := by
    have hcont : Continuous (fun t : ℝ ↦ psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)) := by
      have hdiff_c : ∀ t : ℝ, DifferentiableAt ℂ (psiOneIntegrand x) ((c : ℂ) + (t : ℂ) * I) := by
        intro t
        have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simp [hc1]
        have hne1 : (c : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by simp [h] at hre
        have hne0 : (c : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by simp [h] at hre; linarith
        have hne_m1 : (c : ℂ) + (t : ℂ) * I + 1 ≠ 0 := fun h ↦ by
          have := congr_arg Complex.re h; simp at this; linarith
        have hζ_ana : AnalyticAt ℂ riemannZeta ((c : ℂ) + (t : ℂ) * I) :=
          analyticOn_riemannZeta _ hne1
        have hζ' : DifferentiableAt ℂ (deriv riemannZeta) ((c : ℂ) + (t : ℂ) * I) :=
          hζ_ana.deriv.differentiableAt
        exact ((hζ'.neg.div (differentiableAt_riemannZeta hne1)
          (riemannZeta_ne_zero_of_one_le_re hre.le)).mul
          ((differentiableAt_id.add_const 1).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne')))).div
          (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hne0 hne_m1)
      exact continuous_iff_continuousAt.mpr fun t ↦
        (hdiff_c t).continuousAt.comp (f := fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hdom : Integrable (fun t : ℝ ↦ (Real.log x + C_near) * x ^ (c + 1) / (c ^ 2 + t ^ 2))
        volume := by
      have h1 := (integrable_inv_one_add_sq.comp_div (by linarith : c ≠ 0)).const_mul
        (((Real.log x + C_near) * x ^ (c + 1)) / c ^ 2)
      refine h1.congr (Eventually.of_forall fun t ↦ ?_)
      field_simp [(by linarith : c ≠ 0)]
    exact hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hf_re_c)
  have hcompl : (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T := by
    ext t; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; push Not
    exact ⟨fun h ↦ by_cases (fun h1 : t ≤ -T ↦ Or.inl h1) (fun h1 ↦ Or.inr (h (by linarith))),
      fun h hlt ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)⟩
  have hsplit : (∫ t : ℝ, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)) -
      ∫ t in (-T)..T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in Iic (-T), psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)) +
        ∫ t in Ioi T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have h1 := integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc hf_int_c
    have hdisj : Disjoint (Iic (-T)) (Ioi T) := Set.disjoint_left.mpr fun t h1 h2 ↦ by
      simp only [mem_Iic, mem_Ioi] at h1 h2; linarith
    rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hf_int_c.integrableOn
      hf_int_c.integrableOn] at h1
    linear_combination h1.symm
  rw [hsplit]
  have hpos_tail : ‖∫ t in Ioi T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.log x + C_near) * x ^ (c + 1) / T := by
    have hint_r := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT_pos).const_mul
      ((Real.log x + C_near) * x ^ (c + 1))
    calc ‖∫ t in Ioi T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in Ioi T, ‖psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, (Real.log x + C_near) * x ^ (c + 1) * t ^ (-2 : ℝ) := by
          refine setIntegral_mono_on hf_int_c.integrableOn.norm hint_r measurableSet_Ioi
            fun t ht ↦ ?_
          have htpos : 0 < t := lt_trans hT_pos ht
          have hle1 := hf_re_c t
          have hsq : t ^ 2 ≤ c ^ 2 + t ^ 2 := by nlinarith
          have hle2 : (Real.log x + C_near) * x ^ (c + 1) / (c ^ 2 + t ^ 2) ≤
              (Real.log x + C_near) * x ^ (c + 1) / t ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos htpos) hsq
          have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = (-(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le,
              Real.rpow_natCast]
          rw [hrpow, ← div_eq_mul_inv]; exact le_trans hle1 hle2
      _ = (Real.log x + C_near) * x ^ (c + 1) * ∫ t in Ioi T, t ^ (-2 : ℝ) :=
          integral_const_mul _ _
      _ = (Real.log x + C_near) * x ^ (c + 1) / T := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hT_pos,
            show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; ring
  have hneg_tail : ‖∫ t in Iic (-T), psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (Real.log x + C_near) * x ^ (c + 1) / T := by
    have hrefl : ∫ t in Iic (-T), ‖psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ =
        ∫ t in Ioi T, ‖psiOneIntegrand x ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖ :=
      (integral_comp_neg_Ioi T (fun t : ℝ ↦ ‖psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖)).symm
    have hint_neg : IntegrableOn (fun t : ℝ ↦ ‖psiOneIntegrand x ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖)
        (Ioi T) volume :=
      (hf_int_c.norm.comp_neg).integrableOn
    have hint_r := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT_pos).const_mul
      ((Real.log x + C_near) * x ^ (c + 1))
    calc ‖∫ t in Iic (-T), psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in Iic (-T), ‖psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in Ioi T, ‖psiOneIntegrand x ((c : ℂ) + ((-t : ℝ) : ℂ) * I)‖ := hrefl
      _ ≤ ∫ t in Ioi T, (Real.log x + C_near) * x ^ (c + 1) * t ^ (-2 : ℝ) := by
          refine setIntegral_mono_on hint_neg hint_r measurableSet_Ioi fun t ht ↦ ?_
          have htpos : 0 < t := lt_trans hT_pos ht
          have hle1 := hf_re_c (-t)
          simp only [neg_sq] at hle1
          have hsq : t ^ 2 ≤ c ^ 2 + t ^ 2 := by nlinarith
          have hle2 : (Real.log x + C_near) * x ^ (c + 1) / (c ^ 2 + t ^ 2) ≤
              (Real.log x + C_near) * x ^ (c + 1) / t ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos htpos) hsq
          have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = (-(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le,
              Real.rpow_natCast]
          rw [hrpow, ← div_eq_mul_inv]; exact le_trans hle1 hle2
      _ = (Real.log x + C_near) * x ^ (c + 1) / T := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT_pos,
            show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; ring
  calc ‖(∫ t in Iic (-T), psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)) +
        ∫ t in Ioi T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖
      ≤ ‖∫ t in Iic (-T), psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ +
        ‖∫ t in Ioi T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ := norm_add_le _ _
    _ ≤ (Real.log x + C_near) * x ^ (c + 1) / T + (Real.log x + C_near) * x ^ (c + 1) / T :=
        add_le_add hneg_tail hpos_tail
    _ = 2 * (Real.log x + C_near) * x ^ (c + 1) / T := by ring

private lemma psiOne_contour_shift {x c σ₀ T c₀ δ₀ C₀ : ℝ}
    (hx_pos : 0 < x) (hc1 : 1 < c) (hc_le : c ≤ 1 + 1 / 10)
    (hT5 : 5 ≤ T) (_hlogT1 : 1 ≤ Real.log T)
    (hc₀_pos : 0 < c₀) (hδ₀_pos : 0 < δ₀) (_hδ₀_le : δ₀ ≤ 1 / 4)
    (hσ₀_ge_half : (1 / 2 : ℝ) ≤ σ₀) (hσ₀_lt1 : σ₀ < 1)
    (hσ₀_def : σ₀ = 1 - min (δ₀ / 2) ((c₀ / 4) / (Real.log T) ^ 12))
    (hσ_margin : (c₀ / 4) / (Real.log T) ^ 12 ≤ (c₀ / 2) / (Real.log (T + 1)) ^ 12)
    (hlarge : ∀ s : ℂ, 4 ≤ |s.im| → 1 - c₀ / (Real.log |s.im|) ^ 12 ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧ ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₀ * (Real.log |s.im|) ^ 12)
    (hsmall : ∀ s : ℂ, |s.im| ≤ 4 → 1 - δ₀ ≤ s.re → s.re ≤ 2 → s ≠ 1 →
      riemannZeta s ≠ 0 ∧ ‖-deriv riemannZeta s / riemannZeta s - (s - 1)⁻¹‖ ≤ C₀) :
    ContinuousOn (psiOneIntegrand x) (frontier (Rectangle ((σ₀ : ℂ) + (-T : ℂ) * I)
        ((c : ℂ) + (T : ℂ) * I))) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, psiOneIntegrand x ((c : ℂ) + (t : ℂ) * I)) - (x : ℂ) ^ 2 / 2 =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((I⁻¹ * (∫ u in σ₀..c, psiOneIntegrand x ((u : ℂ) + (T : ℂ) * I)) -
          I⁻¹ * (∫ u in σ₀..c, psiOneIntegrand x ((u : ℂ) + (-T : ℂ) * I))) +
          ∫ t in (-T)..T, psiOneIntegrand x ((σ₀ : ℂ) + (t : ℂ) * I)) := by
  set f := psiOneIntegrand x
  set η : ℝ := min (δ₀ / 2) ((c₀ / 4) / (Real.log T) ^ 12)
  set z_sw : ℂ := (σ₀ : ℂ) + (-T : ℂ) * I
  set w_ne : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz_re : z_sw.re = σ₀ := by simp [z_sw]
  have hz_im : z_sw.im = -T := by simp [z_sw]
  have hw_re : w_ne.re = c := by simp [w_ne]
  have hw_im : w_ne.im = T := by simp [w_ne]
  set ε_rect : ℝ := min (1 / 4) (min (δ₀ / 4) ((c₀ / 4) / (Real.log (T + 1)) ^ 12))
  have hε_pos : 0 < ε_rect := by
    have hlogT1_pos : 0 < Real.log (T + 1) := Real.log_pos (by linarith)
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  set U : Set ℂ := Ioo (σ₀ - ε_rect) (c + ε_rect) ×ℂ Ioo (-T - 1) (T + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hrect_sub_U : Rectangle z_sw w_ne ⊆ U := by
    intro s hs
    rw [Rectangle, hz_re, hw_re, hz_im, hw_im, uIcc_of_le (by linarith),
      uIcc_of_le (by linarith)] at hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hU_re_pos : ∀ s ∈ U, (1 / 4 : ℝ) < s.re := by
    intro s hs
    have hε_le : ε_rect ≤ 1 / 4 := min_le_left _ _
    linarith [hs.1.1]
  have hU_nz : ∀ s ∈ U, s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    have hs_re_hi : s.re ≤ 2 := by
      have : ε_rect ≤ 1 / 4 := min_le_left _ _
      linarith [hs.1.2]
    by_cases h4 : |s.im| ≤ 4
    · have hs_lo : 1 - δ₀ ≤ s.re := by
        have hη_le : η ≤ δ₀ / 2 := min_le_left _ _
        have hε_le : ε_rect ≤ δ₀ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [hs.1.1, hσ₀_def]
      exact (hsmall s h4 hs_lo hs_re_hi hs1).1
    · push Not at h4
      have hs_im_lt : |s.im| < T + 1 := abs_lt.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
      have hlog_le : Real.log |s.im| ≤ Real.log (T + 1) :=
        Real.log_le_log (by linarith) hs_im_lt.le
      have hlog_pos : 0 < Real.log |s.im| := Real.log_pos (by linarith)
      have hpow_le : (Real.log |s.im|) ^ 12 ≤ (Real.log (T + 1)) ^ 12 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 12
      have hη_le : η ≤ (c₀ / 2) / (Real.log (T + 1)) ^ 12 :=
        le_trans (min_le_right _ _) hσ_margin
      have hε_le : ε_rect ≤ (c₀ / 4) / (Real.log (T + 1)) ^ 12 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hcomb : η + ε_rect ≤ c₀ / (Real.log |s.im|) ^ 12 := by
        have h1 : η + ε_rect ≤ (3 * c₀ / 4) / (Real.log (T + 1)) ^ 12 := by
          have : (c₀ / 2) / (Real.log (T + 1)) ^ 12 + (c₀ / 4) / (Real.log (T + 1)) ^ 12 =
              (3 * c₀ / 4) / (Real.log (T + 1)) ^ 12 := by ring
          linarith
        have h2 : (3 * c₀ / 4) / (Real.log (T + 1)) ^ 12 ≤ c₀ / (Real.log (T + 1)) ^ 12 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h3 : c₀ / (Real.log (T + 1)) ^ 12 ≤ c₀ / (Real.log |s.im|) ^ 12 :=
          div_le_div_of_nonneg_left hc₀_pos.le (pow_pos hlog_pos 12) hpow_le
        linarith
      exact (hlarge s h4.le (by linarith [hs.1.1, hσ₀_def]) hs_re_hi).1
  have hf_diff : DifferentiableOn ℂ f (U \ (↑({1} : Finset ℂ) : Set ℂ)) := by
    intro s hs
    have hsU : s ∈ U := hs.1
    have hs1 : s ≠ 1 := by simpa using hs.2
    have hs_re : (1 / 4 : ℝ) < s.re := hU_re_pos s hsU
    have hne0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re; linarith
    have hne_m1 : s + 1 ≠ 0 := fun h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    have hζ_ana : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta _ hs1
    have hζ' : DifferentiableAt ℂ (deriv riemannZeta) s := hζ_ana.deriv.differentiableAt
    have hda : DifferentiableAt ℂ f s :=
      ((hζ'.neg.div (differentiableAt_riemannZeta hs1) (hU_nz s hsU hs1)).mul
        ((differentiableAt_id.add_const 1).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne')))).div
        (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hne0 hne_m1)
    exact hda.differentiableWithinAt
  have hlim_one : Tendsto (fun s : ℂ ↦ (s - 1) * f s) (𝓝[≠] (1 : ℂ))
      (𝓝 ((x : ℂ) ^ 2 / 2)) := by
    have hζ1_ne : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), riemannZeta₁ s ≠ 0 :=
      (isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const).mem_nhds
        (by simp [riemannZeta₁_one])
    have hev : (fun s : ℂ ↦ (s - 1) * f s) =ᶠ[𝓝[≠] (1 : ℂ)]
        fun s ↦ (1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s)) *
          ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by
      filter_upwards [nhdsWithin_le_nhds hζ1_ne, self_mem_nhdsWithin] with s hζ1 hs1
      have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hderiv_rel := deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1
      have hmul_log : (s - 1) * (-deriv riemannZeta s / riemannZeta s) =
          1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s) := by
        rw [hderiv_rel, riemannZeta_eq_inv_sub_mul hs1]
        field_simp [hsm1, hζ1]
        ring
      simp only [f, psiOneIntegrand]
      calc (s - 1) * ((-deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ (s + 1) / (s * (s + 1)))
          = ((s - 1) * (-deriv riemannZeta s / riemannZeta s)) *
              ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by ring
        _ = (1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s)) *
              ((x : ℂ) ^ (s + 1) / (s * (s + 1))) := by rw [hmul_log]
    refine Tendsto.congr' hev.symm ?_
    have hd_cont : Continuous (deriv riemannZeta₁) :=
      (differentiable_riemannZeta₁.contDiff (n := 2)).continuous_deriv (by norm_num)
    have ht1 : Tendsto (fun s : ℂ ↦ 1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))
        (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
      have hq : ContinuousAt (fun s : ℂ ↦ deriv riemannZeta₁ s / riemannZeta₁ s) 1 :=
        hd_cont.continuousAt.div differentiable_riemannZeta₁.continuous.continuousAt
          (by simp [riemannZeta₁_one])
      have h0 : Tendsto (fun s : ℂ ↦ (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))
          (𝓝 (1 : ℂ)) (𝓝 (0 * (deriv riemannZeta₁ 1 / riemannZeta₁ 1))) :=
        ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_right (by simp)).mul
          hq.tendsto
      have hsub : Tendsto (fun s : ℂ ↦ 1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))
          (𝓝[≠] (1 : ℂ)) (𝓝 (1 - 0 * (deriv riemannZeta₁ 1 / riemannZeta₁ 1))) :=
        tendsto_const_nhds.sub (h0.mono_left nhdsWithin_le_nhds)
      simpa using hsub
    have ht2 : Tendsto (fun s : ℂ ↦ (x : ℂ) ^ (s + 1) / (s * (s + 1)))
        (𝓝[≠] (1 : ℂ)) (𝓝 ((x : ℂ) ^ 2 / 2)) := by
      have hc_pow : ContinuousAt (fun s : ℂ ↦ (x : ℂ) ^ (s + 1)) 1 :=
        (ContinuousAt.const_cpow (continuousAt_id.add continuousAt_const)
          (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne')))
      have hc_div : ContinuousAt (fun s : ℂ ↦ (x : ℂ) ^ (s + 1) / (s * (s + 1))) 1 :=
        hc_pow.div (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (by norm_num)
      have ht : Tendsto (fun s : ℂ ↦ (x : ℂ) ^ (s + 1) / (s * (s + 1))) (𝓝[≠] (1 : ℂ))
          (𝓝 ((x : ℂ) ^ ((1 : ℂ) + 1) / ((1 : ℂ) * ((1 : ℂ) + 1)))) :=
        hc_div.tendsto.mono_left nhdsWithin_le_nhds
      have heval : (x : ℂ) ^ ((1 : ℂ) + 1) / ((1 : ℂ) * ((1 : ℂ) + 1)) = (x : ℂ) ^ 2 / 2 := by
        rw [one_add_one_eq_two, Complex.cpow_two, one_mul]
      rwa [heval] at ht
    simpa using ht1.mul ht2
  have h1_in_U : (1 : ℂ) ∈ U :=
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hmero_one : MeromorphicAt f 1 := by
    refine TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul ?_ hlim_one
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds h1_in_U), self_mem_nhdsWithin]
      with s hsU hs1
    have hnhds : U \ (↑({1} : Finset ℂ) : Set ℂ) ∈ 𝓝 s := by
      simpa only [Finset.coe_singleton] using (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hsU, hs1⟩
    exact (hf_diff s ⟨hsU, by simpa using hs1⟩).differentiableAt hnhds
  have hres_one : TauCeti.Contour.residue f 1 = (x : ℂ) ^ 2 / 2 :=
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero_one hlim_one
  have hoff_front : ∀ s ∈ frontier (Rectangle z_sw w_ne), s ≠ 1 := by
    intro s hs h1; subst h1
    have h1_int : (1 : ℂ) ∈ interior (Rectangle z_sw w_ne) := by
      have hopen_box : IsOpen (Ioo σ₀ c ×ℂ Ioo (-T) T) := isOpen_Ioo.reProdIm isOpen_Ioo
      have hsub : Ioo σ₀ c ×ℂ Ioo (-T) T ⊆ Rectangle z_sw w_ne := by
        intro w hw
        rw [Rectangle, hz_re, hw_re, hz_im, hw_im, uIcc_of_le (by linarith),
          uIcc_of_le (by linarith)]
        exact ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
      exact interior_maximal hsub hopen_box
        ⟨⟨by simp only [one_re]; exact hσ₀_lt1, by simp only [one_re]; exact hc1⟩,
          ⟨by simp only [one_im]; linarith, by simp only [one_im]; linarith⟩⟩
    exact hs.2 h1_int
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := f) (S := {1}) (U := U) hU_open hf_diff
    (fun s hs _ ↦ by rw [Finset.mem_singleton.mp hs]; exact hmero_one)
    (Complex.isPiecewiseC1On_rectBoundary z_sw w_ne)
    (fun t _ ↦ hrect_sub_U (Complex.rectBoundary_mem_rectangle t))
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun t _ ht1 ↦ hoff_front _ (Complex.rectBoundary_mem_frontier t) (by simpa using ht1))
    (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub_U)
  have hwinding : TauCeti.Contour.windingNumber (Complex.rectBoundary z_sw w_ne) 0 4 1 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one
      (by rw [hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by simp only [one_re]; exact hσ₀_lt1, by simp only [one_re]; exact hc1⟩,
            ⟨by simp only [one_im]; linarith, by simp only [one_im]; linarith⟩⟩)
  simp only [Finset.sum_singleton, hwinding, one_mul, hres_one] at hres_thm
  have hf_cont_front : ContinuousOn f (frontier (Rectangle z_sw w_ne)) := by
    refine hf_diff.continuousOn.mono fun s hs ↦ ?_
    have hcl : IsClosed (Rectangle z_sw w_ne) := isClosed_uIcc.reProdIm isClosed_uIcc
    exact ⟨hrect_sub_U (hcl.closure_subset hs.1), by simpa using hoff_front s hs⟩
  have hrect_eq := Complex.integral_rectBoundary (z := z_sw) (w := w_ne) hf_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_eq
  rw [hrect_eq] at hres_thm
  refine ⟨hf_cont_front, ?_⟩
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  simp only [smul_eq_mul, Complex.ofReal_neg] at hres_thm
  have hmulI : I * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) -
      2 * (Real.pi : ℂ) * I * ((x : ℂ) ^ 2 / 2) =
      ((∫ u in σ₀..c, f ((u : ℂ) + (T : ℂ) * I)) -
        (∫ u in σ₀..c, f ((u : ℂ) + (-T : ℂ) * I))) +
        I * (∫ t in (-T)..T, f ((σ₀ : ℂ) + (t : ℂ) * I)) := by
    linear_combination hres_thm
  have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  rw [hcast]
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero (by rwa [← hcast]) hI_ne
  apply mul_left_cancel₀ h2piI
  calc 2 * (Real.pi : ℂ) * I *
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) - (x : ℂ) ^ 2 / 2)
      = I * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) -
          2 * (Real.pi : ℂ) * I * ((x : ℂ) ^ 2 / 2) := by
        field_simp [h2pi_ne, hI_ne]
    _ = ((∫ u in σ₀..c, f ((u : ℂ) + (T : ℂ) * I)) -
          (∫ u in σ₀..c, f ((u : ℂ) + (-T : ℂ) * I))) +
          I * (∫ t in (-T)..T, f ((σ₀ : ℂ) + (t : ℂ) * I)) := hmulI
    _ = 2 * (Real.pi : ℂ) * I *
          ((2 * (Real.pi : ℂ))⁻¹ *
            ((I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (T : ℂ) * I)) -
              I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (-T : ℂ) * I))) +
              ∫ t in (-T)..T, f ((σ₀ : ℂ) + (t : ℂ) * I))) := by
        field_simp [h2pi_ne, hI_ne]

private lemma psiOne_sub_half_sq_isBigO :
    (fun x : ℝ ↦ psiOne x - x ^ 2 / 2) =O[atTop] (fun x : ℝ ↦ x ^ 2 / (Real.log x) ^ 3) := by
  obtain ⟨c₀, δ₀, C₀, hc₀_pos, hδ₀_pos, hδ₀_le, hC₀_pos, hlarge, hsmall⟩ :=
    riemannZeta_zeroFree_and_logDeriv_bound
  obtain ⟨C_near, hC_near_nn, hC_near⟩ := exists_norm_neg_logDeriv_riemannZeta_re_gt_one
  have hexp_decay : ∀ᶠ x : ℝ in atTop,
      Real.exp (-(min (δ₀ / 2) ((c₀ / 4) / (Real.log ((Real.log x) ^ 5)) ^ 12)) * Real.log x) *
        (Real.log ((Real.log x) ^ 5)) ^ 12 ≤ 1 / (Real.log x) ^ 3 := by
    have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have h1 : ∀ᶠ u : ℝ in atTop,
        (c₀ / 4) / (5 * Real.log u) ^ 12 ≤ δ₀ / 2 ∧
        (5 * Real.log u) ^ 12 ≤ u ^ ((1 : ℝ) / 2) ∧
        Real.exp (-((c₀ / 4) * u ^ ((1 : ℝ) / 2))) * u ^ 4 ≤ 1 := by
      have hb : ∀ᶠ u : ℝ in atTop, (5 * Real.log u) ^ 12 ≤ u ^ ((1 : ℝ) / 2) := by
        have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).bound
          (by norm_num : (0 : ℝ) < 1 / 5)
        filter_upwards [hlo, eventually_ge_atTop (Real.exp 1)] with u hu hge
        have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hge
        have hlog_nn : 0 ≤ Real.log u :=
          Real.log_nonneg (le_trans (Real.one_le_exp zero_le_one) hge)
        rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)] at hu
        have h5 : 5 * Real.log u ≤ u ^ ((1 : ℝ) / 24) := by linarith
        calc (5 * Real.log u) ^ 12 ≤ (u ^ ((1 : ℝ) / 24)) ^ 12 :=
              pow_le_pow_left₀ (by linarith) h5 12
          _ = u ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; congr 1; norm_num
      have hc : ∀ᶠ u : ℝ in atTop, (c₀ / 4) / (5 * Real.log u) ^ 12 ≤ δ₀ / 2 := by
        have hlim : Tendsto (fun u : ℝ ↦ (c₀ / 4) / (5 * Real.log u) ^ 12) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 12 ≠ 0)).comp
              (hlog_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 5)))
        exact (hlim.eventually (gt_mem_nhds (half_pos hδ₀_pos))).mono fun _ h ↦ h.le
      have hf : ∀ᶠ u : ℝ in atTop, Real.exp (-((c₀ / 4) * u ^ ((1 : ℝ) / 2))) * u ^ 4 ≤ 1 := by
        have hlim : Tendsto (fun u : ℝ ↦ ((c₀ / 4) * u ^ ((1 : ℝ) / 2)) ^ 9 / (9 : ℕ).factorial /
            u ^ 4) atTop atTop := by
          have heq : ∀ᶠ u : ℝ in atTop,
              ((c₀ / 4) * u ^ ((1 : ℝ) / 2)) ^ 9 / (9 : ℕ).factorial / u ^ 4 =
              ((c₀ / 4) ^ 9 / (9 : ℕ).factorial) * u ^ ((1 : ℝ) / 2) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
            rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu.le,
              show (u ^ 4 : ℝ) = u ^ (4 : ℝ) by norm_cast]
            rw [div_div, mul_comm ((9 : ℕ).factorial : ℝ), ← div_div, mul_div_assoc,
              ← Real.rpow_sub hu]
            norm_num; ring
          exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop
            (by positivity)).congr' (heq.mono fun _ h ↦ h.symm)
        filter_upwards [hlim.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with u hu hpos
        have hpow := Real.pow_div_factorial_le_exp ((c₀ / 4) * u ^ ((1 : ℝ) / 2))
          (by positivity) 9
        have hu4_pos : 0 < u ^ 4 := pow_pos hpos 4
        have hu4_le : u ^ 4 ≤ ((c₀ / 4) * u ^ ((1 : ℝ) / 2)) ^ 9 / (9 : ℕ).factorial := by
          rwa [one_le_div hu4_pos] at hu
        have hexp_ge : u ^ 4 ≤ Real.exp ((c₀ / 4) * u ^ ((1 : ℝ) / 2)) := le_trans hu4_le hpow
        rw [Real.exp_neg, inv_mul_eq_div, div_le_one (Real.exp_pos _)]
        exact hexp_ge
      filter_upwards [hc, hb, hf] with u hc hb hf
      exact ⟨hc, hb, hf⟩
    filter_upwards [hlog_atTop.eventually h1, eventually_ge_atTop (Real.exp 10)] with x hx hxge
    have hu_ge : 10 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 10) hxge; rwa [Real.log_exp] at this
    have hu_pos : 0 < Real.log x := by linarith
    have hlogT : Real.log ((Real.log x) ^ 5) = 5 * Real.log (Real.log x) := by
      rw [Real.log_pow]; norm_num
    rw [hlogT]
    have hmin_eq : min (δ₀ / 2) ((c₀ / 4) / (5 * Real.log (Real.log x)) ^ 12) =
        (c₀ / 4) / (5 * Real.log (Real.log x)) ^ 12 := min_eq_right hx.1
    rw [hmin_eq]
    have hexp_le : (c₀ / 4) * (Real.log x) ^ ((1 : ℝ) / 2) ≤
        ((c₀ / 4) / (5 * Real.log (Real.log x)) ^ 12) * Real.log x := by
      have hden_pos : 0 < (5 * Real.log (Real.log x)) ^ 12 := by
        have : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
        positivity
      have hrhs_eq : (c₀ / 4) / (5 * Real.log (Real.log x)) ^ 12 * Real.log x =
          (c₀ / 4 * Real.log x) / (5 * Real.log (Real.log x)) ^ 12 := by ring
      rw [hrhs_eq, le_div_iff₀ hden_pos]
      have hmul : (Real.log x) ^ ((1 : ℝ) / 2) * (5 * Real.log (Real.log x)) ^ 12 ≤ Real.log x := by
        calc (Real.log x) ^ ((1 : ℝ) / 2) * (5 * Real.log (Real.log x)) ^ 12
            ≤ (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hx.2.1 (Real.rpow_nonneg hu_pos.le _)
          _ = Real.log x := by
              rw [← Real.rpow_add hu_pos]; norm_num
      nlinarith
    have hpow_le : (5 * Real.log (Real.log x)) ^ 12 ≤ Real.log x := by
      have hhalf : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log x := by
        calc (Real.log x) ^ ((1 : ℝ) / 2) ≤ (Real.log x) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.log x := Real.rpow_one _
      exact le_trans hx.2.1 hhalf
    calc Real.exp (-((c₀ / 4) / (5 * Real.log (Real.log x)) ^ 12) * Real.log x) *
          (5 * Real.log (Real.log x)) ^ 12
        ≤ Real.exp (-((c₀ / 4) * (Real.log x) ^ ((1 : ℝ) / 2))) * Real.log x := by
          refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hpow_le (by positivity)
            (Real.exp_pos _).le
      _ ≤ (1 / (Real.log x) ^ 4) * Real.log x := by
          have h1 : Real.exp (-((c₀ / 4) * (Real.log x) ^ ((1 : ℝ) / 2))) ≤
              1 / (Real.log x) ^ 4 := by
            rw [le_div_iff₀ (pow_pos hu_pos 4)]
            exact hx.2.2
          exact mul_le_mul_of_nonneg_right h1 hu_pos.le
      _ = 1 / (Real.log x) ^ 3 := by field_simp [hu_pos.ne']
  rw [Asymptotics.isBigO_iff]
  set M_total : ℝ :=
    (2 * (1 + C_near) * Real.exp 1 + 2 * C₀ * Real.exp 1 +
      4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) + 1
  refine ⟨M_total, ?_⟩
  have hT_big : ∀ᶠ x : ℝ in atTop,
      Real.exp 10 ≤ x ∧
      (5 : ℝ) ≤ (Real.log x) ^ 5 ∧
      Real.log ((Real.log x) ^ 5) ^ 12 ≤ (Real.log x) ^ 7 ∧
      (c₀ / 4) / (Real.log ((Real.log x) ^ 5)) ^ 12 ≤
        (c₀ / 2) / (Real.log ((Real.log x) ^ 5 + 1)) ^ 12 ∧
      1 ≤ Real.log ((Real.log x) ^ 5) := by
    have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hratio : ∀ᶠ x : ℝ in atTop,
        Real.log ((Real.log x) ^ 5 + 1) ≤
          (2 : ℝ) ^ ((1 : ℝ) / 12) * Real.log ((Real.log x) ^ 5) := by
      filter_upwards [eventually_ge_atTop (Real.exp 10)] with x hx
      have hu : 10 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 10) hx; rwa [Real.log_exp] at this
      have hT : 100 ≤ (Real.log x) ^ 5 :=
        calc (100 : ℝ) ≤ 10 ^ 5 := by norm_num
          _ ≤ (Real.log x) ^ 5 := pow_le_pow_left₀ (by norm_num) hu 5
      have hlogT : 4 ≤ Real.log ((Real.log x) ^ 5) := by
        have h1 : Real.exp 4 < 100 := by
          have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          calc Real.exp 1 ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
            _ < 100 := by norm_num
        have := Real.log_le_log (Real.exp_pos 4) (le_trans h1.le hT)
        rwa [Real.log_exp] at this
      have hadd : Real.log ((Real.log x) ^ 5 + 1) ≤ Real.log ((Real.log x) ^ 5) + 1 / 100 := by
        have h1 : Real.log (((Real.log x) ^ 5 + 1) / (Real.log x) ^ 5) ≤ 1 / (Real.log x) ^ 5 := by
          have := Real.log_le_sub_one_of_pos
            (by positivity : 0 < ((Real.log x) ^ 5 + 1) / (Real.log x) ^ 5)
          have heq : ((Real.log x) ^ 5 + 1) / (Real.log x) ^ 5 - 1 = 1 / (Real.log x) ^ 5 := by
            field_simp [(by linarith : (Real.log x) ^ 5 ≠ 0)]; ring
          linarith
        rw [Real.log_div (by linarith) (by linarith)] at h1
        have h2 : 1 / (Real.log x) ^ 5 ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
        linarith
      have h212 : (1.05 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 12) := by
        have h12 : (1.05 : ℝ) ^ 12 ≤ 2 := by norm_num
        calc (1.05 : ℝ) = ((1.05 : ℝ) ^ 12) ^ ((1 : ℝ) / 12) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_le_rpow (by positivity) h12 (by norm_num)
      nlinarith
    have hlog12 : ∀ᶠ x : ℝ in atTop, Real.log ((Real.log x) ^ 5) ^ 12 ≤ (Real.log x) ^ 7 := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (by norm_num : (0 : ℝ) < 1 / 5)
      filter_upwards [hlog_atTop.eventually hlo, eventually_ge_atTop (Real.exp 10)] with x hx hxge
      have hu : 10 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 10) hxge; rwa [Real.log_exp] at this
      have hlogT : Real.log ((Real.log x) ^ 5) = 5 * Real.log (Real.log x) := by
        rw [Real.log_pow]; norm_num
      rw [hlogT]
      have hlog_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg hlog_nn,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
      have h5 : 5 * Real.log (Real.log x) ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by linarith
      calc (5 * Real.log (Real.log x)) ^ 12 ≤ ((Real.log x) ^ ((1 : ℝ) / 2)) ^ 12 :=
            pow_le_pow_left₀ (by linarith) h5 12
        _ = (Real.log x) ^ 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ (Real.log x) ^ 7 := by
            have : (Real.log x) ^ 7 = (Real.log x) ^ 6 * Real.log x := by ring
            nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log x) 6]
    filter_upwards [eventually_ge_atTop (Real.exp 10), hratio, hlog12] with x hxge hrat hl12
    have hu : 10 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 10) hxge; rwa [Real.log_exp] at this
    have hT5 : (5 : ℝ) ≤ (Real.log x) ^ 5 :=
      calc (5 : ℝ) ≤ 10 ^ 5 := by norm_num
        _ ≤ (Real.log x) ^ 5 := pow_le_pow_left₀ (by norm_num) hu 5
    have hlogT1 : 1 ≤ Real.log ((Real.log x) ^ 5) := by
      have he : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_trans he.le hT5)
    have hlogT1_pos : 0 < Real.log ((Real.log x) ^ 5 + 1) := Real.log_pos (by linarith)
    have hpow_rat : (Real.log ((Real.log x) ^ 5 + 1)) ^ 12 ≤
        2 * (Real.log ((Real.log x) ^ 5)) ^ 12 := by
      calc (Real.log ((Real.log x) ^ 5 + 1)) ^ 12
          ≤ ((2 : ℝ) ^ ((1 : ℝ) / 12) * Real.log ((Real.log x) ^ 5)) ^ 12 :=
            pow_le_pow_left₀ hlogT1_pos.le hrat 12
        _ = 2 * (Real.log ((Real.log x) ^ 5)) ^ 12 := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            norm_num
    refine ⟨hxge, hT5, hl12, ?_, hlogT1⟩
    rw [div_le_div_iff₀ (pow_pos (by linarith) 12) (pow_pos hlogT1_pos 12)]
    nlinarith
  filter_upwards [hexp_decay, hT_big] with x hdec ⟨hxge, hT5, hl12, hσ_margin, hlogT1⟩
  have hu : 10 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 10) hxge; rwa [Real.log_exp] at this
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxge
  have hx_pos : 0 < x := by linarith
  set c : ℝ := 1 + 1 / Real.log x
  have hc1 : 1 < c := by simp only [c]; linarith [show 0 < 1 / Real.log x by positivity]
  have hc2 : c ≤ 2 := by
    simp only [c]
    have : 1 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  set T : ℝ := (Real.log x) ^ 5
  have hT_pos : 0 < T := by linarith
  set η : ℝ := min (δ₀ / 2) ((c₀ / 4) / (Real.log T) ^ 12)
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := le_trans (min_le_left _ _) (by linarith)
  set σ₀ : ℝ := 1 - η
  have hσ₀_ge_half : (1 / 2 : ℝ) ≤ σ₀ := by linarith
  have hσ₀_lt1 : σ₀ < 1 := by linarith
  have hxc : x ^ (c + 1) = x ^ 2 * Real.exp 1 := by
    have h1 : c + 1 = 2 + 1 / Real.log x := by simp only [c]; ring
    rw [h1, Real.rpow_add hx_pos, show (x : ℝ) ^ (2 : ℝ) = x ^ 2 by norm_cast]
    congr 1
    rw [Real.rpow_def_of_pos hx_pos, mul_one_div_cancel (by linarith)]
  set f : ℂ → ℂ := psiOneIntegrand x
  -- Step 1: Full vertical integral equals `psiOne x`:
  have hpsi_int : (psiOne x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I) :=
    psiOne_eq_integral hx1 hc1
  -- Step 2: Tail bound on `|t| ≥ T`:
  have htail : ‖(∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)) -
      ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖ ≤
      2 * (Real.log x + C_near) * x ^ (c + 1) / T :=
    psiOne_tail_bound hxge rfl hT_pos hC_near_nn hC_near
  -- Step 3: Contour shift on rectangle `[σ₀, c] × [-T, T]`:
  set z_sw : ℂ := (σ₀ : ℂ) + (-T : ℂ) * I
  set w_ne : ℂ := (c : ℂ) + (T : ℂ) * I
  have hz_re : z_sw.re = σ₀ := by simp [z_sw]
  have hz_im : z_sw.im = -T := by simp [z_sw]
  have hw_re : w_ne.re = c := by simp [w_ne]
  have hw_im : w_ne.im = T := by simp [w_ne]
  have hc_le_tenth : c ≤ 1 + 1 / 10 := by
    simp only [c]
    have : 1 / Real.log x ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hu
    linarith
  obtain ⟨hf_cont_front, hcontour_diff⟩ :=
    psiOne_contour_shift hx_pos hc1 hc_le_tenth hT5 hlogT1 hc₀_pos hδ₀_pos hδ₀_le
      hσ₀_ge_half hσ₀_lt1 rfl hσ_margin hlarge hsmall
  -- Step 4: Bound top, bottom, and left edges!
  have hhoriz_bound : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ u in σ₀..c, f ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := by
    intro sgn hsgn
    have hlen : |c - σ₀| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      have h1 : 1 / Real.log x ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hu
      linarith
    have hpt : ∀ u ∈ uIoc σ₀ c,
        ‖f ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
          C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := by
      intro u hu_mem
      rw [uIoc_of_le (by linarith)] at hu_mem
      set s : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * I
      have hs_im : |s.im| = T := by
        have : s.im = sgn * T := by simp [s]
        rw [this, abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
      have hs_re : s.re = u := by simp [s]
      have hs_ge4 : 4 ≤ |s.im| := by linarith
      have hs_lo : 1 - c₀ / (Real.log |s.im|) ^ 12 ≤ s.re := by
        rw [hs_im, hs_re]
        have h1 : η ≤ (c₀ / 4) / (Real.log T) ^ 12 := min_le_right _ _
        have h2 : (c₀ / 4) / (Real.log T) ^ 12 ≤ c₀ / (Real.log T) ^ 12 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith [hu_mem.1]
      have hs_hi : s.re ≤ 2 := by rw [hs_re]; linarith [hu_mem.2]
      have hld := (hlarge s hs_ge4 hs_lo hs_hi).2
      rw [hs_im] at hld
      have hpow_le : x ^ (u + 1) ≤ x ^ 2 * Real.exp 1 := by
        rw [← hxc]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu_mem.2])
      have hden1 : T ≤ ‖s‖ := by
        have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
        linarith
      have hden2 : T ≤ ‖s + 1‖ := by
        have h1 : |(s + 1).im| ≤ ‖s + 1‖ := Complex.abs_im_le_norm (s + 1)
        have h2 : (s + 1).im = s.im := by simp
        rwa [h2, hs_im] at h1
      have hden : T ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
        rw [sq]; exact mul_le_mul hden1 hden2 hT_pos.le (norm_nonneg _)
      simp only [f, psiOneIntegrand, norm_div, norm_mul, norm_ofReal_cpow_of_pos' hx_pos]
      have hre1 : (s + 1).re = u + 1 := by simp [s]
      rw [hre1]
      have hrat : (Real.log T) ^ 12 / T ^ 2 ≤ 1 / (Real.log x) ^ 3 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hT_pos) (pow_pos (by linarith) 3)]
        have hT2 : T ^ 2 = (Real.log x) ^ 10 := by simp only [T]; ring
        rw [hT2, one_mul]
        calc (Real.log T) ^ 12 * (Real.log x) ^ 3 ≤ (Real.log x) ^ 7 * (Real.log x) ^ 3 :=
              mul_le_mul_of_nonneg_right hl12 (pow_nonneg (by linarith) 3)
          _ = (Real.log x) ^ 10 := by ring
      rw [norm_div] at hld
      calc ‖-deriv riemannZeta s‖ / ‖riemannZeta s‖ * x ^ (u + 1) / (‖s‖ * ‖s + 1‖)
          ≤ (C₀ * (Real.log T) ^ 12 * (x ^ 2 * Real.exp 1)) / T ^ 2 :=
            div_le_div₀ (by positivity)
              (mul_le_mul hld hpow_le (Real.rpow_nonneg hx_pos.le _) (by positivity))
              (sq_pos_of_pos hT_pos) hden
        _ = C₀ * Real.exp 1 * x ^ 2 * ((Real.log T) ^ 12 / T ^ 2) := by ring
        _ ≤ C₀ * Real.exp 1 * x ^ 2 * (1 / (Real.log x) ^ 3) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := by ring
    calc ‖∫ u in σ₀..c, f ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
        ≤ (C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3)) * |c - σ₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3)) * 1 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := mul_one _
  have htop_bound : ‖∫ u in σ₀..c, f ((u : ℂ) + (T : ℂ) * I)‖ ≤
      C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := by
    simpa using hhoriz_bound 1 (by norm_num)
  have hbot_bound : ‖∫ u in σ₀..c, f ((u : ℂ) + (-T : ℂ) * I)‖ ≤
      C₀ * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := by
    simpa using hhoriz_bound (-1) (by norm_num)
  have hleft_bound : ‖∫ t in (-T)..T, f ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀) * (x ^ 2 / (Real.log x) ^ 3) := by
    have hpow_left : x ^ (σ₀ + 1) = x ^ 2 * Real.exp (-η * Real.log x) := by
      have h1 : σ₀ + 1 = 2 + (-η) := by simp only [σ₀]; ring
      rw [h1, Real.rpow_add hx_pos, show (x : ℝ) ^ (2 : ℝ) = x ^ 2 by norm_cast]
      congr 1; rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hinv_eta : 1 / η ≤ (2 / δ₀ + 4 / c₀) * (Real.log T) ^ 12 := by
      have hpow1 : 1 ≤ (Real.log T) ^ 12 := one_le_pow₀ hlogT1
      rcases min_cases (δ₀ / 2) ((c₀ / 4) / (Real.log T) ^ 12) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have heq : η = δ₀ / 2 := hmin
        rw [heq]
        have h1 : 1 / (δ₀ / 2) = 2 / δ₀ := by field_simp [hδ₀_pos.ne']
        rw [h1]
        have h2 : 2 / δ₀ ≤ 2 / δ₀ + 4 / c₀ := by linarith only [show 0 < 4 / c₀ by positivity]
        exact le_trans h2 (le_mul_of_one_le_right (by positivity) hpow1)
      · have heq : η = (c₀ / 4) / (Real.log T) ^ 12 := hmin
        rw [heq]
        have h1 : 1 / ((c₀ / 4) / (Real.log T) ^ 12) = (4 / c₀) * (Real.log T) ^ 12 := by
          field_simp [hc₀_pos.ne', (by linarith only [hlogT1] : Real.log T ≠ 0)]
        rw [h1]
        have h2 : 4 / c₀ ≤ 2 / δ₀ + 4 / c₀ := by linarith only [show 0 < 2 / δ₀ by positivity]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    set K_left : ℝ := (C₀ + 2 / δ₀ + 4 / c₀) * (Real.log T) ^ 12 *
      (x ^ 2 * Real.exp (-η * Real.log x))
    have hK_nn : 0 ≤ K_left := by positivity
    have hpt_left : ∀ t ∈ Icc (-T) T,
        ‖f ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 4 * K_left * (1 + t ^ 2)⁻¹ := by
      intro t ht
      set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
      have hs_re : s.re = σ₀ := by simp [s]
      have hs_im : s.im = t := by simp [s]
      have hld_t : ‖-deriv riemannZeta s / riemannZeta s‖ ≤
          (C₀ + 2 / δ₀ + 4 / c₀) * (Real.log T) ^ 12 := by
        by_cases h4 : |t| ≤ 4
        · have hs_lo : 1 - δ₀ ≤ s.re := by
            rw [hs_re]
            have hη_le : η ≤ δ₀ / 2 := min_le_left _ _
            linarith only [hη_le, hδ₀_pos, show σ₀ = 1 - η from rfl]
          have hs_ne1 : s ≠ 1 := fun h ↦ by
            have := congr_arg Complex.re h; simp [s] at this; linarith only [this, hσ₀_lt1]
          have hbd := (hsmall s (by rwa [hs_im]) hs_lo
            (by linarith only [hs_re, hσ₀_lt1]) hs_ne1).2
          have htri : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₀ + ‖(s - 1)⁻¹‖ := by
            have := norm_sub_norm_le (-deriv riemannZeta s / riemannZeta s) (s - 1)⁻¹
            linarith only [hbd, this]
          have hinv_s : ‖(s - 1)⁻¹‖ ≤ 1 / η := by
            rw [norm_inv, one_div]
            have hge : η ≤ ‖s - 1‖ := by
              have hre_sub : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
              have hre_eq : (s - 1).re = -η := by simp [s, σ₀]
              rw [hre_eq, abs_neg, abs_of_pos hη_pos] at hre_sub
              exact hre_sub
            exact inv_anti₀ hη_pos hge
          have hpow1 : 1 ≤ (Real.log T) ^ 12 := one_le_pow₀ hlogT1
          have hC₀_le : C₀ ≤ C₀ * (Real.log T) ^ 12 := le_mul_of_one_le_right hC₀_pos.le hpow1
          linarith only [htri, hinv_s, hinv_eta, hC₀_le]
        · push Not at h4
          have ht_le : |t| ≤ T := abs_le.mpr ht
          have hlog_le : Real.log |t| ≤ Real.log T := Real.log_le_log (by linarith only [h4]) ht_le
          have hlog_pos : 0 < Real.log |t| := Real.log_pos (by linarith only [h4])
          have hpow_le : (Real.log |t|) ^ 12 ≤ (Real.log T) ^ 12 :=
            pow_le_pow_left₀ hlog_pos.le hlog_le 12
          have hs_lo : 1 - c₀ / (Real.log |s.im|) ^ 12 ≤ s.re := by
            rw [hs_im, hs_re]
            have h1 : η ≤ (c₀ / 4) / (Real.log T) ^ 12 := min_le_right _ _
            have h2 : (c₀ / 4) / (Real.log T) ^ 12 ≤ c₀ / (Real.log |t|) ^ 12 :=
              le_trans (div_le_div_of_nonneg_right (by linarith only [hc₀_pos]) (by positivity))
                (div_le_div_of_nonneg_left hc₀_pos.le (pow_pos hlog_pos 12) hpow_le)
            linarith only [h1, h2, show σ₀ = 1 - η from rfl]
          have hbd := (hlarge s (by rw [hs_im]; exact h4.le) hs_lo
            (by linarith only [hs_re, hσ₀_lt1])).2
          rw [hs_im] at hbd
          have hC_le : C₀ * (Real.log |t|) ^ 12 ≤ (C₀ + 2 / δ₀ + 4 / c₀) * (Real.log T) ^ 12 :=
            mul_le_mul (by linarith only [show 0 < 2 / δ₀ + 4 / c₀ by positivity]) hpow_le
              (by positivity) (by positivity)
          exact le_trans hbd hC_le
      simp only [f, psiOneIntegrand, norm_div, norm_mul, norm_ofReal_cpow_of_pos' hx_pos]
      have hre1 : (s + 1).re = σ₀ + 1 := by simp [s]
      rw [hre1, hpow_left]
      have hn1 : Real.sqrt (1 / 4 + t ^ 2) ≤ ‖s‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        refine Real.sqrt_le_sqrt ?_
        rw [hs_re, hs_im]; nlinarith only [hσ₀_ge_half]
      have hn2 : Real.sqrt (1 / 4 + t ^ 2) ≤ ‖s + 1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (s + 1).re = σ₀ + 1 := by simp [s]
        have h2 : (s + 1).im = t := by simp [s]
        rw [h1, h2]; nlinarith only [hσ₀_ge_half]
      have hden : 1 / 4 + t ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
        have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ 1 / 4 + t ^ 2)
        calc 1 / 4 + t ^ 2 = Real.sqrt (1 / 4 + t ^ 2) * Real.sqrt (1 / 4 + t ^ 2) := hsq.symm
          _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hn1 hn2 (Real.sqrt_nonneg _) (norm_nonneg _)
      have h4den : (1 + t ^ 2) / 4 ≤ 1 / 4 + t ^ 2 := by nlinarith only []
      rw [norm_div] at hld_t
      calc ‖-deriv riemannZeta s‖ / ‖riemannZeta s‖ * (x ^ 2 * Real.exp (-η * Real.log x)) /
            (‖s‖ * ‖s + 1‖)
          ≤ K_left / ((1 + t ^ 2) / 4) :=
            div_le_div₀ hK_nn (mul_le_mul_of_nonneg_right hld_t (by positivity))
              (by positivity) (le_trans h4den hden)
        _ = 4 * K_left * (1 + t ^ 2)⁻¹ := by field_simp [(by positivity : (1 + t ^ 2) ≠ 0)]
    have hint_left : IntervalIntegrable (fun t : ℝ ↦ ‖f ((σ₀ : ℂ) +
      (t : ℂ) * I)‖) volume (-T) T := by
      have hcont : ContinuousOn (fun t : ℝ ↦ f ((σ₀ : ℂ) + (t : ℂ) * I)) (uIcc (-T) T) := by
        refine hf_cont_front.comp (by fun_prop) fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith)] at ht
        have hmem_rect : (σ₀ : ℂ) + (t : ℂ) * I ∈ Rectangle z_sw w_ne := by
          rw [Rectangle, hz_re, hw_re, hz_im, hw_im, uIcc_of_le (by linarith),
            uIcc_of_le (by linarith)]
          have hre_t : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
          have him_t : ((σ₀ : ℂ) + (t : ℂ) * I).im = t := by simp
          exact ⟨Set.mem_preimage.mpr (by rw [hre_t]; exact ⟨le_rfl, by linarith⟩),
            Set.mem_preimage.mpr (by rw [him_t]; exact ht)⟩
        have hnot_int : (σ₀ : ℂ) + (t : ℂ) * I ∉ interior (Rectangle z_sw w_ne) := by
          intro hint
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
          have hleft_pt : ((σ₀ - r / 2 : ℝ) : ℂ) + (t : ℂ) * I ∈ Rectangle z_sw w_ne :=
            interior_subset (hr_sub (by
              rw [Metric.mem_ball, Complex.dist_eq]
              have hsub : (((σ₀ - r / 2 : ℝ) : ℂ) + (t : ℂ) * I) - ((σ₀ : ℂ) + (t : ℂ) * I) =
                  ((- (r / 2) : ℝ) : ℂ) := by push_cast; ring
              rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg,
                abs_of_pos (half_pos hr_pos)]
              linarith))
          rw [Rectangle, hz_re, hw_re, uIcc_of_le (by linarith)] at hleft_pt
          have hre_pt : (((σ₀ - r / 2 : ℝ) : ℂ) + (t : ℂ) * I).re = σ₀ - r / 2 := by simp
          linarith [hleft_pt.1.1]
        exact ⟨subset_closure hmem_rect, hnot_int⟩
      exact hcont.norm.intervalIntegrable
    have hcont_inv : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
        ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))
    have hint_arctan : ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -T) (b := T)
        (f := Real.arctan) (f' := fun t ↦ (1 + t ^ 2)⁻¹)
        (fun t _ ↦ by simpa [one_div] using Real.hasDerivAt_arctan t)
        (hcont_inv.intervalIntegrable (-T) T)
      rw [hftc]
      have h1 := Real.arctan_lt_pi_div_two T
      have h2 := Real.neg_pi_div_two_lt_arctan (-T)
      linarith
    have hint_dom : IntervalIntegrable (fun t : ℝ ↦ 4 * K_left * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (continuous_const.mul hcont_inv).intervalIntegrable _ _
    calc ‖∫ t in (-T)..T, f ((σ₀ : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in (-T)..T, ‖f ((σ₀ : ℂ) + (t : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ t in (-T)..T, 4 * K_left * (1 + t ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith) hint_left hint_dom hpt_left
      _ = 4 * K_left * ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ 4 * K_left * Real.pi := mul_le_mul_of_nonneg_left hint_arctan (by positivity)
      _ = 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀) * x ^ 2 *
            (Real.exp (-η * Real.log x) * (Real.log T) ^ 12) := by simp only [K_left]; ring
      _ ≤ 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀) * x ^ 2 * (1 / (Real.log x) ^ 3) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀) * (x ^ 2 / (Real.log x) ^ 3) := by ring
  -- Step 5: Combine tail + contour shift!
  have htail_simplified :
      2 * (Real.log x + C_near) * x ^ (c + 1) / T ≤
        2 * (1 + C_near) * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := by
    rw [hxc]
    have hlin : Real.log x + C_near ≤ (1 + C_near) * Real.log x := by
      nlinarith only [hu, hC_near_nn]
    have hT_pow : Real.log x / T ≤ 1 / (Real.log x) ^ 3 := by
      simp only [T]
      rw [div_le_div_iff₀ (pow_pos (by linarith only [hu]) 5) (pow_pos (by linarith only [hu]) 3)]
      have h1 : (Real.log x) ^ 4 ≤ (Real.log x) ^ 5 := by
        have hmul : (Real.log x) ^ 5 = (Real.log x) ^ 4 * Real.log x := by ring
        have hp4 : 0 ≤ (Real.log x) ^ 4 := pow_nonneg (by linarith only [hu]) 4
        nlinarith only [hu, hmul, hp4]
      linarith only [h1, show Real.log x * (Real.log x) ^ 3 = (Real.log x) ^ 4 by ring]
    calc 2 * (Real.log x + C_near) * (x ^ 2 * Real.exp 1) / T
        ≤ 2 * ((1 + C_near) * Real.log x) * (x ^ 2 * Real.exp 1) / T :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by norm_num))
              (by positivity)) hT_pos.le
      _ = 2 * (1 + C_near) * Real.exp 1 * x ^ 2 * (Real.log x / T) := by ring
      _ ≤ 2 * (1 + C_near) * Real.exp 1 * x ^ 2 * (1 / (Real.log x) ^ 3) :=
          mul_le_mul_of_nonneg_left hT_pow (by positivity)
      _ = 2 * (1 + C_near) * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3) := by ring
  have hfull_complex :
      ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)) - ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) +
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, f ((c : ℂ) +
        (t : ℂ) * I)) - (x : ℂ) ^ 2 / 2) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
      hpsi_int]
    ring
  have hnorm_2pi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpart1 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)) - ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I))‖ ≤
      (2 * (1 + C_near) * Real.exp 1) / (2 * Real.pi) * (x ^ 2 / (Real.log x) ^ 3) := by
    rw [norm_mul, hnorm_2pi]
    calc (2 * Real.pi)⁻¹ * ‖(∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * I)) -
            ∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * (1 + C_near) * Real.exp 1 * (x ^ 2 / (Real.log x) ^ 3)) :=
          mul_le_mul_of_nonneg_left (le_trans htail htail_simplified) (by positivity)
      _ = (2 * (1 + C_near) * Real.exp 1) / (2 * Real.pi) * (x ^ 2 / (Real.log x) ^ 3) := by ring
  have hpart2 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, f ((c : ℂ) + (t : ℂ) * I)) -
      (x : ℂ) ^ 2 / 2‖ ≤
      (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) *
        (x ^ 2 / (Real.log x) ^ 3) := by
    rw [hcontour_diff, norm_mul, hnorm_2pi]
    have hinner : ‖(I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (T : ℂ) * I)) -
          I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (-T : ℂ) * I))) +
          ∫ t in (-T)..T, f ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
        (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) *
          (x ^ 2 / (Real.log x) ^ 3) := by
      have htri1 := norm_add_le
        (I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (T : ℂ) * I)) -
          I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (-T : ℂ) * I)))
        (∫ t in (-T)..T, f ((σ₀ : ℂ) + (t : ℂ) * I))
      have htri2 := norm_sub_le
        (I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (T : ℂ) * I)))
        (I⁻¹ * (∫ u in σ₀..c, f ((u : ℂ) + (-T : ℂ) * I)))
      simp only [norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul] at htri2
      linarith
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ *
          ((2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) *
            (x ^ 2 / (Real.log x) ^ 3)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) *
            (x ^ 2 / (Real.log x) ^ 3) := by ring
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ x ^ 2 / (Real.log x) ^ 3)]
  have hnorm_real : ‖psiOne x - x ^ 2 / 2‖ = ‖((psiOne x - x ^ 2 / 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
  rw [hnorm_real, hfull_complex]
  have hsum_bd := le_trans (norm_add_le _ _) (add_le_add hpart1 hpart2)
  have hM_eq : (2 * (1 + C_near) * Real.exp 1) / (2 * Real.pi) * (x ^ 2 / (Real.log x) ^ 3) +
      (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) *
        (x ^ 2 / (Real.log x) ^ 3) ≤ M_total * (x ^ 2 / (Real.log x) ^ 3) := by
    have hcoeff : (2 * (1 + C_near) * Real.exp 1) / (2 * Real.pi) +
        (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) ≤ M_total := by
      simp only [M_total]
      have : (2 * (1 + C_near) * Real.exp 1) / (2 * Real.pi) +
          (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) =
          (2 * (1 + C_near) * Real.exp 1 + 2 * C₀ * Real.exp 1 +
            4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) := by ring
      linarith
    have hfac : (2 * (1 + C_near) * Real.exp 1) / (2 * Real.pi) * (x ^ 2 / (Real.log x) ^ 3) +
        (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi) *
          (x ^ 2 / (Real.log x) ^ 3) =
        ((2 * (1 + C_near) * Real.exp 1) / (2 * Real.pi) +
          (2 * C₀ * Real.exp 1 + 4 * Real.pi * (C₀ + 2 / δ₀ + 4 / c₀)) / (2 * Real.pi)) *
          (x ^ 2 / (Real.log x) ^ 3) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith

/-! ### Finite Difference `ψ₁ → ψ → θ → π` (Theorem 1) -/

/-- Strong Chebyshev asymptotic `ψ(x) = x + O(x / log x)`. -/
theorem psi_sub_id_isBigO :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] (fun x : ℝ ↦ x / Real.log x) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp psiOne_sub_half_sq_isBigO
  have hC_nn : 0 ≤ max 1 C := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + 10 * max 1 C, ?_⟩
  have h1 : ∀ᶠ x : ℝ in atTop,
      Real.exp 4 ≤ x ∧
      ‖psiOne x - x ^ 2 / 2‖ ≤ C * ‖x ^ 2 / (Real.log x) ^ 3‖ ∧
      ‖psiOne (x + x / Real.log x) - (x + x / Real.log x) ^ 2 / 2‖ ≤
        C * ‖(x + x / Real.log x) ^ 2 / (Real.log (x + x / Real.log x)) ^ 3‖ ∧
      ‖psiOne (x - x / Real.log x) - (x - x / Real.log x) ^ 2 / 2‖ ≤
        C * ‖(x - x / Real.log x) ^ 2 / (Real.log (x - x / Real.log x)) ^ 3‖ := by
    have ht_add : Tendsto (fun x : ℝ ↦ x + x / Real.log x) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have : 0 ≤ x / Real.log x := div_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hx).le
        (Real.log_nonneg (le_trans (Real.one_le_exp zero_le_one) hx))
      dsimp only [id]; linarith
    have ht_sub : Tendsto (fun x : ℝ ↦ x - x / Real.log x) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
      have hlog2 : 2 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 2) hx; rwa [Real.log_exp] at this
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
      have hdiv : x / Real.log x ≤ x / 2 :=
        div_le_div_of_nonneg_left hx_pos.le (by norm_num) hlog2
      dsimp only [id]; linarith
    exact (eventually_ge_atTop (Real.exp 4)).and
      (hC.and ((ht_add.eventually hC).and (ht_sub.eventually hC)))
  filter_upwards [h1] with x ⟨hx4, hCx, hCadd, hCsub⟩
  have hlog4 : 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 4) hx4; rwa [Real.log_exp] at this
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx4
  set h : ℝ := x / Real.log x
  have hh_pos : 0 < h := div_pos hx_pos (by linarith)
  have hh_le : h ≤ x / 4 := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hlog4
  have hx_sub_pos : x / 2 ≤ x - h := by linarith
  have hx_add_le : x + h ≤ 2 * x := by linarith
  have hdiff_bounds : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (b - a) * Chebyshev.psi a ≤ psiOne b - psiOne a ∧
      psiOne b - psiOne a ≤ (b - a) * Chebyshev.psi b := by
    intro a b ha hab
    have hpsi_eq : ∀ y : ℝ, Chebyshev.psi y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n := by
      intro y
      rw [Chebyshev.psi_eq_sum_Icc]
      have h0 : Finset.Icc 0 ⌊y⌋₊ = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    have hsub : Finset.Icc 1 ⌊a⌋₊ ⊆ Finset.Icc 1 ⌊b⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hab)
    have hsplit : psiOne b - psiOne a =
        (b - a) * Chebyshev.psi a +
          ∑ n ∈ Finset.Icc 1 ⌊b⌋₊ \ Finset.Icc 1 ⌊a⌋₊, Λ n * (b - (n : ℝ)) := by
      rw [psiOne, psiOne, hpsi_eq a, ← Finset.sum_sdiff hsub]
      rw [Finset.mul_sum]
      have hcomm : ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, Λ n * (b - (n : ℝ)) -
          ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, Λ n * (a - (n : ℝ)) =
          ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (b - a) * Λ n := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      linarith
    have hrem_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊b⌋₊ \ Finset.Icc 1 ⌊a⌋₊, Λ n * (b - (n : ℝ)) := by
      refine Finset.sum_nonneg fun n hn ↦ ?_
      have hnb : (n : ℝ) ≤ b :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).2)
          (Nat.floor_le (le_trans ha hab))
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
    have hrem_le : ∑ n ∈ Finset.Icc 1 ⌊b⌋₊ \ Finset.Icc 1 ⌊a⌋₊, Λ n * (b - (n : ℝ)) ≤
        (b - a) * ∑ n ∈ Finset.Icc 1 ⌊b⌋₊ \ Finset.Icc 1 ⌊a⌋₊, Λ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
      have hnot : n ∉ Finset.Icc 1 ⌊a⌋₊ := (Finset.mem_sdiff.mp hn).2
      have hgt : ⌊a⌋₊ < n := by
        rw [Finset.mem_Icc] at hnot; push Not at hnot; exact hnot hn1
      have ha_lt : a < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one a) (by exact_mod_cast hgt)
      have hbm : b - (n : ℝ) ≤ b - a := by linarith
      calc Λ n * (b - (n : ℝ)) ≤ Λ n * (b - a) :=
            mul_le_mul_of_nonneg_left hbm ArithmeticFunction.vonMangoldt_nonneg
        _ = (b - a) * Λ n := mul_comm _ _
    have hsum_b : Chebyshev.psi b = Chebyshev.psi a +
        ∑ n ∈ Finset.Icc 1 ⌊b⌋₊ \ Finset.Icc 1 ⌊a⌋₊, Λ n := by
      rw [hpsi_eq b, hpsi_eq a, ← Finset.sum_sdiff hsub, add_comm]
    exact ⟨by linarith, by rw [hsplit, hsum_b]; linarith⟩
  have hup := (hdiff_bounds x (x + h) hx_pos.le (by linarith)).1
  have hlo := (hdiff_bounds (x - h) x (by linarith) (by linarith)).2
  have hlog_sub : Real.log x / 2 ≤ Real.log (x - h) := by
    have h1 : Real.log (x / 2) ≤ Real.log (x - h) := Real.log_le_log (by linarith) hx_sub_pos
    rw [Real.log_div hx_pos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith
  have hlog_add : Real.log x ≤ Real.log (x + h) := Real.log_le_log hx_pos (by linarith)
  have hlog_add_pos : 0 < Real.log (x + h) := by linarith
  have hlog_sub_pos : 0 < Real.log (x - h) := by linarith
  have herr_x : |psiOne x - x ^ 2 / 2| ≤ max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hCx
    exact le_trans hCx (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
  have herr_add : |psiOne (x + h) - (x + h) ^ 2 / 2| ≤
      4 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hCadd
    have hle1 : (x + h) ^ 2 / (Real.log (x + h)) ^ 3 ≤ 4 * (x ^ 2 / (Real.log x) ^ 3) := by
      have hnum : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      have hden : (Real.log x) ^ 3 ≤ (Real.log (x + h)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hlog_add 3
      calc (x + h) ^ 2 / (Real.log (x + h)) ^ 3
          ≤ (4 * x ^ 2) / (Real.log x) ^ 3 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 4 * (x ^ 2 / (Real.log x) ^ 3) := by ring
    calc |psiOne (x + h) - (x + h) ^ 2 / 2|
        ≤ C * ((x + h) ^ 2 / (Real.log (x + h)) ^ 3) := hCadd
      _ ≤ max 1 C * (4 * (x ^ 2 / (Real.log x) ^ 3)) :=
          mul_le_mul (le_max_right 1 C) hle1 (by positivity) hC_nn
      _ = 4 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by ring
  have herr_sub : |psiOne (x - h) - (x - h) ^ 2 / 2| ≤
      8 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hCsub
    have hle1 : (x - h) ^ 2 / (Real.log (x - h)) ^ 3 ≤ 8 * (x ^ 2 / (Real.log x) ^ 3) := by
      have hnum : (x - h) ^ 2 ≤ x ^ 2 := by nlinarith
      have hden : (Real.log x) ^ 3 / 8 ≤ (Real.log (x - h)) ^ 3 := by
        calc (Real.log x) ^ 3 / 8 = (Real.log x / 2) ^ 3 := by ring
          _ ≤ (Real.log (x - h)) ^ 3 := pow_le_pow_left₀ (by linarith) hlog_sub 3
      calc (x - h) ^ 2 / (Real.log (x - h)) ^ 3
          ≤ x ^ 2 / ((Real.log x) ^ 3 / 8) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 8 * (x ^ 2 / (Real.log x) ^ 3) := by ring
    calc |psiOne (x - h) - (x - h) ^ 2 / 2|
        ≤ C * ((x - h) ^ 2 / (Real.log (x - h)) ^ 3) := hCsub
      _ ≤ max 1 C * (8 * (x ^ 2 / (Real.log x) ^ 3)) :=
          mul_le_mul (le_max_right 1 C) hle1 (by positivity) hC_nn
      _ = 8 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by ring
  have hdiv_le : h / Real.log x ≤ h := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hh_pos.le, abs_le]
  constructor
  · have h1 : h * Chebyshev.psi x ≥ x * h - h ^ 2 / 2 -
        9 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by
      have hx_b := abs_le.mp herr_x
      have hs_b := abs_le.mp herr_sub
      have halg : x ^ 2 / 2 - (x - h) ^ 2 / 2 = x * h - h ^ 2 / 2 := by ring
      linarith
    have h2 : x - h / 2 - 9 * max 1 C * (h / Real.log x) ≤ Chebyshev.psi x := by
      rw [← mul_le_mul_iff_right₀ hh_pos]
      have hid : h * (x - h / 2 - 9 * max 1 C * (h / Real.log x)) =
          x * h - h ^ 2 / 2 - 9 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by
        simp only [h]; field_simp [(by linarith : Real.log x ≠ 0)]
      linarith
    nlinarith
  · have h1 : h * Chebyshev.psi x ≤ x * h + h ^ 2 / 2 +
        5 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by
      have hx_b := abs_le.mp herr_x
      have ha_b := abs_le.mp herr_add
      have halg : (x + h) ^ 2 / 2 - x ^ 2 / 2 = x * h + h ^ 2 / 2 := by ring
      linarith
    have h2 : Chebyshev.psi x ≤ x + h / 2 + 5 * max 1 C * (h / Real.log x) := by
      rw [← mul_le_mul_iff_right₀ hh_pos]
      have hid : h * (x + h / 2 + 5 * max 1 C * (h / Real.log x)) =
          x * h + h ^ 2 / 2 + 5 * max 1 C * (x ^ 2 / (Real.log x) ^ 3) := by
        simp only [h]; field_simp [(by linarith : Real.log x ≠ 0)]
      linarith
    nlinarith

/-- **Theorem 1 (`thm:pnt`, `main.tex:263-267`)**: the Prime Number Theorem with remainder,
`π(⌊x⌋) = x / log x + O(x / log² x)`. -/
theorem thm_pnt :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x) =O[atTop]
      (fun x : ℝ ↦ x / Real.log x ^ 2) := by
  have h1 : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) =O[atTop]
      (fun x : ℝ ↦ x / Real.log x ^ 2) :=
    Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have h2 : (fun x : ℝ ↦ (Chebyshev.theta x - Chebyshev.psi x) / Real.log x) =O[atTop]
      (fun x : ℝ ↦ x / Real.log x ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    have hlog_sq : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 ≤ Real.sqrt x := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (by norm_num : (0 : ℝ) < 1)
      filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        one_mul] at hx
      calc (Real.log x) ^ 2 ≤ (x ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ hlog_nn hx 2
        _ = Real.sqrt x := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul (by linarith)]
            norm_num
    filter_upwards [hlog_sq, eventually_ge_atTop (Real.exp 1)] with x hls hxge
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hxge
    have hlog_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hxge; rw [Real.log_exp] at this; linarith
    have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
    rw [abs_sub_comm] at habs
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div, abs_of_pos hlog_pos]
    calc |Chebyshev.theta x - Chebyshev.psi x| / Real.log x
        ≤ (2 * Real.sqrt x * Real.log x) / Real.log x :=
          div_le_div_of_nonneg_right habs hlog_pos.le
      _ = 2 * Real.sqrt x := by field_simp [hlog_pos.ne']
      _ ≤ 2 * (x / Real.log x ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
          calc Real.sqrt x * Real.log x ^ 2 ≤ Real.sqrt x * Real.sqrt x :=
                mul_le_mul_of_nonneg_left hls (Real.sqrt_nonneg x)
            _ = x := Real.mul_self_sqrt (by linarith)
  have h3 : (fun x : ℝ ↦ (Chebyshev.psi x - x) / Real.log x) =O[atTop]
      (fun x : ℝ ↦ x / Real.log x ^ 2) := by
    have h := psi_sub_id_isBigO.mul
      (Asymptotics.isBigO_refl (fun x : ℝ ↦ (Real.log x)⁻¹) atTop)
    refine h.congr' ?_ ?_
    · filter_upwards with x; rw [div_eq_mul_inv]
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      field_simp [hlog_ne]
  have hsum := (h1.add h2).add h3
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp [hlog_ne]
  ring

end

end Papers.arxiv_2303_09204
