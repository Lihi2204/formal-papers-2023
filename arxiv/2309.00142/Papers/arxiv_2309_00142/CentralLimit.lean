module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00142.CharFunApproximation
public import Papers.arxiv_2309_00142.CharFunDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central Limit Theorem for Block Occurrences

This module proves Theorem 2.1 of Bartosz Sobolewski and Lukas Spiegelhofer,
*Block occurrences in the binary expansion* (`arXiv:2309.00142`,
`Block_occurences.tex`, Section 2 and Subsection 3.5): there exist
effective absolute constants $C > 0$ and $N_0 \ge 1$ such that for every $t \in \mathbb{N}$ with
$N = |t|_{\mathtt{01}} \ge N_0$ and every $k \in \mathbb{Z}$,
$$
  \left| c_t(k) - (2\pi v_t)^{-1/2} \exp\left(-\frac{k^2}{2 v_t}\right) \right|
  \le C \frac{(\log N)^2}{N}.
$$

## Main declarations

* `Papers.arxiv_2309_00142.exists_diffDensity_gaussian_approx`: Theorem 2.1.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Section 2 (lines 399–409) and Subsection 3.5 (lines 1451–1817): Theorem 2.1.

## Formalization Notes

None.
-/

open MeasureTheory Filter

public section

namespace Papers.arxiv_2309_00142

/-! ### Gaussian tail and Fourier integral estimates -/

private lemma integral_Ioi_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    ∫ x in Set.Ioi x₀, x * Real.exp (-c * x ^ 2) = (1 / (2 * c)) * Real.exp (-c * x₀ ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ -(1 / (2 * c)) * Real.exp (-c * x ^ 2)
  have hderiv : ∀ x ∈ Set.Ici x₀, HasDerivAt f (x * Real.exp (-c * x ^ 2)) x := by
    intro x _
    have hd1 : HasDerivAt (fun y : ℝ ↦ -c * y ^ 2) (-c * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (-c)).congr_deriv (by ring)
    have hd2 := (Real.hasDerivAt_exp _).comp x hd1
    have hd3 := hd2.const_mul (-(1 / (2 * c)))
    exact hd3.congr_deriv (by field_simp)
  have htend : Tendsto f atTop (nhds 0) := by
    rw [show (0 : ℝ) = -(1 / (2 * c)) * 0 by ring]
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-c * x ^ 2)) (Set.Ioi x₀) :=
    (integrable_mul_exp_neg_mul_sq hc).integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp only [f]
  ring

private lemma integral_Ioi_exp_neg_mul_sq_le {c x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 < x₀) :
    ∫ x in Set.Ioi x₀, Real.exp (-c * x ^ 2) ≤
      (1 / (2 * c * x₀)) * Real.exp (-c * x₀ ^ 2) := by
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) (Set.Ioi x₀) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ ↦ (1 / x₀) * (x * Real.exp (-c * x ^ 2))) (Set.Ioi x₀) :=
    ((integrable_mul_exp_neg_mul_sq hc).const_mul (1 / x₀)).integrableOn
  have hmono : ∫ x in Set.Ioi x₀, Real.exp (-c * x ^ 2) ≤
      ∫ x in Set.Ioi x₀, (1 / x₀) * (x * Real.exp (-c * x ^ 2)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun x hx ↦ ?_
    have hgt : x₀ < x := hx
    have h1 : (1 : ℝ) ≤ (1 / x₀) * x := by
      rw [one_div, inv_mul_eq_div, one_le_div hx₀]
      exact le_of_lt hgt
    have hexp : 0 ≤ Real.exp (-c * x ^ 2) := Real.exp_nonneg _
    nlinarith
  rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hc x₀] at hmono
  calc ∫ x in Set.Ioi x₀, Real.exp (-c * x ^ 2)
      ≤ (1 / x₀) * ((1 / (2 * c)) * Real.exp (-c * x₀ ^ 2)) := hmono
    _ = (1 / (2 * c * x₀)) * Real.exp (-c * x₀ ^ 2) := by ring

private lemma norm_charFunApprox_mul_expI (t : ℕ) (k : ℤ) (θ : ℝ) :
    ‖charFunApprox t θ * expI (-(k : ℝ) * θ)‖ = Real.exp (-(recVar t / 2) * θ ^ 2) := by
  rw [norm_mul, norm_expI, mul_one, charFunApprox_def, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.div_ofNat_re, sq]

private lemma integrable_charFunApprox_mul_expI {t : ℕ} (hv : 0 < recVar t) (k : ℤ) :
    Integrable (fun θ : ℝ ↦ charFunApprox t θ * expI (-(k : ℝ) * θ)) := by
  have hb : 0 < ((recVar t : ℂ) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hquad := integrable_cexp_quadratic hb (-(Complex.I * (k : ℂ))) 0
  refine hquad.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [charFunApprox_def, expI_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_intervalIntegral_charFunApprox_sub_integral_le {t : ℕ} (hv : 0 < recVar t)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (k : ℤ) :
    ‖(∫ θ in (-θ₀)..θ₀, charFunApprox t θ * expI (-(k : ℝ) * θ)) -
        (∫ θ : ℝ, charFunApprox t θ * expI (-(k : ℝ) * θ))‖ ≤
      (2 / (recVar t * θ₀)) * Real.exp (-(recVar t / 2) * θ₀ ^ 2) := by
  let g : ℝ → ℂ := fun θ ↦ charFunApprox t θ * expI (-(k : ℝ) * θ)
  have hg_int : Integrable g := integrable_charFunApprox_mul_expI hv k
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsplit := integral_add_compl (s := Set.Ioc (-θ₀) θ₀) measurableSet_Ioc hg_int
  have hdiff : (∫ θ in Set.Ioc (-θ₀) θ₀, g θ) - (∫ θ : ℝ, g θ) =
      -(∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, g θ) := by
    rw [← hsplit]
    abel
  rw [hdiff, norm_neg]
  have hcompl : (Set.Ioc (-θ₀) θ₀)ᶜ = Set.Iic (-θ₀) ∪ Set.Ioi θ₀ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor <;> intro hx
    · by_cases h1 : x ≤ -θ₀
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 ↦ hx ⟨lt_of_not_ge h1, h2⟩)
    · rintro ⟨h1, h2⟩
      rcases hx with hx | hx <;> linarith
  have hc : 0 < recVar t / 2 := half_pos hv
  have hnorm_int : Integrable (fun θ : ℝ ↦ Real.exp (-(recVar t / 2) * θ ^ 2)) :=
    integrable_exp_neg_mul_sq hc
  have h_ic : ∫ θ in Set.Iic (-θ₀), Real.exp (-(recVar t / 2) * θ ^ 2) =
      ∫ θ in Set.Ioi θ₀, Real.exp (-(recVar t / 2) * θ ^ 2) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Iic (-θ₀) = Set.Ici θ₀ := by
      ext x
      simp
    have h1 := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun θ : ℝ ↦ Real.exp (-(recVar t / 2) * θ ^ 2)) (Set.Iic (-θ₀))
    simp only [neg_sq, hpre] at h1
    rw [← h1, integral_Ici_eq_integral_Ioi]
  calc ‖∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, g θ‖
      ≤ ∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, ‖g θ‖ := norm_integral_le_integral_norm _
    _ = ∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, Real.exp (-(recVar t / 2) * θ ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioc.compl fun θ _ ↦ ?_
        exact norm_charFunApprox_mul_expI t k θ
    _ = (∫ θ in Set.Iic (-θ₀), Real.exp (-(recVar t / 2) * θ ^ 2)) +
          (∫ θ in Set.Ioi θ₀, Real.exp (-(recVar t / 2) * θ ^ 2)) := by
        have hdisj : Disjoint (Set.Iic (-θ₀)) (Set.Ioi θ₀) :=
          Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
            simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2
            linarith
        rw [hcompl, setIntegral_union hdisj measurableSet_Ioi
          hnorm_int.integrableOn hnorm_int.integrableOn]
    _ = 2 * ∫ θ in Set.Ioi θ₀, Real.exp (-(recVar t / 2) * θ ^ 2) := by
        rw [h_ic]
        ring
    _ ≤ 2 * ((1 / (2 * (recVar t / 2) * θ₀)) * Real.exp (-(recVar t / 2) * θ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_exp_neg_mul_sq_le hc hθ₀) (by norm_num)
    _ = (2 / (recVar t * θ₀)) * Real.exp (-(recVar t / 2) * θ₀ ^ 2) := by ring

private lemma integral_charFunApprox_mul_expI {t : ℕ} (hv : 0 < recVar t) (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ θ : ℝ, charFunApprox t θ * expI (-(k : ℝ) * θ) =
      (((2 * Real.pi * recVar t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((k : ℝ) ^ 2) / (2 * recVar t)) : ℝ) : ℂ) := by
  have hb : 0 < ((recVar t : ℂ) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hfg := fourierIntegral_gaussian hb (-(k : ℂ))
  have hint : (∫ θ : ℝ, charFunApprox t θ * expI (-(k : ℝ) * θ)) =
      (Real.pi / ((recVar t : ℂ) / 2)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(-(k : ℂ)) ^ 2 / (4 * ((recVar t : ℂ) / 2))) := by
    rw [← hfg]
    congr 1 with θ
    rw [charFunApprox_def, expI_def, mul_comm]
    congr 2
    push_cast
    ring
  rw [hint]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hv_ne : recVar t ≠ 0 := ne_of_gt hv
  have h1 : (Real.pi : ℂ) / ((recVar t : ℂ) / 2) =
      ((2 * Real.pi / recVar t : ℝ) : ℂ) := by
    push_cast
    field_simp
  have h2 : -(-(k : ℂ)) ^ 2 / (4 * ((recVar t : ℂ) / 2)) =
      ((-((k : ℝ) ^ 2) / (2 * recVar t) : ℝ) : ℂ) := by
    push_cast
    field_simp
    norm_num
  have hcpow : (((2 * Real.pi / recVar t : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      (((2 * Real.pi / recVar t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hpos : 0 < 2 * Real.pi / recVar t := by positivity
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)),
      Real.rpow_def_of_pos hpos, ← Complex.ofReal_log (le_of_lt hpos), Complex.ofReal_exp]
    push_cast
    ring
  rw [h1, h2, hcpow, ← Complex.ofReal_exp]
  have h3 : (1 / (2 * Real.pi : ℂ)) *
      (((2 * Real.pi / recVar t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      (((2 * Real.pi * recVar t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    norm_cast
    have hlhs : 0 ≤ 1 / (2 * Real.pi) * (2 * Real.pi / recVar t) ^ (1 / 2 : ℝ) := by positivity
    have hrhs : 0 ≤ (2 * Real.pi * recVar t) ^ (-(1 / 2 : ℝ)) := by positivity
    refine (sq_eq_sq₀ hlhs hrhs).mp ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 * Real.pi / recVar t) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((2 * Real.pi * recVar t) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  rw [← mul_assoc, h3, Complex.ofReal_mul]

/-! ### Main central limit theorem -/

/-- Central limit theorem for block occurrences: there exist effective
absolute constants $C > 0$ and $N_0 \ge 1$ such that for all $t \in \mathbb{N}$ with
$N = |t|_{\mathtt{01}} \ge N_0$ and all $k \in \mathbb{Z}$,
$$
  \left| c_t(k) - (2\pi v_t)^{-1/2} \exp\left(-\frac{k^2}{2 v_t}\right) \right|
  \le C \frac{(\log N)^2}{N}.
$$
-/
theorem exists_diffDensity_gaussian_approx :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 1 ≤ N₀ ∧
      ∀ (t : ℕ) (k : ℤ), N₀ ≤ blockCount01 t →
        |diffDensity t k -
            (2 * Real.pi * recVar t) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((k : ℝ) ^ 2) / (2 * recVar t))| ≤
          C * (Real.log (blockCount01 t : ℝ)) ^ 2 / (blockCount01 t : ℝ) := by
  obtain ⟨L, hL, happrox⟩ := exists_charFunErr_bound
  refine ⟨(1 + 131072 * L + 24) / 6, 2 ^ 16, by positivity, by norm_num, fun t k hN0 ↦ ?_⟩
  set N : ℝ := (blockCount01 t : ℝ)
  have hN_ge : (65536 : ℝ) ≤ N := by
    have hcast : ((2 ^ 16 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hN0
    push_cast at hcast
    linarith
  have hN_pos : 0 < N := by linarith
  have hlog_ge : (1 : ℝ) ≤ Real.log N := by
    have hexp1 : Real.exp 1 ≤ N := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) hexp1
  have hlog_pos : 0 < Real.log N := by linarith
  have hlog_lt_sqrt : Real.log N < 2 * Real.sqrt N := by
    have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hlog_sq : Real.log N = 2 * Real.log (Real.sqrt N) := by
      have h1 : Real.log (Real.sqrt N ^ 2) = 2 * Real.log (Real.sqrt N) := by
        rw [Real.log_pow]
        norm_num
      rwa [Real.sq_sqrt (le_of_lt hN_pos)] at h1
    have hlog_le := Real.log_le_sub_one_of_pos hsq_pos
    linarith
  have hsqrt_ge : (256 : ℝ) ≤ Real.sqrt N := by
    have : Real.sqrt (256 ^ 2) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  set θ₀ : ℝ := 16 * Real.sqrt (Real.log N / N)
  have hθ₀_pos : 0 < θ₀ := by
    dsimp only [θ₀]
    positivity
  have hθ₀_sq : θ₀ ^ 2 = 256 * (Real.log N / N) := by
    dsimp only [θ₀]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hθ₀_lt_three : θ₀ < 3 := by
    have hsq_lt : θ₀ ^ 2 < 9 := by
      rw [hθ₀_sq, mul_div_assoc', div_lt_iff₀ hN_pos]
      have hN_eq : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
      nlinarith
    nlinarith [sq_nonneg (θ₀ - 3)]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hθ₀_le_pi : θ₀ ≤ Real.pi := by linarith
  have hv_bounds := recVar_bounds t
  have hv_low : (3 / 4 : ℝ) * N ≤ recVar t := hv_bounds.1
  have hv_pos : 0 < recVar t := by linarith
  -- Split the Fourier inversion integral at `±θ₀`.
  let f : ℝ → ℂ := fun θ ↦ charFun t θ * expI (-(k : ℝ) * θ)
  let g : ℝ → ℂ := fun θ ↦ charFunApprox t θ * expI (-(k : ℝ) * θ)
  let h : ℝ → ℂ := fun θ ↦ charFunErr t θ * expI (-(k : ℝ) * θ)
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp_rw [charFun_def, expI_def]
    refine Continuous.mul ?_ (by fun_prop)
    refine continuous_tsum (fun m ↦ by fun_prop) (summable_diffDensity t) fun m θ ↦ ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_exp,
      Real.norm_of_nonneg (diffDensity_nonneg t m)]
    have hre : (Complex.I * ((m : ℝ) * θ : ℝ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  have hg_cont : Continuous g := by
    have hg_eq : g = fun θ : ℝ ↦
        Complex.exp (-(recVar t : ℂ) / 2 * (θ : ℂ) ^ 2) *
          Complex.exp (Complex.I * (-(k : ℝ) * θ : ℝ)) :=
      funext fun θ ↦ by dsimp only [g]; rw [charFunApprox_def, expI_def]; ring_nf
    rw [hg_eq]
    fun_prop
  have hh_cont : Continuous h := by
    have : h = fun θ ↦ f θ - g θ := by
      ext θ
      dsimp only [f, g, h]
      rw [charFunErr_def]
      ring
    rw [this]
    exact hf_cont.sub hg_cont
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) (-θ₀))
    (hf_cont.intervalIntegrable (μ := volume) (-θ₀) Real.pi)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-θ₀) θ₀)
    (hf_cont.intervalIntegrable (μ := volume) θ₀ Real.pi)
  have hmid : ∫ θ in (-θ₀)..θ₀, f θ =
      (∫ θ in (-θ₀)..θ₀, g θ) + (∫ θ in (-θ₀)..θ₀, h θ) := by
    have hfg_eq : ∀ θ : ℝ, f θ = g θ + h θ := fun θ ↦ by
      dsimp only [f, g, h]
      rw [charFunErr_def]
      ring
    simp_rw [hfg_eq]
    exact intervalIntegral.integral_add
      (hg_cont.intervalIntegrable (μ := volume) (-θ₀) θ₀)
      (hh_cont.intervalIntegrable (μ := volume) (-θ₀) θ₀)
  set I₁_tail : ℂ := (∫ θ in (-θ₀)..θ₀, g θ) - (∫ θ : ℝ, g θ)
  set I₂ : ℂ := ∫ θ in (-θ₀)..θ₀, h θ
  set I₃ : ℂ := (∫ θ in (-Real.pi)..(-θ₀), f θ) + (∫ θ in θ₀..Real.pi, f θ)
  -- Bound `I₁_tail`.
  have hI₁_bound : ‖I₁_tail‖ ≤ (Real.log N) ^ 2 / N := by
    have htail := norm_intervalIntegral_charFunApprox_sub_integral_le hv_pos hθ₀_pos k
    have hθ₀_lb : 16 / Real.sqrt N ≤ θ₀ := by
      dsimp only [θ₀]
      have h1 : 1 / N ≤ Real.log N / N := div_le_div_of_nonneg_right hlog_ge (le_of_lt hN_pos)
      have h2 : 1 / Real.sqrt N ≤ Real.sqrt (Real.log N / N) := by
        calc 1 / Real.sqrt N = Real.sqrt (1 / N) := by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
          _ ≤ Real.sqrt (Real.log N / N) := Real.sqrt_le_sqrt h1
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hprod_lb : 12 * Real.sqrt N ≤ recVar t * θ₀ := by
      calc 12 * Real.sqrt N = ((3 / 4 : ℝ) * (Real.sqrt N * Real.sqrt N)) * (16 / Real.sqrt N) := by
            field_simp
            ring
        _ = ((3 / 4 : ℝ) * N) * (16 / Real.sqrt N) := by
            rw [Real.mul_self_sqrt (le_of_lt hN_pos)]
        _ ≤ recVar t * θ₀ := mul_le_mul hv_low hθ₀_lb (by positivity) (le_of_lt hv_pos)
    have hden_ge : (1 : ℝ) ≤ recVar t * θ₀ := by linarith
    have hexp_arg : Real.log N ≤ (recVar t / 2) * θ₀ ^ 2 := by
      rw [hθ₀_sq]
      have h1 : 96 * Real.log N ≤ (recVar t / 2) * (256 * (Real.log N / N)) := by
        have : 96 * Real.log N = ((3 / 4 : ℝ) * N / 2) * (256 * (Real.log N / N)) := by
          field_simp
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hexp_le : Real.exp (-(recVar t / 2) * θ₀ ^ 2) ≤ 1 / N := by
      calc Real.exp (-(recVar t / 2) * θ₀ ^ 2)
          ≤ Real.exp (-Real.log N) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / N := by rw [Real.exp_neg, Real.exp_log hN_pos, one_div]
    have h1_le_sq : 1 / N ≤ (Real.log N) ^ 2 / N := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
      nlinarith
    have hpref1 : 2 / (recVar t * θ₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hexp_nn : 0 ≤ Real.exp (-(recVar t / 2) * θ₀ ^ 2) := Real.exp_nonneg _
    calc ‖I₁_tail‖
        ≤ (2 / (recVar t * θ₀)) * Real.exp (-(recVar t / 2) * θ₀ ^ 2) := htail
      _ ≤ 1 * Real.exp (-(recVar t / 2) * θ₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hpref1 hexp_nn
      _ ≤ 1 / N := by linarith
      _ ≤ (Real.log N) ^ 2 / N := h1_le_sq
  -- Bound `I₂`.
  have hI₂_bound : ‖I₂‖ ≤ (131072 * L) * ((Real.log N) ^ 2 / N) := by
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := -θ₀) (b := θ₀)
      (C := L * N * θ₀ ^ 3) fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        have habs : |θ| ≤ θ₀ := abs_le.mpr ⟨le_of_lt hθ.1, hθ.2⟩
        change ‖charFunErr t θ * expI (-(k : ℝ) * θ)‖ ≤ L * N * θ₀ ^ 3
        rw [norm_mul, norm_expI, mul_one]
        calc ‖charFunErr t θ‖
            ≤ L * N * |θ| ^ 3 := happrox t θ (habs.trans hθ₀_le_pi)
          _ ≤ L * N * θ₀ ^ 3 := by
              gcongr
    have hθ₀_four : θ₀ ^ 4 = 65536 * ((Real.log N) ^ 2 / N ^ 2) := by
      calc θ₀ ^ 4 = (θ₀ ^ 2) ^ 2 := by ring
        _ = (256 * (Real.log N / N)) ^ 2 := by rw [hθ₀_sq]
        _ = 65536 * ((Real.log N) ^ 2 / N ^ 2) := by ring
    calc ‖I₂‖
        ≤ L * N * θ₀ ^ 3 * |θ₀ - -θ₀| := hint_le
      _ = 2 * L * N * θ₀ ^ 4 := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]
          ring
      _ = (131072 * L) * ((Real.log N) ^ 2 / N) := by
          rw [hθ₀_four]
          field_simp
          ring
  -- Bound `I₃`.
  have hI₃_bound : ‖I₃‖ ≤ 24 * ((Real.log N) ^ 2 / N) := by
    have htail_pt : ∀ θ : ℝ, θ₀ ≤ |θ| → |θ| ≤ Real.pi → ‖f θ‖ ≤ 3 / N := by
      intro θ hθ_lo hθ_hi
      dsimp only [f]
      rw [norm_mul, norm_expI, mul_one]
      have hdecay := norm_charFun_le t hθ_hi
      have hbase_nn : 0 ≤ 1 - θ ^ 2 / 128 := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have := abs_le.mp hθ_hi
        nlinarith
      have hbase_le : 1 - θ ^ 2 / 128 ≤ Real.exp (-θ₀ ^ 2 / 128) := by
        have hsq : θ₀ ^ 2 ≤ θ ^ 2 := by
          rw [← sq_abs θ]
          exact pow_le_pow_left₀ (le_of_lt hθ₀_pos) hθ_lo 2
        calc 1 - θ ^ 2 / 128
            ≤ -θ₀ ^ 2 / 128 + 1 := by linarith
          _ ≤ Real.exp (-θ₀ ^ 2 / 128) := Real.add_one_le_exp _
      have hhalf_ge : (N - 1) / 2 ≤ ((blockCount01 t / 2 : ℕ) : ℝ) := by
        have hnat : blockCount01 t ≤ 2 * (blockCount01 t / 2) + 1 := by omega
        have hcast : ((blockCount01 t : ℕ) : ℝ) ≤ ((2 * (blockCount01 t / 2) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        push_cast at hcast
        linarith
      have hexp_bound : -(((blockCount01 t / 2 : ℕ) : ℝ) * (θ₀ ^ 2 / 128)) ≤ -Real.log N + 1 := by
        have h1 : ((N - 1) / 2) * (θ₀ ^ 2 / 128) ≤
            ((blockCount01 t / 2 : ℕ) : ℝ) * (θ₀ ^ 2 / 128) :=
          mul_le_mul_of_nonneg_right hhalf_ge (by positivity)
        have h2 : ((N - 1) / 2) * (θ₀ ^ 2 / 128) = Real.log N - Real.log N / N := by
          rw [hθ₀_sq]
          field_simp
          ring
        have h2sqrt : 2 * Real.sqrt N ≤ N := by
          have hN_eq : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
          nlinarith
        have h3 : Real.log N / N ≤ 1 := by
          rw [div_le_one hN_pos]
          linarith
        linarith
      calc ‖charFun t θ‖
          ≤ (1 - θ ^ 2 / 128) ^ (blockCount01 t / 2) := hdecay
        _ ≤ (Real.exp (-θ₀ ^ 2 / 128)) ^ (blockCount01 t / 2) :=
            pow_le_pow_left₀ hbase_nn hbase_le _
        _ = Real.exp (-(((blockCount01 t / 2 : ℕ) : ℝ) * (θ₀ ^ 2 / 128))) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ Real.exp (-Real.log N + 1) := Real.exp_le_exp.mpr hexp_bound
        _ = Real.exp 1 / N := by
            rw [Real.exp_add, Real.exp_neg, Real.exp_log hN_pos, inv_mul_eq_div]
        _ ≤ 3 / N := by
            have := Real.exp_one_lt_d9
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hN_pos)
    have hleft := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -θ₀)
      (C := 3 / N) fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        have habs_lo : θ₀ ≤ |θ| := by
          rw [abs_of_neg (by linarith [hθ.2])]
          linarith [hθ.2]
        have habs_hi : |θ| ≤ Real.pi := abs_le.mpr ⟨le_of_lt hθ.1, by linarith [hθ.2]⟩
        exact htail_pt θ habs_lo habs_hi
    have hright := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₀) (b := Real.pi)
      (C := 3 / N) fun θ hθ ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        have habs_lo : θ₀ ≤ |θ| := by
          rw [abs_of_pos (by linarith [hθ.1])]
          exact le_of_lt hθ.1
        have habs_hi : |θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
        exact htail_pt θ habs_lo habs_hi
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    calc ‖I₃‖
        ≤ ‖∫ θ in (-Real.pi)..(-θ₀), f θ‖ + ‖∫ θ in θ₀..Real.pi, f θ‖ := norm_add_le _ _
      _ ≤ (3 / N) * |-θ₀ - -Real.pi| + (3 / N) * |Real.pi - θ₀| := add_le_add hleft hright
      _ ≤ 24 * (1 / N) := by
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
          have hsum : (-θ₀ - -Real.pi) + (Real.pi - θ₀) ≤ 8 := by linarith
          calc (3 / N) * (-θ₀ - -Real.pi) + (3 / N) * (Real.pi - θ₀)
              = (3 / N) * ((-θ₀ - -Real.pi) + (Real.pi - θ₀)) := by ring
            _ ≤ (3 / N) * 8 := mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = 24 * (1 / N) := by ring
      _ ≤ 24 * ((Real.log N) ^ 2 / N) := by
          have h1 : 1 / N ≤ (Real.log N) ^ 2 / N := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
            nlinarith
          linarith
  -- Combine the Fourier integral decomposition and divide by `2π`.
  set mainTerm : ℝ :=
    (2 * Real.pi * recVar t) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / (2 * recVar t))
  have hcomplex : ((diffDensity t k - mainTerm : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * (I₁_tail + I₂ + I₃) := by
    rw [Complex.ofReal_sub, diffDensity_eq_integral_charFun t k,
      ← integral_charFunApprox_mul_expI hv_pos k]
    have htot : (∫ θ in (-Real.pi)..Real.pi, f θ) =
        (∫ θ in (-θ₀)..θ₀, g θ) + I₂ + I₃ := by
      rw [← hsplit1, ← hsplit2, hmid]
      dsimp only [I₂, I₃]
      ring
    change (1 / (2 * Real.pi : ℂ)) * (∫ θ in (-Real.pi)..Real.pi, f θ) -
        (1 / (2 * Real.pi : ℂ)) * (∫ θ : ℝ, g θ) =
      (1 / (2 * Real.pi : ℂ)) * (I₁_tail + I₂ + I₃)
    rw [htot]
    dsimp only [I₁_tail]
    ring
  have hnorm_eq : |diffDensity t k - mainTerm| =
      ‖I₁_tail + I₂ + I₃‖ / (2 * Real.pi) := by
    conv_lhs =>
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hcomplex, norm_mul, norm_div, norm_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    ring
  rw [hnorm_eq, div_le_iff₀ (by linarith [Real.pi_pos])]
  have htri : ‖I₁_tail + I₂ + I₃‖ ≤ ‖I₁_tail‖ + ‖I₂‖ + ‖I₃‖ := by
    linarith [norm_add_le I₁_tail I₂, norm_add_le (I₁_tail + I₂) I₃]
  have h2pi_ge : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hrhs_nn : 0 ≤ ((1 + 131072 * L + 24) / 6) * (Real.log N) ^ 2 / N := by positivity
  calc ‖I₁_tail + I₂ + I₃‖
      ≤ ‖I₁_tail‖ + ‖I₂‖ + ‖I₃‖ := htri
    _ ≤ (1 + 131072 * L + 24) * ((Real.log N) ^ 2 / N) := by linarith
    _ = (((1 + 131072 * L + 24) / 6) * (Real.log N) ^ 2 / N) * 6 := by ring
    _ ≤ (((1 + 131072 * L + 24) / 6) * (Real.log N) ^ 2 / N) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left h2pi_ge hrhs_nn

end Papers.arxiv_2309_00142
