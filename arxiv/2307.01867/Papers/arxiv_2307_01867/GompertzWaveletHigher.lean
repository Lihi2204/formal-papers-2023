module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Normalized Gompertz
   wavelets and their application", arXiv:2307.01867, https://arxiv.org/abs/2307.01867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01867.GompertzWaveletTwo
public import Papers.arxiv_2307_01867.BernoulliProperties
import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Higher-Order Gompertz Mother Wavelets (Section 3.3)

Formalization of Section 3.3 (`Gompertz_G_Rzadkowski.tex`, lines 254–327) of Grzegorz Rządkowski,
*"Normalized Gompertz wavelets and their application"* (`arXiv:2307.01867`):

- The standardized `n`-th derivative formula `iteratedDeriv_stdGompertz_eq_sum` (Eq. `(4a)`):
  `x^{(n)}(t) = (-1)^n x(t) ∑_{k=1}^n {n \brace k} log^k x(t)`.
- `L¹(ℝ)` integrability (`integrable_iteratedDeriv_stdGompertz`) and the explicit Stirling–factorial
  `L¹` upper bound `integral_abs_iteratedDeriv_stdGompertz_le`
  (`∫ |x^{(n)}| ≤ ∑_{k=1}^n {n \brace k} (k - 1)!`).
- The unitary Fourier transform `unitaryFourierTransform_iteratedDeriv_stdGompertz` (Eq. `(4d)`):
  `𝓕_u(x^{(n)})(ξ) = ((iξ)^{n-1} / √(2π)) Γ(1 + iξ)`.
- `L²(ℝ)` membership (`memLp_iteratedDeriv_stdGompertz`) and the exact Bernoulli-number `L²`-norm
  identities `integral_sq_iteratedDeriv_stdGompertz` and `integral_sq_iteratedDeriv_stdGompertz_abs`
  (Eq. `(4b)`): `∫ (x^{(n)})² = (-1)^n B_{2n} (1 - 2^{2n}) / (2n) = |B_{2n}| (2^{2n} - 1) / (2n)`.
- The normalized `n`-th order Gompertz mother wavelet `gompertzWaveletN` (Eq. `(4c)`), its `n = 2`
  coincidence `gompertzWaveletN_two`, `L¹(ℝ) ∩ L²(ℝ)` membership, unit `L²` norm, unitary Fourier
  transform `unitaryFourierTransform_gompertzWaveletN` (Eq. `(4d)`), admissibility
  `isAdmissibleWavelet_gompertzWaveletN` for `n ≥ 2`, and closed-form admissibility constant
  `admissibilityConst_gompertzWaveletN`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal FourierTransform

namespace Papers.arxiv_2307_01867

/-! ### Finite-Sum Helpers -/

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_sub : ∀ i ∈ s, Integrable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s hf_sub), Finset.sum_insert ha, ih hf_sub]

private lemma tendsto_finset_sum_zero_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfun]; simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_finset_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤
        (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      calc 2 * f a * ∑ i ∈ s, f i
          = ∑ i ∈ s, 2 * f a * f i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ s, ((f a) ^ 2 + (f i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ two_mul_le_add_sq (f a) (f i)
        _ = (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by simp [Finset.sum_add_distrib]
    nlinarith [ih]

/-! ### Higher Derivatives of the Standardized Gompertz Function `(4a)` and `L¹` Bounds -/

/-- Explicit Stirling formula for the `n`-th derivative (`1 ≤ n`) of the standardized Gompertz
function `stdGompertz` (Section 3.3, Eq. `(4a)` of `arXiv:2307.01867`):
`x^{(n)}(t) = (-1)^n x(t) ∑_{k=1}^n {n \brace k} log^k x(t)`. -/
theorem iteratedDeriv_stdGompertz_eq_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iteratedDeriv n stdGompertz t =
      (-1 : ℝ) ^ n * stdGompertz t *
        ∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℝ) * Real.log (stdGompertz t) ^ k := by
  have heq : stdGompertz = gompertzFun 1 1 0 := rfl
  rw [heq, iteratedDeriv_gompertzFun hn zero_lt_one 1 0 t, one_pow, one_mul, one_div, Real.log_inv]
  have hsum :
      (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (n - k) * (Nat.stirlingSecond n k : ℝ) *
          (-Real.log (gompertzFun 1 1 0 t)) ^ k) =
      (-1 : ℝ) ^ n *
        ∑ k ∈ Finset.Icc 1 n,
          (Nat.stirlingSecond n k : ℝ) * Real.log (gompertzFun 1 1 0 t) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [neg_pow (Real.log (gompertzFun 1 1 0 t)) k, ← mul_assoc,
      mul_right_comm ((-1 : ℝ) ^ (n - k)), ← pow_add, Nat.sub_add_cancel hkn]
    ring
  rw [hsum]; ring

private lemma stdGompertz_mul_log_pow {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    stdGompertz t * Real.log (stdGompertz t) ^ k =
      (-1 : ℝ) ^ k * (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) := by
  have hlog : Real.log (stdGompertz t) = -Real.exp (-t) := by rw [stdGompertz_apply, Real.log_exp]
  rw [hlog, neg_pow]
  have hk_pow : (Real.exp (-t)) ^ k = Real.exp (-t) * (Real.exp (-t)) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hk_pow, stdGompertz_apply, stdGompertzDeriv1_apply]; ring

private lemma iteratedDeriv_stdGompertz_eq_exp_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iteratedDeriv n stdGompertz t =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (n + k) * (Nat.stirlingSecond n k : ℝ) *
          (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) := by
  rw [iteratedDeriv_stdGompertz_eq_sum hn t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [mul_assoc ((-1 : ℝ) ^ n), mul_left_comm (stdGompertz t),
    stdGompertz_mul_log_pow hk1 t, pow_add]
  ring

private lemma image_exp_neg_univ :
    (fun t : ℝ ↦ Real.exp (-t)) '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
  ext u; simp only [mem_image, mem_univ, true_and, mem_Ioi]
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ Real.exp_pos _, fun hu ↦ ⟨-Real.log u, by rw [neg_neg, Real.exp_log hu]⟩⟩

private lemma injOn_exp_neg_univ : InjOn (fun s : ℝ ↦ Real.exp (-s)) univ :=
  fun _ _ _ _ hab ↦ neg_injective (Real.exp_injective hab)

private lemma hasDerivWithinAt_exp_neg_univ (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) univ t :=
  ((hasDerivAt_neg' t).exp.congr_deriv (by ring)).hasDerivWithinAt

private lemma integrable_stdGompertzDeriv1_mul_exp_neg_pow (m : ℕ) :
    Integrable (fun t : ℝ ↦ stdGompertzDeriv1 t * (Real.exp (-t)) ^ m) := by
  rw [← integrableOn_univ]
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (((m + 1 : ℕ) : ℝ) - 1))
      ((fun t : ℝ ↦ Real.exp (-t)) '' (univ : Set ℝ)) := by
    rw [image_exp_neg_univ]; exact Real.GammaIntegral_convergent (by positivity)
  have hiff := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ hasDerivWithinAt_exp_neg_univ t) injOn_exp_neg_univ
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (((m + 1 : ℕ) : ℝ) - 1))).mp hgam
  refine hiff.congr_fun (fun t _ ↦ ?_) MeasurableSet.univ
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  dsimp only [smul_eq_mul]
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), hsub, Real.rpow_natCast, stdGompertzDeriv1_apply]
  ring

private lemma integral_stdGompertzDeriv1_mul_exp_neg_pow (m : ℕ) :
    ∫ t : ℝ, stdGompertzDeriv1 t * (Real.exp (-t)) ^ m = (m.factorial : ℝ) := by
  have hchg := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ hasDerivWithinAt_exp_neg_univ t) injOn_exp_neg_univ
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (((m + 1 : ℕ) : ℝ) - 1))
  rw [image_exp_neg_univ, ← Real.Gamma_eq_integral (by positivity), Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial] at hchg
  rw [← setIntegral_univ, hchg]
  refine setIntegral_congr_fun MeasurableSet.univ fun t _ ↦ ?_
  have hsub : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
  dsimp only [smul_eq_mul]
  rw [abs_neg, abs_of_pos (Real.exp_pos (-t)), hsub, Real.rpow_natCast, stdGompertzDeriv1_apply]
  ring

/-- The `n`-th derivative (`1 ≤ n`) of `stdGompertz` is integrable on `ℝ`
(Section 3.3, line 267). -/
theorem integrable_iteratedDeriv_stdGompertz {n : ℕ} (hn : 1 ≤ n) :
    Integrable (iteratedDeriv n stdGompertz) := by
  rw [show iteratedDeriv n stdGompertz = _ from funext (iteratedDeriv_stdGompertz_eq_exp_sum hn)]
  exact integrable_finset_sum_aux (Finset.Icc 1 n) fun k _ ↦
    (integrable_stdGompertzDeriv1_mul_exp_neg_pow (k - 1)).const_mul _

/-- Stirling–factorial upper bound on the `L¹` norm of `iteratedDeriv n stdGompertz` (`1 ≤ n`):
`∫ t, |x^{(n)}(t)| dt ≤ ∑_{k=1}^n {n \brace k} (k - 1)!` (Section 3.3, lines 262–265). -/
theorem integral_abs_iteratedDeriv_stdGompertz_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, |iteratedDeriv n stdGompertz t| ≤
      ∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℝ) * ((k - 1).factorial : ℝ) := by
  have hdom_int : Integrable (fun t : ℝ ↦
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : ℝ) * (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1))) :=
    integrable_finset_sum_aux (Finset.Icc 1 n) fun k _ ↦
      (integrable_stdGompertzDeriv1_mul_exp_neg_pow (k - 1)).const_mul _
  have hpt : ∀ t : ℝ, |iteratedDeriv n stdGompertz t| ≤
      ∑ k ∈ Finset.Icc 1 n,
        (Nat.stirlingSecond n k : ℝ) * (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) := by
    intro t; rw [iteratedDeriv_stdGompertz_eq_exp_sum hn t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hnonneg : 0 ≤ (Nat.stirlingSecond n k : ℝ) *
        (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) := by
      simp only [stdGompertzDeriv1_apply]; positivity
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← abs_mul,
      abs_of_nonneg hnonneg]
  calc ∫ t : ℝ, |iteratedDeriv n stdGompertz t|
      ≤ ∫ t : ℝ, ∑ k ∈ Finset.Icc 1 n,
          (Nat.stirlingSecond n k : ℝ) * (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) :=
        integral_mono (integrable_iteratedDeriv_stdGompertz hn).norm hdom_int hpt
    _ = ∑ k ∈ Finset.Icc 1 n,
          ∫ t : ℝ, (Nat.stirlingSecond n k : ℝ) *
            (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) :=
        integral_finset_sum_aux (Finset.Icc 1 n) fun k _ ↦
          (integrable_stdGompertzDeriv1_mul_exp_neg_pow (k - 1)).const_mul _
    _ = ∑ k ∈ Finset.Icc 1 n, (Nat.stirlingSecond n k : ℝ) * ((k - 1).factorial : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_stdGompertzDeriv1_mul_exp_neg_pow]

/-! ### Unitary Fourier Transform of `x^{(n)}` `(4d)` -/

private lemma unitaryFourierTransform_deriv_of_tendsto {f f' : ℝ → ℝ}
    (hf : Integrable f) (hf' : Integrable f') (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 0)) (ξ : ℝ) :
    unitaryFourierTransform f' ξ = (Complex.I * ξ) * unitaryFourierTransform f ξ := by
  let g : ℝ → ℂ := fun t ↦ (f t : ℂ) * Complex.exp (-Complex.I * ξ * t)
  let g' : ℝ → ℂ := fun t ↦
    (f' t : ℂ) * Complex.exp (-Complex.I * ξ * t) +
      (f t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' t : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ξ * s))
        (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (ξ : ℂ) * (s : ℂ))
          (-Complex.I * (ξ : ℂ) * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (ξ : ℂ))
      refine ((Complex.hasDerivAt_exp (-Complex.I * (ξ : ℂ) * (t : ℂ))).comp t hlin).congr_deriv ?_
      ring
    exact h1.mul h2
  have hphase_norm : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
    intro t
    have hexp : -Complex.I * (ξ : ℂ) * (t : ℂ) = (((-(ξ * t) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hint1 : Integrable (fun t : ℝ ↦ (f' t : ℂ) * Complex.exp (-Complex.I * ξ * t)) := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (f' t : ℂ) * Complex.exp (-Complex.I * ξ * t)) volume :=
      hf'.ofReal.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))).aestronglyMeasurable
    refine hf'.norm.mono' hmeas (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, hphase_norm, mul_one]
  have hint2 : Integrable (fun t : ℝ ↦
      (f t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))) := by
    rw [show (fun t : ℝ ↦ (f t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))) =
        fun t : ℝ ↦ (-Complex.I * ξ) * ((f t : ℂ) * Complex.exp (-Complex.I * ξ * t)) from
      funext fun _ ↦ by ring]
    refine Integrable.const_mul ?_ (-Complex.I * ξ)
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-Complex.I * ξ * t)) volume :=
      hf.ofReal.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))).aestronglyMeasurable
    refine hf.norm.mono' hmeas (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, hphase_norm, mul_one]
  have hg_lim : ∀ {l : Filter ℝ}, Tendsto f l (𝓝 0) → Tendsto g l (𝓝 0) := by
    intro l hl
    rw [tendsto_zero_iff_norm_tendsto_zero] at hl ⊢
    have hnorm : (fun t : ℝ ↦ ‖g t‖) = fun t : ℝ ↦ ‖f t‖ := by
      ext t; change ‖(f t : ℂ) * Complex.exp (-Complex.I * ξ * t)‖ = ‖f t‖
      rw [norm_mul, Complex.norm_real, hphase_norm, mul_one]
    rwa [hnorm]
  have hftc := integral_of_hasDerivAt_of_tendsto hg_deriv (hint1.add hint2)
    (hg_lim hbot) (hg_lim htop)
  rw [sub_self, integral_add hint1 hint2] at hftc
  have hibp : (∫ t : ℝ, (f' t : ℂ) * Complex.exp (-Complex.I * ξ * t)) =
      Complex.I * ξ * ∫ t : ℝ, (f t : ℂ) * Complex.exp (-Complex.I * ξ * t) := by
    have hpull : (∫ t : ℝ, (f t : ℂ) * (-Complex.I * ξ * Complex.exp (-Complex.I * ξ * t))) =
        (-Complex.I * ξ) * ∫ t : ℝ, (f t : ℂ) * Complex.exp (-Complex.I * ξ * t) := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun t ↦ ?_); ring
    rw [hpull] at hftc; linear_combination hftc
  rw [unitaryFourierTransform_def, unitaryFourierTransform_def, hibp]; ring

private lemma tendsto_stdGompertzDeriv1_mul_pow_atTop (m : ℕ) :
    Tendsto (fun t : ℝ ↦ stdGompertzDeriv1 t * (Real.exp (-t)) ^ m) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-Real.exp (-t))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by simpa using hexp0.neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
  have hpow : Tendsto (fun t : ℝ ↦ (Real.exp (-t)) ^ (m + 1)) atTop (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero m)] using hexp0.pow (m + 1)
  have hmul : Tendsto (fun t : ℝ ↦ Real.exp (-Real.exp (-t)) * (Real.exp (-t)) ^ (m + 1))
      atTop (𝓝 0) := by simpa using hexp1.mul hpow
  refine hmul.congr fun t ↦ ?_
  simp only [stdGompertzDeriv1_apply, pow_succ']; ring

private lemma tendsto_stdGompertzDeriv1_mul_pow_atBot (m : ℕ) :
    Tendsto (fun t : ℝ ↦ stdGompertzDeriv1 t * (Real.exp (-t)) ^ m) atBot (𝓝 0) := by
  have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atBot atTop :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  have h0 : Tendsto (fun t : ℝ ↦ (Real.exp (-t)) ^ (m + 1) * Real.exp (-Real.exp (-t)))
      atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp hexp_top
  refine h0.congr fun t ↦ ?_
  simp only [stdGompertzDeriv1_apply, pow_succ']; ring

private lemma tendsto_iteratedDeriv_stdGompertz_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n stdGompertz) atTop (𝓝 0) := by
  rw [show iteratedDeriv n stdGompertz = _ from funext (iteratedDeriv_stdGompertz_eq_exp_sum hn)]
  exact tendsto_finset_sum_zero_aux (Finset.Icc 1 n) fun k _ ↦ by
    simpa using (tendsto_stdGompertzDeriv1_mul_pow_atTop (k - 1)).const_mul _

private lemma tendsto_iteratedDeriv_stdGompertz_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (iteratedDeriv n stdGompertz) atBot (𝓝 0) := by
  rw [show iteratedDeriv n stdGompertz = _ from funext (iteratedDeriv_stdGompertz_eq_exp_sum hn)]
  exact tendsto_finset_sum_zero_aux (Finset.Icc 1 n) fun k _ ↦ by
    simpa using (tendsto_stdGompertzDeriv1_mul_pow_atBot (k - 1)).const_mul _

private lemma unitaryFourierTransform_iteratedDeriv_stdGompertz_aux (m : ℕ) (ξ : ℝ) :
    unitaryFourierTransform (iteratedDeriv (m + 1) stdGompertz) ξ =
      (Complex.I * ξ) ^ m / Real.sqrt (2 * Real.pi) * Complex.Gamma (1 + Complex.I * ξ) := by
  induction m with
  | zero =>
    have h1 : iteratedDeriv (0 + 1) stdGompertz = stdGompertzDeriv1 := by
      ext t; rw [zero_add, iteratedDeriv_one, deriv_stdGompertz]
    rw [h1, unitaryFourierTransform_stdGompertzDeriv1]; simp [div_eq_mul_inv]
  | succ m ih =>
    have hderiv : ∀ t : ℝ,
        HasDerivAt (iteratedDeriv (m + 1) stdGompertz) (iteratedDeriv (m + 2) stdGompertz t) t := by
      intro t
      have hdiff : Differentiable ℝ (iteratedDeriv (m + 1) stdGompertz) :=
        (contDiff_gompertzFun 1 1 0).differentiable_iteratedDeriv (m + 1) (by simp)
      simpa [iteratedDeriv_succ] using hdiff.differentiableAt.hasDerivAt
    have hibp := unitaryFourierTransform_deriv_of_tendsto
      (integrable_iteratedDeriv_stdGompertz (by omega : 1 ≤ m + 1))
      (integrable_iteratedDeriv_stdGompertz (by omega : 1 ≤ m + 2)) hderiv
      (tendsto_iteratedDeriv_stdGompertz_atBot (by omega : 1 ≤ m + 1))
      (tendsto_iteratedDeriv_stdGompertz_atTop (by omega : 1 ≤ m + 1)) ξ
    rw [hibp, ih, pow_succ']; ring

/-- Unitary Fourier transform of the `n`-th derivative (`1 ≤ n`) of `stdGompertz`
(Section 3.3, line 302 of `arXiv:2307.01867`):
`𝓕_u(x^{(n)})(ξ) = ((iξ)^{n-1} / √(2π)) Γ(1 + iξ)`. -/
theorem unitaryFourierTransform_iteratedDeriv_stdGompertz {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    unitaryFourierTransform (iteratedDeriv n stdGompertz) ξ =
      (Complex.I * ξ) ^ (n - 1) / Real.sqrt (2 * Real.pi) * Complex.Gamma (1 + Complex.I * ξ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using unitaryFourierTransform_iteratedDeriv_stdGompertz_aux m ξ

/-! ### `L²` Norm of `x^{(n)}` in Terms of Bernoulli Numbers `(4b)` -/

/-- The `n`-th derivative (`1 ≤ n`) of `stdGompertz` belongs to `L²(ℝ)` (Section 3.3, line 271). -/
theorem memLp_iteratedDeriv_stdGompertz {n : ℕ} (hn : 1 ≤ n) :
    MemLp (iteratedDeriv n stdGompertz) 2 volume := by
  have hcont : Continuous (iteratedDeriv n stdGompertz) :=
    (contDiff_gompertzFun 1 1 0).continuous_iteratedDeriv n le_top
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  set s := Finset.Icc 1 n
  have hdom_int : Integrable (fun t : ℝ ↦
      (s.card : ℝ) * ∑ k ∈ s,
        (Nat.stirlingSecond n k : ℝ) ^ 2 *
          (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (2 * (k - 1) + 1))) :=
    (integrable_finset_sum_aux s fun k _ ↦
      (integrable_stdGompertzDeriv1_mul_exp_neg_pow (2 * (k - 1) + 1)).const_mul _).const_mul _
  refine hdom_int.mono' (hcont.pow 2).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), iteratedDeriv_stdGompertz_eq_exp_sum hn t]
  have hcs := sq_finset_sum_le_card_mul_sum_sq s
    (fun k ↦ (-1 : ℝ) ^ (n + k) * (Nat.stirlingSecond n k : ℝ) *
      (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)))
  refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg _))
  have hsign : ((-1 : ℝ) ^ (n + k)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hsq_term : (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) ^ 2 ≤
      stdGompertzDeriv1 t * (Real.exp (-t)) ^ (2 * (k - 1) + 1) := by
    simp only [stdGompertzDeriv1_apply]
    have hexp_le : Real.exp (-2 * Real.exp (-t)) ≤ Real.exp (-Real.exp (-t)) :=
      Real.exp_le_exp.mpr (by linarith [Real.exp_pos (-t)])
    have hexp_sq : (Real.exp (-Real.exp (-t))) ^ 2 = Real.exp (-2 * Real.exp (-t)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (Real.exp (-Real.exp (-t)) * Real.exp (-t) * (Real.exp (-t)) ^ (k - 1)) ^ 2
        = (Real.exp (-Real.exp (-t))) ^ 2 * ((Real.exp (-t)) ^ (k - 1 + 1)) ^ 2 := by
          rw [pow_succ' (Real.exp (-t))]; ring
      _ = Real.exp (-2 * Real.exp (-t)) * (Real.exp (-t)) ^ (2 * (k - 1) + 2) := by
          rw [hexp_sq, ← pow_mul]; congr 2; omega
      _ ≤ Real.exp (-Real.exp (-t)) * (Real.exp (-t)) ^ (2 * (k - 1) + 2) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = Real.exp (-Real.exp (-t)) * Real.exp (-t) * (Real.exp (-t)) ^ (2 * (k - 1) + 1) := by
          rw [pow_succ' (Real.exp (-t)) (2 * (k - 1) + 1)]; ring
  calc ((-1 : ℝ) ^ (n + k) * (Nat.stirlingSecond n k : ℝ) *
          (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1))) ^ 2
      = (Nat.stirlingSecond n k : ℝ) ^ 2 *
          (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (k - 1)) ^ 2 := by
        rw [mul_pow, mul_pow, hsign, one_mul]
    _ ≤ (Nat.stirlingSecond n k : ℝ) ^ 2 *
          (stdGompertzDeriv1 t * (Real.exp (-t)) ^ (2 * (k - 1) + 1)) :=
        mul_le_mul_of_nonneg_left hsq_term (sq_nonneg _)

private def evenSinhKernel (m : ℕ) (ξ : ℝ) : ℝ :=
  |ξ| ^ m / Real.sinh (Real.pi * |ξ|)

private lemma evenSinhKernel_neg (m : ℕ) (ξ : ℝ) :
    evenSinhKernel m (-ξ) = evenSinhKernel m ξ := by simp [evenSinhKernel, abs_neg]

private lemma ae_eq_univ_Iio_union_Ioi_zero' :
    (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) =ᵐ[volume] (univ : Set ℝ) := by
  have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({(0 : ℝ)}ᶜ : Set ℝ) := by
    ext ξ; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    exact lt_or_lt_iff_ne
  rw [hcompl, ae_eq_univ, compl_compl, measure_singleton]

private lemma self_le_sinh_of_nonneg {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sinh y := by
  have hmv := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    (fun x _ ↦ by rw [Real.deriv_sinh]; exact Real.one_le_cosh x)
    (0 : ℝ) (mem_Ici.mpr le_rfl) y (mem_Ici.mpr hy) hy
  simpa using hmv

private lemma integrableOn_evenSinhKernel_Ioc {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (evenSinhKernel m) (Ioc (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable (evenSinhKernel m) volume :=
    (by unfold evenSinhKernel; fun_prop :
      Measurable (evenSinhKernel m)).aemeasurable.aestronglyMeasurable
  refine Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) hmeas (M := Real.pi⁻¹) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
  have hξ_pos : 0 < ξ := hξ.1
  have hpiξ : 0 < Real.pi * ξ := mul_pos Real.pi_pos hξ_pos
  have hsinh_pos : 0 < Real.sinh (Real.pi * ξ) := Real.sinh_pos_iff.mpr hpiξ
  have hnn : 0 ≤ evenSinhKernel m ξ := by
    dsimp [evenSinhKernel]; rw [abs_of_pos hξ_pos]; positivity
  rw [Real.norm_of_nonneg hnn]; dsimp [evenSinhKernel]; rw [abs_of_pos hξ_pos]
  have hpow_le : ξ ^ m ≤ ξ := by
    conv_rhs => rw [← pow_one ξ]
    exact pow_le_pow_of_le_one hξ_pos.le hξ.2 hm
  calc ξ ^ m / Real.sinh (Real.pi * ξ)
      ≤ ξ / (Real.pi * ξ) :=
        div_le_div₀ hξ_pos.le hpow_le hpiξ (self_le_sinh_of_nonneg hpiξ.le)
    _ = Real.pi⁻¹ := by field_simp [hξ_pos.ne', Real.pi_ne_zero]

private lemma integrableOn_evenSinhKernel_Ioi_one {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (evenSinhKernel m) (Ioi (1 : ℝ)) := by
  have hp : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  have hscale : IntegrableOn
      (fun ξ : ℝ ↦ Real.exp (-(Real.pi * ξ)) * (Real.pi * ξ) ^ (((m + 1 : ℕ) : ℝ) - 1))
      (Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (((m + 1 : ℕ) : ℝ) - 1))
        (Ioi (Real.pi * 0)) := by
      simpa using Real.GammaIntegral_convergent (zero_lt_one.trans hp)
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ Real.exp (-y) * y ^ (((m + 1 : ℕ) : ℝ) - 1)) (0 : ℝ) Real.pi_pos).mpr h0
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hdom : IntegrableOn (fun ξ : ℝ ↦ 4 * (Real.pi ^ m)⁻¹ *
      (Real.exp (-(Real.pi * ξ)) * (Real.pi * ξ) ^ (((m + 1 : ℕ) : ℝ) - 1))) (Ioi (1 : ℝ)) :=
    (hscale.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (4 * (Real.pi ^ m)⁻¹)
  refine hdom.mono' ?_ ?_
  · exact (by unfold evenSinhKernel; fun_prop :
      Measurable (evenSinhKernel m)).aemeasurable.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ_pos : 0 < ξ := zero_lt_one.trans hξ
    have hpiξ : 0 < Real.pi * ξ := mul_pos Real.pi_pos hξ_pos
    have hpi_gt : 1 < Real.pi * ξ := by nlinarith [Real.two_le_pi, (mem_Ioi.mp hξ)]
    have hexp_ge2 : 2 ≤ Real.exp (Real.pi * ξ) := by
      have h1 := Real.add_one_le_exp (Real.pi * ξ); linarith
    have hsinh_lb : Real.exp (Real.pi * ξ) / 4 ≤ Real.sinh (Real.pi * ξ) := by
      rw [Real.sinh_eq]
      have hexp_inv : Real.exp (-(Real.pi * ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hsinh_pos : 0 < Real.sinh (Real.pi * ξ) := Real.sinh_pos_iff.mpr hpiξ
    have hnn : 0 ≤ evenSinhKernel m ξ := by
      dsimp [evenSinhKernel]; rw [abs_of_pos hξ_pos]; positivity
    rw [Real.norm_of_nonneg hnn]; dsimp [evenSinhKernel]
    simp only [abs_of_pos hξ_pos, hsub, Real.rpow_natCast, mul_pow]
    have hinv_le : (Real.sinh (Real.pi * ξ))⁻¹ ≤ 4 * Real.exp (-(Real.pi * ξ)) := by
      have h0 := inv_anti₀ (by positivity : 0 < Real.exp (Real.pi * ξ) / 4) hsinh_lb
      rwa [inv_div, div_eq_mul_inv, ← Real.exp_neg] at h0
    have hpi_ne : Real.pi ^ m ≠ 0 := pow_ne_zero m Real.pi_ne_zero
    calc ξ ^ m / Real.sinh (Real.pi * ξ)
        = ξ ^ m * (Real.sinh (Real.pi * ξ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ξ ^ m * (4 * Real.exp (-(Real.pi * ξ))) :=
          mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hξ_pos.le m)
      _ = 4 * (Real.pi ^ m)⁻¹ * (Real.exp (-(Real.pi * ξ)) * (Real.pi ^ m * ξ ^ m)) := by
          field_simp [hpi_ne]

private lemma preimage_neg_Ioi : Neg.neg ⁻¹' (Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext; simp

private lemma integrable_evenSinhKernel {m : ℕ} (hm : 1 ≤ m) :
    Integrable (evenSinhKernel m) := by
  have hIoi : IntegrableOn (evenSinhKernel m) (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (integrableOn_evenSinhKernel_Ioc hm).union (integrableOn_evenSinhKernel_Ioi_one hm)
  have hIio : IntegrableOn (evenSinhKernel m) (Iio (0 : ℝ)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) (f := evenSinhKernel m)
    rw [preimage_neg_Ioi] at hmp
    exact (hmp.mpr hIoi).congr_fun (fun ξ _ ↦ evenSinhKernel_neg m ξ) measurableSet_Iio
  rw [← integrableOn_univ]
  exact (hIio.union hIoi).congr_set_ae ae_eq_univ_Iio_union_Ioi_zero'.symm

private lemma integral_evenSinhKernel {m : ℕ} (hm : 1 ≤ m) :
    ∫ ξ : ℝ, evenSinhKernel m ξ =
      4 * Real.Gamma (m + 1) / Real.pi ^ (m + 1) *
        (1 - (2 : ℝ)⁻¹ ^ (m + 1)) * (riemannZeta (m + 1)).re := by
  have hp : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hval_Ioi : ∫ ξ in Ioi (0 : ℝ), evenSinhKernel m ξ =
      2 * Real.Gamma (m + 1) / Real.pi ^ (m + 1) *
        (1 - (2 : ℝ)⁻¹ ^ (m + 1)) * (riemannZeta (m + 1)).re := by
    have hdw := integral_rpow_div_sinh_Ioi Real.pi_pos hp
    have heq : ∫ ξ in Ioi (0 : ℝ), evenSinhKernel m ξ =
        ∫ ξ in Ioi (0 : ℝ), ξ ^ (((m + 1 : ℕ) : ℝ) - 1) / Real.sinh (Real.pi * ξ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
      dsimp [evenSinhKernel]; rw [abs_of_pos hξ, hsub, Real.rpow_natCast]
    rw [heq, hdw, ← Real.rpow_natCast Real.pi (m + 1), ← Real.rpow_natCast (2 : ℝ)⁻¹ (m + 1)]
    push_cast; rfl
  have hval_Iio : ∫ ξ in Iio (0 : ℝ), evenSinhKernel m ξ =
      2 * Real.Gamma (m + 1) / Real.pi ^ (m + 1) *
        (1 - (2 : ℝ)⁻¹ ^ (m + 1)) * (riemannZeta (m + 1)).re := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (evenSinhKernel m) (Ioi (0 : ℝ))
    rw [preimage_neg_Ioi] at hmp
    have heven : ∫ ξ in Iio (0 : ℝ), evenSinhKernel m (-ξ) =
        ∫ ξ in Iio (0 : ℝ), evenSinhKernel m ξ :=
      setIntegral_congr_fun measurableSet_Iio fun ξ _ ↦ evenSinhKernel_neg m ξ
    rw [← heven, hmp, hval_Ioi]
  have hint := integrable_evenSinhKernel hm
  rw [← setIntegral_univ, ← setIntegral_congr_set ae_eq_univ_Iio_union_Ioi_zero',
    setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr (le_of_lt hx1) hx2)
      measurableSet_Ioi hint.integrableOn hint.integrableOn, hval_Iio, hval_Ioi]
  ring

private lemma norm_sq_unitaryFourierTransform_iteratedDeriv_ae {n : ℕ} (hn : 1 ≤ n) :
    (fun ξ : ℝ ↦ ‖unitaryFourierTransform (iteratedDeriv n stdGompertz) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ (1 / 2 : ℝ) * evenSinhKernel (2 * n - 1) ξ := by
  have hne0 : ∀ᶠ ξ : ℝ in ae volume, ξ ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [hne0] with ξ hξ
  rw [unitaryFourierTransform_iteratedDeriv_stdGompertz hn ξ, norm_mul, norm_div, norm_pow,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, ← pow_mul,
    Real.sq_sqrt (by positivity), normSq_complexGamma_one_add_mul_I hξ]
  have hexp_eq : (n - 1) * 2 + 1 = 2 * n - 1 := by omega
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hsinh : Real.sinh (Real.pi * (-ξ)) = -Real.sinh (Real.pi * ξ) := by
      rw [mul_neg, Real.sinh_neg]
    dsimp [evenSinhKernel]; rw [abs_of_neg hneg, hsinh, ← hexp_eq, pow_succ]
    field_simp [Real.pi_ne_zero, hneg.ne]
  · dsimp [evenSinhKernel]; rw [abs_of_pos hpos, ← hexp_eq, pow_succ]
    field_simp [Real.pi_ne_zero, hpos.ne']

/-- Bernoulli-number formula for the `L²` norm squared of the `n`-th derivative (`1 ≤ n`) of
`stdGompertz` (Section 3.3, Eq. `(4b)` of `arXiv:2307.01867`):
`∫ t, (x^{(n)}(t))^2 dt = (-1)^n B_{2n} (1 - 2^{2n}) / (2n)`. -/
theorem integral_sq_iteratedDeriv_stdGompertz {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, (iteratedDeriv n stdGompertz t) ^ 2 =
      (-1 : ℝ) ^ n * ((bernoulli (2 * n) : ℝ) * (1 - (2 : ℝ) ^ (2 * n))) / (2 * n) := by
  have h1 : Integrable (iteratedDeriv n stdGompertz) := integrable_iteratedDeriv_stdGompertz hn
  have h2 : MemLp (iteratedDeriv n stdGompertz) 2 volume := memLp_iteratedDeriv_stdGompertz hn
  let f : ℝ → ℂ := fun t ↦ Complex.ofReal (iteratedDeriv n stdGompertz t)
  have hf : Integrable f := h1.ofReal
  have hf₂ : MemLp f 2 volume := h2.ofReal
  have hpl := hf.integral_norm_sq_bochnerFourier_eq hf₂
  have hL : ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ t : ℝ, (iteratedDeriv n stdGompertz t) ^ 2 := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hR : ∫ ξ : ℝ, ‖bochnerFourier f ξ‖ ^ 2 =
      ∫ ξ : ℝ, ‖unitaryFourierTransform (iteratedDeriv n stdGompertz) ξ‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [f]; rw [unitaryFourierTransform_eq_bochnerFourier]
  rw [← hL, ← hpl, hR,
    integral_congr_ae (norm_sq_unitaryFourierTransform_iteratedDeriv_ae hn),
    integral_const_mul, integral_evenSinhKernel (by omega : 1 ≤ 2 * n - 1)]
  have h2n_eq : (2 * n - 1 : ℕ) + 1 = 2 * n := by omega
  have hcast_c : ((2 * n - 1 : ℕ) : ℂ) + 1 = ((2 * n : ℕ) : ℂ) := by exact_mod_cast h2n_eq
  rw [Real.Gamma_nat_eq_factorial, hcast_c, h2n_eq]
  have hz : (riemannZeta ((2 * n : ℕ) : ℂ)).re =
      (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
        (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ) := by
    have hzc := riemannZeta_two_mul_eq_bernoulli hn
    have harg : ((2 * n : ℕ) : ℂ) = 2 * (n : ℂ) := by push_cast; ring
    have hrhs : (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ (2 * n - 1) * (Real.pi : ℂ) ^ (2 * n) *
        (bernoulli (2 * n) : ℂ) / ((2 * n).factorial : ℂ) =
        (((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
          (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [harg, hzc, hrhs, Complex.ofReal_re]
  rw [hz]
  have hfac : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : 2 * n ≠ 0)).symm
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (2 * n - 1) = (2 : ℝ) ^ (2 * n) := by
    conv_rhs => rw [← h2n_eq, pow_succ']
  have hpi_ne : Real.pi ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) Real.pi_ne_zero
  have hfac_ne : ((2 * n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) two_ne_zero
  rw [hfac, inv_pow]
  calc (1 / 2 : ℝ) * (4 * ((2 * n - 1).factorial : ℝ) / Real.pi ^ (2 * n) *
          (1 - ((2 : ℝ) ^ (2 * n))⁻¹) *
          ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
            (bernoulli (2 * n) : ℝ) / (2 * (n : ℝ) * ((2 * n - 1).factorial : ℝ))))
      = (-1 : ℝ) ^ (n + 1) * (bernoulli (2 * n) : ℝ) *
          ((2 : ℝ) * (2 : ℝ) ^ (2 * n - 1) * (1 - ((2 : ℝ) ^ (2 * n))⁻¹)) / (2 * (n : ℝ)) := by
        field_simp [hpi_ne, hfac_ne, hn_ne]; ring
    _ = (-1 : ℝ) ^ (n + 1) * (bernoulli (2 * n) : ℝ) * ((2 : ℝ) ^ (2 * n) - 1) / (2 * (n : ℝ)) := by
        rw [hpow2, mul_sub, mul_one, mul_inv_cancel₀ h2_ne]
    _ = (-1 : ℝ) ^ n * ((bernoulli (2 * n) : ℝ) * (1 - (2 : ℝ) ^ (2 * n))) / (2 * (n : ℝ)) := by
        rw [pow_succ (-1 : ℝ)]; ring

/-- Absolute-value Bernoulli-number formula for the `L²` norm squared of
`iteratedDeriv n stdGompertz` (`1 ≤ n`; Section 3.3, Eq. `(4b)`):
`∫ t, (x^{(n)}(t))^2 dt = |B_{2n}| (2^{2n} - 1) / (2n)`. -/
theorem integral_sq_iteratedDeriv_stdGompertz_abs {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, (iteratedDeriv n stdGompertz t) ^ 2 =
      |(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1) / (2 * n) := by
  have hsq := integral_sq_iteratedDeriv_stdGompertz hn
  have hnonneg : 0 ≤ ∫ t : ℝ, (iteratedDeriv n stdGompertz t) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hsq] at hnonneg ⊢
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hprod_nonneg : 0 ≤ ((-1 : ℝ) ^ n * (bernoulli (2 * n) : ℝ)) * (1 - (2 : ℝ) ^ (2 * n)) := by
    have hmul := mul_nonneg hnonneg h2n_pos.le
    rw [div_mul_cancel₀ _ h2n_pos.ne'] at hmul
    linarith
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * n) := one_lt_pow₀ one_lt_two (by omega)
  have hsign_nonpos : (-1 : ℝ) ^ n * (bernoulli (2 * n) : ℝ) ≤ 0 := by nlinarith
  have habs_eq : |(bernoulli (2 * n) : ℝ)| = -((-1 : ℝ) ^ n * (bernoulli (2 * n) : ℝ)) := by
    calc |(bernoulli (2 * n) : ℝ)|
        = |(-1 : ℝ) ^ n| * |(bernoulli (2 * n) : ℝ)| := by
          rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = |(-1 : ℝ) ^ n * (bernoulli (2 * n) : ℝ)| := (abs_mul _ _).symm
      _ = -((-1 : ℝ) ^ n * (bernoulli (2 * n) : ℝ)) := abs_of_nonpos hsign_nonpos
  rw [habs_eq]; ring

/-! ### Normalized Higher-Order Gompertz Mother Wavelets `ψ_n` `(4c)`–`(4d)` and Admissibility -/

/-- The normalized `n`-th order Gompertz mother wavelet
`ψ_n(t) = (2n / (|B_{2n}| (2^{2n} - 1)))^{1/2} x^{(n)}(t)`
(Section 3.3, Eq. `(4c)` of `arXiv:2307.01867`). -/
def gompertzWaveletN (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 * n : ℝ) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1))) *
    iteratedDeriv n stdGompertz t

/-- Definitional unfolding of `gompertzWaveletN`. -/
@[simp]
theorem gompertzWaveletN_apply (n : ℕ) (t : ℝ) :
    gompertzWaveletN n t =
      Real.sqrt ((2 * n : ℝ) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1))) *
        iteratedDeriv n stdGompertz t :=
  rfl

/-- For `n = 2`, `gompertzWaveletN 2` coincides with the second-order Gompertz mother wavelet
`gompertzWavelet2` (Section 3.3, lines 291–292). -/
theorem gompertzWaveletN_two : gompertzWaveletN 2 = gompertzWavelet2 := by
  ext t
  rw [gompertzWaveletN_apply, gompertzWavelet2_apply, iteratedDeriv_two_stdGompertz]
  congr 1
  have hb4 : bernoulli 4 = -1 / 30 := bernoulli_table_values.2.2.2.1
  have hval : (2 * (2 : ℕ) : ℝ) / (|(bernoulli (2 * 2) : ℝ)| * ((2 : ℝ) ^ (2 * 2) - 1)) = 8 := by
    norm_num [hb4]
  rw [hval, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- `gompertzWaveletN n ∈ L¹(ℝ)` for all `n ≥ 1` (Section 3.3, line 267). -/
theorem integrable_gompertzWaveletN {n : ℕ} (hn : 1 ≤ n) : Integrable (gompertzWaveletN n) :=
  (integrable_iteratedDeriv_stdGompertz hn).const_mul _

/-- `gompertzWaveletN n ∈ L²(ℝ)` for all `n ≥ 1` (Section 3.3, line 298). -/
theorem memLp_gompertzWaveletN {n : ℕ} (hn : 1 ≤ n) : MemLp (gompertzWaveletN n) 2 volume :=
  (memLp_iteratedDeriv_stdGompertz hn).const_mul _

private lemma bernoulliNormDenom_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < |(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1) :=
  mul_pos (abs_bernoulli_two_mul_pos hn)
    (sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega)))

private lemma normFactorN_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (2 * (n : ℝ)) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1)) :=
  div_pos (mul_pos two_pos (Nat.cast_pos.mpr (by omega))) (bernoulliNormDenom_pos hn)

/-- Unit `L²` normalization of `gompertzWaveletN n`: `∫ t, (ψ_n(t))² dt = 1` for all `n ≥ 1`
(Section 3.3, line 298 of `arXiv:2307.01867`). -/
theorem integral_sq_gompertzWaveletN {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, (gompertzWaveletN n t) ^ 2 = 1 := by
  have hc_pos := normFactorN_pos hn
  have hden_ne := (bernoulliNormDenom_pos hn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun t : ℝ ↦ (gompertzWaveletN n t) ^ 2) = fun t : ℝ ↦
      ((2 * (n : ℝ)) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1))) *
        (iteratedDeriv n stdGompertz t) ^ 2 := by
    ext t; rw [gompertzWaveletN_apply, mul_pow, Real.sq_sqrt hc_pos.le]
  rw [heq, integral_const_mul, integral_sq_iteratedDeriv_stdGompertz_abs hn]
  field_simp [hden_ne, hn_ne]; exact div_self hden_ne

/-- Unitary Fourier transform of the `n`-th order Gompertz mother wavelet `ψ_n` (`1 ≤ n`;
Section 3.3, Eq. `(4d)` of `arXiv:2307.01867`):
`𝓕_u(ψ_n)(ξ) = (n / (|B_{2n}| (2^{2n} - 1) π))^{1/2} (iξ)^{n-1} Γ(1 + iξ)`. -/
theorem unitaryFourierTransform_gompertzWaveletN {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    unitaryFourierTransform (gompertzWaveletN n) ξ =
      Real.sqrt ((n : ℝ) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1) * Real.pi)) *
        (Complex.I * ξ) ^ (n - 1) * Complex.Gamma (1 + Complex.I * ξ) := by
  have hsmul : gompertzWaveletN n =
      (Real.sqrt ((2 * n : ℝ) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1)))) •
        iteratedDeriv n stdGompertz := rfl
  rw [hsmul, unitaryFourierTransform_const_smul,
    unitaryFourierTransform_iteratedDeriv_stdGompertz hn ξ]
  have hden_ne := (bernoulliNormDenom_pos hn).ne'
  have hsqrt_div :
      Real.sqrt ((2 * (n : ℝ)) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1))) /
        Real.sqrt (2 * Real.pi) =
      Real.sqrt ((n : ℝ) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1) * Real.pi)) := by
    rw [← Real.sqrt_div (normFactorN_pos hn).le]
    congr 1; field_simp [hden_ne, Real.pi_ne_zero]
  rw [← hsqrt_div, Complex.ofReal_div]; ring

private lemma admissibilityIntegrand_gompertzWaveletN_ae {n : ℕ} (hn : 2 ≤ n) :
    (fun ξ : ℝ ↦ |ξ|⁻¹ * ‖unitaryFourierTransform (gompertzWaveletN n) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ ((n : ℝ) / (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1))) *
        evenSinhKernel (2 * n - 2) ξ := by
  have hne0 : ∀ᶠ ξ : ℝ in ae volume, ξ ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  have hden_pos := bernoulliNormDenom_pos (by omega : 1 ≤ n)
  have hrad_nonneg : 0 ≤ (n : ℝ) /
      (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1) * Real.pi) := by positivity
  have hexp_eq : (n - 1) * 2 = 2 * n - 2 := by omega
  filter_upwards [hne0] with ξ hξ
  rw [unitaryFourierTransform_gompertzWaveletN (by omega : 1 ≤ n) ξ, norm_mul, norm_mul, norm_pow,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt hrad_nonneg, ← pow_mul, hexp_eq, normSq_complexGamma_one_add_mul_I hξ]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · have hsinh : Real.sinh (Real.pi * (-ξ)) = -Real.sinh (Real.pi * ξ) := by
      rw [mul_neg, Real.sinh_neg]
    dsimp [evenSinhKernel]; rw [abs_of_neg hneg, hsinh]
    field_simp [hden_pos.ne', Real.pi_ne_zero, hneg.ne]
  · dsimp [evenSinhKernel]; rw [abs_of_pos hpos]
    field_simp [hden_pos.ne', Real.pi_ne_zero, hpos.ne']

/-- The `n`-th order Gompertz mother wavelet `ψ_n` is an admissible mother wavelet for every `n ≥ 2`
(Section 3.3, lines 314–319 of `arXiv:2307.01867`). -/
theorem isAdmissibleWavelet_gompertzWaveletN {n : ℕ} (hn : 2 ≤ n) :
    IsAdmissibleWavelet (gompertzWaveletN n) := by
  refine ⟨integrable_gompertzWaveletN (by omega : 1 ≤ n), ?_⟩
  exact ((integrable_evenSinhKernel (by omega : 1 ≤ 2 * n - 2)).const_mul _).congr
    (admissibilityIntegrand_gompertzWaveletN_ae hn).symm

/-- Closed-form admissibility constant of `ψ_n` for `n ≥ 2` in terms of the Gamma function,
Bernoulli numbers, and the Riemann zeta function
(Section 3.3, line 318 of `arXiv:2307.01867`):
`C_{ψ_n} = n (2^{2n-1} - 1) Γ(2n - 1) / (|B_{2n}| (2^{2n} - 1) 2^{2n-4} π^{2n-2}) ζ(2n - 1)`. -/
theorem admissibilityConst_gompertzWaveletN {n : ℕ} (hn : 2 ≤ n) :
    admissibilityConst (gompertzWaveletN n) =
      (n : ℝ) * ((2 : ℝ) ^ (2 * n - 1) - 1) * Real.Gamma (2 * n - 1) /
        (|(bernoulli (2 * n) : ℝ)| * ((2 : ℝ) ^ (2 * n) - 1) *
          (2 : ℝ) ^ (2 * n - 4) * Real.pi ^ (2 * n - 2)) *
        (riemannZeta (2 * n - 1)).re := by
  rw [admissibilityConst_def, integral_congr_ae (admissibilityIntegrand_gompertzWaveletN_ae hn),
    integral_const_mul, integral_evenSinhKernel (by omega : 1 ≤ 2 * n - 2)]
  have h2n1_nat : (2 * n - 2 : ℕ) + 1 = 2 * n - 1 := by omega
  have hcast_2n1 : ((2 * n - 2 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) - 1 := by
    have hnat : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
    rw [← hnat]; exact_mod_cast h2n1_nat
  have hcast_2n1_c : ((2 * n - 2 : ℕ) : ℂ) + 1 = 2 * (n : ℂ) - 1 := by exact_mod_cast hcast_2n1
  simp only [hcast_2n1, hcast_2n1_c]
  have hpi_pow : Real.pi ^ ((2 * n - 2) + 1) = Real.pi ^ (2 * n - 2) * Real.pi := pow_succ _ _
  have hpow2_rel : (2 : ℝ) ^ (2 * n - 1) = (2 : ℝ) ^ (2 * n - 4) * 8 := by
    have hsplit : 2 * n - 1 = (2 * n - 4) + 3 := by omega
    rw [hsplit, pow_add]; norm_num
  have h2_pow : (2 : ℝ)⁻¹ ^ ((2 * n - 2) + 1) = ((2 : ℝ) ^ (2 * n - 4) * 8)⁻¹ := by
    rw [h2n1_nat, inv_pow, hpow2_rel]
  rw [hpi_pow, h2_pow]
  have hden_ne := (bernoulliNormDenom_pos (by omega : 1 ≤ n)).ne'
  have h2_ne : (2 : ℝ) ^ (2 * n - 4) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpi_ne : Real.pi ^ (2 * n - 2) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  rw [hpow2_rel]; field_simp [hden_ne, h2_ne, hpi_ne, Real.pi_ne_zero]; ring

end Papers.arxiv_2307_01867
