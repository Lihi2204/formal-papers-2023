module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rima Alaifari, Francesca Bartolucci,
   Matthias Wellershoff, "Uncovering the limits of uniqueness in sampled Gabor phase retrieval:
   A dense set of counterexamples in $L^2(\mathbb{R})$", arXiv:2307.03940 (v1),
   https://arxiv.org/abs/2307.03940, DOI: https://doi.org/10.1109/SampTA59647.2023.10301382.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03940.Density

/-!
# Hermite Functions and Explicit Perturbed Counterexamples (Example 3.4)

This module formalizes Example 3.4 (`final.tex:387--413`) of Alaifari, Bartolucci, and
Wellershoff (`arXiv:2307.03940v1`): the `n`-th $L^2$-normalized Hermite function $H_n$ with
$\mathcal{B} H_n = e_n$, its explicit Gabor transform $\mathcal{G} H_n(x, \omega)$, the
perturbed signal $g^+_\delta = \mathcal{B}^{-1}(\mathcal{B} H_n \cdot H^+_\delta)$ lying in
$\mathfrak{C}(\mathbb{R} \times a \mathbb{Z})$, its Gabor product formula, and the benchmark
instance $(n, a, \delta) = (5, 1/4, \frac{1}{50}\exp(-10\pi))$ illustrated in Figure 1.

## Main declarations

* `hermiteSignal`, `bargmannTransform_hermiteSignal`, `coeFn_hermiteSignal`: the `n`-th
  $L^2$-normalized Hermite function $H_n$ characterized by $\mathcal{B} H_n = e_n$.
* `gaborTransform_hermiteSignal`: explicit formula for $\mathcal{G} H_n(x, \omega)$.
* `hermitePerturbedSignal`, `hermitePerturbedSignal_mem_counterexampleSet`,
  `gaborTransform_hermitePerturbedSignal`: perturbed Hermite counterexamples $g^+_\delta$.
* `hermiteFivePerturbed_mem_counterexampleSet`: concrete instance at $n = 5$, $a = 1/4$,
  $\delta = \frac{1}{50}\exp(-10\pi)$ (`\label{fig:counterexample}`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Complex

namespace Papers.arxiv_2307_03940

/-! ### Example 3.4: Hermite Functions and Perturbed Hermite Counterexamples -/

/-- The `n`-th `L²`-normalized Hermite function `H_n ∈ L²(ℝ)` characterized by
`\mathcal{B} H_n = e_n` (`Example 3.4`, `final.tex:388--391` of `arXiv:2307.03940v1`). -/
def hermiteSignal (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  bargmannTransform.symm (Complex.fockMonomial Real.pi n)

/-- Definitional unfolding of `hermiteSignal`. -/
theorem hermiteSignal_def (n : ℕ) :
    hermiteSignal n = bargmannTransform.symm (Complex.fockMonomial Real.pi n) := by rfl

/-- Bargmann transform of the `n`-th Hermite function (`final.tex:390` of `arXiv:2307.03940v1`):
`\mathcal{B} H_n(z) = (\pi^n / n!)^{1/2} z^n`. -/
theorem bargmannTransform_hermiteSignal (n : ℕ) (z : ℂ) :
    bargmannTransform (hermiteSignal n) z =
      ((Real.sqrt (Real.pi ^ n / Nat.factorial n) : ℝ) : ℂ) * z ^ n := by
  rw [hermiteSignal_def, bargmannTransform.apply_symm_apply, Complex.fockMonomial_apply]

/-- Almost-everywhere time-domain formula for `hermiteSignal n` in terms of
`Complex.scaledHermiteFunction` (`Example 3.4` of `arXiv:2307.03940v1`). -/
theorem coeFn_hermiteSignal (n : ℕ) :
    (⇑(hermiteSignal n) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((Real.pi ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        Complex.scaledHermiteFunction n (Real.sqrt Real.pi * t) := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let f₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    (Gabor.dilateLp (Real.sqrt Real.pi) hs_pos).symm (Complex.scaledHermiteHilbertBasis n)
  have hf₀_eq : hermiteSignal n = f₀ := by
    apply bargmannTransform.injective
    rw [hermiteSignal_def, bargmannTransform.apply_symm_apply]
    ext z
    rw [Complex.fockMonomial_apply, bargmannTransform_def, Gabor.bargmannTransformPi_apply]
    have hdil : ∫ t : ℝ, (f₀ : ℝ → ℂ) t *
          Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
            (Real.pi / 2 : ℂ) * z ^ 2) =
        ∫ x : ℝ, (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) x *
          (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
            Complex.exp (2 * (x : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) - (x : ℂ) ^ 2 -
              ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2)) := by
      have hae : ∫ t : ℝ, (f₀ : ℝ → ℂ) t *
            Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
              (Real.pi / 2 : ℂ) * z ^ 2) =
          ∫ t : ℝ, ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
            (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) (Real.sqrt Real.pi * t) *
            Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
              (Real.pi / 2 : ℂ) * z ^ 2) := by
        refine integral_congr_ae ?_
        have hcoe : (⇑f₀ : ℝ → ℂ) =ᵐ[volume]
            Gabor.dilateFun (Real.sqrt Real.pi)⁻¹ (Complex.scaledHermiteHilbertBasis n) := by
          dsimp only [f₀]
          rw [Gabor.dilateLp_symm]
          exact Gabor.coeFn_dilateLp (inv_pos.mpr hs_pos) _
        filter_upwards [hcoe] with t ht
        rw [ht, Gabor.dilateFun_apply, Real.sqrt_inv, Complex.ofReal_inv, inv_inv,
          div_inv_eq_mul, mul_comm t]
      rw [hae]
      have hcov := Measure.integral_comp_mul_left
        (fun x : ℝ ↦ (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) x *
          (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
            Complex.exp (2 * (x : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) - (x : ℂ) ^ 2 -
              ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2))) (Real.sqrt Real.pi)
      rw [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul, Complex.ofReal_inv] at hcov
      have hmul := congrArg (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * w) hcov
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'),
        one_mul] at hmul
      rw [← hmul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      have hsq_pi : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
      have hexp : 2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) -
          ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 - ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2 =
          2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2 := by
        push_cast
        linear_combination (2 * (t : ℂ) * z - (t : ℂ) ^ 2 - z ^ 2 / 2) * hsq_pi
      have hcancel : (Real.sqrt Real.pi : ℂ) * ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) =
          ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) := by
        have hne : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
          (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
        congr 1
        rw [mul_inv_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
      rw [hexp]
      calc ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
            (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) (Real.sqrt Real.pi * t) *
            Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
              (Real.pi / 2 : ℂ) * z ^ 2)
          = ((Real.sqrt Real.pi : ℂ) * ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ)) *
              (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) (Real.sqrt Real.pi * t) *
              Complex.exp (2 * Real.pi * (t : ℂ) * z - Real.pi * (t : ℂ) ^ 2 -
                (Real.pi / 2 : ℂ) * z ^ 2) := by rw [hcancel]
        _ = _ := by ring
    rw [hdil]
    have hherm : ∫ x : ℝ, (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) x *
          Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x =
        ((Real.sqrt Real.pi : ℂ) * z) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := by
      have h1 : ∫ x : ℝ, (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) x *
            Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x =
          Complex.bargmannIntegral (Complex.scaledHermiteFunction n)
            ((Real.sqrt Real.pi : ℂ) * z) := by
        rw [Complex.bargmannIntegral_apply]
        exact integral_congr_ae ((Complex.coeFn_scaledHermiteHilbertBasis n).mono fun x hx ↦ by
          dsimp only; rw [hx])
      rw [h1, Complex.bargmannIntegral_scaledHermiteFunction]
    have hconst : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) =
        (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
      norm_cast
      rw [Real.div_rpow zero_le_two Real.pi_pos.le, div_eq_mul_inv]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    have hkern_eq : ∫ x : ℝ, (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) x *
          (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
            Complex.exp (2 * (x : ℂ) * ((Real.sqrt Real.pi : ℂ) * z) - (x : ℂ) ^ 2 -
              ((Real.sqrt Real.pi : ℂ) * z) ^ 2 / 2)) =
        (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          ((((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ))⁻¹) *
          ∫ x : ℝ, (Complex.scaledHermiteHilbertBasis n : ℝ → ℂ) x *
            Complex.bargmannKernel ((Real.sqrt Real.pi : ℂ) * z) x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.bargmannKernel_apply]
      have hc0 : (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [hc0]
    rw [hkern_eq, hherm]
    have hpref : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (Real.sqrt Real.pi))⁻¹ : ℂ) *
          ((((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ))⁻¹) = 1 := by
      rw [← mul_assoc, hconst, mul_inv_cancel₀
        (Complex.ofReal_ne_zero.mpr (by positivity))]
    rw [← mul_assoc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ), hpref, one_mul, mul_pow]
    have hsqrt_num : (Real.sqrt Real.pi : ℂ) ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi ^ n / Nat.factorial n) : ℝ) : ℂ) := by
      have hsqrt_numR : Real.sqrt Real.pi ^ n / Real.sqrt (n.factorial : ℝ) =
          Real.sqrt (Real.pi ^ n / Nat.factorial n) := by
        rw [Real.sqrt_div (by positivity)]
        congr 1
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul Real.pi_pos.le, mul_comm]
      exact_mod_cast hsqrt_numR
    rw [mul_div_right_comm, hsqrt_num]
  rw [hf₀_eq]
  dsimp only [f₀]
  rw [Gabor.dilateLp_symm]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero (inv_pos.mpr hs_pos).ne')
  filter_upwards [Gabor.coeFn_dilateLp (inv_pos.mpr hs_pos) (Complex.scaledHermiteHilbertBasis n),
    hqmp.ae_eq_comp (Complex.coeFn_scaledHermiteHilbertBasis n)] with t h1 h2
  simp only [Function.comp_apply, smul_eq_mul, inv_inv] at h2
  rw [h1, Gabor.dilateFun_apply, Real.sqrt_inv, Complex.ofReal_inv, inv_inv,
    div_inv_eq_mul, mul_comm t, h2]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]
  norm_num

/-- Gabor transform formula for the `n`-th Hermite function (`final.tex:395` of
`arXiv:2307.03940v1`):
`\mathcal{G} H_n(x,\omega) = (\pi^n/n!)^{1/2} e^{-\pi i x\omega}(x-i\omega)^n`
`\cdot e^{-\frac{\pi}{2}(x^2+\omega^2)}`. -/
theorem gaborTransform_hermiteSignal (n : ℕ) (x ω : ℝ) :
    gaborTransform (hermiteSignal n) x ω =
      ((Real.sqrt (Real.pi ^ n / Nat.factorial n) : ℝ) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) *
        ((x : ℂ) - (ω : ℂ) * Complex.I) ^ n *
        Complex.exp (-((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2))) := by
  have hrel := gabor_bargmann_relation (hermiteSignal n) x (-ω)
  rw [neg_neg] at hrel
  have hz : (x : ℂ) + ((-ω : ℝ) : ℂ) * Complex.I = (x : ℂ) - (ω : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, bargmannTransform_hermiteSignal] at hrel
  have hexp1 : Real.pi * Complex.I * (x : ℂ) * ((-ω : ℝ) : ℂ) =
      -Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) := by
    push_cast; ring
  have hexp2 : -((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + ((-ω : ℝ) : ℂ) ^ 2)) =
      -((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2)) := by
    push_cast; ring
  rw [hrel, hexp1, hexp2]
  ring

/-- Perturbed Hermite signal `g^+_δ = \mathcal{B}^{-1}(\mathcal{B} H_n \cdot H^+_δ)`
(`Example 3.4`, `final.tex:397` of `arXiv:2307.03940v1`). -/
def hermitePerturbedSignal (n : ℕ) (a δ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  polyPerturbedSignal
    (Polynomial.C ((Real.sqrt (Real.pi ^ n / Nat.factorial n) : ℝ) : ℂ) * Polynomial.X ^ n)
    0 a δ (0, 0) true

/-- Definitional unfolding of `hermitePerturbedSignal`. -/
theorem hermitePerturbedSignal_def (n : ℕ) (a δ : ℝ) :
    hermitePerturbedSignal n a δ =
      polyPerturbedSignal
        (Polynomial.C ((Real.sqrt (Real.pi ^ n / Nat.factorial n) : ℝ) : ℂ) * Polynomial.X ^ n)
        0 a δ (0, 0) true := by rfl

/-- For `a > 0` and `δ ≠ 0`, `hermitePerturbedSignal n a δ` is a counterexample on
`parallelLinesSet 0 a (0, 0)` (`Example 3.4` of `arXiv:2307.03940v1`). -/
theorem hermitePerturbedSignal_mem_counterexampleSet (n : ℕ) {a δ : ℝ} (ha : 0 < a) (hδ : δ ≠ 0) :
    hermitePerturbedSignal n a δ ∈ counterexampleSet (parallelLinesSet 0 a (0, 0)) := by
  let P : Polynomial ℂ :=
    Polynomial.C ((Real.sqrt (Real.pi ^ n / Nat.factorial n) : ℝ) : ℂ) * Polynomial.X ^ n
  have hP : P ≠ 0 := by
    dsimp only [P]
    exact mul_ne_zero
      (Polynomial.C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))
      (pow_ne_zero n Polynomial.X_ne_zero)
  rw [hermitePerturbedSignal_def, mem_counterexampleSet_iff]
  exact ⟨polyPerturbedSignal P 0 a δ (0, 0) false,
    fun p hp ↦ norm_gaborTransform_polyPerturbedSignal_eq P ha (0, 0) hp,
    not_phaseEquiv_polyPerturbedSignal hP ha hδ (0, 0)⟩

/-- Spectrogram/Gabor formula for `hermitePerturbedSignal` (`final.tex:399` of
`arXiv:2307.03940v1`):
`\mathcal{G} g^+_δ(x, \omega) = \mathcal{G} H_n(x, \omega) \cdot H^+_δ(x - i \omega)`. -/
theorem gaborTransform_hermitePerturbedSignal (n : ℕ) (a δ x ω : ℝ) :
    gaborTransform (hermitePerturbedSignal n a δ) x ω =
      gaborTransform (hermiteSignal n) x ω *
        fockMultiplier a δ true ((x : ℂ) - (ω : ℂ) * Complex.I) := by
  have hrel := gabor_bargmann_relation (hermitePerturbedSignal n a δ) x (-ω)
  rw [neg_neg] at hrel
  have hz : (x : ℂ) + ((-ω : ℝ) : ℂ) * Complex.I = (x : ℂ) - (ω : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, hermitePerturbedSignal_def, bargmannTransform_polyPerturbedSignal,
    polyFockPerturb_apply, rotatedFockMultiplier_zero] at hrel
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hrel
  rw [hermitePerturbedSignal_def, hrel, gaborTransform_hermiteSignal]
  have hexp1 : Real.pi * Complex.I * (x : ℂ) * ((-ω : ℝ) : ℂ) =
      -Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) := by
    push_cast; ring
  have hexp2 : -((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + ((-ω : ℝ) : ℂ) ^ 2)) =
      -((Real.pi / 2 : ℂ) * ((x : ℂ) ^ 2 + (ω : ℂ) ^ 2)) := by
    push_cast; ring
  rw [hexp1, hexp2]
  ring

/-- Concrete instantiation of Example 3.4 (`\label{fig:counterexample}`, `final.tex:401`) for
`n = 5`, `a = 1 / 4`, and `δ = (1 / 50) * Real.exp (-10 * Real.pi)`. -/
theorem hermiteFivePerturbed_mem_counterexampleSet :
    hermitePerturbedSignal 5 (1 / 4) ((1 / 50) * Real.exp (-10 * Real.pi)) ∈
      counterexampleSet (parallelLinesSet 0 (1 / 4) (0, 0)) :=
  hermitePerturbedSignal_mem_counterexampleSet 5 (by norm_num) (by positivity)

end Papers.arxiv_2307_03940
