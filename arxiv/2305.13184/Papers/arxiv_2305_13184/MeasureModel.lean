module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Matrix-element probability measure for the non-Hermitian beta-ensemble

This module constructs the exact joint probability measure of the diagonal entries
`a : Fin (m + 1) → ℂ` and subdiagonal entries `b : Fin m → ℂ` of the `(m + 1) × (m + 1)` complex
tridiagonal random matrix `T` of Mezzadri and Taylor, computes its exact joint Lebesgue density
and polar-coordinate integral formula, matching `Z_β` in Eq. (4.1) of `betaEnsembles_revised.tex`
(and recording the historical comparison with the v1 `Z_β` formula).

## Main declarations

* `Papers.«arxiv-2305.13184».stdComplexGaussian_eq_withDensity` — Lebesgue density
  `(2π)⁻¹ exp(-|z|²/2)` on `ℂ` for `ProbabilityTheory.stdComplexGaussian`.
* `Papers.«arxiv-2305.13184».complexChiMeasure`,
  `Papers.«arxiv-2305.13184».complexChiMeasure_eq_withDensity` — circular chi entry law with
  `χ_α` modulus and independent `U(0, 2π)` phase, and its Lebesgue density on `ℂ`.
* `Papers.«arxiv-2305.13184».lintegral_complex_eq_polar`,
  `Papers.«arxiv-2305.13184».lintegral_pi_complex_eq_polar` — polar-coordinate `∫⁻`
  change-of-variables formulas over `(0, ∞) × (0, 2π]` on `ℂ` and `Fin m → ℂ`.
* `Papers.«arxiv-2305.13184».tridiagBetaSubdiagMeasure`,
  `Papers.«arxiv-2305.13184».tridiagBetaMeasure`,
  `Papers.«arxiv-2305.13184».isProbabilityMeasure_tridiagBetaMeasure` — the joint probability
  measure on `(Fin (m + 1) → ℂ) × (Fin m → ℂ)` using `ProbabilityTheory.stdComplexVecMeasure`.
* `Papers.«arxiv-2305.13184».tridiagNormConst`, `Papers.«arxiv-2305.13184».tridiagLebesgueDensity`,
  `Papers.«arxiv-2305.13184».tridiagBetaMeasure_eq_withDensity`,
  `Papers.«arxiv-2305.13184».lintegral_tridiagBetaMeasure_eq_polar` — normalization constant, joint
  Lebesgue density, and polar-coordinate integral formula.
* `Papers.«arxiv-2305.13184».paperNormConst`,
  `Papers.«arxiv-2305.13184».tridiagNormConst_eq_paperNormConst_mul`,
  `Papers.«arxiv-2305.13184».paperLebesgueDensity`,
  `Papers.«arxiv-2305.13184».lintegral_paperDensity_eq`,
  `Papers.«arxiv-2305.13184».lintegral_paperDensity_ne_one` — historical comparison with the v1
  formula for `Z_β` (`(2π)^{3n/2 - 1}`), which was corrected to `(2π)^{2n - 1}` in
  `betaEnsembles_revised.tex` Eq. (4.1).

## Source correspondence

Formalizes Eqs. (1.3a)–(1.3c) (Section 1) and Eq. (4.1) (Section 4) of
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble"
(`arXiv:2305.13184v2`, `betaEnsembles_revised.tex`).
-/

public section

noncomputable section


namespace Papers.arxiv_2305_13184

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

open Matrix

/-! ### Complex Gaussian and circular chi entry measures -/

/-- The standard complex normal measure `ProbabilityTheory.stdComplexGaussian` has Lebesgue density
`(2π)⁻¹ exp(-‖z‖² / 2)` on `ℂ`. -/
theorem stdComplexGaussian_eq_withDensity :
    ProbabilityTheory.stdComplexGaussian =
      volume.withDensity fun z : ℂ ↦
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / 2))) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hmap : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) = ⇑Complex.measurableEquivRealProd.symm := by
    funext p
    exact Complex.ext rfl rfl
  have hm_prod : Measurable fun p : ℝ × ℝ ↦ gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 :=
    (measurable_gaussianPDF 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have hm_rhs : Measurable fun z : ℂ ↦
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / 2))) := by
    fun_prop
  rw [ProbabilityTheory.stdComplexGaussian_def, hmap,
    lintegral_map hg Complex.measurableEquivRealProd.symm.measurable,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    ← Measure.volume_eq_prod]
  have hcomp_lhs :
      (∫⁻ a : ℝ × ℝ, g (Complex.measurableEquivRealProd.symm a)
          ∂volume.withDensity fun z ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) =
        ∫⁻ a : ℝ × ℝ,
          (fun z : ℂ ↦ (gaussianPDF 0 1 z.re * gaussianPDF 0 1 z.im) * g z)
            (Complex.measurableEquivRealProd.symm a) ∂volume := by
    change (∫⁻ a : ℝ × ℝ, (g ∘ ⇑Complex.measurableEquivRealProd.symm) a
        ∂volume.withDensity fun z ↦ gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hm_prod
      (hg.comp Complex.measurableEquivRealProd.symm.measurable)]
    refine lintegral_congr fun a ↦ ?_
    simp
  rw [hcomp_lhs, Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z : ℂ ↦ (gaussianPDF 0 1 z.re * gaussianPDF 0 1 z.im) * g z),
    lintegral_withDensity_eq_lintegral_mul _ hm_rhs hg]
  refine lintegral_congr fun z ↦ ?_
  congr 1
  simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsqrt : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-(z.re ^ 2) / 2) * Real.exp (-(z.im ^ 2) / 2) =
      Real.exp (-(‖z‖ ^ 2 / 2)) := by
    rw [← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]
    congr 1
    ring
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-(z.re ^ 2) / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(z.im ^ 2) / 2))
      = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
          (Real.exp (-(z.re ^ 2) / 2) * Real.exp (-(z.im ^ 2) / 2)) := by ring
    _ = (2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / 2)) := by rw [hsqrt, hexp]

/-- The complex circular chi entry measure of degree `α`, defined as the pushforward of
`(chiMeasure α 1).prod (uniformMeasure 0 (2π))` along `(r, θ) ↦ r * exp(i θ)`. -/
def complexChiMeasure (α : ℝ) : Measure ℂ :=
  ((TauCeti.Probability.chiMeasure α 1).prod
    (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))).map
    fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))

/-- For `0 ≤ α`, `complexChiMeasure α` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_complexChiMeasure {α : ℝ} (hα : 0 ≤ α) :
    IsProbabilityMeasure (complexChiMeasure α) := by
  have hchi : IsProbabilityMeasure (TauCeti.Probability.chiMeasure α 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hα zero_lt_one
  have hunif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-! ### Polar-coordinate integration on `ℂ` and `Fin m → ℂ` -/

/-- Shifting a `2π`-periodic `ℝ≥0∞`-valued Lebesgue integral from `(-π, π)` to `(0, 2π]`. -/
private theorem setLIntegral_Ioo_neg_pi_pi_eq_Ioc (f : ℝ → ℝ≥0∞)
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, f θ ∂volume =
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), f θ ∂volume := by
  have hioc : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    ring_nf
  have hioc0 : Set.Ioc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (0 + 2 * Real.pi) := by
    rw [zero_add]
  have hinv : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * Real.pi)) ℝ volume :=
    ⟨fun c s _ ↦ measure_preimage_add _ _ _⟩
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, hioc, hioc0]
  exact (isAddFundamentalDomain_Ioc Real.two_pi_pos (-Real.pi)).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos 0) f hf.map_vadd_zmultiples

/-- Polar-coordinate lower integral on `ℂ` parameterized over `(0, ∞) × (0, 2π]`. -/
theorem lintegral_complex_eq_polar (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z : ℂ, g z ∂volume =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal r * g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∂volume ∂volume := by
  rw [← Complex.lintegral_comp_polarCoord_symm g, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hfun : ∀ θ : ℝ,
        ENNReal.ofReal r • g (Complex.polarCoord.symm (r, θ)) =
          ENNReal.ofReal r * g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      intro θ
      rw [smul_eq_mul, Complex.polarCoord_symm_apply]
      congr 2
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
    simp_rw [hfun]
    refine setLIntegral_Ioo_neg_pi_pi_eq_Ioc _ fun θ ↦ ?_
    congr 2
    rw [Complex.ofReal_add, mul_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_periodic]
  · have hm : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) := by
      simp_rw [smul_eq_mul, Complex.polarCoord_symm_apply]
      fun_prop
    exact hm.aemeasurable

/-- Shifting a coordinatewise `2π`-periodic `ℝ≥0∞`-valued integral on `Fin m → ℝ` from
`(-π, π)^m` to `(0, 2π]^m`. -/
private theorem setLIntegral_pi_Ioo_neg_pi_pi_eq_Ioc :
    ∀ {m : ℕ} (F : (Fin m → ℝ) → ℝ≥0∞), Measurable F →
      (∀ (j : Fin m) (θ : Fin m → ℝ),
        F (Function.update θ j (θ j + 2 * Real.pi)) = F θ) →
      ∫⁻ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioo (-Real.pi) Real.pi), F θ ∂volume =
        ∫⁻ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), F θ ∂volume
  | 0, F, _, _ => by
    have hs1 : Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioo (-Real.pi) Real.pi) = Set.univ := by
      ext x; simp
    have hs2 : Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)) = Set.univ := by
      ext x; simp
    rw [hs1, hs2]
  | m + 1, F, hF, hper => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hpre (S : Set ℝ) :
        e ⁻¹' (Set.pi Set.univ fun _ : Fin (m + 1) ↦ S) =
          S ×ˢ (Set.pi Set.univ fun _ : Fin m ↦ S) := by
      ext ⟨t₀, t'⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod,
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ, e]
    have hsplit (S : Set ℝ) (hS : MeasurableSet S) :
        ∫⁻ θ in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ S), F θ ∂volume =
          ∫⁻ t₀ in S, ∫⁻ t' in Set.pi Set.univ (fun _ : Fin m ↦ S),
            F (Fin.cons t₀ t') ∂volume ∂volume := by
      rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding F
            (Set.pi Set.univ fun _ : Fin (m + 1) ↦ S),
        hpre S, Measure.volume_eq_prod, setLIntegral_prod]
      · refine setLIntegral_congr_fun hS fun t₀ _ ↦ ?_
        refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hS) fun t' _ ↦ ?_
        simp [e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      · exact (hF.comp e.measurable).aemeasurable
    rw [hsplit _ measurableSet_Ioo, hsplit _ measurableSet_Ioc]
    have hinner : ∀ t₀ : ℝ,
        ∫⁻ t' in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioo (-Real.pi) Real.pi),
          F (Fin.cons t₀ t') ∂volume =
          ∫⁻ t' in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
            F (Fin.cons t₀ t') ∂volume := by
      intro t₀
      refine setLIntegral_pi_Ioo_neg_pi_pi_eq_Ioc (fun t' ↦ F (Fin.cons t₀ t'))
        (hF.comp_finCons.comp measurable_prodMk_left) fun j t' ↦ ?_
      have hupd : Fin.cons t₀ (Function.update t' j (t' j + 2 * Real.pi)) =
          Function.update (Fin.cons t₀ t' : Fin (m + 1) → ℝ) j.succ
            ((Fin.cons t₀ t' : Fin (m + 1) → ℝ) j.succ + 2 * Real.pi) := by
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [(Fin.succ_ne_zero j).symm]
        · intro i
          by_cases hi : i = j
          · subst hi; simp
          · simp [Function.update_of_ne hi, Fin.succ_inj.ne.mpr hi]
      rw [hupd, hper]
    simp_rw [hinner]
    refine setLIntegral_Ioo_neg_pi_pi_eq_Ioc _ fun t₀ ↦ ?_
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun t' _ ↦ ?_
    have hupd0 : Fin.cons (t₀ + 2 * Real.pi) t' =
        Function.update (Fin.cons t₀ t' : Fin (m + 1) → ℝ) 0
          ((Fin.cons t₀ t' : Fin (m + 1) → ℝ) 0 + 2 * Real.pi) := by
      ext k
      refine Fin.cases ?_ ?_ k <;> simp
    rw [hupd0, hper]

/-- Polar-coordinate lower integral on `Fin m → ℂ` parameterized over
`(0, ∞)^m × (0, 2π]^m`. -/
theorem lintegral_pi_complex_eq_polar {m : ℕ} (g : (Fin m → ℂ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z : Fin m → ℂ, g z ∂volume =
      ∫⁻ r in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
        ∫⁻ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
          (∏ j : Fin m, ENNReal.ofReal (r j)) *
            g (fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) ∂volume ∂volume := by
  rw [← Complex.lintegral_comp_pi_polarCoord_symm g]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
  have hsymm_apply : ∀ (r θ : Fin m → ℝ) (j : Fin m), e.symm (r, θ) j = (r j, θ j) :=
    fun _ _ _ ↦ rfl
  have htarget :
      e.symm ⁻¹' (Set.pi Set.univ fun _ : Fin m ↦ Complex.polarCoord.target) =
        (Set.pi Set.univ fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) ×ˢ
          (Set.pi Set.univ fun _ : Fin m ↦ Set.Ioo (-Real.pi) Real.pi) := by
    ext ⟨r, θ⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Complex.polarCoord_target, Set.mem_prod,
      Set.mem_Ioi, Set.mem_Ioo, hsymm_apply, forall_and]
  have hsymm_eq : ∀ (r θ : Fin m → ℝ) (j : Fin m),
      Complex.polarCoord.symm (e.symm (r, θ) j) =
        (r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) := by
    intro r θ j
    rw [hsymm_apply, Complex.polarCoord_symm_apply]
    congr 1
    rw [mul_comm Complex.I (θ j : ℂ), Complex.exp_ofReal_mul_I]
  rw [← hmp.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
        (fun p : Fin m → ℝ × ℝ ↦
          (∏ j : Fin m, ENNReal.ofReal (p j).1) * g fun j ↦ Complex.polarCoord.symm (p j))
        (Set.pi Set.univ fun _ : Fin m ↦ Complex.polarCoord.target),
    htarget, Measure.volume_eq_prod, setLIntegral_prod]
  · refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun r _ ↦ ?_
    have hfun : ∀ θ : Fin m → ℝ,
        (∏ j : Fin m, ENNReal.ofReal (e.symm (r, θ) j).1) *
            g (fun j ↦ Complex.polarCoord.symm (e.symm (r, θ) j)) =
          (∏ j : Fin m, ENNReal.ofReal (r j)) *
            g (fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) := by
      intro θ
      refine congr_arg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun j _ ↦ rfl
      · exact congrArg g (funext (hsymm_eq r θ))
    simp_rw [hfun]
    refine setLIntegral_pi_Ioo_neg_pi_pi_eq_Ioc _ (by fun_prop) fun j θ ↦ ?_
    congr 2
    ext k
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, Complex.ofReal_add, mul_add]
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_periodic]
    · simp [Function.update_of_ne hk]
  · have hm : Measurable fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        (∏ j : Fin m, ENNReal.ofReal (e.symm q j).1) *
          g (fun j ↦ Complex.polarCoord.symm (e.symm q j)) := by
      simp_rw [hsymm_eq]
      fun_prop
    exact hm.aemeasurable

/-- For `0 < α`, `complexChiMeasure α` has Lebesgue density
`2^(1 - α / 2) / (2π Γ(α / 2)) * ‖z‖^(α - 2) * exp(-‖z‖² / 2)` on `ℂ`. -/
theorem complexChiMeasure_eq_withDensity {α : ℝ} (hα : 0 < α) :
    complexChiMeasure α =
      volume.withDensity fun z : ℂ ↦
        ENNReal.ofReal
          ((2 : ℝ) ^ (1 - α / 2) / (2 * Real.pi * Real.Gamma (α / 2)) *
            ‖z‖ ^ (α - 2) * Real.exp (-(‖z‖ ^ 2 / 2))) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hchi_prob : IsProbabilityMeasure (TauCeti.Probability.chiMeasure α 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hα.le zero_lt_one
  have hunif_prob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hmap_meas : Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
    fun_prop
  have hm_rho : Measurable fun z : ℂ ↦
      ENNReal.ofReal
        ((2 : ℝ) ^ (1 - α / 2) / (2 * Real.pi * Real.Gamma (α / 2)) *
          ‖z‖ ^ (α - 2) * Real.exp (-(‖z‖ ^ 2 / 2))) := by
    fun_prop
  rw [complexChiMeasure, lintegral_map hg hmap_meas,
    lintegral_prod (fun p : ℝ × ℝ ↦ g ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))))
      (hg.comp hmap_meas).aemeasurable]
  have hinner : ∀ r : ℝ,
      ∫⁻ θ : ℝ, g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) =
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∂volume := by
    intro r
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, lintegral_smul_measure, smul_eq_mul]
  simp_rw [hinner]
  rw [TauCeti.Probability.chiMeasure_eq_withDensity hα,
    lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_chiPDF α 1)]
  swap
  · refine Measurable.mul measurable_const ?_
    have hunc : Measurable (Function.uncurry
        fun (r : ℝ) (θ : ℝ) ↦ g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      hg.comp hmap_meas
    exact hunc.lintegral_prod_right
  have hlhs_ioi :
      ∫⁻ r : ℝ, TauCeti.Probability.chiPDF α 1 r *
          ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∂volume) ∂volume =
        ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          TauCeti.Probability.chiPDF α 1 r * (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∂volume ∂volume := by
    have hsplit : ∀ r : ℝ,
        TauCeti.Probability.chiPDF α 1 r *
            ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∂volume) =
          (Set.Ioi (0 : ℝ)).indicator
            (fun r ↦ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              TauCeti.Probability.chiPDF α 1 r * (ENNReal.ofReal (2 * Real.pi))⁻¹ *
                g ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∂volume) r := by
      intro r
      by_cases hr : 0 < r
      · rw [Set.indicator_of_mem hr, ← mul_assoc,
          ← lintegral_const_mul _ (by fun_prop)]
      · rw [Set.indicator_of_notMem hr,
          TauCeti.Probability.chiPDF_of_nonpos (le_of_not_gt hr), zero_mul]
    rw [lintegral_congr hsplit, lintegral_indicator measurableSet_Ioi]
  simp only [Pi.mul_apply]
  rw [hlhs_ioi, lintegral_withDensity_eq_lintegral_mul _ hm_rho hg,
    lintegral_complex_eq_polar _ (hm_rho.mul hg)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  have hrpos : 0 < r := hr
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  refine congr_arg₂ (· * ·) ?_ rfl
  rw [TauCeti.Probability.chiPDF_of_pos hα zero_lt_one hrpos,
    ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hrpos.le, hnorm]
  congr 1
  have hrpow : r * r ^ (α - 2) = r ^ (α - 1) := by
    nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  simp only [div_one]
  calc (2 : ℝ) ^ (1 - α / 2) / Real.Gamma (α / 2) * r ^ (α - 1) * Real.exp (-(r ^ 2) / 2) *
        (2 * Real.pi)⁻¹
      = (2 : ℝ) ^ (1 - α / 2) / (2 * Real.pi * Real.Gamma (α / 2)) *
          r ^ (α - 1) * Real.exp (-(r ^ 2 / 2)) := by
        rw [neg_div]
        ring
    _ = r * ((2 : ℝ) ^ (1 - α / 2) / (2 * Real.pi * Real.Gamma (α / 2)) *
          r ^ (α - 2) * Real.exp (-(r ^ 2 / 2))) := by
        rw [← hrpow]
        ring

/-! ### Joint matrix-element distribution and Lebesgue density -/

/-- The joint distribution of the `m` independent complex circular chi subdiagonal entries `b_j`
with degrees `β * (j + 1) / 2`. -/
def tridiagBetaSubdiagMeasure (β : ℝ) (m : ℕ) : Measure (Fin m → ℂ) :=
  Measure.pi fun j : Fin m ↦ complexChiMeasure (β * ((j.val + 1 : ℕ) : ℝ) / 2)

/-- For `0 ≤ β`, `tridiagBetaSubdiagMeasure β m` is a probability measure. -/
theorem isProbabilityMeasure_tridiagBetaSubdiagMeasure {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    IsProbabilityMeasure (tridiagBetaSubdiagMeasure β m) := by
  have hcoord : ∀ j : Fin m,
      IsProbabilityMeasure (complexChiMeasure (β * ((j.val + 1 : ℕ) : ℝ) / 2)) :=
    fun j ↦ isProbabilityMeasure_complexChiMeasure (by positivity)
  exact Measure.pi.instIsProbabilityMeasure _

/-- The joint probability measure of the matrix elements `(a, b)` of the `(m + 1) × (m + 1)`
complex tridiagonal random matrix `T` with parameter `β`, using the canonical complex normal
vector measure `ProbabilityTheory.stdComplexVecMeasure` on the diagonal. -/
def tridiagBetaMeasure (β : ℝ) (m : ℕ) : Measure ((Fin (m + 1) → ℂ) × (Fin m → ℂ)) :=
  (ProbabilityTheory.stdComplexVecMeasure (m + 1)).prod (tridiagBetaSubdiagMeasure β m)

/-- For `0 < β`, `tridiagBetaMeasure β m` is a probability measure. -/
theorem isProbabilityMeasure_tridiagBetaMeasure {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    IsProbabilityMeasure (tridiagBetaMeasure β m) := by
  have hsub : IsProbabilityMeasure (tridiagBetaSubdiagMeasure β m) :=
    isProbabilityMeasure_tridiagBetaSubdiagMeasure hβ.le m
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- The exact normalization constant `Z_β` for the `(m + 1) × (m + 1)` tridiagonal ensemble
(correcting the power of `2π` in eq. `jpdf_mat_el` from `3(m+1)/2 - 1` to `2m + 1`). -/
def tridiagNormConst (β : ℝ) (m : ℕ) : ℝ :=
  (2 * Real.pi) ^ (2 * m + 1) /
    (2 : ℝ) ^ ((m : ℝ) - ((m + 1 : ℝ) * (m : ℝ) * β / 8)) *
    ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4)

/-- Definitional formula for `tridiagNormConst β m`. -/
theorem tridiagNormConst_def (β : ℝ) (m : ℕ) :
    tridiagNormConst β m =
      (2 * Real.pi) ^ (2 * m + 1) /
        (2 : ℝ) ^ ((m : ℝ) - ((m + 1 : ℝ) * (m : ℝ) * β / 8)) *
        ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4) := by
  unfold tridiagNormConst
  rfl

/-- For `0 < β`, the normalization constant `tridiagNormConst β m` is strictly positive. -/
theorem tridiagNormConst_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) : 0 < tridiagNormConst β m := by
  rw [tridiagNormConst_def]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hprod : 0 < ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4) :=
    Finset.prod_pos fun k _ ↦ Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- The joint Lebesgue density of `tridiagBetaMeasure β m` on `(Fin (m + 1) → ℂ) × (Fin m → ℂ)`. -/
def tridiagLebesgueDensity (β : ℝ) (m : ℕ) (p : (Fin (m + 1) → ℂ) × (Fin m → ℂ)) : ℝ :=
  (tridiagNormConst β m)⁻¹ *
    (∏ j : Fin m, ‖p.2 j‖ ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 2)) *
    Real.exp (-(1 / 2 : ℝ) * ((∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) + ∑ j : Fin m, ‖p.2 j‖ ^ 2))

/-- Evaluative formula for `tridiagLebesgueDensity β m p`. -/
theorem tridiagLebesgueDensity_apply (β : ℝ) (m : ℕ)
    (p : (Fin (m + 1) → ℂ) × (Fin m → ℂ)) :
    tridiagLebesgueDensity β m p =
      (tridiagNormConst β m)⁻¹ *
        (∏ j : Fin m, ‖p.2 j‖ ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 2)) *
        Real.exp
          (-(1 / 2 : ℝ) * ((∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) + ∑ j : Fin m, ‖p.2 j‖ ^ 2)) := by
  unfold tridiagLebesgueDensity
  rfl

/-- Borel measurability of `tridiagLebesgueDensity β m`. -/
theorem measurable_tridiagLebesgueDensity (β : ℝ) (m : ℕ) :
    Measurable (tridiagLebesgueDensity β m) := by
  unfold tridiagLebesgueDensity
  fun_prop

private theorem sum_fin_val_add_one (m : ℕ) :
    ∑ j : Fin m, ((j.val + 1 : ℕ) : ℝ) = (m + 1 : ℝ) * (m : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- For `0 < β`, `tridiagBetaMeasure β m` is absolutely continuous with respect to Lebesgue measure
with exact density `tridiagLebesgueDensity β m`. -/
theorem tridiagBetaMeasure_eq_withDensity {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    tridiagBetaMeasure β m =
      volume.withDensity fun p ↦ ENNReal.ofReal (tridiagLebesgueDensity β m p) := by
  let f₁ : ℂ → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / 2)))
  let α : Fin m → ℝ := fun j ↦ β * ((j.val + 1 : ℕ) : ℝ) / 2
  let f₂ : Fin m → ℂ → ℝ≥0∞ := fun j z ↦
    ENNReal.ofReal ((2 : ℝ) ^ (1 - α j / 2) / (2 * Real.pi * Real.Gamma (α j / 2)) *
      ‖z‖ ^ (α j - 2) * Real.exp (-(‖z‖ ^ 2 / 2)))
  have hαpos : ∀ j : Fin m, 0 < α j := fun j ↦ by
    dsimp [α]; positivity
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : ∀ j : Fin m, Measurable (f₂ j) := fun j ↦ by fun_prop
  have hsf₁ : SigmaFinite ((volume : Measure ℂ).withDensity f₁) := by
    rw [← stdComplexGaussian_eq_withDensity]
    infer_instance
  have hsf₂ : ∀ j : Fin m, SigmaFinite ((volume : Measure ℂ).withDensity (f₂ j)) := by
    intro j
    rw [← complexChiMeasure_eq_withDensity (hαpos j)]
    have hprob := isProbabilityMeasure_complexChiMeasure (hαpos j).le
    infer_instance
  have hdiag :
      ProbabilityTheory.stdComplexVecMeasure (m + 1) =
        (volume : Measure (Fin (m + 1) → ℂ)).withDensity fun a ↦ ∏ j : Fin (m + 1), f₁ (a j) := by
    rw [ProbabilityTheory.stdComplexVecMeasure_def]
    simp_rw [stdComplexGaussian_eq_withDensity]
    rw [TauCeti.pi_withDensity (fun _ ↦ volume) (fun _ ↦ hf₁), ← volume_pi]
  have hsub :
      tridiagBetaSubdiagMeasure β m =
        (volume : Measure (Fin m → ℂ)).withDensity fun b ↦ ∏ j : Fin m, f₂ j (b j) := by
    rw [tridiagBetaSubdiagMeasure]
    have hpi_eq :
        (fun j : Fin m ↦ complexChiMeasure (β * ((j.val + 1 : ℕ) : ℝ) / 2)) =
          fun j : Fin m ↦ (volume : Measure ℂ).withDensity (f₂ j) :=
      funext fun j ↦ complexChiMeasure_eq_withDensity (hαpos j)
    rw [hpi_eq, TauCeti.pi_withDensity (fun _ ↦ volume) hf₂, ← volume_pi]
  have hm₁ : Measurable fun a : Fin (m + 1) → ℂ ↦ ∏ j : Fin (m + 1), f₁ (a j) :=
    Finset.measurable_prod _ fun j _ ↦ hf₁.comp (measurable_pi_apply j)
  have hm₂ : Measurable fun b : Fin m → ℂ ↦ ∏ j : Fin m, f₂ j (b j) :=
    Finset.measurable_prod _ fun j _ ↦ (hf₂ j).comp (measurable_pi_apply j)
  rw [tridiagBetaMeasure, hdiag, hsub, prod_withDensity hm₁ hm₂, ← Measure.volume_eq_prod]
  refine withDensity_congr_ae (.of_forall fun p ↦ ?_)
  have hnn₁ : ∀ j : Fin (m + 1),
      0 ≤ (2 * Real.pi)⁻¹ * Real.exp (-(‖p.1 j‖ ^ 2 / 2)) :=
    fun j ↦ by positivity
  have hnn₂ : ∀ j : Fin m,
      0 ≤ (2 : ℝ) ^ (1 - α j / 2) / (2 * Real.pi * Real.Gamma (α j / 2)) *
        ‖p.2 j‖ ^ (α j - 2) * Real.exp (-(‖p.2 j‖ ^ 2 / 2)) := by
    intro j
    have hΓ : 0 < Real.Gamma (α j / 2) := Real.Gamma_pos_of_pos (half_pos (hαpos j))
    have hrpow : 0 ≤ ‖p.2 j‖ ^ (α j - 2) := Real.rpow_nonneg (norm_nonneg _) _
    positivity
  have hprod₁ :
      ∏ j : Fin (m + 1), f₁ (p.1 j) =
        ENNReal.ofReal (∏ j : Fin (m + 1), (2 * Real.pi)⁻¹ * Real.exp (-(‖p.1 j‖ ^ 2 / 2))) :=
    (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hnn₁ j).symm
  have hprod₂ :
      ∏ j : Fin m, f₂ j (p.2 j) =
        ENNReal.ofReal (∏ j : Fin m,
          (2 : ℝ) ^ (1 - α j / 2) / (2 * Real.pi * Real.Gamma (α j / 2)) *
            ‖p.2 j‖ ^ (α j - 2) * Real.exp (-(‖p.2 j‖ ^ 2 / 2))) :=
    (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hnn₂ j).symm
  dsimp only
  rw [hprod₁, hprod₂, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ hnn₁ j)]
  congr 1
  have hdiag_real :
      ∏ j : Fin (m + 1), (2 * Real.pi)⁻¹ * Real.exp (-(‖p.1 j‖ ^ 2 / 2)) =
        (2 * Real.pi)⁻¹ ^ (m + 1) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub_real :
      ∏ j : Fin m,
          ((2 : ℝ) ^ (1 - α j / 2) / (2 * Real.pi * Real.Gamma (α j / 2)) *
            ‖p.2 j‖ ^ (α j - 2) * Real.exp (-(‖p.2 j‖ ^ 2 / 2))) =
        (∏ j : Fin m, (2 : ℝ) ^ (1 - α j / 2) / (2 * Real.pi * Real.Gamma (α j / 2))) *
          (∏ j : Fin m, ‖p.2 j‖ ^ (α j - 2)) *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, ‖p.2 j‖ ^ 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 1
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hconst_sub :
      ∏ j : Fin m, (2 : ℝ) ^ (1 - α j / 2) / (2 * Real.pi * Real.Gamma (α j / 2)) =
        (2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) /
          ((2 * Real.pi) ^ m * ∏ j : Fin m, Real.Gamma (β * ((j.val + 1 : ℕ) : ℝ) / 4)) := by
    rw [Finset.prod_div_distrib, ← Real.rpow_sum_of_pos zero_lt_two]
    have hexp_sum :
        ∑ j : Fin m, (1 - α j / 2) = (m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8 := by
      have hα_half : ∀ j : Fin m, α j / 2 = β / 4 * ((j.val + 1 : ℕ) : ℝ) := by
        intro j
        dsimp [α]
        ring
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hα_half, ← Finset.mul_sum, sum_fin_val_add_one]
      ring
    rw [hexp_sum]
    have hdenom :
        ∏ x : Fin m, (2 * Real.pi * Real.Gamma (α x / 2)) =
          (2 * Real.pi) ^ m * ∏ j : Fin m, Real.Gamma (β * ((j.val + 1 : ℕ) : ℝ) / 4) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [α]
      ring_nf
    rw [hdenom]
  rw [hdiag_real, hsub_real, hconst_sub, tridiagLebesgueDensity, tridiagNormConst]
  have hexp_tot :
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, ‖p.2 j‖ ^ 2) =
        Real.exp (-(1 / 2 : ℝ) *
          ((∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) + ∑ j : Fin m, ‖p.2 j‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpi_pow : (2 * Real.pi) ^ (2 * m + 1) = (2 * Real.pi) ^ (m + 1) * (2 * Real.pi) ^ m := by
    rw [← pow_add, show (m + 1) + m = 2 * m + 1 by omega]
  have hnorm_eq :
      (2 * Real.pi)⁻¹ ^ (m + 1) *
          ((2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) /
            ((2 * Real.pi) ^ m *
              ∏ j : Fin m, Real.Gamma (β * ((j.val + 1 : ℕ) : ℝ) / 4))) =
        ((2 * Real.pi) ^ (2 * m + 1) /
            (2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) *
            ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4))⁻¹ := by
    rw [inv_pow, hpi_pow, mul_inv, inv_div]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  calc ((2 * Real.pi)⁻¹ ^ (m + 1) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2)) *
        ((2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) /
            ((2 * Real.pi) ^ m * ∏ j : Fin m, Real.Gamma (β * ((j.val + 1 : ℕ) : ℝ) / 4)) *
          (∏ j : Fin m, ‖p.2 j‖ ^ (α j - 2)) *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, ‖p.2 j‖ ^ 2))
      = ((2 * Real.pi)⁻¹ ^ (m + 1) *
            ((2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) /
              ((2 * Real.pi) ^ m *
                ∏ j : Fin m, Real.Gamma (β * ((j.val + 1 : ℕ) : ℝ) / 4)))) *
          (∏ j : Fin m, ‖p.2 j‖ ^ (α j - 2)) *
          (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin m, ‖p.2 j‖ ^ 2)) := by ring
    _ = ((2 * Real.pi) ^ (2 * m + 1) /
            (2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) *
            ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4))⁻¹ *
          (∏ j : Fin m, ‖p.2 j‖ ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 2)) *
          Real.exp (-(1 / 2 : ℝ) *
            ((∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) + ∑ j : Fin m, ‖p.2 j‖ ^ 2)) := by
        rw [hnorm_eq, hexp_tot]

/-- Polar-coordinate integral form of `tridiagBetaMeasure β m`, matching eq. `jpdf_mat_el`
with exponent `β (j + 1) / 2 - 1` against `∏ j, d|b_j| dθ_j`. -/
theorem lintegral_tridiagBetaMeasure_eq_polar {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (g : ((Fin (m + 1) → ℂ) × (Fin m → ℂ)) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p, g p ∂tridiagBetaMeasure β m =
      ∫⁻ a : Fin (m + 1) → ℂ,
        ∫⁻ r in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          ∫⁻ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
            ENNReal.ofReal
              ((tridiagNormConst β m)⁻¹ *
                (∏ j : Fin m, r j ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 1)) *
                Real.exp (-(1 / 2 : ℝ) *
                  ((∑ j : Fin (m + 1), ‖a j‖ ^ 2) + ∑ j : Fin m, r j ^ 2))) *
              g (a, fun j ↦ (r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)))
            ∂volume ∂volume ∂volume := by
  have hm_enn : Measurable fun p : (Fin (m + 1) → ℂ) × (Fin m → ℂ) ↦
      ENNReal.ofReal (tridiagLebesgueDensity β m p) :=
    (measurable_tridiagLebesgueDensity β m).ennreal_ofReal
  rw [tridiagBetaMeasure_eq_withDensity hβ m, lintegral_withDensity_eq_lintegral_mul _ hm_enn hg,
    Measure.volume_eq_prod, lintegral_prod _ (hm_enn.mul hg).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  have hm_b : Measurable fun b : Fin m → ℂ ↦
      ENNReal.ofReal (tridiagLebesgueDensity β m (a, b)) * g (a, b) :=
    (hm_enn.comp measurable_prodMk_left).mul (hg.comp measurable_prodMk_left)
  simp only [Pi.mul_apply]
  rw [lintegral_pi_complex_eq_polar _ hm_b]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun r hr ↦ ?_
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun θ _ ↦ ?_
  have hrpos : ∀ j : Fin m, 0 < r j := fun j ↦ hr j (Set.mem_univ j)
  have hnorm : ∀ j : Fin m,
      ‖(r j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))‖ = r j := by
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos j),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [← mul_assoc, ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hrpos j).le,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ (hrpos j).le)]
  congr 2
  rw [tridiagLebesgueDensity_apply]
  simp only [hnorm]
  have hrpow :
      (∏ j : Fin m, r j) * (∏ j : Fin m, r j ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 2)) =
        ∏ j : Fin m, r j ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    nth_rw 1 [← Real.rpow_one (r j)]
    rw [← Real.rpow_add (hrpos j)]
    congr 1
    ring
  calc (∏ j : Fin m, r j) *
        ((tridiagNormConst β m)⁻¹ *
          (∏ j : Fin m, r j ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 2)) *
          Real.exp (-(1 / 2 : ℝ) * ((∑ j : Fin (m + 1), ‖a j‖ ^ 2) + ∑ j : Fin m, r j ^ 2)))
      = (tridiagNormConst β m)⁻¹ *
          ((∏ j : Fin m, r j) * (∏ j : Fin m, r j ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 2))) *
          Real.exp (-(1 / 2 : ℝ) * ((∑ j : Fin (m + 1), ‖a j‖ ^ 2) + ∑ j : Fin m, r j ^ 2)) := by
        ring
    _ = (tridiagNormConst β m)⁻¹ *
          (∏ j : Fin m, r j ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 1)) *
          Real.exp (-(1 / 2 : ℝ) * ((∑ j : Fin (m + 1), ‖a j‖ ^ 2) + ∑ j : Fin m, r j ^ 2)) := by
        rw [hrpow]

/-! ### Normalization erratum for the paper's `Z_β` -/

/-- The normalization constant printed in the v1 preprint at eq. `jpdf_mat_el`, with
`(2π)^(3(m + 1)/2 - 1)` in place of `(2π)^(2m + 1)` (corrected to `(2π)^(2m + 1)` in
`betaEnsembles_revised.tex` Eq. (4.1)). -/
def paperNormConst (β : ℝ) (m : ℕ) : ℝ :=
  (2 * Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ) / 2) - 1) /
    (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * (m : ℝ) * β / 8 - 1) *
    ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4)

/-- For `0 < β`, `paperNormConst β m` is strictly positive. -/
theorem paperNormConst_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) : 0 < paperNormConst β m := by
  unfold paperNormConst
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hprod : 0 < ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4) :=
    Finset.prod_pos fun k _ ↦ Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- The true normalization constant `tridiagNormConst β m` equals `paperNormConst β m` times
`(2π)^((m + 1) / 2)`. -/
theorem tridiagNormConst_eq_paperNormConst_mul {β : ℝ} (m : ℕ) :
    tridiagNormConst β m = paperNormConst β m * (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  unfold tridiagNormConst paperNormConst
  have hpi_pow :
      (2 * Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ) / 2) - 1) *
          (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) =
        (2 * Real.pi) ^ (2 * m + 1) := by
    rw [← Real.rpow_add Real.two_pi_pos, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have htwo_pow :
      ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * (m : ℝ) * β / 8 - 1 =
        (m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8 := by
    push_cast
    ring
  rw [htwo_pow]
  calc (2 * Real.pi) ^ (2 * m + 1) /
        (2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) *
        ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4)
      = ((2 * Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ) / 2) - 1) *
          (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2)) /
          (2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) *
          ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4) := by
        rw [hpi_pow]
    _ = ((2 * Real.pi) ^ ((3 * ((m + 1 : ℕ) : ℝ) / 2) - 1) /
          (2 : ℝ) ^ ((m : ℝ) - (m + 1 : ℝ) * (m : ℝ) * β / 8) *
          ∏ k : Fin m, Real.Gamma (β * ((k.val + 1 : ℕ) : ℝ) / 4)) *
          (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) := by ring

/-- The Lebesgue density obtained using the paper's normalization constant `paperNormConst`. -/
def paperLebesgueDensity (β : ℝ) (m : ℕ) (p : (Fin (m + 1) → ℂ) × (Fin m → ℂ)) : ℝ :=
  (paperNormConst β m)⁻¹ *
    (∏ j : Fin m, ‖p.2 j‖ ^ (β * ((j.val + 1 : ℕ) : ℝ) / 2 - 2)) *
    Real.exp (-(1 / 2 : ℝ) * ((∑ j : Fin (m + 1), ‖p.1 j‖ ^ 2) + ∑ j : Fin m, ‖p.2 j‖ ^ 2))

/-- The Lebesgue integral of `paperLebesgueDensity β m` over `(Fin (m + 1) → ℂ) × (Fin m → ℂ)`
equals `ENNReal.ofReal ((2π)^((m + 1) / 2))`. -/
theorem lintegral_paperDensity_eq {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∫⁻ p : (Fin (m + 1) → ℂ) × (Fin m → ℂ),
      ENNReal.ofReal (paperLebesgueDensity β m p) ∂volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
  have hratio :
      (paperNormConst β m)⁻¹ =
        (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) * (tridiagNormConst β m)⁻¹ := by
    have hnorm := tridiagNormConst_eq_paperNormConst_mul (β := β) m
    have hp := (paperNormConst_pos hβ m).ne'
    have hpi := (Real.rpow_pos_of_pos Real.two_pi_pos (((m + 1 : ℕ) : ℝ) / 2)).ne'
    rw [hnorm, mul_inv]
    field_simp
  have hpoint : ∀ p : (Fin (m + 1) → ℂ) × (Fin m → ℂ),
      ENNReal.ofReal (paperLebesgueDensity β m p) =
        ENNReal.ofReal ((2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2)) *
          ENNReal.ofReal (tridiagLebesgueDensity β m p) := by
    intro p
    have hpi_nn : 0 ≤ (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
      (Real.rpow_pos_of_pos Real.two_pi_pos _).le
    rw [← ENNReal.ofReal_mul hpi_nn]
    congr 1
    rw [paperLebesgueDensity, tridiagLebesgueDensity, hratio]
    ring
  have hprob : IsProbabilityMeasure (tridiagBetaMeasure β m) :=
    isProbabilityMeasure_tridiagBetaMeasure hβ m
  have hunit :
      ∫⁻ p : (Fin (m + 1) → ℂ) × (Fin m → ℂ),
        ENNReal.ofReal (tridiagLebesgueDensity β m p) ∂volume = 1 := by
    have h := congrArg (fun μ ↦ μ Set.univ) (tridiagBetaMeasure_eq_withDensity hβ m)
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    exact h.symm
  simp_rw [hpoint]
  rw [lintegral_const_mul, hunit, mul_one]
  unfold tridiagLebesgueDensity
  fun_prop

/-- The Lebesgue integral of `paperLebesgueDensity β m` is strictly greater than `1`, hence not
equal to `1`, exhibiting why the v1 normalization constant required the `(2π)^(2n - 1)` power
present in `betaEnsembles_revised.tex` Eq. (4.1). -/
theorem lintegral_paperDensity_ne_one {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∫⁻ p : (Fin (m + 1) → ℂ) × (Fin m → ℂ),
      ENNReal.ofReal (paperLebesgueDensity β m p) ∂volume ≠ 1 := by
  rw [lintegral_paperDensity_eq hβ m]
  have hpi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hexp_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / 2 := by positivity
  have hgt : (1 : ℝ) < (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
    Real.one_lt_rpow hpi_gt hexp_pos
  have hne : (1 : ℝ≥0∞) < ENNReal.ofReal ((2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hgt
  exact hne.ne'

end Papers.arxiv_2305_13184
