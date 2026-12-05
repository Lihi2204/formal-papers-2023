module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song,
   "Quantification and cross-fitting inference of asymmetric relations under generative exposure
   mapping models", arXiv:2311.04696 (v7), https://arxiv.org/abs/2311.04696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2311_04696.Asymmetry
public import Papers.arxiv_2311_04696.CrossFitting
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Normality and Cross-Fitting CI Tests (Sections 5.2–5.3)

Formalization of Lemma 1 (`thm:slutsky2`), Corollary 1 (`thm:asymp_c`), and the Section 5.3
one-sided asymptotic confidence-interval tests (`eq:pointwise`, `eq:pointwise2`) of Purkayastha &
Song (`arXiv:2311.04696v7`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
* `logDensityPair` and the joint oracle CLT (`thm:slutsky2`) with `√n`-scaling covariance
  `(1 / 2 : ℝ) • Σ_log`.
* Asymptotic normality of `crossFittedAsymmetryCoeff` (`thm:asymp_c`) under general
  negligibility, uniform `o_P(n^{-1/2})` rates, and cross-fitting `L²` `o_P(n^{-1/4})` rates.
* Repaired one-sided 95% CI tests: contracting lower-bound test `oneSidedRejectsNull` (`0 < L̂`,
  vs. `L̂ ≤ 0` in the paper) and expanding upper-bound test `oneSidedRejectsExpandingNull`
  (`Û < 0`), each with asymptotic boundary size `α = 1 / 20`, interior-null size `0`, and
  alternative power `1`.

## Source correspondence
`01_main_v2.tex`, Sections 5.2–5.3 (lines 422–446).
-/

public section
namespace Papers.arxiv_2311_04696
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Joint CLT (`thm:slutsky2`) and asymptotic normality (`thm:asymp_c`) -/
section AsymptoticNormality

/-- 2D negative log-density score vector `(-log(f_X(z.1)), -log(f_Y(z.2)))`. -/
noncomputable def logDensityPair (f_X f_Y : ℝ → ℝ) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.log (f_X z.1), -Real.log (f_Y z.2)]

/-- Unapplied definitional equality for `logDensityPair`. -/
theorem logDensityPair_def (f_X f_Y : ℝ → ℝ) : logDensityPair f_X f_Y = fun z ↦
    WithLp.toLp 2 ![-Real.log (f_X z.1), -Real.log (f_Y z.2)] := by rfl

/-- Evaluation formula for `logDensityPair`. -/
@[simp, grind =] theorem logDensityPair_apply (f_X f_Y : ℝ → ℝ) (z : ℝ × ℝ) :
    logDensityPair f_X f_Y z = WithLp.toLp 2 ![-Real.log (f_X z.1), -Real.log (f_Y z.2)] := by rfl

private lemma measurable_toLp2 :
    Measurable (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
    fin_cases i <;> [simpa using measurable_fst; simpa using measurable_snd])

private lemma memLp_logDensityPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ × ℝ} {f_X f_Y : ℝ → ℝ} (hLpX : MemLp (fun ω ↦ -Real.log (f_X (Z ω).1)) 2 P)
    (hLpY : MemLp (fun ω ↦ -Real.log (f_Y (Z ω).2)) 2 P) :
    MemLp (fun ω ↦ logDensityPair f_X f_Y (Z ω)) 2 P := by
  refine (hLpX.norm.add hLpY.norm).mono' (measurable_toLp2.comp_aemeasurable
    (hLpX.aestronglyMeasurable.aemeasurable.prodMk hLpY.aestronglyMeasurable.aemeasurable)
    ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, logDensityPair_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_sq]
  linarith [mul_nonneg (abs_nonneg (-Real.log (f_X (Z ω).1)))
    (abs_nonneg (-Real.log (f_Y (Z ω).2)))]

private lemma aemeasurable_oracleCrossFittedEntropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (n : ℕ) :
    AEMeasurable (fun ω ↦ oracleCrossFittedEntropy f (fun k ↦ X k ω) n) P := by
  have hm := Real.measurable_log.comp_aemeasurable (hf.integrable.aestronglyMeasurable.aemeasurable
    |>.mono_ac (hmap ▸ withDensity_absolutelyContinuous _ _))
  simp_rw [oracleCrossFittedEntropy_eq_neg_inv_two_mul_sum]
  exact (Finset.aemeasurable_fun_sum _ fun k _ ↦ ((hident k).map_eq.symm ▸ hm).comp_aemeasurable
    (hX k)).const_mul _

private lemma aemeasurable_crossFittedEntropy_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    {g₁ g₂ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hg₁ : ∀ n, Measurable (Function.uncurry (g₁ n)))
    (hg₂ : ∀ n, Measurable (Function.uncurry (g₂ n))) (n : ℕ) :
    AEMeasurable (fun ω ↦ crossFittedEntropy (g₁ n (fun j : Fin n ↦ X j.1 ω))
      (g₂ n (fun j : Fin n ↦ X (n + j.1) ω)) (fun k ↦ X k ω) n) P := by
  have hm1 := Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦ (Real.measurable_log.comp
    (hg₂ n)).comp_aemeasurable ((AEMeasurable.of_eval fun j : Fin n ↦ hX (n + j.1)).prodMk (hX j))
  have hm2 := Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦ (Real.measurable_log.comp
    (hg₁ n)).comp_aemeasurable ((AEMeasurable.of_eval fun j : Fin n ↦ hX j.1).prodMk (hX (n + j)))
  simp_rw [crossFittedEntropy_apply]
  exact (((hm1.const_mul _).neg).add ((hm2.const_mul _).neg)).div_const 2

private lemma sqrt_mul_oracle_sub_eq (f : ℝ → ℝ) (x : ℕ → ℝ) (H : ℝ) (n : ℕ) :
    √(n : ℝ) * (oracleCrossFittedEntropy f x n - H) = (1 / √2 : ℝ) * ((√((2 * n : ℕ) : ℝ))⁻¹ *
      ((∑ k ∈ Finset.range (2 * n), -Real.log (f (x k))) - ((2 * n : ℕ) : ℝ) * H)) := by
  rw [oracleCrossFittedEntropy_eq_neg_inv_two_mul_sum, Finset.sum_neg_distrib]
  rcases eq_or_ne n 0 with rfl | hn; · simp
  · rw [show √((2 * n : ℕ) : ℝ) = √2 * √(n : ℝ) by push_cast; rw [Real.sqrt_mul (by norm_num)]]
    push_cast; field_simp [(Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)).ne']
    ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Joint asymptotic normality of the `√n`-scaled oracle cross-fitted entropy vector around
`(H(X), H(Y))` with limiting distribution `multivariateGaussian 0 ((1 / 2) • Σ_log)`. -/
theorem tendstoInDistribution_sqrt_mul_oracleCrossFittedEntropy_pair_sub {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX : IsProbabilityDensity f_X) (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    (hLpX : MemLp (fun ω ↦ -Real.log (f_X (Z 0 ω).1)) 2 P)
    (hLpY : MemLp (fun ω ↦ -Real.log (f_Y (Z 0 ω).2)) 2 P)
    {W_lim : Ω' → EuclideanSpace ℝ (Fin 2)} (hW_lim : HasLaw W_lim (multivariateGaussian 0
      ((1 / 2 : ℝ) • TauCeti.covMatrix (P.map (logDensityPair f_X f_Y ∘ Z 0)))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • WithLp.toLp 2
      ![oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n -
          (diffEntropy (P.map fun ω' ↦ (Z 0 ω').1)).toReal,
        oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n -
          (diffEntropy (P.map fun ω' ↦ (Z 0 ω').2)).toReal])
      atTop W_lim (fun _ ↦ P) P' := by
  have hZ1 (k) := measurable_fst.comp_aemeasurable (hZ k)
  have hZ2 (k) := measurable_snd.comp_aemeasurable (hZ k)
  let fX_am := hfX.integrable.aestronglyMeasurable.aemeasurable
  let fY_am := hfY.integrable.aestronglyMeasurable.aemeasurable
  let fX_m := fX_am.mk f_X; let fY_m := fY_am.mk f_Y
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ↦ logDensityPair f_X f_Y ∘ Z k
  let W_m : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ↦ logDensityPair fX_m fY_m ∘ Z k
  have hW_ae (k) : W k =ᵐ[P] W_m k := by
    filter_upwards [ae_of_ae_map (hZ1 k) (((hident k).comp measurable_fst).map_eq ▸
        (hmapX ▸ withDensity_absolutelyContinuous _ _) fX_am.ae_eq_mk),
      ae_of_ae_map (hZ2 k) (((hident k).comp measurable_snd).map_eq ▸
        (hmapY ▸ withDensity_absolutelyContinuous _ _) fY_am.ae_eq_mk)] with ω hx hy
    simp only [W, W_m, Function.comp_apply, logDensityPair_apply] at hx hy ⊢; rw [hx, hy]
  have hWm_m : Measurable (logDensityPair fX_m fY_m) := measurable_toLp2.comp
    ((Real.measurable_log.comp (fX_am.measurable_mk.comp measurable_fst)).neg.prodMk
      (Real.measurable_log.comp (fY_am.measurable_mk.comp measurable_snd)).neg)
  have hW_Lp : MemLp (W 0) 2 P := memLp_logDensityPair hLpX hLpY
  have hWm_Lp : MemLp (W_m 0) 2 P := hW_Lp.ae_eq (hW_ae 0)
  have hSigma : (TauCeti.covMatrix (P.map (W 0))).PosSemidef := posSemidef_covMatrix_map hW_Lp
  let H_X := (diffEntropy (P.map fun ω' ↦ (Z 0 ω').1)).toReal
  let H_Y := (diffEntropy (P.map fun ω' ↦ (Z 0 ω').2)).toReal
  have h_int_W : ∫ ω', W_m 0 ω' ∂P = WithLp.toLp 2 ![H_X, H_Y] := by
    rw [integral_congr_ae (hW_ae 0).symm]; ext i
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ a, W 0 a ∂P) = _
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hW_Lp.integrable one_le_two)]
    fin_cases i
    · exact (integrable_mul_log_and_integral_neg_log_of_map (hZ1 0) hfX hmapX hLpX).2
    · exact (integrable_mul_log_and_integral_neg_log_of_map (hZ2 0) hfY hmapY hLpY).2
  let Ω0 := EuclideanSpace ℝ (Fin 2)
  let μ0 : Measure Ω0 := multivariateGaussian 0 (TauCeti.covMatrix (P.map (W 0)))
  have hclt := (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian (P' := μ0)
    (Z := id) (hindep.comp (fun _ ↦ logDensityPair fX_m fY_m) (fun _ ↦ hWm_m))
    (fun k ↦ (hident k).comp hWm_m) hWm_Lp (Measure.map_congr (hW_ae 0).symm ▸ HasLaw.id)
    ).continuous_comp (continuous_const_smul (1 / √2 : ℝ))
  let G : ℕ → Ω → Ω0 := fun n ω ↦ (1 / √2 : ℝ) • ((√((2 * n : ℕ) : ℝ))⁻¹ •
    (∑ k ∈ Finset.range (2 * n), W_m k ω - ((2 * n : ℕ) : ℝ) • ∫ ω', W_m 0 ω' ∂P))
  have hlim_law : (⟨μ0.map (fun z : Ω0 ↦ (1 / √2 : ℝ) • z), inferInstance⟩ :
      ProbabilityMeasure Ω0) = ⟨P'.map W_lim, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : Ω0) hSigma (0 : Ω0) (1 / √2)
    simp only [zero_add, smul_zero, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    change μ0.map (fun z : Ω0 ↦ (1 / √2 : ℝ) • z) = P'.map W_lim
    rw [show (fun z : Ω0 ↦ (1 / √2 : ℝ) • z) = fun z ↦ (√2)⁻¹ • z by simp [one_div],
      show μ0 = multivariateGaussian 0 (TauCeti.covMatrix (P.map (logDensityPair f_X f_Y ∘ Z 0)))
        from rfl, h1, hW_lim.map_eq, one_div]
  have hclt_Wlim : TendstoInDistribution G atTop W_lim (fun _ ↦ P) P' :=
    ⟨fun n ↦ hclt.forall_aemeasurable (2 * n), hW_lim.aemeasurable, hlim_law ▸ hclt.tendsto.comp
      ((tendsto_atTop_atTop).mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)⟩
  have h_ae_all : ∀ᵐ ω ∂P, ∀ k, W k ω = W_m k ω := ae_all_iff.mpr hW_ae
  let F : ℕ → Ω → Ω0 := fun n ω ↦ √(n : ℝ) • WithLp.toLp 2
    ![oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n - H_X,
      oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n - H_Y]
  have h_eq_of n ω (hω : ∀ k, W k ω = W_m k ω) : F n ω = G n ω := by
    dsimp only [F, G]; rw [h_int_W]; ext i
    simp_rw [show ∀ x : Ω0, x.ofLp i = EuclideanSpace.proj (𝕜 := ℝ) i x from fun _ ↦ rfl]
    rw [map_smul, map_smul, map_smul, map_sub, map_smul, map_sum,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    fin_cases i <;> [rw [Fin.mk_zero]; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]]
    · change √(n : ℝ) * (oracleCrossFittedEntropy f_X _ n - H_X) = _
      rw [show (EuclideanSpace.proj (𝕜 := ℝ) 0) (WithLp.toLp 2 ![H_X, H_Y]) = H_X from rfl,
        Finset.sum_congr rfl fun k _ ↦ by rw [← hω k]]
      exact sqrt_mul_oracle_sub_eq f_X (fun k ↦ (Z k ω).1) H_X n
    · change √(n : ℝ) * (oracleCrossFittedEntropy f_Y _ n - H_Y) = _
      rw [show (EuclideanSpace.proj (𝕜 := ℝ) 1) (WithLp.toLp 2 ![H_X, H_Y]) = H_Y from rfl,
        Finset.sum_congr rfl fun k _ ↦ by rw [← hω k]]
      exact sqrt_mul_oracle_sub_eq f_Y (fun k ↦ (Z k ω).2) H_Y n
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_Wlim (fun n ↦
      (hclt_Wlim.forall_aemeasurable n).congr (h_ae_all.mono fun ω hω ↦ (h_eq_of n ω hω).symm))
    fun ε hε ↦ tendsto_const_nhds.congr fun n ↦ (le_antisymm ((measureReal_mono
      (s₂ := {ω | ¬ ∀ k, W k ω = W_m k ω}) fun ω hω h_all ↦ by
        have hω' : ε ≤ dist (F n ω) (G n ω) := hω
        rw [h_eq_of n ω h_all, dist_self] at hω'; linarith
      ).trans (by rw [measureReal_def, ae_iff.mp h_ae_all, ENNReal.toReal_zero]))
      measureReal_nonneg).symm

private lemma half_var_diff_eq_dotProduct_covMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ × ℝ} {f_X f_Y : ℝ → ℝ}
    (hLpX : MemLp (fun ω ↦ -Real.log (f_X (Z ω).1)) 2 P)
    (hLpY : MemLp (fun ω ↦ -Real.log (f_Y (Z ω).2)) 2 P) :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let S := (1 / 2 : ℝ) • TauCeti.covMatrix (P.map fun ω ↦ logDensityPair f_X f_Y (Z ω))
    u.ofLp ⬝ᵥ S.mulVec u.ofLp =
      (1 / 2 : ℝ) * Var[fun ω ↦ -Real.log (f_X (Z ω).1) + Real.log (f_Y (Z ω).2); P] := by
  intro u S; have hW := memLp_logDensityPair hLpX hLpY
  have hvar := ProbabilityTheory.variance_sub hLpX hLpY
  rw [show (fun ω ↦ -Real.log (f_X (Z ω).1)) - (fun ω ↦ -Real.log (f_Y (Z ω).2)) =
    fun ω ↦ -Real.log (f_X (Z ω).1) + Real.log (f_Y (Z ω).2) by ext; simp [sub_neg_eq_add]] at hvar
  simp only [S, u, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [covMatrix_map_apply hW 0 0, covMatrix_map_apply hW 0 1, covMatrix_map_apply hW 1 0,
    covMatrix_map_apply hW 1 1]
  simp only [logDensityPair_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ProbabilityTheory.covariance_self hLpX.aestronglyMeasurable.aemeasurable,
    ProbabilityTheory.covariance_self hLpY.aestronglyMeasurable.aemeasurable]
  rw [ProbabilityTheory.covariance_comm (fun ω ↦ -Real.log (f_Y (Z ω).2)), hvar]; ring

/-- Asymptotic normality of `crossFittedAsymmetryCoeff` around `asymmetryCoeff (P.map X) (P.map Y)`
with asymptotic variance `σ_C² = (1 / 2) * Var[-log(f_X(X)) + log(f_Y(Y)); P]` under general
`√n`-negligibility. -/
theorem tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX : IsProbabilityDensity f_X) (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    (hLpX : MemLp (fun ω ↦ -Real.log (f_X (Z 0 ω).1)) 2 P)
    (hLpY : MemLp (fun ω ↦ -Real.log (f_Y (Z 0 ω).2)) 2 P)
    {fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℕ → Ω → ℝ → ℝ}
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦ crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω)
      (fun k ↦ (Z k ω).1) n) P) (hY_meas : ∀ n, AEMeasurable (fun ω ↦ crossFittedEntropy
      (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n) P)
    (h_op1 : TendstoInMeasure P (fun (n : ℕ) ω ↦ WithLp.toLp 2
      ![√(n : ℝ) * (crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n -
          oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
        √(n : ℝ) * (crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n -
          oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)]) atTop 0)
    {W_C : Ω' → ℝ} (hW_C : HasLaw W_C (gaussianReal 0 ⟨(1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P],
      mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (crossFittedAsymmetryCoeff (fHatX₁ n ω) (fHatX₂ n ω) (fHatY₁ n ω) (fHatY₂ n ω)
        (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n -
        asymmetryCoeff (P.map fun ω' ↦ (Z 0 ω').1) (P.map fun ω' ↦ (Z 0 ω').2)))
      atTop W_C (fun _ ↦ P) P' := by
  let S_h := (1 / 2 : ℝ) • TauCeti.covMatrix (P.map (logDensityPair f_X f_Y ∘ Z 0))
  have hS_h : S_h.PosSemidef :=
    (posSemidef_covMatrix_map (memLp_logDensityPair hLpX hLpY)).smul (by norm_num)
  let Ω0 := EuclideanSpace ℝ (Fin 2); let μ0 : Measure Ω0 := multivariateGaussian 0 S_h
  have h_oracle := tendstoInDistribution_sqrt_mul_oracleCrossFittedEntropy_pair_sub
    (P' := μ0) (W_lim := id) hZ hindep hident hfX hfY hmapX hmapY hLpX hLpY HasLaw.id
  have h_op1_am (n : ℕ) : AEMeasurable (fun ω ↦ WithLp.toLp 2
      ![√(n : ℝ) * (crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n -
          oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
        √(n : ℝ) * (crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n -
          oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)]) P :=
    (measurable_toLp2.comp_aemeasurable ((((hX_meas n).sub (aemeasurable_oracleCrossFittedEntropy
      (fun k ↦ measurable_fst.comp_aemeasurable (hZ k)) (fun k ↦ (hident k).comp measurable_fst)
      hfX hmapX n)).const_mul √(n : ℝ)).prodMk (((hY_meas n).sub
      (aemeasurable_oracleCrossFittedEntropy (fun k ↦ measurable_snd.comp_aemeasurable (hZ k))
        (fun k ↦ (hident k).comp measurable_snd) hfY hmapY n)).const_mul √(n : ℝ)))).congr
      (Eventually.of_forall fun ω ↦ by ext i; fin_cases i <;> rfl)
  let u : Ω0 := WithLp.toLp 2 ![1, -1]
  have h_joint := h_oracle.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : Ω0 × Ω0 ↦ ⟪p.1 + p.2, u⟫)
    ((continuous_fst.add continuous_snd).inner continuous_const) h_op1_am fun ε hε ↦ by
      simpa only [Pi.zero_apply, dist_eq_norm] using
        (tendstoInMeasure_iff_measureReal_norm.mp h_op1) ε hε
  have h_proj_law : HasLaw (fun z : Ω0 ↦ ⟪z + 0, u⟫) (gaussianReal 0 ⟨(1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P],
      mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) μ0 := by
    have hveq : (⟨u.ofLp ⬝ᵥ S_h.mulVec u.ofLp, hS_h.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
        ⟨(1 / 2 : ℝ) * Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P],
          mul_nonneg (by norm_num) (variance_nonneg _ _)⟩ :=
      Subtype.ext (half_var_diff_eq_dotProduct_covMatrix hLpX hLpY)
    rw [show (fun z : Ω0 ↦ ⟪z + 0, u⟫) = fun ω' ↦ ⟪id ω', u⟫ by ext; simp, ← hveq]
    simpa only [inner_zero_left] using
      hasLaw_inner_right_multivariateGaussian hS_h (HasLaw.id (μ := μ0)) u
  have hlim_eq : (⟨μ0.map (fun z : Ω0 ↦ ⟪z + 0, u⟫), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map W_C, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (h_proj_law.map_eq.trans hW_C.map_eq.symm)
  have h_rew : (fun (n : ℕ) ω ↦ ⟪√(n : ℝ) • WithLp.toLp 2
      ![oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n -
          (diffEntropy (P.map fun ω' ↦ (Z 0 ω').1)).toReal,
        oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n -
          (diffEntropy (P.map fun ω' ↦ (Z 0 ω').2)).toReal] + WithLp.toLp 2
      ![√(n : ℝ) * (crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n -
          oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
        √(n : ℝ) * (crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n -
          oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)], u⟫) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (crossFittedAsymmetryCoeff (fHatX₁ n ω) (fHatX₂ n ω)
        (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n -
        asymmetryCoeff (P.map fun ω' ↦ (Z 0 ω').1) (P.map fun ω' ↦ (Z 0 ω').2)) := by
    funext n ω; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, crossFittedAsymmetryCoeff_def,
      asymmetryCoeff_apply]; ring
  rw [← h_rew]; exact ⟨h_joint.forall_aemeasurable, hW_C.aemeasurable, hlim_eq ▸ h_joint.tendsto⟩

/-- Asymptotic normality of `crossFittedAsymmetryCoeff` under `IsBoundedAwayFromZeroAndTopOn`
and uniform `o_P(n^{-1/2})` rates on `S_X, S_Y`. -/
theorem tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub_of_rate {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX : IsProbabilityDensity f_X) (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    {S_X S_Y : Set ℝ} (hSX : MeasurableSet S_X) (hSY : MeasurableSet S_Y)
    (hbddX : IsBoundedAwayFromZeroAndTopOn f_X S_X) (hbddY : IsBoundedAwayFromZeroAndTopOn f_Y S_Y)
    (hmemX : ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ S_X) (hmemY : ∀ᵐ ω ∂P, (Z 0 ω).2 ∈ S_Y)
    {fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℕ → Ω → ℝ → ℝ}
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦ crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω)
      (fun k ↦ (Z k ω).1) n) P) (hY_meas : ∀ n, AEMeasurable (fun ω ↦ crossFittedEntropy
      (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n) P)
    (hX₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ √(n : ℝ) * |fHatX₁ n ω x - f_X x|}) atTop (𝓝 0))
    (hX₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ x ∈ S_X, ε ≤ √(n : ℝ) * |fHatX₂ n ω x - f_X x|}) atTop (𝓝 0))
    (hY₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ y ∈ S_Y, ε ≤ √(n : ℝ) * |fHatY₁ n ω y - f_Y y|}) atTop (𝓝 0))
    (hY₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real
      {ω | ∃ y ∈ S_Y, ε ≤ √(n : ℝ) * |fHatY₂ n ω y - f_Y y|}) atTop (𝓝 0))
    {W_C : Ω' → ℝ} (hW_C : HasLaw W_C (gaussianReal 0 ⟨(1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P],
      mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (crossFittedAsymmetryCoeff (fHatX₁ n ω) (fHatX₂ n ω) (fHatY₁ n ω) (fHatY₂ n ω)
        (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n -
        asymmetryCoeff (P.map fun ω' ↦ (Z 0 ω').1) (P.map fun ω' ↦ (Z 0 ω').2)))
      atTop W_C (fun _ ↦ P) P' :=
  tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub hZ hindep hident hfX hfY hmapX hmapY
    (bounded_support_facts (measurable_fst.comp_aemeasurable (hZ 0)) hfX hmapX hSX hbddX hmemX).2.2
    (bounded_support_facts (measurable_snd.comp_aemeasurable (hZ 0)) hfY hmapY hSY hbddY hmemY).2.2
    hX_meas hY_meas (tendstoInMeasure_sqrt_mul_crossFittedEntropy_pair_of_rate hZ hident hSX hSY
      hbddX hbddY hmemX hmemY hX₁ hX₂ hY₁ hY₂) hW_C

/-- Asymptotic normality of `crossFittedAsymmetryCoeff` under `IsBoundedAwayFromZeroAndTopOn`
and cross-fitting `L²` `o_P(n^{-1/4})` rates. -/
theorem tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub_of_L2_rate {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX_meas : Measurable f_X) (hfY_meas : Measurable f_Y) (hfX : IsProbabilityDensity f_X)
    (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    {S_X S_Y : Set ℝ} (hSX : MeasurableSet S_X) (hSY : MeasurableSet S_Y)
    (hbddX : IsBoundedAwayFromZeroAndTopOn f_X S_X) (hbddY : IsBoundedAwayFromZeroAndTopOn f_Y S_Y)
    (hmemX : ∀ᵐ ω ∂P, (Z 0 ω).1 ∈ S_X) (hmemY : ∀ᵐ ω ∂P, (Z 0 ω).2 ∈ S_Y)
    (gX₁ gX₂ gY₁ gY₂ : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ)
    (hgX₁_meas : ∀ n, Measurable (Function.uncurry (gX₁ n)))
    (hgX₂_meas : ∀ n, Measurable (Function.uncurry (gX₂ n)))
    (hgY₁_meas : ∀ n, Measurable (Function.uncurry (gY₁ n)))
    (hgY₂_meas : ∀ n, Measurable (Function.uncurry (gY₂ n)))
    (hgX₁_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, gX₁ n v x = 1)
    (hgX₂_mass : ∀ n ≥ 1, ∀ v, ∫ x in S_X, gX₂ n v x = 1)
    (hgY₁_mass : ∀ n ≥ 1, ∀ v, ∫ y in S_Y, gY₁ n v y = 1)
    (hgY₂_mass : ∀ n ≥ 1, ∀ v, ∫ y in S_Y, gY₂ n v y = 1)
    (hsupX₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ x ∈ S_X,
      ε ≤ |gX₁ n (fun j : Fin n ↦ (Z j.1 ω).1) x - f_X x|}) atTop (𝓝 0))
    (hsupX₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ x ∈ S_X,
      ε ≤ |gX₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).1) x - f_X x|}) atTop (𝓝 0))
    (hsupY₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ y ∈ S_Y,
      ε ≤ |gY₁ n (fun j : Fin n ↦ (Z j.1 ω).2) y - f_Y y|}) atTop (𝓝 0))
    (hsupY₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ∃ y ∈ S_Y,
      ε ≤ |gY₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).2) y - f_Y y|}) atTop (𝓝 0))
    (hL2X₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in S_X, (gX₁ n (fun j : Fin n ↦ (Z j.1 ω).1) x - f_X x) ^ 2}) atTop (𝓝 0))
    (hL2X₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ x in S_X, (gX₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).1) x - f_X x) ^ 2}) atTop (𝓝 0))
    (hL2Y₁ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ y in S_Y, (gY₁ n (fun j : Fin n ↦ (Z j.1 ω).2) y - f_Y y) ^ 2}) atTop (𝓝 0))
    (hL2Y₂ : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ √(n : ℝ) *
      ∫ y in S_Y, (gY₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).2) y - f_Y y) ^ 2}) atTop (𝓝 0))
    {W_C : Ω' → ℝ} (hW_C : HasLaw W_C (gaussianReal 0 ⟨(1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P],
      mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (crossFittedAsymmetryCoeff (gX₁ n (fun j : Fin n ↦ (Z j.1 ω).1))
          (gX₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).1))
          (gY₁ n (fun j : Fin n ↦ (Z j.1 ω).2))
          (gY₂ n (fun j : Fin n ↦ (Z (n + j.1) ω).2))
        (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n -
        asymmetryCoeff (P.map fun ω' ↦ (Z 0 ω').1) (P.map fun ω' ↦ (Z 0 ω').2)))
      atTop W_C (fun _ ↦ P) P' :=
  tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub hZ hindep hident hfX hfY hmapX hmapY
    (bounded_support_facts (measurable_fst.comp_aemeasurable (hZ 0)) hfX hmapX hSX hbddX hmemX).2.2
    (bounded_support_facts (measurable_snd.comp_aemeasurable (hZ 0)) hfY hmapY hSY hbddY hmemY).2.2
    (aemeasurable_crossFittedEntropy_of_measurable
      (fun k ↦ measurable_fst.comp_aemeasurable (hZ k)) hgX₁_meas hgX₂_meas)
    (aemeasurable_crossFittedEntropy_of_measurable
      (fun k ↦ measurable_snd.comp_aemeasurable (hZ k)) hgY₁_meas hgY₂_meas)
    (tendstoInMeasure_sqrt_mul_crossFittedEntropy_pair_of_L2_rate hZ hindep hident hfX_meas hfY_meas
      hfX hfY hmapX hmapY hSX hSY hbddX hbddY hmemX hmemY gX₁ gX₂ gY₁ gY₂
      hgX₁_meas hgX₂_meas hgY₁_meas hgY₂_meas hgX₁_mass hgX₂_mass hgY₁_mass hgY₂_mass
      hsupX₁ hsupX₂ hsupY₁ hsupY₂ hL2X₁ hL2X₂ hL2Y₁ hL2Y₂) hW_C

end AsymptoticNormality

/-! ### 2. One-sided confidence interval tests (Section 5.3, `eq:pointwise` and `eq:pointwise2`) -/
section OneSidedCI

/-- One-sided lower confidence bound `L̂_z := cHat - z * sigmaHat / √n`. -/
noncomputable def oneSidedLowerCI (z cHat sigmaHat : ℝ) (n : ℕ) : ℝ :=
  cHat - z * sigmaHat / √(n : ℝ)

/-- Unapplied definitional equality for `oneSidedLowerCI`. -/
theorem oneSidedLowerCI_def (z cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedLowerCI z cHat sigmaHat n = cHat - z * sigmaHat / √(n : ℝ) := by rfl

/-- Evaluation formula for `oneSidedLowerCI`. -/
@[simp, grind =] theorem oneSidedLowerCI_apply (z cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedLowerCI z cHat sigmaHat n = cHat - z * sigmaHat / √(n : ℝ) := by rfl

/-- Repaired one-sided rejection rule (`0 < L̂_z`, vs. `L̂ ≤ 0` in the paper). -/
def oneSidedRejectsNullOf (z cHat sigmaHat : ℝ) (n : ℕ) : Prop :=
  0 < oneSidedLowerCI z cHat sigmaHat n

/-- Unapplied definitional equality for `oneSidedRejectsNullOf`. -/
theorem oneSidedRejectsNullOf_def : oneSidedRejectsNullOf = fun z cHat sigmaHat n ↦
    0 < oneSidedLowerCI z cHat sigmaHat n := by rfl

/-- Characterization of `oneSidedRejectsNullOf`. -/
@[simp, grind =] theorem oneSidedRejectsNullOf_iff (z cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedRejectsNullOf z cHat sigmaHat n ↔ 0 < cHat - z * sigmaHat / √(n : ℝ) := Iff.rfl

/-- One-sided 95% asymptotic lower confidence bound `L̂_{0.05}`. -/
noncomputable def oneSidedLowerCI95 (cHat sigmaHat : ℝ) (n : ℕ) : ℝ :=
  oneSidedLowerCI (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n

/-- Unapplied definitional equality for `oneSidedLowerCI95`. -/
theorem oneSidedLowerCI95_def (cHat sigmaHat : ℝ) (n : ℕ) : oneSidedLowerCI95 cHat sigmaHat n =
    oneSidedLowerCI (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n := by rfl

/-- Evaluation formula for `oneSidedLowerCI95`. -/
@[simp, grind =] theorem oneSidedLowerCI95_apply (cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedLowerCI95 cHat sigmaHat n =
      cHat - stdNormalUpperQuantile (1 / 20) * sigmaHat / √(n : ℝ) := by rfl

/-- Repaired one-sided 95% rejection rule (`0 < L̂_{0.05}`). -/
def oneSidedRejectsNull (cHat sigmaHat : ℝ) (n : ℕ) : Prop :=
  oneSidedRejectsNullOf (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n

/-- Unapplied definitional equality for `oneSidedRejectsNull`. -/
theorem oneSidedRejectsNull_def : oneSidedRejectsNull = fun cHat sigmaHat n ↦
    oneSidedRejectsNullOf (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n := by rfl

/-- Characterization of `oneSidedRejectsNull`. -/
@[simp, grind =] theorem oneSidedRejectsNull_iff (cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedRejectsNull cHat sigmaHat n ↔
      0 < cHat - stdNormalUpperQuantile (1 / 20) * sigmaHat / √(n : ℝ) := Iff.rfl

private lemma prob_gt_eq_one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) (x : ℝ) :
    P.real {ω | x < f ω} = 1 - P.real {ω | f ω ≤ x} := by
  rw [show {ω | x < f ω} = (f ⁻¹' Set.Iic x)ᶜ from Set.ext fun _ ↦ by simp [not_le],
    measureReal_compl₀ (hf.nullMeasurable measurableSet_Iic)]; simp [measureReal_def]; rfl

private lemma tendsto_prob_le_and_gt_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) (x : ℝ) :
    Tendsto (fun n ↦ P.real {ω | T n ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) ∧
      Tendsto (fun n ↦ P.real {ω | x < T n ω}) atTop (𝓝 (1 - cdf (gaussianReal 0 1) x)) := by
  have hle : Tendsto (fun n ↦ P.real {ω | T n ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub (hv := one_ne_zero)
        hT.forall_aemeasurable (HasLaw.id (μ := gaussianReal 0 1))).mp hT)
    have hbdd := MeasureTheory.bddAbove_range_abs_measureReal_le_sub P (gaussianReal 0 1) (T n) id
    simp_rw [show ∀ y : ℝ, (gaussianReal 0 1).real {z | id z ≤ y} = cdf (gaussianReal 0 1) y from
      fun y ↦ (ProbabilityTheory.cdf_eq_real (μ := gaussianReal 0 1) y).symm] at hbdd
    simpa only [Real.norm_eq_abs] using le_csSup hbdd ⟨x, rfl⟩
  exact ⟨hle, by simp_rw [prob_gt_eq_one_sub_le (hT.forall_aemeasurable _) x]
                 exact tendsto_const_nhds.sub hle⟩

private lemma oneSided_not_bad_bounds {z c s σ C sq : ℝ} (hσ : 0 < σ) (hsq : 0 < sq)
    (hb : ¬ σ / 2 ≤ |s - σ|) : (0 < s ∧ s ≤ 3 * σ / 2) ∧
      (0 < c - z * s / sq ↔ z < sq * (c - C) / s + sq * C / s) := by
  have h1 := abs_lt.mp (not_le.mp hb); have hs : 0 < s := by linarith
  refine ⟨⟨hs, by linarith⟩, ?_⟩
  rw [sub_pos, div_lt_iff₀ hsq, mul_comm c sq, ← lt_div_iff₀ hs,
    show sq * c / s = sq * (c - C) / s + sq * C / s by ring]

private lemma measureReal_le_add_of_not_bad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} {s : Ω → ℝ} {σ : ℝ}
    (h : ∀ ω, ¬ σ / 2 ≤ |s ω - σ| → ω ∈ A → ω ∈ B) :
    P.real A ≤ P.real B + P.real {ω | σ / 2 ≤ |s ω - σ|} :=
  (measureReal_mono (s₂ := B ∪ {ω | σ / 2 ≤ |s ω - σ|}) fun ω hω ↦
    (le_or_gt (σ / 2) |s ω - σ|).elim Or.inr fun hlt ↦ Or.inl (h ω hlt.not_ge hω)).trans
    (measureReal_union_le _ _)

/-- At the null boundary `C = 0`, the repaired one-sided test has asymptotic rejection probability
`1 - Φ(z)` for any critical value `z : ℝ`. -/
theorem tendsto_prob_oneSidedRejectsNullOf_eq {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {σ : ℝ} (hσ : 0 < σ) (hC : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - 0)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0))
    (z : ℝ) : Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n})
      atTop (𝓝 (1 - cdf (gaussianReal 0 1) z)) := by
  let T (n : ℕ) ω := (√(n : ℝ) * (cHat n ω - 0)) / sigmaHat n ω
  have hlim := (tendsto_prob_le_and_gt_of_gaussian
    (tendstoInDistribution_div_gaussianReal_std hσ hC hW HasLaw.id hsig_am hsig_c) z).2
  rw [Metric.tendsto_nhds] at hlim ⊢; intro ε hε
  filter_upwards [hlim (ε / 2) (half_pos hε), (Metric.tendsto_nhds.mp (hsig_c (σ / 2)
    (half_pos hσ))) (ε / 2) (half_pos hε), eventually_ge_atTop (1 : ℕ)] with n hn_lim hn_sig hn1
  have heq {ω} (h : ¬ σ / 2 ≤ |sigmaHat n ω - σ|) :
      oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n ↔ z < T n ω := by
    simpa [T] using (oneSided_not_bad_bounds (C := 0) hσ
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)) h).2
  have h1 := measureReal_le_add_of_not_bad (P := P) (s := sigmaHat n)
    (A := {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n}) (B := {ω | z < T n ω})
    fun ω h ↦ (heq h).mp
  have h2 := measureReal_le_add_of_not_bad (P := P) (s := sigmaHat n) (A := {ω | z < T n ω})
    (B := {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n}) fun ω h ↦ (heq h).mpr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_sig
  rw [Real.dist_eq] at hn_lim ⊢; exact abs_lt.mpr
    ⟨by linarith [(abs_sub_lt_iff.mp hn_lim).2], by linarith [(abs_sub_lt_iff.mp hn_lim).1]⟩

/-- At level `α ∈ (0, 1)`, using `z_α = stdNormalUpperQuantile α` gives asymptotic size `α`. -/
theorem tendsto_prob_oneSidedRejectsNullOf_eq_alpha {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {σ α : ℝ} (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α < 1) (hC : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - 0)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsNullOf (stdNormalUpperQuantile α)
      (cHat n ω) (sigmaHat n ω) n}) atTop (𝓝 α) := by
  simpa only [cdf_gaussianReal_stdNormalUpperQuantile hα0 hα1, sub_sub_cancel] using
    tendsto_prob_oneSidedRejectsNullOf_eq hσ hC hW hsig_am hsig_c (stdNormalUpperQuantile α)

/-- Asymptotic size control at `α = 1 / 20` for the repaired one-sided 95% CI test. -/
theorem tendsto_prob_oneSidedRejectsNull_eq {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {σ : ℝ} (hσ : 0 < σ) (hC : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - 0)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsNull (cHat n ω) (sigmaHat n ω) n})
      atTop (𝓝 (1 / 20 : ℝ)) :=
  tendsto_prob_oneSidedRejectsNullOf_eq_alpha hσ (by norm_num) (by norm_num) hC hW hsig_am hsig_c

/-- Under the strict null interior `C < 0`, the rejection probability converges to `0`. -/
theorem tendsto_prob_oneSidedRejectsNullOf_of_lt_zero {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {C σ : ℝ} (hC_lt : C < 0)
    (hσ : 0 < σ) (hC : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - C))
      atTop W (fun _ ↦ P) P') (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P) (hsig_c : ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n})
      atTop (𝓝 0) := by
  let T (n : ℕ) ω := (√(n : ℝ) * (cHat n ω - C)) / sigmaHat n ω
  have hT := tendstoInDistribution_div_gaussianReal_std hσ hC hW HasLaw.id hsig_am hsig_c
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_nhds.mp (by simpa only [sub_self] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (ProbabilityTheory.tendsto_cdf_atTop
      (μ := gaussianReal 0 1)))) (ε / 4) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))] at hM
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_prob_le_and_gt_of_gaussian hT M).2)
      (ε / 4) (by positivity), (Metric.tendsto_nhds.mp (hsig_c (σ / 2) (half_pos hσ)))
      (ε / 2) (by positivity), ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).atTop_mul_const (div_pos (neg_pos.mpr hC_lt)
      (by positivity : (0 : ℝ) < 3 * σ / 2))).eventually_ge_atTop (M + |z| + 1),
    eventually_ge_atTop (1 : ℕ)] with n hn_gt hn_sig hn_div hn1
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hle := measureReal_le_add_of_not_bad (P := P) (s := sigmaHat n)
    (A := {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n}) (B := {ω | M < T n ω})
    fun ω hb hω ↦ by
      obtain ⟨⟨hs_p, hs_hi⟩, hiff⟩ := oneSided_not_bad_bounds (C := C) hσ hsq hb
      have hz := hiff.mp ((oneSidedRejectsNullOf_iff _ _ _ _).mp hω)
      have hneg := hn_div.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (neg_pos.mpr hC_lt).le hs_p hs_hi) hsq.le).trans_eq (mul_div_assoc _ _ _).symm)
      dsimp only [Set.mem_ofPred_eq, T] at hz ⊢; linarith [neg_abs_le z,
        show √(n : ℝ) * C / sigmaHat n ω = -(√(n : ℝ) * (-C) / sigmaHat n ω) by ring]
  rw [Real.dist_eq] at hn_gt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_sig ⊢
  linarith [(abs_sub_lt_iff.mp hn_gt).1]

/-- Under the alternative `0 < C`, the rejection probability converges to `1` (asymptotic power). -/
theorem tendsto_prob_oneSidedRejectsNullOf_of_pos {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {C σ : ℝ} (hC_pos : 0 < C)
    (hσ : 0 < σ) (hC : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - C))
      atTop W (fun _ ↦ P) P') (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P) (hsig_c : ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n})
      atTop (𝓝 1) := by
  let T (n : ℕ) ω := (√(n : ℝ) * (cHat n ω - C)) / sigmaHat n ω
  have hT := tendstoInDistribution_div_gaussianReal_std hσ hC hW HasLaw.id hsig_am hsig_c
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_nhds.mp (ProbabilityTheory.tendsto_cdf_atBot
    (μ := gaussianReal 0 1)) (ε / 4) (by positivity)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdf_nonneg _ _)] at hM
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_prob_le_and_gt_of_gaussian hT M).1)
      (ε / 4) (by positivity), (Metric.tendsto_nhds.mp (hsig_c (σ / 2) (half_pos hσ)))
      (ε / 2) (by positivity), ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).atTop_mul_const (div_pos hC_pos
      (by positivity : (0 : ℝ) < 3 * σ / 2))).eventually_ge_atTop (|z| + |M| + 1),
    eventually_ge_atTop (1 : ℕ)] with n hn_le hn_sig hn_div hn1
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have h_ge := measureReal_le_add_of_not_bad (P := P) (s := sigmaHat n)
    (A := {ω | M < T n ω}) (B := {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n})
    fun ω hb hω ↦ by
      obtain ⟨⟨hs_p, hs_hi⟩, hiff⟩ := oneSided_not_bad_bounds (C := C) hσ hsq hb
      have hpos_ge := hn_div.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC_pos.le
        hs_p hs_hi) hsq.le).trans_eq (mul_div_assoc _ _ _).symm)
      dsimp only [Set.mem_ofPred_eq, T] at hω ⊢
      exact (oneSidedRejectsNullOf_iff _ _ _ _).mpr
        (hiff.mpr (by linarith [neg_abs_le M, le_abs_self z]))
  rw [prob_gt_eq_one_sub_le (hT.forall_aemeasurable n) M] at h_ge
  rw [Real.dist_eq] at hn_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_sig
  have h_le_one : P.real {ω | oneSidedRejectsNullOf z (cHat n ω) (sigmaHat n ω) n} ≤ 1 :=
    measureReal_le_one
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [(abs_sub_lt_iff.mp hn_le).1], by linarith⟩

/-- Null-boundary 95% CI size control (`α = 1 / 20`) specialized to `crossFittedAsymmetryCoeff`. -/
theorem tendsto_prob_oneSidedRejectsNull_crossFittedAsymmetryCoeff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ} (hZ : ∀ k, AEMeasurable (Z k) P)
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX : IsProbabilityDensity f_X) (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    (hLpX : MemLp (fun ω ↦ -Real.log (f_X (Z 0 ω).1)) 2 P)
    (hLpY : MemLp (fun ω ↦ -Real.log (f_Y (Z 0 ω).2)) 2 P)
    (hnull : asymmetryCoeff (P.map fun ω ↦ (Z 0 ω).1) (P.map fun ω ↦ (Z 0 ω).2) = 0)
    (hvar_pos : 0 < Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P])
    {fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℕ → Ω → ℝ → ℝ}
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦
      crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n) P)
    (hY_meas : ∀ n, AEMeasurable (fun ω ↦
      crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n) P)
    (h_op1 : TendstoInMeasure P (fun (n : ℕ) ω ↦ WithLp.toLp 2
      ![√(n : ℝ) * (crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n -
          oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
        √(n : ℝ) * (crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n -
          oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)]) atTop 0)
    {sigmaHat : ℕ → Ω → ℝ} (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - √((1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P])|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsNull (crossFittedAsymmetryCoeff
        (fHatX₁ n ω) (fHatX₂ n ω) (fHatY₁ n ω) (fHatY₂ n ω)
        (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n) (sigmaHat n ω) n}) atTop (𝓝 (1 / 20 : ℝ)) := by
  let v := (1 / 2 : ℝ) * Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P]
  have hv_pos : 0 < v := mul_pos (by norm_num) hvar_pos
  have : IsProbabilityMeasure (gaussianReal 0 ⟨v, hv_pos.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hC := tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub
    (P' := gaussianReal 0 ⟨v, hv_pos.le⟩) (W_C := id) hZ hindep hident hfX hfY hmapX hmapY
    hLpX hLpY hX_meas hY_meas h_op1 HasLaw.id
  rw [hnull] at hC
  exact tendsto_prob_oneSidedRejectsNull_eq (Real.sqrt_pos.mpr hv_pos) hC (by
    rw [show (⟨(√v) ^ 2, sq_nonneg (√v)⟩ : ℝ≥0) = ⟨v, hv_pos.le⟩ from
      Subtype.ext (Real.sq_sqrt hv_pos.le)]; exact HasLaw.id) hsig_am hsig_c

/-- One-sided upper confidence bound `Û_z := cHat + z * sigmaHat / √n`. -/
noncomputable def oneSidedUpperCI (z cHat sigmaHat : ℝ) (n : ℕ) : ℝ :=
  cHat + z * sigmaHat / √(n : ℝ)

/-- Unapplied definitional equality for `oneSidedUpperCI`. -/
theorem oneSidedUpperCI_def (z cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedUpperCI z cHat sigmaHat n = cHat + z * sigmaHat / √(n : ℝ) := by rfl

/-- Evaluation formula for `oneSidedUpperCI`. -/
@[simp, grind =] theorem oneSidedUpperCI_apply (z cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedUpperCI z cHat sigmaHat n = cHat + z * sigmaHat / √(n : ℝ) := by rfl

/-- One-sided expanding rejection rule (`Û_z < 0`, testing `H₀ : C ≥ 0` vs. `H₁ : C < 0`). -/
def oneSidedRejectsExpandingNullOf (z cHat sigmaHat : ℝ) (n : ℕ) : Prop :=
  oneSidedUpperCI z cHat sigmaHat n < 0

/-- Unapplied definitional equality for `oneSidedRejectsExpandingNullOf`. -/
theorem oneSidedRejectsExpandingNullOf_def :
    oneSidedRejectsExpandingNullOf = fun z cHat sigmaHat n ↦
      oneSidedUpperCI z cHat sigmaHat n < 0 := by rfl

/-- Characterization of `oneSidedRejectsExpandingNullOf`. -/
@[simp, grind =] theorem oneSidedRejectsExpandingNullOf_iff (z cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedRejectsExpandingNullOf z cHat sigmaHat n ↔ cHat + z * sigmaHat / √(n : ℝ) < 0 :=
  Iff.rfl

/-- One-sided 95% asymptotic upper confidence bound `Û_{0.05}`. -/
noncomputable def oneSidedUpperCI95 (cHat sigmaHat : ℝ) (n : ℕ) : ℝ :=
  oneSidedUpperCI (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n

/-- Unapplied definitional equality for `oneSidedUpperCI95`. -/
theorem oneSidedUpperCI95_def (cHat sigmaHat : ℝ) (n : ℕ) : oneSidedUpperCI95 cHat sigmaHat n =
    oneSidedUpperCI (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n := by rfl

/-- Evaluation formula for `oneSidedUpperCI95`. -/
@[simp, grind =] theorem oneSidedUpperCI95_apply (cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedUpperCI95 cHat sigmaHat n =
      cHat + stdNormalUpperQuantile (1 / 20) * sigmaHat / √(n : ℝ) := by rfl

/-- One-sided 95% expanding rejection rule (`Û_{0.05} < 0`). -/
def oneSidedRejectsExpandingNull (cHat sigmaHat : ℝ) (n : ℕ) : Prop :=
  oneSidedRejectsExpandingNullOf (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n

/-- Unapplied definitional equality for `oneSidedRejectsExpandingNull`. -/
theorem oneSidedRejectsExpandingNull_def : oneSidedRejectsExpandingNull = fun cHat sigmaHat n ↦
    oneSidedRejectsExpandingNullOf (stdNormalUpperQuantile (1 / 20)) cHat sigmaHat n := by rfl

/-- Characterization of `oneSidedRejectsExpandingNull`. -/
@[simp, grind =] theorem oneSidedRejectsExpandingNull_iff (cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedRejectsExpandingNull cHat sigmaHat n ↔
      cHat + stdNormalUpperQuantile (1 / 20) * sigmaHat / √(n : ℝ) < 0 := Iff.rfl

private lemma oneSidedRejectsExpandingNullOf_eq_neg_rejectsNullOf (z cHat sigmaHat : ℝ) (n : ℕ) :
    oneSidedRejectsExpandingNullOf z cHat sigmaHat n ↔
      oneSidedRejectsNullOf z (-cHat) sigmaHat n := by
  simp only [oneSidedRejectsExpandingNullOf_iff, oneSidedRejectsNullOf_iff]
  constructor <;> intro h <;> linarith

private lemma tendstoInDistribution_neg_centered {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {cHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {C σ : ℝ} (hC : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - C)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (-cHat n ω - (-C)))
        atTop (fun ω' ↦ -W ω') (fun _ ↦ P) P' ∧
      HasLaw (fun ω' ↦ -W ω') (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P' := by
  have hneg := hC.continuous_comp continuous_neg
  have hC' : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (-cHat n ω - (-C)))
      atTop (fun ω' ↦ -W ω') (fun _ ↦ P) P' := by
    have hfun : (fun (n : ℕ) ω ↦ -(√(n : ℝ) * (cHat n ω - C))) =
        fun (n : ℕ) ω ↦ √(n : ℝ) * (-cHat n ω - (-C)) := by
      funext n ω; ring
    simpa only [Function.comp_def, hfun] using hneg
  have hW' : HasLaw (fun ω' ↦ -W ω') (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P' := by
    refine ⟨hW.aemeasurable.neg, ?_⟩
    rw [show (fun ω' ↦ -W ω') = (fun x : ℝ ↦ -x) ∘ W from rfl,
      ← measurable_neg.aemeasurable.map_map_of_aemeasurable hW.aemeasurable, hW.map_eq]
    simpa only [neg_zero] using
      (gaussianReal_map_neg (μ := (0 : ℝ)) (v := ⟨σ ^ 2, sq_nonneg σ⟩))
  exact ⟨hC', hW'⟩

/-- At the null boundary `C = 0`, the one-sided expanding test has asymptotic rejection
probability `1 - Φ(z)` for any critical value `z : ℝ`. -/
theorem tendsto_prob_oneSidedRejectsExpandingNullOf_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hC : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - 0)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0))
    (z : ℝ) : Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsExpandingNullOf z (cHat n ω)
      (sigmaHat n ω) n}) atTop (𝓝 (1 - cdf (gaussianReal 0 1) z)) := by
  obtain ⟨hC', hW'⟩ := tendstoInDistribution_neg_centered hC hW
  rw [neg_zero] at hC'
  simpa only [oneSidedRejectsExpandingNullOf_eq_neg_rejectsNullOf] using
    tendsto_prob_oneSidedRejectsNullOf_eq hσ hC' hW' hsig_am hsig_c z

/-- At level `α ∈ (0, 1)`, using `z_α = stdNormalUpperQuantile α` gives asymptotic size `α` for
the expanding null-boundary test. -/
theorem tendsto_prob_oneSidedRejectsExpandingNullOf_eq_alpha {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {σ α : ℝ} (hσ : 0 < σ)
    (hα0 : 0 < α) (hα1 : α < 1) (hC : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - 0)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsExpandingNullOf (stdNormalUpperQuantile α)
      (cHat n ω) (sigmaHat n ω) n}) atTop (𝓝 α) := by
  simpa only [cdf_gaussianReal_stdNormalUpperQuantile hα0 hα1, sub_sub_cancel] using
    tendsto_prob_oneSidedRejectsExpandingNullOf_eq hσ hC hW hsig_am hsig_c
      (stdNormalUpperQuantile α)

/-- Asymptotic size control at `α = 1 / 20` for the one-sided 95% expanding CI test. -/
theorem tendsto_prob_oneSidedRejectsExpandingNull_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hC : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - 0)) atTop W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsExpandingNull (cHat n ω) (sigmaHat n ω) n})
      atTop (𝓝 (1 / 20 : ℝ)) :=
  tendsto_prob_oneSidedRejectsExpandingNullOf_eq_alpha hσ (by norm_num) (by norm_num) hC hW hsig_am
    hsig_c

/-- Under the strict expanding null interior `0 < C`, the upper-CI rejection probability converges
to `0`. -/
theorem tendsto_prob_oneSidedRejectsExpandingNullOf_of_pos {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {C σ : ℝ} (hC_pos : 0 < C)
    (hσ : 0 < σ) (hC : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - C))
      atTop W (fun _ ↦ P) P') (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P) (hsig_c : ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsExpandingNullOf z (cHat n ω)
      (sigmaHat n ω) n}) atTop (𝓝 0) := by
  obtain ⟨hC', hW'⟩ := tendstoInDistribution_neg_centered hC hW
  simpa only [oneSidedRejectsExpandingNullOf_eq_neg_rejectsNullOf] using
    tendsto_prob_oneSidedRejectsNullOf_of_lt_zero (neg_lt_zero.mpr hC_pos) hσ hC' hW' hsig_am
      hsig_c z

/-- Under the expanding alternative `C < 0`, the upper-CI rejection probability converges to `1`.
-/
theorem tendsto_prob_oneSidedRejectsExpandingNullOf_of_lt_zero {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {cHat sigmaHat : ℕ → Ω → ℝ} {W : Ω' → ℝ} {C σ : ℝ} (hC_lt : C < 0)
    (hσ : 0 < σ) (hC : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (cHat n ω - C))
      atTop W (fun _ ↦ P) P') (hW : HasLaw W (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P')
    (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P) (hsig_c : ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - σ|}) atTop (𝓝 0)) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsExpandingNullOf z (cHat n ω)
      (sigmaHat n ω) n}) atTop (𝓝 1) := by
  obtain ⟨hC', hW'⟩ := tendstoInDistribution_neg_centered hC hW
  simpa only [oneSidedRejectsExpandingNullOf_eq_neg_rejectsNullOf] using
    tendsto_prob_oneSidedRejectsNullOf_of_pos (neg_pos.mpr hC_lt) hσ hC' hW' hsig_am hsig_c z

/-- Null-boundary 95% expanding-CI size control (`α = 1 / 20`) specialized to
`crossFittedAsymmetryCoeff`. -/
theorem tendsto_prob_oneSidedRejectsExpandingNull_crossFittedAsymmetryCoeff {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ × ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {f_X f_Y : ℝ → ℝ}
    (hfX : IsProbabilityDensity f_X) (hfY : IsProbabilityDensity f_Y)
    (hmapX : P.map (fun ω ↦ (Z 0 ω).1) = volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
    (hmapY : P.map (fun ω ↦ (Z 0 ω).2) = volume.withDensity fun y ↦ ENNReal.ofReal (f_Y y))
    (hLpX : MemLp (fun ω ↦ -Real.log (f_X (Z 0 ω).1)) 2 P)
    (hLpY : MemLp (fun ω ↦ -Real.log (f_Y (Z 0 ω).2)) 2 P)
    (hnull : asymmetryCoeff (P.map fun ω ↦ (Z 0 ω).1) (P.map fun ω ↦ (Z 0 ω).2) = 0)
    (hvar_pos : 0 < Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P])
    {fHatX₁ fHatX₂ fHatY₁ fHatY₂ : ℕ → Ω → ℝ → ℝ}
    (hX_meas : ∀ n, AEMeasurable (fun ω ↦
      crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n) P)
    (hY_meas : ∀ n, AEMeasurable (fun ω ↦
      crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n) P)
    (h_op1 : TendstoInMeasure P (fun (n : ℕ) ω ↦ WithLp.toLp 2
      ![√(n : ℝ) * (crossFittedEntropy (fHatX₁ n ω) (fHatX₂ n ω) (fun k ↦ (Z k ω).1) n -
          oracleCrossFittedEntropy f_X (fun k ↦ (Z k ω).1) n),
        √(n : ℝ) * (crossFittedEntropy (fHatY₁ n ω) (fHatY₂ n ω) (fun k ↦ (Z k ω).2) n -
          oracleCrossFittedEntropy f_Y (fun k ↦ (Z k ω).2) n)]) atTop 0)
    {sigmaHat : ℕ → Ω → ℝ} (hsig_am : ∀ n, AEMeasurable (sigmaHat n) P)
    (hsig_c : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |sigmaHat n ω - √((1 / 2 : ℝ) *
      Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P])|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | oneSidedRejectsExpandingNull (crossFittedAsymmetryCoeff
        (fHatX₁ n ω) (fHatX₂ n ω) (fHatY₁ n ω) (fHatY₂ n ω)
        (fun k ↦ (Z k ω).1) (fun k ↦ (Z k ω).2) n) (sigmaHat n ω) n}) atTop (𝓝 (1 / 20 : ℝ)) := by
  let v := (1 / 2 : ℝ) * Var[fun ω ↦ -Real.log (f_X (Z 0 ω).1) + Real.log (f_Y (Z 0 ω).2); P]
  have hv_pos : 0 < v := mul_pos (by norm_num) hvar_pos
  have : IsProbabilityMeasure (gaussianReal 0 ⟨v, hv_pos.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hC := tendstoInDistribution_sqrt_mul_crossFittedAsymmetryCoeff_sub
    (P' := gaussianReal 0 ⟨v, hv_pos.le⟩) (W_C := id) hZ hindep hident hfX hfY hmapX hmapY
    hLpX hLpY hX_meas hY_meas h_op1 HasLaw.id
  rw [hnull] at hC
  exact tendsto_prob_oneSidedRejectsExpandingNull_eq (Real.sqrt_pos.mpr hv_pos) hC (by
    rw [show (⟨(√v) ^ 2, sq_nonneg (√v)⟩ : ℝ≥0) = ⟨v, hv_pos.le⟩ from
      Subtype.ext (Real.sq_sqrt hv_pos.le)]; exact HasLaw.id) hsig_am hsig_c

end OneSidedCI

end Papers.arxiv_2311_04696
