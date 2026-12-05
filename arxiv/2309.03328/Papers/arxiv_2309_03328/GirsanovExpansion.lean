module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.GirsanovPerturbation
import PaperLib.Probability.Distributions.GaussianTrigonometric
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Perturbative Girsanov Expansion in Coupling Strength (Eq. (26))

This module formalizes the finite-time perturbative Girsanov expansion (Section 2, Eq. (26)) of
`arXiv:2309.03328v1` for weak anharmonic coupling `lam ε j l = ε * lam₀ j l` strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform OU `L^p` Moment Bounds**: finite `L^p` integrability (`memLp_ouDuhamelProcess_any`),
   uniform-in-`s ≤ t` coordinate moment bounds via `HasGaussianLaw` and
   `integral_sub_pow_two_mul_gaussianReal`, and Riemann-sum `L^p` integrability of time integrals.
2. **Uniform Exponential Integrability & Scaling**: scaling identities in `ε`, uniform `L^2`
   moments of `exp |ΔF_ε + ∫ W_ε|` via `stochasticExp_rpow_indist`.
3. **Finite-`t` Eq. (26) `O(|ε|³)` Expansion**: rigorous remainder bounds in raw, covariance
   (truncated expectation), and coupled-SDE forms, plus unit normalization `∫ Z_ε = 1`.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

/-! ### 1. Exponential Taylor Bound and Uniform OU `L^p` Moment Bounds -/

section UniformOUMoments

private lemma abs_exp_neg_sub_one_sub_le (x : ℝ) :
    |Real.exp (-x) - (1 - x)| ≤ (1 / 2 : ℝ) * x ^ 2 * Real.exp |x| := by
  have hgen (u : ℝ) : |Real.exp u - 1 - u| ≤ (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := by
    let F : ℝ → ℝ := fun θ ↦ Real.exp (θ * u) + (1 - θ) * u * Real.exp (θ * u)
    have hderiv (θ : ℝ) : HasDerivAt F ((1 - θ) * u ^ 2 * Real.exp (θ * u)) θ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * u)) (Real.exp (θ * u) * u) θ := by
        simpa [mul_one] using ((hasDerivAt_id' θ).mul_const u).exp
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * u) (-u) θ := by
        simpa using ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id' θ)).mul_const u
      have h3 : HasDerivAt (fun s : ℝ ↦ ((1 - s) * u) * Real.exp (s * u))
          ((-u) * Real.exp (θ * u) + ((1 - θ) * u) * (Real.exp (θ * u) * u)) θ :=
        h2.mul h1
      refine (h1.add h3).congr_deriv ?_
      ring
    have hcont : Continuous (fun θ : ℝ ↦ (1 - θ) * u ^ 2 * Real.exp (θ * u)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      (hcont.intervalIntegrable 0 1)
    have hF1 : F 1 = Real.exp u := by simp [F]
    have hF0 : F 0 = 1 + u := by simp [F]
    rw [hF1, hF0] at hftc
    have hsub : Real.exp u - 1 - u =
        ∫ θ in (0 : ℝ)..1, (1 - θ) * u ^ 2 * Real.exp (θ * u) := by linarith
    rw [hsub]
    have hmono : ∫ θ in (0 : ℝ)..1, ‖(1 - θ) * u ^ 2 * Real.exp (θ * u)‖ ≤
        ∫ θ in (0 : ℝ)..1, (1 - θ) * (u ^ 2 * Real.exp |u|) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont.norm.intervalIntegrable 0 1)
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
        fun θ hθ ↦ ?_
      have h1m : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1m, abs_of_nonneg (sq_nonneg u),
        abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)) h1m
      exact Real.exp_le_exp.mpr ((le_abs_self (θ * u)).trans (by
        rw [abs_mul, abs_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (abs_nonneg u) hθ.2))
    have hrhs : ∫ θ in (0 : ℝ)..1, (1 - θ) * (u ^ 2 * Real.exp |u|) =
        (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := by
      have hid : ∫ θ in (0 : ℝ)..1, (1 - θ) = (1 / 2 : ℝ) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun θ : ℝ ↦ θ - θ ^ 2 / 2)
          (fun θ _ ↦ by simpa using (hasDerivAt_id' θ).fun_sub ((hasDerivAt_pow 2 θ).div_const 2))
          ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
        norm_num at h
        exact h
      rw [intervalIntegral.integral_mul_const, hid]
      ring
    calc |∫ θ in (0 : ℝ)..1, (1 - θ) * u ^ 2 * Real.exp (θ * u)|
        ≤ ∫ θ in (0 : ℝ)..1, ‖(1 - θ) * u ^ 2 * Real.exp (θ * u)‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ θ in (0 : ℝ)..1, (1 - θ) * (u ^ 2 * Real.exp |u|) := hmono
      _ = (1 / 2 : ℝ) * u ^ 2 * Real.exp |u| := hrhs
  have h1 := hgen (-x)
  rw [abs_neg, neg_sq] at h1
  rwa [show Real.exp (-x) - (1 - x) = Real.exp (-x) - 1 - (-x) by ring]

private lemma isBrownianReal_multiWienerCoord {N : ℕ} (j : Fin N) :
    IsBrownianReal (multiWienerCoord j) (multiWienerMeasure (Fin N)) :=
  ⟨(isFilteredPreBrownianReal_multiWienerCoord j).toIsPreBrownianReal,
    .of_forall (continuous_multiWienerCoord j)⟩

private lemma iIndepFun_multiWienerCoord {N : ℕ} :
    iIndepFun (fun (j : Fin N) (ω : MultiWienerSpace (Fin N)) t ↦ multiWienerCoord j t ω)
      (multiWienerMeasure (Fin N)) := by
  rw [multiWienerMeasure_def]
  exact iIndepFun_pi fun j ↦ (measurable_pi_iff.mpr fun t ↦
    measurable_gluedWienerProcess t).aemeasurable

/-- At every time `s : ℝ≥0` and finite exponent `p : ℝ≥0`, `ouDuhamelProcess m M ζ T ... 0 s`
belongs to `L^p(multiWienerMeasure (Fin N))`. -/
theorem memLp_ouDuhamelProcess_any {N : ℕ} (m M ζ T : Fin N → ℝ) (s p : ℝ≥0) :
    MemLp (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s) p
      (multiWienerMeasure (Fin N)) :=
  (hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
    iIndepFun_multiWienerCoord s).memLp ENNReal.coe_ne_top

private def coordProjCLM {N : ℕ} (x : Fin N ⊕ Fin N) : PhaseSpace N →L[ℝ] ℝ :=
  ⟨⟨⟨fun v ↦ v.ofLp x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    (continuous_apply x).comp (PiLp.continuous_ofLp 2 fun _ : Fin N ⊕ Fin N ↦ ℝ)⟩

private lemma hasGaussianLaw_ouCoord {N : ℕ} (m M ζ T : Fin N → ℝ) (s : ℝ≥0)
    (x : Fin N ⊕ Fin N) :
    HasGaussianLaw (fun ω ↦
      (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x)
      (multiWienerMeasure (Fin N)) :=
  (hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
    iIndepFun_multiWienerCoord s).map_fun (coordProjCLM x)

private lemma integral_ouCoord_eq_zero {N : ℕ} (m M ζ T : Fin N → ℝ) (s : ℝ≥0)
    (x : Fin N ⊕ Fin N) :
    ∫ ω, (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x
      ∂(multiWienerMeasure (Fin N)) = 0 := by
  have hint := (memLp_ouDuhamelProcess_any m M ζ T s 2).integrable one_le_two
  change ∫ ω, coordProjCLM x (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω)
      ∂(multiWienerMeasure (Fin N)) = 0
  rw [(coordProjCLM x).integral_comp_comm hint,
    integral_ouDuhamelProcess_zero_eq_zero m M ζ T isBrownianReal_multiWienerCoord s, map_zero]

private lemma variance_ouCoord_eq {N : ℕ} (m M ζ T : Fin N → ℝ) (s : ℝ≥0) (x : Fin N ⊕ Fin N) :
    Var[fun ω ↦ (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x;
      multiWienerMeasure (Fin N)] = ouSameTimeCov m M ζ T s x x := by
  rw [← covariance_self (hasGaussianLaw_ouCoord m M ζ T s x).aemeasurable]
  exact covariance_ouDuhamelProcess_same_time m M ζ T isBrownianReal_multiWienerCoord
    iIndepFun_multiWienerCoord s x x

private lemma continuous_ouSameTimeCov_entry {N : ℕ} (m M ζ T : Fin N → ℝ) (x y : Fin N ⊕ Fin N) :
    Continuous fun s : ℝ≥0 ↦ ouSameTimeCov m M ζ T s x y := by
  simp_rw [ouSameTimeCov_apply, Matrix.matrixIntervalIntegral_apply]
  have hcont : Continuous fun u : ℝ ↦
      (NormedSpace.exp (-u • driftMatrix m M ζ) *
        (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
        NormedSpace.exp (-u • (driftMatrix m M ζ)ᵀ)) x y :=
    (continuous_apply y).comp ((continuous_apply x).comp
      (((Matrix.continuous_exp_smul _).comp continuous_neg |>.matrix_mul continuous_const)
        |>.matrix_mul ((Matrix.continuous_exp_smul _).comp continuous_neg)))
  exact (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0).comp
    NNReal.continuous_coe

private lemma exists_integral_ouCoord_pow_bound {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0)
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin N ⊕ Fin N, ∀ s ≤ t,
      ∫ ω, ((ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x) ^ (2 * n)
        ∂(multiWienerMeasure (Fin N)) ≤ C := by
  have hbd (x : Fin N ⊕ Fin N) : ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ s ≤ t,
      |ouSameTimeCov m M ζ T s x x| ≤ Cx := by
    obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ≥0) t) (continuous_ouSameTimeCov_entry m M ζ T x x).continuousOn
    exact ⟨max Cx 0, le_max_right _ _, fun s hs ↦ (hCx s ⟨zero_le, hs⟩).trans (le_max_left _ _)⟩
  choose Cx hCx_nn hCx using hbd
  let V : ℝ := ∑ x : Fin N ⊕ Fin N, Cx x
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun x _ ↦ hCx_nn x
  refine ⟨V ^ n * ((2 * n - 1 : ℕ).doubleFactorial : ℝ), by positivity, fun x s hs ↦ ?_⟩
  let P := multiWienerMeasure (Fin N)
  let Z : MultiWienerSpace (Fin N) → ℝ :=
    fun ω ↦ (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x
  have hG := hasGaussianLaw_ouCoord m M ζ T s x
  have hm0 := integral_ouCoord_eq_zero m M ζ T s x
  have hvar := variance_ouCoord_eq m M ζ T s x
  have hmap : ∫ ω, (Z ω) ^ (2 * n) ∂P = ∫ y : ℝ, (y - 0) ^ (2 * n) ∂(P.map Z) := by
    rw [integral_map hG.aemeasurable (by fun_prop)]
    simp only [sub_zero]; rfl
  rw [hmap, hG.map_eq_gaussianReal, hm0,
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 _ n]
  have hvar_nn : 0 ≤ Var[Z; P] := variance_nonneg Z P
  rw [Real.coe_toNNReal _ hvar_nn, hvar]
  have hcov_le : ouSameTimeCov m M ζ T s x x ≤ V := by
    have hxV : Cx x ≤ V := Finset.single_le_sum (fun y _ ↦ hCx_nn y) (Finset.mem_univ x)
    exact (le_abs_self _).trans ((hCx x s hs).trans hxV)
  have hcov_nn : 0 ≤ ouSameTimeCov m M ζ T s x x := hvar.symm ▸ hvar_nn
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcov_nn hcov_le n) (Nat.cast_nonneg _)

end UniformOUMoments

/-! ### 1b. Polynomial Growth Bounds and Time-Integral `L^p` Moments -/

section PolynomialBoundsAndTimeIntegrals

private lemma memLp_ouCoord {N : ℕ} (m M ζ T : Fin N → ℝ) (s p : ℝ≥0) (x : Fin N ⊕ Fin N) :
    MemLp (fun ω ↦ (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω).ofLp x)
      p (multiWienerMeasure (Fin N)) :=
  (hasGaussianLaw_ouCoord m M ζ T s x).memLp ENNReal.coe_ne_top

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (add_nonneg ha hb) h1 n
  have h3 : (max a b) ^ n ≤ a ^ n + b ^ n := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha n]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb n]
  calc (a + b) ^ n ≤ 2 ^ n * (max a b) ^ n := by simpa [mul_pow] using h2
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma abs_sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    |∑ i ∈ s, f i| ^ n ≤ (s.card : ℝ) ^ n * ∑ i ∈ s, |f i| ^ n := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Nat.ne_of_gt hn]
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ |f i|) hne
    have hsum : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * |f i₀| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i hi ↦ hmax i hi).trans_eq (by simp [nsmul_eq_mul])
    have hpow : |∑ i ∈ s, f i| ^ n ≤ ((s.card : ℝ) * |f i₀|) ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) hsum n
    have hi_sum : |f i₀| ^ n ≤ ∑ i ∈ s, |f i| ^ n :=
      Finset.single_le_sum (f := fun i ↦ |f i| ^ n)
        (fun i _ ↦ pow_nonneg (abs_nonneg (f i)) n) hi₀
    calc |∑ i ∈ s, f i| ^ n ≤ (s.card : ℝ) ^ n * |f i₀| ^ n := by simpa [mul_pow] using hpow
      _ ≤ (s.card : ℝ) ^ n * ∑ i ∈ s, |f i| ^ n := mul_le_mul_of_nonneg_left hi_sum (by positivity)

private lemma continuous_posCoord {N : ℕ} (j : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ posCoord v j) := by
  rw [posCoord_def]
  exact (continuous_apply (Sum.inl j)).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_momCoord {N : ℕ} (j : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ momCoord v j) := by
  rw [momCoord_def]
  exact (continuous_apply (Sum.inr j)).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_bulkObservableOmega {N : ℕ} (m : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    Continuous (bulkObservableOmega m lam κ α) := by
  simp_rw [bulkObservableOmega_def, rightHeatFlux_apply, pairForce_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun β _ ↦ ?_)
  refine (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
    ((continuous_posCoord α).sub (continuous_posCoord β))))).mul ?_
  exact ((continuous_momCoord α).div_const _).add ((continuous_momCoord β).div_const _)

private lemma continuous_girsanovBoundaryF {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovBoundaryF m ζ T lam κ) := by
  simp_rw [girsanovBoundaryF_def, pairForce_apply]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (continuous_finsetSum _ fun l _ ↦
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      ((continuous_posCoord j).sub (continuous_posCoord l)))))).mul (continuous_momCoord j)

private lemma continuous_girsanovW123 {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (fun v : PhaseSpace N ↦
      girsanovW1 m M ζ T lam κ v + girsanovW2 m ζ T lam κ v + girsanovW3 m ζ T lam κ v) := by
  have hc1 : Continuous (girsanovW1 m M ζ T lam κ) := by
    simp_rw [girsanovW1_def]
    exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
      ((continuous_const.mul (continuous_posCoord j)).div_const _).mul
        (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l))))
  have hc2 : Continuous (girsanovW2 m ζ T lam κ) := by
    simp_rw [girsanovW2_def]
    exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
      ((continuous_const.mul (continuous_momCoord j)).div_const _).mul
        (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l))))
  have hc3 : Continuous (girsanovW3 m ζ T lam κ) := by
    simp_rw [girsanovW3_def]
    exact (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
      (((continuous_const.mul (continuous_momCoord j)).div_const _).mul
        (Real.continuous_cos.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l))))).mul
        (((continuous_momCoord j).div_const _).sub ((continuous_momCoord l).div_const _))).neg
  exact (hc1.add hc2).add hc3

private lemma continuous_girsanovW4 {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovW4 m ζ T lam κ) := by
  simp_rw [girsanovW4_def]
  exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
    continuous_finsetSum _ fun l' _ ↦
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        ((continuous_posCoord j).sub (continuous_posCoord l))))).mul
        (Real.continuous_sin.comp (continuous_const.mul
          ((continuous_posCoord j).sub (continuous_posCoord l'))))

private lemma abs_coord_le_one_add_sumSq {N : ℕ} (v : PhaseSpace N) (x : Fin N ⊕ Fin N) :
    |v.ofLp x| ≤ 1 + ∑ y : Fin N ⊕ Fin N, (v.ofLp y) ^ 2 := by
  have h1 : |v.ofLp x| ≤ 1 + (v.ofLp x) ^ 2 := by
    nlinarith [sq_nonneg (|v.ofLp x| - 1), sq_abs (v.ofLp x)]
  have h2 : (v.ofLp x) ^ 2 ≤ ∑ y : Fin N ⊕ Fin N, (v.ofLp y) ^ 2 :=
    Finset.single_le_sum (fun y _ ↦ sq_nonneg _) (Finset.mem_univ x)
  linarith

private lemma abs_coord_mul_le_sumSq {N : ℕ} (v : PhaseSpace N) (x y : Fin N ⊕ Fin N) :
    |v.ofLp x * v.ofLp y| ≤ 2 * (1 + ∑ z : Fin N ⊕ Fin N, (v.ofLp z) ^ 2) := by
  have h1 : |v.ofLp x * v.ofLp y| ≤ (v.ofLp x) ^ 2 + (v.ofLp y) ^ 2 := by
    rw [abs_mul]
    have h := two_mul_le_add_sq |v.ofLp x| |v.ofLp y|
    rw [sq_abs, sq_abs] at h
    linarith [mul_nonneg (abs_nonneg (v.ofLp x)) (abs_nonneg (v.ofLp y))]
  have hx : (v.ofLp x) ^ 2 ≤ ∑ z : Fin N ⊕ Fin N, (v.ofLp z) ^ 2 :=
    Finset.single_le_sum (fun z _ ↦ sq_nonneg _) (Finset.mem_univ x)
  have hy : (v.ofLp y) ^ 2 ≤ ∑ z : Fin N ⊕ Fin N, (v.ofLp z) ^ 2 :=
    Finset.single_le_sum (fun z _ ↦ sq_nonneg _) (Finset.mem_univ y)
  linarith

private lemma abs_bulkObservableOmega_le_quad {N : ℕ} (m : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : PhaseSpace N,
      |bulkObservableOmega m lam κ α v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) := by
  let A : ℝ := (1 / 2 : ℝ) * ∑ β ∈ Finset.univ.filter (α < ·),
    |lam α β * κ| * (|(m α)⁻¹| + |(m β)⁻¹|)
  refine ⟨A, by positivity, fun v ↦ ?_⟩
  rw [bulkObservableOmega_apply, rightHeatFlux_apply, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  dsimp only [A]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [abs_mul]
  have hf := abs_pairForce_le lam κ α β (posCoord v α - posCoord v β)
  have hm : |momCoord v α / m α + momCoord v β / m β| ≤
      (|(m α)⁻¹| + |(m β)⁻¹|) * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) := by
    have ha := abs_coord_le_one_add_sumSq v (Sum.inr α)
    have hb := abs_coord_le_one_add_sumSq v (Sum.inr β)
    have h1 := mul_le_mul_of_nonneg_left ha (abs_nonneg (m α)⁻¹)
    have h2 := mul_le_mul_of_nonneg_left hb (abs_nonneg (m β)⁻¹)
    calc |momCoord v α / m α + momCoord v β / m β|
        ≤ |momCoord v α * (m α)⁻¹| + |momCoord v β * (m β)⁻¹| := by
          simpa [div_eq_mul_inv] using abs_add_le (momCoord v α / m α) (momCoord v β / m β)
      _ = |(m α)⁻¹| * |v.ofLp (Sum.inr α)| + |(m β)⁻¹| * |v.ofLp (Sum.inr β)| := by
          simp only [abs_mul, momCoord_apply, mul_comm]
      _ ≤ |(m α)⁻¹| * (1 + ∑ x, (v.ofLp x) ^ 2) + |(m β)⁻¹| * (1 + ∑ x, (v.ofLp x) ^ 2) := by
          linarith
      _ = (|(m α)⁻¹| + |(m β)⁻¹|) * (1 + ∑ x, (v.ofLp x) ^ 2) := by ring
  calc |pairForce lam κ α β (posCoord v α - posCoord v β)| *
        |momCoord v α / m α + momCoord v β / m β|
      ≤ |lam α β * κ| * ((|(m α)⁻¹| + |(m β)⁻¹|) * (1 + ∑ x, (v.ofLp x) ^ 2)) :=
        mul_le_mul hf hm (abs_nonneg _) (abs_nonneg _)
    _ = |lam α β * κ| * (|(m α)⁻¹| + |(m β)⁻¹|) * (1 + ∑ x, (v.ofLp x) ^ 2) := by ring

private lemma abs_girsanovBoundaryF_le_quad {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : PhaseSpace N,
      |girsanovBoundaryF m ζ T lam κ v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) := by
  let A : ℝ := ∑ j : Fin N, |(1 / (2 * ζ j * m j * T j))| * ∑ l ∈ Finset.univ.erase j, |lam j l * κ|
  refine ⟨A, Finset.sum_nonneg fun j _ ↦ by positivity, fun v ↦ ?_⟩
  rw [girsanovBoundaryF_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul]
  have hs : |∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord v j - posCoord v l)| ≤
      ∑ l ∈ Finset.univ.erase j, |lam j l * κ| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ abs_pairForce_le _ _ _ _ _)
  have hp : |momCoord v j| ≤ 1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2 := by
    rw [momCoord_apply]; exact abs_coord_le_one_add_sumSq v (Sum.inr j)
  calc |1 / (2 * ζ j * m j * T j)| *
        |∑ l ∈ Finset.univ.erase j, pairForce lam κ j l (posCoord v j - posCoord v l)| *
        |momCoord v j|
      ≤ |1 / (2 * ζ j * m j * T j)| * (∑ l ∈ Finset.univ.erase j, |lam j l * κ|) *
          (1 + ∑ x, (v.ofLp x) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hp (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma abs_girsanovW123_le_quad {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : PhaseSpace N,
      |girsanovW1 m M ζ T lam κ v + girsanovW2 m ζ T lam κ v + girsanovW3 m ζ T lam κ v| ≤
        A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) := by
  let A1 : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, |lam j l * κ * M j / (2 * ζ j * m j * T j)|
  let A2 : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, |lam j l * κ * ζ j / (2 * ζ j * m j * T j)|
  let A3 : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j,
    |lam j l * κ ^ 2 / (2 * ζ j * m j * T j)| * (2 * (|(m j)⁻¹| + |(m l)⁻¹|))
  have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA2 : 0 ≤ A2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA3 : 0 ≤ A3 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨A1 + A2 + A3, by positivity, fun v ↦ ?_⟩
  let S := 1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2
  have hS : 0 ≤ S := by positivity
  have hw1 : |girsanovW1 m M ζ T lam κ v| ≤ A1 * S := by
    rw [girsanovW1_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [show lam j l * κ * M j * posCoord v j / (2 * ζ j * m j * T j) *
        Real.sin (κ * (posCoord v j - posCoord v l)) =
        (lam j l * κ * M j / (2 * ζ j * m j * T j)) *
        (posCoord v j * Real.sin (κ * (posCoord v j - posCoord v l))) by ring, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    rw [posCoord_apply]; exact abs_coord_le_one_add_sumSq v (Sum.inl j)
  have hw2 : |girsanovW2 m ζ T lam κ v| ≤ A2 * S := by
    rw [girsanovW2_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [show lam j l * κ * ζ j * momCoord v j / (2 * ζ j * m j * T j) *
        Real.sin (κ * (posCoord v j - posCoord v l)) =
        (lam j l * κ * ζ j / (2 * ζ j * m j * T j)) *
        (momCoord v j * Real.sin (κ * (posCoord v j - posCoord v l))) by ring, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    rw [momCoord_apply]; exact abs_coord_le_one_add_sumSq v (Sum.inr j)
  have hw3 : |girsanovW3 m ζ T lam κ v| ≤ A3 * S := by
    rw [girsanovW3_apply, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [show lam j l * κ ^ 2 * momCoord v j / (2 * ζ j * m j * T j) *
        Real.cos (κ * (posCoord v j - posCoord v l)) * (momCoord v j / m j - momCoord v l / m l) =
        (lam j l * κ ^ 2 / (2 * ζ j * m j * T j)) *
        (Real.cos (κ * (posCoord v j - posCoord v l)) *
          ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
            (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)))) by
      simp [momCoord_apply]; ring, abs_mul,
      mul_assoc (|lam j l * κ ^ 2 / (2 * ζ j * m j * T j)|)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul]
    have hc : |Real.cos (κ * (posCoord v j - posCoord v l))| ≤ 1 := Real.abs_cos_le_one _
    have hp : |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
        (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))| ≤
        2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S := by
      have hjj := mul_le_mul_of_nonneg_left (abs_coord_mul_le_sumSq v (Sum.inr j) (Sum.inr j))
        (abs_nonneg (m j)⁻¹)
      have hjl := mul_le_mul_of_nonneg_left (abs_coord_mul_le_sumSq v (Sum.inr j) (Sum.inr l))
        (abs_nonneg (m l)⁻¹)
      calc |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
            (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))|
          ≤ |(m j)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)| +
              |(m l)⁻¹| * |v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)| := by
            simpa [abs_mul] using abs_sub
              ((m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)))
              ((m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l)))
        _ ≤ |(m j)⁻¹| * (2 * S) + |(m l)⁻¹| * (2 * S) := by linarith
        _ = 2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S := by ring
    calc |Real.cos (κ * (posCoord v j - posCoord v l))| *
          |(m j)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr j)) -
            (m l)⁻¹ * (v.ofLp (Sum.inr j) * v.ofLp (Sum.inr l))|
        ≤ 1 * (2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S) := mul_le_mul hc hp (abs_nonneg _) zero_le_one
      _ = 2 * (|(m j)⁻¹| + |(m l)⁻¹|) * S := one_mul _
  linarith [abs_add_le (girsanovW1 m M ζ T lam κ v) (girsanovW2 m ζ T lam κ v),
    abs_add_le (girsanovW1 m M ζ T lam κ v + girsanovW2 m ζ T lam κ v)
      (girsanovW3 m ζ T lam κ v)]

private lemma abs_girsanovW4_le_const {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : PhaseSpace N, |girsanovW4 m ζ T lam κ v| ≤ A := by
  let A : ℝ := ∑ j : Fin N, ∑ l ∈ Finset.univ.erase j, ∑ l' ∈ Finset.univ.erase j,
    |lam j l * lam j l' * κ ^ 2 / (4 * ζ j * m j * T j)|
  refine ⟨A, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun v ↦ ?_⟩
  rw [girsanovW4_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l' _ ↦ ?_)
  rw [abs_mul, abs_mul]
  calc |lam j l * lam j l' * κ ^ 2 / (4 * ζ j * m j * T j)| *
        |Real.sin (κ * (posCoord v j - posCoord v l))| *
        |Real.sin (κ * (posCoord v j - posCoord v l'))|
      ≤ |lam j l * lam j l' * κ ^ 2 / (4 * ζ j * m j * T j)| * 1 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_sin_le_one _
    _ = _ := by ring

private lemma exists_quad_lintegral_bound {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0)
    (n : ℕ) (hn : 1 ≤ n) {g : PhaseSpace N → ℝ} (hg_cont : Continuous g)
    {A : ℝ} (hA : 0 ≤ A)
    (hg_bd : ∀ v : PhaseSpace N, |g v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ t,
      AEStronglyMeasurable (fun ω ↦ g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω))
          (multiWienerMeasure (Fin N)) ∧
        MemLp (fun ω ↦ g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω))
          (n : ℕ) (multiWienerMeasure (Fin N)) ∧
        ∫⁻ ω, ‖g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω)‖ₑ ^ (n : ℝ)
          ∂(multiWienerMeasure (Fin N)) ≤ ENNReal.ofReal B := by
  let P := multiWienerMeasure (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  obtain ⟨C, hC_nn, hC⟩ := exists_integral_ouCoord_pow_bound m M ζ T t n
  let d : ℕ := Fintype.card (Fin N ⊕ Fin N)
  let B : ℝ := A ^ n * 2 ^ n * (1 + (d : ℝ) ^ n * (d : ℝ) * C)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨B, hB_nn, fun s hs ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ g (φ s ω)) P :=
    hg_cont.comp_aestronglyMeasurable
      (hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
        iIndepFun_multiWienerCoord s).aemeasurable.aestronglyMeasurable
  have hpow_int (x : Fin N ⊕ Fin N) :
      Integrable (fun ω ↦ ((φ s ω).ofLp x) ^ (2 * n)) P := by
    have hmp := (memLp_ouCoord m M ζ T s (2 * n : ℕ) x).integrable_norm_pow (by positivity)
    refine hmp.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  have hdom_int : Integrable (fun ω ↦ A ^ n * 2 ^ n * (1 + (d : ℝ) ^ n *
      ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ (2 * n))) P :=
    ((integrable_const 1).add ((integrable_finsetSum Finset.univ fun x _ ↦
      hpow_int x).const_mul _)).const_mul _
  have hpt (ω : MultiWienerSpace (Fin N)) :
      ‖g (φ s ω)‖ ^ (n : ℝ) ≤ A ^ n * 2 ^ n * (1 + (d : ℝ) ^ n *
        ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ (2 * n)) := by
    rw [Real.norm_eq_abs, Real.rpow_natCast]
    have h1 : |g (φ s ω)| ^ n ≤ (A * (1 + ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ 2)) ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) (hg_bd (φ s ω)) n
    have h2 : (1 + ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ 2) ^ n ≤
        2 ^ n * (1 + (∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ 2) ^ n) := by
      simpa only [one_pow] using add_pow_le_two_pow_mul zero_le_one
        (Finset.sum_nonneg fun x _ ↦ sq_nonneg _) n
    have h3 : (∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ 2) ^ n ≤
        (d : ℝ) ^ n * ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ (2 * n) := by
      have ha := abs_sum_pow_le_card_pow_mul_sum_pow Finset.univ
        (fun x : Fin N ⊕ Fin N ↦ ((φ s ω).ofLp x) ^ 2) hn
      rw [abs_of_nonneg (Finset.sum_nonneg fun x _ ↦ sq_nonneg _), Finset.card_univ] at ha
      refine ha.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by positivity))
      rw [abs_of_nonneg (sq_nonneg _), ← pow_mul, mul_comm 2 n]
    calc |g (φ s ω)| ^ n ≤ A ^ n * (1 + ∑ x, ((φ s ω).ofLp x) ^ 2) ^ n := by
          simpa [mul_pow] using h1
      _ ≤ A ^ n * (2 ^ n * (1 + (d : ℝ) ^ n * ∑ x, ((φ s ω).ofLp x) ^ (2 * n))) :=
          mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (pow_nonneg hA n)
      _ = _ := by ring
  have hrpow_int : Integrable (fun ω ↦ ‖g (φ s ω)‖ ^ (n : ℝ)) P :=
    hdom_int.mono' ((hmeas.norm.aemeasurable.pow_const (n : ℝ)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hpt ω)
  have hmem : MemLp (fun ω ↦ g (φ s ω)) (n : ℕ) P := by
    have hn_ne0 : ((n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_netop : ((n : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
    rw [← integrable_norm_rpow_iff hmeas hn_ne0 hn_netop]
    simpa only [ENNReal.toReal_natCast] using hrpow_int
  have hdom_le : ∫ ω, A ^ n * 2 ^ n * (1 + (d : ℝ) ^ n *
      ∑ x : Fin N ⊕ Fin N, ((φ s ω).ofLp x) ^ (2 * n)) ∂P ≤ B := by
    rw [integral_const_mul, integral_add (integrable_const 1)
      ((integrable_finsetSum Finset.univ fun x _ ↦ hpow_int x).const_mul _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_finsetSum Finset.univ fun x _ ↦ hpow_int x]
    have hsum_le : ∑ x : Fin N ⊕ Fin N, ∫ ω, ((φ s ω).ofLp x) ^ (2 * n) ∂P ≤ (d : ℝ) * C := by
      calc ∑ x : Fin N ⊕ Fin N, ∫ ω, ((φ s ω).ofLp x) ^ (2 * n) ∂P
          ≤ ∑ _ : Fin N ⊕ Fin N, C := Finset.sum_le_sum fun x _ ↦ hC x s hs
        _ = (d : ℝ) * C := by simp [d, nsmul_eq_mul]
    calc A ^ n * 2 ^ n * (1 + (d : ℝ) ^ n * ∑ x, ∫ ω, ((φ s ω).ofLp x) ^ (2 * n) ∂P)
        ≤ A ^ n * 2 ^ n * (1 + (d : ℝ) ^ n * ((d : ℝ) * C)) := by gcongr
      _ = B := by dsimp only [B]; ring
  have hlin : ∫⁻ ω, ‖g (φ s ω)‖ₑ ^ (n : ℝ) ∂P ≤ ENNReal.ofReal B := by
    have heq : (fun ω ↦ ‖g (φ s ω)‖ₑ ^ (n : ℝ)) =
        fun ω ↦ ENNReal.ofReal (‖g (φ s ω)‖ ^ (n : ℝ)) := by
      ext ω
      rw [← eNorm_norm (g (φ s ω)), Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg n)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hrpow_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal ((integral_mono hrpow_int hdom_int hpt).trans hdom_le)
  exact ⟨hmeas, hmem, hlin⟩

private lemma tendsto_leftRiemannSum_real {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) * f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne; · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k, smul_eq_mul]
  rw [Real.dist_eq, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u| ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) := by linarith [hstep k, div_nonneg t.coe_nonneg hn1.le]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)), ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr (by
          nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by field_simp]
  exact half_lt_self hε

private lemma setIntegral_Ioc_coe_nnvolume_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), f s.toNNReal := by
  have h1 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  have h2 : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), f r.toNNReal =
      ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
    rw [h1, setIntegral_map measurableSet_Ioc
      (hf.comp continuous_real_toNNReal).aestronglyMeasurable
      NNReal.continuous_coe.aemeasurable (f := fun r : ℝ ↦ f r.toNNReal), hpre]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]
  rw [← h2, ← intervalIntegral.integral_of_le t.coe_nonneg]

private lemma memLp_timeIntegral_of_quad_bound {N : ℕ} (m M ζ T : Fin N → ℝ) (t : ℝ≥0)
    (n : ℕ) (hn : 2 ≤ n) {g : PhaseSpace N → ℝ} (hg_cont : Continuous g)
    {A : ℝ} (hA : 0 ≤ A)
    (hg_bd : ∀ v : PhaseSpace N, |g v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2)) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t,
        g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω) ∂nnvolume)
      (n : ℕ) (multiWienerMeasure (Fin N)) ∧
      ∀ B₁ : ℝ, 0 ≤ B₁ →
        (∀ s ≤ t, ∫ ω, |g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω)|
          ∂(multiWienerMeasure (Fin N)) ≤ B₁) →
        ∫ ω, |∫ s in Set.Ioc 0 t,
            g (ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0 s ω) ∂nnvolume|
          ∂(multiWienerMeasure (Fin N)) ≤ (t : ℝ) * B₁ := by
  let P := multiWienerMeasure (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  obtain ⟨B, hB_nn, hB⟩ := exists_quad_lintegral_bound m M ζ T t n (by omega) hg_cont hA hg_bd
  let tk (k i : ℕ) : ℝ≥0 := ((i : ℝ) * (t : ℝ) / ((k : ℝ) + 1)).toNNReal
  have htk_le (k i : ℕ) (hi : i ∈ Finset.range (k + 1)) : tk k i ≤ t := by
    rw [Real.toNNReal_le_iff_le_coe]
    have hi_le : (i : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (Nat.le_succ k)
    rw [mul_comm (i : ℝ) (t : ℝ), mul_div_assoc]
    exact mul_le_of_le_one_right t.coe_nonneg ((div_le_one (by positivity)).mpr hi_le)
  let S (k : ℕ) (ω : MultiWienerSpace (Fin N)) : ℝ :=
    ∑ i ∈ Finset.range (k + 1), ((t : ℝ) / ((k : ℝ) + 1)) * g (φ (tk k i) ω)
  let I (ω : MultiWienerSpace (Fin N)) : ℝ := ∫ s in Set.Ioc 0 t, g (φ s ω) ∂nnvolume
  have hS_meas (k : ℕ) : AEStronglyMeasurable (S k) P :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range (k + 1)) fun i hi ↦
      ((hB (tk k i) (htk_le k i hi)).1).const_mul _
  have hS_lim (ω : MultiWienerSpace (Fin N)) : Tendsto (fun k ↦ S k ω) atTop (𝓝 (I ω)) := by
    have hcont : Continuous fun u : ℝ ↦ g (φ u.toNNReal ω) :=
      hg_cont.comp ((continuous_ouDuhamelProcess m M ζ T 0
        (fun j ↦ continuous_multiWienerCoord j ω)).comp continuous_real_toNNReal)
    have htend := tendsto_leftRiemannSum_real hcont t
    have hcont_nn : Continuous fun s : ℝ≥0 ↦ g (φ s ω) :=
      hg_cont.comp (continuous_ouDuhamelProcess m M ζ T 0
        fun j ↦ continuous_multiWienerCoord j ω)
    rw [show I ω = ∫ u in (0 : ℝ)..(t : ℝ), g (φ u.toNNReal ω) from
      setIntegral_Ioc_coe_nnvolume_eq hcont_nn t]
    exact htend
  let Btot : ℝ≥0∞ := (ENNReal.ofReal (t : ℝ)) ^ (n : ℝ) * ENNReal.ofReal B
  have hBtot_ne_top : Btot ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg n) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hS_rpow (k : ℕ) : ∫⁻ ω, ‖S k ω‖ₑ ^ (n : ℝ) ∂P ≤ Btot := by
    have h1_le : (1 : ℝ≥0∞) ≤ (n : ℕ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_ne0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_coe_ne0 : ((n : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hn_ne0
    have hn_coe_netop : ((n : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hel_le : eLpNorm (S k) (n : ℝ≥0) P ≤
        ENNReal.ofReal (t : ℝ) * (ENNReal.ofReal B) ^ (1 / (n : ℝ)) := by
      have hS_eq : S k = ∑ i ∈ Finset.range (k + 1),
          fun ω ↦ ((t : ℝ) / ((k : ℝ) + 1)) * g (φ (tk k i) ω) := by
        ext ω; simp [S]
      rw [hS_eq]
      refine (eLpNorm_sum_le (μ := P) (p := (n : ℝ≥0)) h1_le).trans ?_
      have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
          eLpNorm (fun ω ↦ ((t : ℝ) / ((k : ℝ) + 1)) * g (φ (tk k i) ω)) (n : ℝ≥0) P ≤
            ENNReal.ofReal ((t : ℝ) / ((k : ℝ) + 1)) * (ENNReal.ofReal B) ^ (1 / (n : ℝ)) := by
        rw [show (fun ω ↦ ((t : ℝ) / ((k : ℝ) + 1)) * g (φ (tk k i) ω)) =
            ((t : ℝ) / ((k : ℝ) + 1)) • (fun ω ↦ g (φ (tk k i) ω)) from rfl,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hn_coe_ne0 hn_coe_netop
          (hB (tk k i) (htk_le k i hi)).1, ENNReal.coe_toReal, NNReal.coe_natCast]
        exact ENNReal.rpow_le_rpow (hB (tk k i) (htk_le k i hi)).2.2 (by positivity)
      calc ∑ i ∈ Finset.range (k + 1),
            eLpNorm (fun ω ↦ ((t : ℝ) / ((k : ℝ) + 1)) * g (φ (tk k i) ω)) (n : ℝ≥0) P
          ≤ ∑ _ ∈ Finset.range (k + 1),
              ENNReal.ofReal ((t : ℝ) / ((k : ℝ) + 1)) * (ENNReal.ofReal B) ^ (1 / (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (t : ℝ) * (ENNReal.ofReal B) ^ (1 / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
    calc ∫⁻ ω, ‖S k ω‖ₑ ^ (n : ℝ) ∂P
        ≤ eLpNorm (S k) (n : ℝ≥0) P ^ ((n : ℝ≥0) : ℝ) :=
          TauCeti.lintegral_rpow_enorm_le_rpow_eLpNorm hn_ne0 (S k)
      _ ≤ (ENNReal.ofReal (t : ℝ) * (ENNReal.ofReal B) ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
          simpa only [NNReal.coe_natCast] using ENNReal.rpow_le_rpow hel_le (Nat.cast_nonneg n)
      _ = Btot := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n), ← ENNReal.rpow_mul,
            one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), ENNReal.rpow_one]
  obtain ⟨hI_int, hI_rpow, _⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
    (p := (n : ℝ)) (by exact_mod_cast (by omega : 1 < n)) hBtot_ne_top hS_meas hS_rpow
    (.of_forall hS_lim)
  have hI_mem : MemLp I (n : ℕ) P := by
    change eLpNorm I (n : ℕ) P < ∞
    have hn_ne0 : ((n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_netop : ((n : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hn_ne0 hn_netop
      hI_int.aestronglyMeasurable, ENNReal.toReal_natCast]
    exact hI_rpow.trans_lt hBtot_ne_top.lt_top
  refine ⟨hI_mem, fun B₁ hB₁_nn hB₁ ↦ ?_⟩
  have hSabs_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ |S k ω|) atTop (𝓝 |I ω|) :=
    .of_forall fun ω ↦ (continuous_abs.tendsto _).comp (hS_lim ω)
  have hSabs_rpow (k : ℕ) : ∫⁻ ω, ‖|S k ω|‖ₑ ^ (n : ℝ) ∂P ≤ Btot := by
    simpa only [← Real.norm_eq_abs, eNorm_norm] using hS_rpow k
  obtain ⟨_, _, htend_univ⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
    (p := (n : ℝ)) (by exact_mod_cast (by omega : 1 < n)) hBtot_ne_top
    (fun k ↦ (hS_meas k).norm) hSabs_rpow hSabs_lim
  have htend_abs : Tendsto (fun k ↦ ∫ ω, |S k ω| ∂P) atTop (𝓝 (∫ ω, |I ω| ∂P)) := by
    simpa only [setIntegral_univ, Real.norm_eq_abs] using htend_univ Set.univ
  refine le_of_tendsto htend_abs (.of_forall fun k ↦ ?_)
  have hpt_k (ω : MultiWienerSpace (Fin N)) :
      |S k ω| ≤ ∑ i ∈ Finset.range (k + 1), ((t : ℝ) / ((k : ℝ) + 1)) * |g (φ (tk k i) ω)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
  have hi_term (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      Integrable (fun ω ↦ ((t : ℝ) / ((k : ℝ) + 1)) * |g (φ (tk k i) ω)|) P :=
    (((hB (tk k i) (htk_le k i hi)).2.1.integrable
      (by exact_mod_cast (by omega : 1 ≤ n))).norm).const_mul _
  have hSabs_int : Integrable (fun ω ↦ |S k ω|) P :=
    (integrable_finsetSum (Finset.range (k + 1)) hi_term).mono' (hS_meas k).norm
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt_k ω)
  calc ∫ ω, |S k ω| ∂P
      ≤ ∫ ω, ∑ i ∈ Finset.range (k + 1), ((t : ℝ) / ((k : ℝ) + 1)) * |g (φ (tk k i) ω)| ∂P :=
        integral_mono hSabs_int (integrable_finsetSum _ hi_term) hpt_k
    _ = ∑ i ∈ Finset.range (k + 1), ((t : ℝ) / ((k : ℝ) + 1)) * ∫ ω, |g (φ (tk k i) ω)| ∂P := by
        rw [integral_finsetSum _ hi_term]
        exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    _ ≤ ∑ _ ∈ Finset.range (k + 1), ((t : ℝ) / ((k : ℝ) + 1)) * B₁ :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hB₁ (tk k i) (htk_le k i hi))
          (by positivity)
    _ = (t : ℝ) * B₁ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, Nat.cast_add,
          Nat.cast_one, mul_div_cancel₀ _ (by positivity)]

end PolynomialBoundsAndTimeIntegrals

/-! ### 2. Coupling-Strength Scaling and Uniform `L²` Exponential Integrability -/

section ScalingAndExponentialIntegrability

private lemma continuous_integrableOn_Ioc_nnvolume {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) : IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ≥0) t) hf.continuousOn
  exact IntegrableOn.of_bound (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    hf.measurable.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s ⟨zero_le, hs.2⟩)

private lemma continuous_girsanovDriftVec {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (k : Fin N) :
    Continuous (fun v : PhaseSpace N ↦ girsanovDriftVec m ζ T lam κ v k) := by
  simp_rw [girsanovDriftVec_apply, pairForce_apply, posCoord_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun l _ ↦ continuous_const.mul ?_)
  exact Real.continuous_sin.comp (continuous_const.mul
    (((continuous_apply (Sum.inl k)).comp (PiLp.continuous_ofLp 2 _)).sub
      ((continuous_apply (Sum.inl l)).comp (PiLp.continuous_ofLp 2 _))))

private lemma continuous_girsanovTotalW {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    Continuous (girsanovTotalW m M ζ T lam κ) := by
  simp_rw [girsanovTotalW_def]
  exact (continuous_girsanovW123 m M ζ T lam κ).add (continuous_girsanovW4 m ζ T lam κ)

private lemma abs_girsanovTotalW_le_quad {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : PhaseSpace N,
      |girsanovTotalW m M ζ T lam κ v| ≤ A * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) := by
  obtain ⟨A1, hA1, h1⟩ := abs_girsanovW123_le_quad m M ζ T lam κ
  obtain ⟨A4, hA4, h4⟩ := abs_girsanovW4_le_const m ζ T lam κ
  refine ⟨A1 + A4, add_nonneg hA1 hA4, fun v ↦ ?_⟩
  rw [girsanovTotalW_apply]
  have hs : 1 ≤ 1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2 := by
    linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦ sq_nonneg (v.ofLp x)]
  have h4' : |girsanovW4 m ζ T lam κ v| ≤ A4 * (1 + ∑ x : Fin N ⊕ Fin N, (v.ofLp x) ^ 2) :=
    (h4 v).trans (le_mul_of_one_le_right hA4 hs)
  linarith [abs_add_le (girsanovW1 m M ζ T lam κ v + girsanovW2 m ζ T lam κ v +
    girsanovW3 m ζ T lam κ v) (girsanovW4 m ζ T lam κ v), h1 v, h4']

private lemma bulkObservableOmega_scale {N : ℕ} (m : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (α : Fin N) (v : PhaseSpace N) :
    bulkObservableOmega m (fun j l ↦ ε * lam₀ j l) κ α v =
      ε * bulkObservableOmega m lam₀ κ α v := by
  simp only [bulkObservableOmega_apply, rightHeatFlux_apply, pairForce_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma girsanovBoundaryF_scale {N : ℕ} (m ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovBoundaryF m ζ T (fun j l ↦ ε * lam₀ j l) κ v =
      ε * girsanovBoundaryF m ζ T lam₀ κ v := by
  simp only [girsanovBoundaryF_apply, pairForce_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma girsanovBoundaryF_zero {N : ℕ} (m ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) : girsanovBoundaryF m ζ T lam κ 0 = 0 := by
  simp [girsanovBoundaryF_apply, momCoord_apply]

private lemma girsanovW1_scale {N : ℕ} (m M ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovW1 m M ζ T (fun j l ↦ ε * lam₀ j l) κ v = ε * girsanovW1 m M ζ T lam₀ κ v := by
  simp only [girsanovW1_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma girsanovW2_scale {N : ℕ} (m ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovW2 m ζ T (fun j l ↦ ε * lam₀ j l) κ v = ε * girsanovW2 m ζ T lam₀ κ v := by
  simp only [girsanovW2_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma girsanovW3_scale {N : ℕ} (m ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovW3 m ζ T (fun j l ↦ ε * lam₀ j l) κ v = ε * girsanovW3 m ζ T lam₀ κ v := by
  simp only [girsanovW3_apply, mul_neg, Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)

private lemma girsanovW4_scale {N : ℕ} (m ζ T : Fin N → ℝ) (lam₀ : Fin N → Fin N → ℝ)
    (κ ε : ℝ) (v : PhaseSpace N) :
    girsanovW4 m ζ T (fun j l ↦ ε * lam₀ j l) κ v = ε ^ 2 * girsanovW4 m ζ T lam₀ κ v := by
  simp only [girsanovW4_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun l' _ ↦ by ring

private lemma rotorGirsanovDriftBound_scale {N : ℕ} (m ζ T : Fin N → ℝ)
    (lam₀ : Fin N → Fin N → ℝ) (κ ε : ℝ) :
    rotorGirsanovDriftBound m ζ T (fun j l ↦ ε * lam₀ j l) κ =
      |ε| * rotorGirsanovDriftBound m ζ T lam₀ κ := by
  simp only [rotorGirsanovDriftBound_apply, Finset.mul_sum, abs_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma integral_stochasticExp_rpow_le_of_bdd {N : ℕ} (k : Fin N)
    {H : ℝ≥0 → MultiWienerSpace (Fin N) → ℝ}
    (hH_pred : IsStronglyPredictable (multiWienerFiltration (Fin N)) H)
    (hH_cont : ∀ ω, Continuous (fun s ↦ H s ω))
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) (t : ℝ≥0) (q : ℝ) :
    Integrable (fun ω ↦
        ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp H t ω) ^ q)
        (multiWienerMeasure (Fin N)) ∧
      ∫ ω, ((isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp H t ω) ^ q
        ∂(multiWienerMeasure (Fin N)) ≤ Real.exp (|q * (q - 1) / 2| * ((t : ℝ) * K ^ 2)) := by
  let P := multiWienerMeasure (Fin N)
  let ℱ := multiWienerFiltration (Fin N)
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin N) k
  have hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ multiWienerCoord k s ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    (brownianIntegrable_of_bound hH_pred hHb).locallyBrownianIntegrable
  let Hq : ℝ≥0 → MultiWienerSpace (Fin N) → ℝ := fun s ω ↦ q * H s ω
  have hHq_pred : IsStronglyPredictable ℱ Hq := hH_pred.const_mul q
  have hHq_bdd : ∀ s ω, |Hq s ω| ≤ |q| * K := fun s ω ↦ by
    dsimp only [Hq]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hHb s ω) (abs_nonneg q)
  have hmart := hW.martingale_stochasticExp_of_bdd hc hHq_pred (mul_nonneg (abs_nonneg q) hK0)
    hHq_bdd
  let Cexp : ℝ := Real.exp (|q * (q - 1) / 2| * ((t : ℝ) * K ^ 2))
  have hCexp_nn : 0 ≤ Cexp := (Real.exp_pos _).le
  have hqv_le (ω : MultiWienerSpace (Fin N)) : itoQuadVar H t ω ≤ (t : ℝ) * K ^ 2 := by
    rw [itoQuadVar_apply]
    have hi1 : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Set.Ioc 0 t) nnvolume :=
      continuous_integrableOn_Ioc_nnvolume ((hH_cont ω).pow 2) t
    have hi2 : IntegrableOn (fun _ : ℝ≥0 ↦ K ^ 2) (Set.Ioc 0 t) nnvolume :=
      continuous_integrableOn_Ioc_nnvolume continuous_const t
    calc ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Set.Ioc 0 t, K ^ 2 ∂nnvolume :=
          setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun s _ ↦ by
            rw [← sq_abs (H s ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb s ω) 2
      _ = (t : ℝ) * K ^ 2 := by
          rw [setIntegral_const, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, smul_eq_mul]
  have hdom : ∀ᵐ ω ∂P,
      ((hW.stochasticExp H t ω) ^ q) ≤ Cexp * hW.stochasticExp Hq t ω := by
    filter_upwards [(hW.stochasticExp_rpow_indist hc hH_loc q).ae_eq_eval t] with ω hω
    rw [hω, mul_comm Cexp _]
    refine mul_le_mul_of_nonneg_left ?_ (hW.stochasticExp_nonneg _ _ _)
    refine Real.exp_le_exp.mpr ?_
    have hqv_nn : 0 ≤ itoQuadVar H t ω := itoQuadVar_nonneg H t ω
    calc (q * (q - 1) / 2) * itoQuadVar H t ω
        ≤ |q * (q - 1) / 2| * itoQuadVar H t ω :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hqv_nn
      _ ≤ |q * (q - 1) / 2| * ((t : ℝ) * K ^ 2) :=
          mul_le_mul_of_nonneg_left (hqv_le ω) (abs_nonneg _)
  have hmeas : AEStronglyMeasurable (fun ω ↦ (hW.stochasticExp H t ω) ^ q) P :=
    (((hW.stronglyAdapted_stochasticExp hH_pred t).mono (ℱ.le t)).measurable.pow_const
      q).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ (hW.stochasticExp H t ω) ^ q) P := by
    refine ((hmart.1.integrable t).const_mul Cexp).mono' hmeas ?_
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hW.stochasticExp_nonneg _ _ _) q)]
    exact hω
  refine ⟨hint, ?_⟩
  calc ∫ ω, (hW.stochasticExp H t ω) ^ q ∂P
      ≤ ∫ ω, Cexp * hW.stochasticExp Hq t ω ∂P :=
        integral_mono_ae hint ((hmart.1.integrable t).const_mul Cexp) hdom
    _ = Cexp * ∫ ω, hW.stochasticExp Hq t ω ∂P := integral_const_mul _ _
    _ = Cexp := by rw [hmart.2.1 t, mul_one]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private lemma prod_le_sum_pow_card {N : ℕ} (hN : Nonempty (Fin N)) (y : Fin N → ℝ)
    (hy : ∀ k, 0 ≤ y k) :
    ∏ k : Fin N, y k ≤ ∑ k : Fin N, (y k) ^ N := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hprod : ∏ k : Fin N, y k ≤ ∏ _ : Fin N, y k₀ :=
    prod_le_prod_nonneg Finset.univ (fun k _ ↦ hy k) fun k hk ↦ hk₀ k hk
  have hcard : ∏ _ : Fin N, y k₀ = (y k₀) ^ N := by simp [Finset.prod_const]
  exact hprod.trans <| hcard.le.trans <|
    Finset.single_le_sum (f := fun k ↦ (y k) ^ N) (fun k _ ↦ pow_nonneg (hy k) N)
      (Finset.mem_univ k₀)

private lemma exists_exp_abs_ibp_L2_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam₀ : Fin N → Fin N → ℝ) (κ : ℝ) (t : ℝ≥0) :
    ∃ Bexp : ℝ, 0 ≤ Bexp ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
      let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
      let X : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
        (girsanovBoundaryF m ζ T lam κ (φ t ω) - girsanovBoundaryF m ζ T lam κ (φ 0 ω)) +
          ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ (φ s ω) ∂nnvolume
      MemLp (fun ω ↦ Real.exp |X ω|) 2 (multiWienerMeasure (Fin N)) ∧
        ∫ ω, (Real.exp |X ω|) ^ 2 ∂(multiWienerMeasure (Fin N)) ≤ Bexp := by
  let P := multiWienerMeasure (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine ⟨1, zero_le_one, fun ε _ ↦ ?_⟩
    intro lam φ₁ X
    have hX0 : X = 0 := by
      ext ω; simp [X, girsanovBoundaryF_apply, girsanovTotalW_apply, girsanovW1_apply,
        girsanovW2_apply, girsanovW3_apply, girsanovW4_apply]
    simp [hX0]
  · have hNne : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    let K₀ : ℝ := rotorGirsanovDriftBound m ζ T lam₀ κ
    have hK₀ : 0 ≤ K₀ := rotorGirsanovDriftBound_nonneg m ζ T lam₀ κ
    let q₁ : ℝ := 2 * (N : ℝ)
    let q₂ : ℝ := -(2 * (N : ℝ))
    let C₁ : ℝ := Real.exp (|q₁ * (q₁ - 1) / 2| * ((t : ℝ) * K₀ ^ 2))
    let C₂ : ℝ := Real.exp (|q₂ * (q₂ - 1) / 2| * ((t : ℝ) * K₀ ^ 2))
    let Bexp : ℝ := 2 * ((N : ℝ) * C₁ + (N : ℝ) * C₂)
    refine ⟨Bexp, by positivity, fun ε hε ↦ ?_⟩
    intro lam φ₁ X
    have hZ_ibp := rotorGirsanovRadonNikodym_eq_exp_ibp (M := M) hpos lam κ
      stronglyMeasurable_zero MemLp.zero
    have hHb (k : Fin N) (s : ℝ≥0) (ω : MultiWienerSpace (Fin N)) :
        |rotorGirsanovDrift m M ζ T lam κ 0 k s ω| ≤ K₀ :=
      (abs_rotorGirsanovDrift_le m M ζ T lam κ 0 k s ω).trans <| by
        dsimp only [lam]; rw [rotorGirsanovDriftBound_scale]; exact mul_le_of_le_one_left hK₀ hε
    have hcont (k : Fin N) (ω : MultiWienerSpace (Fin N)) :
        Continuous (fun s ↦ rotorGirsanovDrift m M ζ T lam κ 0 k s ω) := by
      simp_rw [rotorGirsanovDrift_apply]
      exact (continuous_girsanovDriftVec m ζ T lam κ k).comp
        (continuous_ouDuhamelProcess m M ζ T 0 fun j ↦ continuous_multiWienerCoord j ω)
    have hsp (k : Fin N) :=
      isStronglyPredictable_rotorGirsanovDrift m M ζ T lam κ stronglyMeasurable_zero k
    have hp₁ (k : Fin N) :=
      integral_stochasticExp_rpow_le_of_bdd k (hsp k) (hcont k) hK₀ (hHb k) t q₁
    have hp₂ (k : Fin N) :=
      integral_stochasticExp_rpow_le_of_bdd k (hsp k) (hcont k) hK₀ (hHb k) t q₂
    let A (k : Fin N) (ω : MultiWienerSpace (Fin N)) : ℝ :=
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp
        (rotorGirsanovDrift m M ζ T lam κ 0 k) t ω
    let Z (ω : MultiWienerSpace (Fin N)) : ℝ :=
      rotorGirsanovRadonNikodym m M ζ T lam κ 0 t ω
    have hZ_sq (ω : MultiWienerSpace (Fin N)) : Z ω ^ 2 ≤ ∑ k : Fin N, (A k ω) ^ q₁ := by
      rw [show Z ω ^ 2 = ∏ k : Fin N, (A k ω) ^ 2 by
        simp only [Z, rotorGirsanovRadonNikodym_apply, multiStochasticExp_apply,
          Finset.prod_pow, A]]
      refine (prod_le_sum_pow_card hNne (fun k ↦ (A k ω) ^ 2) fun k ↦ sq_nonneg _).trans_eq
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have hZ_inv_sq (ω : MultiWienerSpace (Fin N)) :
        (Z ω)⁻¹ ^ 2 ≤ ∑ k : Fin N, (A k ω) ^ q₂ := by
      rw [show (Z ω)⁻¹ ^ 2 = ∏ k : Fin N, ((A k ω)⁻¹) ^ 2 by
        simp only [Z, rotorGirsanovRadonNikodym_apply, multiStochasticExp_apply,
          Finset.prod_inv_distrib, Finset.prod_pow, A]]
      refine (prod_le_sum_pow_card hNne (fun k ↦ ((A k ω)⁻¹) ^ 2)
        fun k ↦ sq_nonneg _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hA_nn : 0 ≤ A k ω :=
        (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_nonneg _ _ _
      rw [← pow_mul, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hA_nn]
      congr 1; push_cast; ring
    have hX_meas : AEStronglyMeasurable X P := by
      have hF_meas : AEStronglyMeasurable
          (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
            girsanovBoundaryF m ζ T lam κ (φ 0 ω)) P :=
        ((continuous_girsanovBoundaryF m ζ T lam κ).comp_aestronglyMeasurable
          (hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
            iIndepFun_multiWienerCoord t).aemeasurable.aestronglyMeasurable).sub
          ((continuous_girsanovBoundaryF m ζ T lam κ).comp_aestronglyMeasurable
            (hasGaussianLaw_ouDuhamelProcess m M ζ T isBrownianReal_multiWienerCoord
              iIndepFun_multiWienerCoord 0).aemeasurable.aestronglyMeasurable)
      obtain ⟨AW, hAW_nn, hAW⟩ := abs_girsanovTotalW_le_quad m M ζ T lam κ
      have hW_mem := (memLp_timeIntegral_of_quad_bound m M ζ T t 2 le_rfl
        (continuous_girsanovTotalW m M ζ T lam κ) hAW_nn hAW).1
      exact hF_meas.add (hW_mem.integrable one_le_two).aestronglyMeasurable
    have hExp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp |X ω|) P :=
      (Real.continuous_exp.comp continuous_abs).comp_aestronglyMeasurable hX_meas
    have hExp_dom : ∀ᵐ ω ∂P,
        (Real.exp |X ω|) ^ 2 ≤ 2 * (∑ k : Fin N, (A k ω) ^ q₁ + ∑ k : Fin N, (A k ω) ^ q₂) := by
      filter_upwards [hZ_ibp] with ω hω
      have hZ_eq : Z ω = Real.exp (-X ω) := by dsimp only [Z, X, φ₁]; rw [hω t]; congr 1; ring
      have hexp_abs : Real.exp |X ω| ≤ Z ω + (Z ω)⁻¹ := by
        rw [hZ_eq, ← Real.exp_neg, neg_neg]
        rcases le_total 0 (X ω) with hx | hx
        · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-X ω)]
        · rw [abs_of_nonpos hx]; linarith [Real.exp_pos (X ω)]
      have hsq : (Real.exp |X ω|) ^ 2 ≤ 2 * (Z ω ^ 2 + (Z ω)⁻¹ ^ 2) := by
        have h1 : (Real.exp |X ω|) ^ 2 ≤ (Z ω + (Z ω)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_abs 2
        nlinarith [sq_nonneg (Z ω - (Z ω)⁻¹)]
      exact hsq.trans (mul_le_mul_of_nonneg_left (add_le_add (hZ_sq ω) (hZ_inv_sq ω)) zero_le_two)
    have hRHS_int : Integrable (fun ω ↦
        2 * (∑ k : Fin N, (A k ω) ^ q₁ + ∑ k : Fin N, (A k ω) ^ q₂)) P :=
      ((integrable_finsetSum Finset.univ fun k _ ↦ (hp₁ k).1).add
        (integrable_finsetSum Finset.univ fun k _ ↦ (hp₂ k).1)).const_mul 2
    have hExp_sq_int : Integrable (fun ω ↦ (Real.exp |X ω|) ^ 2) P :=
      hRHS_int.mono' (hExp_meas.pow 2) (hExp_dom.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
    have hExp_mem : MemLp (fun ω ↦ Real.exp |X ω|) 2 P := by
      rw [← integrable_norm_rpow_iff hExp_meas (by norm_num) (by norm_num)]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hExp_sq_int
    refine ⟨hExp_mem, ?_⟩
    calc ∫ ω, (Real.exp |X ω|) ^ 2 ∂P
        ≤ ∫ ω, 2 * (∑ k : Fin N, (A k ω) ^ q₁ + ∑ k : Fin N, (A k ω) ^ q₂) ∂P :=
          integral_mono_ae hExp_sq_int hRHS_int hExp_dom
      _ = 2 * ((∑ k : Fin N, ∫ ω, (A k ω) ^ q₁ ∂P) + (∑ k : Fin N, ∫ ω, (A k ω) ^ q₂ ∂P)) := by
          rw [integral_const_mul, integral_add
            (integrable_finsetSum Finset.univ fun k _ ↦ (hp₁ k).1)
            (integrable_finsetSum Finset.univ fun k _ ↦ (hp₂ k).1),
            integral_finsetSum Finset.univ fun k _ ↦ (hp₁ k).1,
            integral_finsetSum Finset.univ fun k _ ↦ (hp₂ k).1]
      _ ≤ 2 * ((∑ _ : Fin N, C₁) + (∑ _ : Fin N, C₂)) := by
          gcongr with k _ k _
          · exact (hp₁ k).2
          · exact (hp₂ k).2
      _ = Bexp := by simp [Bexp, nsmul_eq_mul]

end ScalingAndExponentialIntegrability

/-! ### 3. Finite-Time Perturbative `O(|ε|³)` Expansion (Eq. (26)) -/

section FiniteTimePerturbativeExpansion

/-- **Finite-time Girsanov perturbative expansion (Eq. (26) raw form)**: for
`lam ε j l = ε * lam₀ j l` with `|ε| ≤ 1`, expanding `Z_ε(t) = exp (-ΔF_ε - ∫ W_total,ε)`
around `1 - ΔF_ε - ∫ (W₁ + W₂ + W₃)_ε` yields an `O(|ε|³)` remainder uniform in `|ε| ≤ 1`. -/
theorem exists_girsanov_perturb_expansion_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam₀ : Fin N → Fin N → ℝ) (κ : ℝ)
    (α : Fin N) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
      let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
      |∫ ω, bulkObservableOmega m lam κ α (φ t ω) *
          rotorGirsanovRadonNikodym m M ζ T lam κ 0 t ω ∂(multiWienerMeasure (Fin N)) -
        (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂(multiWienerMeasure (Fin N)) -
          ∫ ω, bulkObservableOmega m lam κ α (φ t ω) *
            (girsanovBoundaryF m ζ T lam κ (φ t ω) -
              girsanovBoundaryF m ζ T lam κ (φ 0 ω)) ∂(multiWienerMeasure (Fin N)) -
          ∫ ω, bulkObservableOmega m lam κ α (φ t ω) *
            (∫ s in Set.Ioc 0 t,
              girsanovW1 m M ζ T lam κ (φ s ω) + girsanovW2 m ζ T lam κ (φ s ω) +
                girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume) ∂(multiWienerMeasure (Fin N)))| ≤
        C * |ε| ^ 3 := by
  let P := multiWienerMeasure (Fin N)
  let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
  let Ω₁ : MultiWienerSpace (Fin N) → ℝ := fun ω ↦ bulkObservableOmega m lam₀ κ α (φ t ω)
  let ΔF₁ : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
    girsanovBoundaryF m ζ T lam₀ κ (φ t ω) - girsanovBoundaryF m ζ T lam₀ κ (φ 0 ω)
  let I₁₂₃ : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
    ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam₀ κ (φ s ω) +
      girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω) ∂nnvolume
  let L₁ : MultiWienerSpace (Fin N) → ℝ := fun ω ↦ ΔF₁ ω + I₁₂₃ ω
  let Q₁ : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
    ∫ s in Set.Ioc 0 t, girsanovW4 m ζ T lam₀ κ (φ s ω) ∂nnvolume
  obtain ⟨AΩ, hAΩ_nn, hAΩ⟩ := abs_bulkObservableOmega_le_quad m lam₀ κ α
  obtain ⟨BΩ, _, hBΩ⟩ := exists_quad_lintegral_bound m M ζ T t 4 (by omega)
    (continuous_bulkObservableOmega m lam₀ κ α) hAΩ_nn hAΩ
  have hΩ_L4 : MemLp Ω₁ 4 P := (hBΩ t le_rfl).2.1
  have hΩ_L2 : MemLp Ω₁ 2 P := hΩ_L4.mono_exponent (by norm_num)
  obtain ⟨AF, hAF_nn, hAF⟩ := abs_girsanovBoundaryF_le_quad m ζ T lam₀ κ
  obtain ⟨BF, _, hBF⟩ := exists_quad_lintegral_bound m M ζ T t 8 (by omega)
    (continuous_girsanovBoundaryF m ζ T lam₀ κ) hAF_nn hAF
  have hΔF_L8 : MemLp ΔF₁ 8 P := (hBF t le_rfl).2.1.sub (hBF 0 zero_le).2.1
  obtain ⟨AW, hAW_nn, hAW⟩ := abs_girsanovW123_le_quad m M ζ T lam₀ κ
  have hI_L8 : MemLp I₁₂₃ 8 P := (memLp_timeIntegral_of_quad_bound m M ζ T t 8 (by omega)
    (continuous_girsanovW123 m M ζ T lam₀ κ) hAW_nn hAW).1
  obtain ⟨A4, hA4_nn, hA4⟩ := abs_girsanovW4_le_const m ζ T lam₀ κ
  have hQ_L8 : MemLp Q₁ 8 P := (memLp_timeIntegral_of_quad_bound m M ζ T t 8 (by omega)
    (continuous_girsanovW4 m ζ T lam₀ κ) hA4_nn fun v ↦ (hA4 v).trans (le_mul_of_one_le_right
      hA4_nn (by linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦
        sq_nonneg (v.ofLp x)]))).1
  have hL_L2 : MemLp L₁ 2 P := (hΔF_L8.add hI_L8).mono_exponent (by norm_num)
  have hΔF_L2 : MemLp ΔF₁ 2 P := hΔF_L8.mono_exponent (by norm_num)
  have hI_L2 : MemLp I₁₂₃ 2 P := hI_L8.mono_exponent (by norm_num)
  have hQ_L2 : MemLp Q₁ 2 P := hQ_L8.mono_exponent (by norm_num)
  let G : MultiWienerSpace (Fin N) → ℝ := fun ω ↦ |Ω₁ ω| * (|L₁ ω| + |Q₁ ω|) ^ 2
  have hG_meas : AEStronglyMeasurable G P := hΩ_L2.aestronglyMeasurable.norm.mul
    ((hL_L2.aestronglyMeasurable.norm.add hQ_L2.aestronglyMeasurable.norm).pow 2)
  have hG_L2 : MemLp G 2 P := by
    have h4 : Integrable (fun ω ↦ ‖Ω₁ ω‖ ^ (4 : ℝ)) P := by
      simpa only [ENNReal.toReal_ofNat] using hΩ_L4.integrable_norm_rpow (by norm_num) (by norm_num)
    have h8 : Integrable (fun ω ↦ ‖|L₁ ω| + |Q₁ ω|‖ ^ (8 : ℝ)) P := by
      simpa only [ENNReal.toReal_ofNat, Pi.add_apply, Real.norm_eq_abs, abs_abs] using
        (hΔF_L8.add hI_L8 |>.norm.add hQ_L8.norm).integrable_norm_rpow (by norm_num) (by norm_num)
    have hsq : Integrable (fun ω ↦ ‖G ω‖ ^ (2 : ℝ)) P := by
      refine (h4.add h8).mono' (hG_meas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖G ω‖ ^ (2 : ℝ) = |Ω₁ ω| ^ 2 * (|L₁ ω| + |Q₁ ω|) ^ 4 := by
            rw [Real.rpow_two, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), mul_pow, ← pow_mul]
        _ ≤ (|Ω₁ ω| ^ 2) ^ 2 + ((|L₁ ω| + |Q₁ ω|) ^ 4) ^ 2 := by
            have h2 := two_mul_le_add_sq (|Ω₁ ω| ^ 2) ((|L₁ ω| + |Q₁ ω|) ^ 4)
            have hnn := mul_nonneg (sq_nonneg |Ω₁ ω|)
              (pow_nonneg (add_nonneg (abs_nonneg (L₁ ω)) (abs_nonneg (Q₁ ω))) 4)
            linarith
        _ = ‖Ω₁ ω‖ ^ (4 : ℝ) + ‖|L₁ ω| + |Q₁ ω|‖ ^ (8 : ℝ) := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (add_nonneg (abs_nonneg (L₁ ω)) (abs_nonneg (Q₁ ω))), ← pow_mul,
              ← pow_mul]
            norm_cast
    rw [← integrable_norm_rpow_iff hG_meas (by norm_num) (by norm_num)]
    simpa only [ENNReal.toReal_ofNat] using hsq
  obtain ⟨Bexp, _, hBexp⟩ := exists_exp_abs_ibp_L2_bound (M := M) hpos lam₀ κ t
  have hΩQ_int : Integrable (fun ω ↦ |Ω₁ ω * Q₁ ω|) P := (hΩ_L2.integrable_mul hQ_L2).norm
  have hG_sq_int : Integrable (fun ω ↦ G ω ^ 2) P := hG_L2.integrable_sq
  let C : ℝ := (1 / 2 : ℝ) * Real.sqrt ((∫ ω, G ω ^ 2 ∂P) * Bexp) + ∫ ω, |Ω₁ ω * Q₁ ω| ∂P
  refine ⟨C, by positivity, fun ε hε ↦ ?_⟩
  intro lam φ₁
  have hZ_ibp := rotorGirsanovRadonNikodym_eq_exp_ibp (M := M) hpos lam κ
    stronglyMeasurable_zero MemLp.zero
  let Xε : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
    (girsanovBoundaryF m ζ T lam κ (φ₁ t ω) - girsanovBoundaryF m ζ T lam κ (φ₁ 0 ω)) +
      ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ (φ₁ s ω) ∂nnvolume
  have hΩ_sc (ω : MultiWienerSpace (Fin N)) :
      bulkObservableOmega m lam κ α (φ₁ t ω) = ε * Ω₁ ω :=
    bulkObservableOmega_scale m lam₀ κ ε α (φ t ω)
  have hΔF_sc (ω : MultiWienerSpace (Fin N)) :
      girsanovBoundaryF m ζ T lam κ (φ₁ t ω) - girsanovBoundaryF m ζ T lam κ (φ₁ 0 ω) =
        ε * ΔF₁ ω := by
    dsimp only [ΔF₁]; simp only [lam, φ₁, girsanovBoundaryF_scale]; ring
  have hI_sc (ω : MultiWienerSpace (Fin N)) :
      ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ₁ s ω) +
          girsanovW2 m ζ T lam κ (φ₁ s ω) + girsanovW3 m ζ T lam κ (φ₁ s ω) ∂nnvolume =
        ε * I₁₂₃ ω := by
    rw [show (fun s ↦ girsanovW1 m M ζ T lam κ (φ₁ s ω) + girsanovW2 m ζ T lam κ (φ₁ s ω) +
        girsanovW3 m ζ T lam κ (φ₁ s ω)) = fun s ↦ ε * (girsanovW1 m M ζ T lam₀ κ (φ s ω) +
        girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω)) by
      ext s; simp only [lam, φ₁, girsanovW1_scale, girsanovW2_scale, girsanovW3_scale]; ring,
      integral_const_mul]
  have hXε_eq (ω : MultiWienerSpace (Fin N)) : Xε ω = ε * L₁ ω + ε ^ 2 * Q₁ ω := by
    have hφ_c : Continuous (fun s ↦ φ s ω) :=
      continuous_ouDuhamelProcess m M ζ T 0 fun j ↦ continuous_multiWienerCoord j ω
    have hi123 : IntegrableOn (fun s ↦ ε * (girsanovW1 m M ζ T lam₀ κ (φ s ω) +
        girsanovW2 m ζ T lam₀ κ (φ s ω) + girsanovW3 m ζ T lam₀ κ (φ s ω)))
        (Set.Ioc 0 t) nnvolume :=
      (continuous_integrableOn_Ioc_nnvolume
        ((continuous_girsanovW123 m M ζ T lam₀ κ).comp hφ_c) t).const_mul ε
    have hi4 : IntegrableOn (fun s ↦ ε ^ 2 * girsanovW4 m ζ T lam₀ κ (φ s ω))
        (Set.Ioc 0 t) nnvolume :=
      (continuous_integrableOn_Ioc_nnvolume
        ((continuous_girsanovW4 m ζ T lam₀ κ).comp hφ_c) t).const_mul (ε ^ 2)
    have hW_int : ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ (φ₁ s ω) ∂nnvolume =
        ε * I₁₂₃ ω + ε ^ 2 * Q₁ ω := by
      rw [show (fun s ↦ girsanovTotalW m M ζ T lam κ (φ₁ s ω)) =
          fun s ↦ ε * (girsanovW1 m M ζ T lam₀ κ (φ s ω) + girsanovW2 m ζ T lam₀ κ (φ s ω) +
            girsanovW3 m ζ T lam₀ κ (φ s ω)) + ε ^ 2 * girsanovW4 m ζ T lam₀ κ (φ s ω) by
          ext s; simp only [lam, φ₁, girsanovTotalW_apply, girsanovW1_scale, girsanovW2_scale,
            girsanovW3_scale, girsanovW4_scale]; ring,
        integral_add hi123 hi4, integral_const_mul, integral_const_mul]
    dsimp only [Xε, L₁]; rw [hΔF_sc ω, hW_int]; ring
  let Zε : MultiWienerSpace (Fin N) → ℝ := rotorGirsanovRadonNikodym m M ζ T lam κ 0 t
  have hZ_L2 : MemLp Zε 2 P := by
    simpa only [ENNReal.coe_ofNat] using
      memLp_rotorGirsanovRadonNikodym m M ζ T lam κ stronglyMeasurable_zero t 2
  let F₁ (ω) := bulkObservableOmega m lam κ α (φ₁ t ω) * Zε ω
  let F₂ (ω) := bulkObservableOmega m lam κ α (φ₁ t ω)
  let F₃ (ω) := F₂ ω * (girsanovBoundaryF m ζ T lam κ (φ₁ t ω) -
    girsanovBoundaryF m ζ T lam κ (φ₁ 0 ω))
  let F₄ (ω) := F₂ ω * ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ₁ s ω) +
    girsanovW2 m ζ T lam κ (φ₁ s ω) + girsanovW3 m ζ T lam κ (φ₁ s ω) ∂nnvolume
  have hF₂_L2 : MemLp F₂ 2 P := (hΩ_L2.const_mul ε).ae_eq (.of_forall fun ω ↦ (hΩ_sc ω).symm)
  have hF₃_L2 : MemLp (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ₁ t ω) -
      girsanovBoundaryF m ζ T lam κ (φ₁ 0 ω)) 2 P :=
    (hΔF_L2.const_mul ε).ae_eq (.of_forall fun ω ↦ (hΔF_sc ω).symm)
  have hF₄_L2 : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ₁ s ω) +
      girsanovW2 m ζ T lam κ (φ₁ s ω) + girsanovW3 m ζ T lam κ (φ₁ s ω) ∂nnvolume) 2 P :=
    (hI_L2.const_mul ε).ae_eq (.of_forall fun ω ↦ (hI_sc ω).symm)
  have h1 : Integrable F₁ P := hF₂_L2.integrable_mul hZ_L2
  have h2 : Integrable F₂ P := hF₂_L2.integrable one_le_two
  have h3 : Integrable F₃ P := hF₂_L2.integrable_mul hF₃_L2
  have h4 : Integrable F₄ P := hF₂_L2.integrable_mul hF₄_L2
  have h23 : Integrable (fun ω ↦ F₂ ω - F₃ ω) P := h2.sub h3
  have h234 : Integrable (fun ω ↦ F₂ ω - F₃ ω - F₄ ω) P := h23.sub h4
  have hdiff_eq : (∫ ω, F₁ ω ∂P) - ((∫ ω, F₂ ω ∂P) - (∫ ω, F₃ ω ∂P) - (∫ ω, F₄ ω ∂P)) =
      ∫ ω, F₁ ω - (F₂ ω - F₃ ω - F₄ ω) ∂P := by
    symm; rw [integral_sub h1 h234, integral_sub h23 h4, integral_sub h2 h3]
  change |∫ ω, F₁ ω ∂P - (∫ ω, F₂ ω ∂P - ∫ ω, F₃ ω ∂P - ∫ ω, F₄ ω ∂P)| ≤ C * |ε| ^ 3
  rw [hdiff_eq]
  obtain ⟨hExp_L2, hExp_bd⟩ := hBexp ε hε
  have hGExp_int : Integrable (fun ω ↦ G ω * Real.exp |Xε ω|) P := hG_L2.integrable_mul hExp_L2
  have hRHS_int : Integrable (fun ω ↦
      |ε| ^ 3 * ((1 / 2 : ℝ) * (G ω * Real.exp |Xε ω|) + |Ω₁ ω * Q₁ ω|)) P :=
    ((hGExp_int.const_mul (1 / 2 : ℝ)).add hΩQ_int).const_mul (|ε| ^ 3)
  have hpt_ae : ∀ᵐ ω ∂P, ‖F₁ ω - (F₂ ω - F₃ ω - F₄ ω)‖ ≤
      |ε| ^ 3 * ((1 / 2 : ℝ) * (G ω * Real.exp |Xε ω|) + |Ω₁ ω * Q₁ ω|) := by
    filter_upwards [hZ_ibp] with ω hω
    have hZ_eq : Zε ω = Real.exp (-Xε ω) := by
      dsimp only [Zε, Xε, φ₁]; rw [hω t]; congr 1; ring
    have hfac : F₁ ω - (F₂ ω - F₃ ω - F₄ ω) =
        ε * Ω₁ ω * ((Real.exp (-Xε ω) - (1 - Xε ω)) - ε ^ 2 * Q₁ ω) := by
      dsimp only [F₁, F₂, F₃, F₄]; rw [hZ_eq, hΩ_sc, hΔF_sc, hI_sc, hXε_eq]; ring
    rw [Real.norm_eq_abs, hfac, abs_mul, abs_mul]
    have hX_sq : (Xε ω) ^ 2 ≤ ε ^ 2 * (|L₁ ω| + |Q₁ ω|) ^ 2 := by
      rw [hXε_eq, show ε * L₁ ω + ε ^ 2 * Q₁ ω = ε * (L₁ ω + ε * Q₁ ω) by ring, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
      have hεQ : |ε * Q₁ ω| ≤ |Q₁ ω| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hε
      have h1' : |L₁ ω + ε * Q₁ ω| ≤ |L₁ ω| + |Q₁ ω| :=
        (abs_add_le (L₁ ω) (ε * Q₁ ω)).trans (add_le_add le_rfl hεQ)
      calc (L₁ ω + ε * Q₁ ω) ^ 2 = |L₁ ω + ε * Q₁ ω| ^ 2 := (sq_abs _).symm
        _ ≤ (|L₁ ω| + |Q₁ ω|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have hrem : |Real.exp (-Xε ω) - (1 - Xε ω) - ε ^ 2 * Q₁ ω| ≤
        |ε| ^ 2 * ((1 / 2 : ℝ) * (|L₁ ω| + |Q₁ ω|) ^ 2 * Real.exp |Xε ω| + |Q₁ ω|) := by
      calc |Real.exp (-Xε ω) - (1 - Xε ω) - ε ^ 2 * Q₁ ω|
          ≤ |Real.exp (-Xε ω) - (1 - Xε ω)| + |ε ^ 2 * Q₁ ω| := abs_sub _ _
        _ ≤ (1 / 2 : ℝ) * (Xε ω) ^ 2 * Real.exp |Xε ω| + ε ^ 2 * |Q₁ ω| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
            exact add_le_add (abs_exp_neg_sub_one_sub_le (Xε ω)) le_rfl
        _ ≤ (1 / 2 : ℝ) * (ε ^ 2 * (|L₁ ω| + |Q₁ ω|) ^ 2) * Real.exp |Xε ω| + ε ^ 2 * |Q₁ ω| := by
            gcongr
        _ = |ε| ^ 2 * ((1 / 2 : ℝ) * (|L₁ ω| + |Q₁ ω|) ^ 2 * Real.exp |Xε ω| + |Q₁ ω|) := by
            rw [sq_abs]; ring
    calc |ε| * |Ω₁ ω| * |Real.exp (-Xε ω) - (1 - Xε ω) - ε ^ 2 * Q₁ ω|
        ≤ |ε| * |Ω₁ ω| *
            (|ε| ^ 2 * ((1 / 2 : ℝ) * (|L₁ ω| + |Q₁ ω|) ^ 2 * Real.exp |Xε ω| + |Q₁ ω|)) :=
          mul_le_mul_of_nonneg_left hrem (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |ε| ^ 3 * ((1 / 2 : ℝ) * (G ω * Real.exp |Xε ω|) + |Ω₁ ω * Q₁ ω|) := by
          simp only [G, abs_mul]; ring
  have hcs : ∫ ω, G ω * Real.exp |Xε ω| ∂P ≤ Real.sqrt ((∫ ω, G ω ^ 2 ∂P) * Bexp) :=
    Real.le_sqrt_of_sq_le
      ((TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hG_L2 hExp_L2).trans
        (mul_le_mul_of_nonneg_left hExp_bd (integral_nonneg fun _ ↦ sq_nonneg _)))
  calc ‖∫ ω, F₁ ω - (F₂ ω - F₃ ω - F₄ ω) ∂P‖
      ≤ ∫ ω, |ε| ^ 3 * ((1 / 2 : ℝ) * (G ω * Real.exp |Xε ω|) + |Ω₁ ω * Q₁ ω|) ∂P :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hRHS_int hpt_ae)
    _ = |ε| ^ 3 * ((1 / 2 : ℝ) * (∫ ω, G ω * Real.exp |Xε ω| ∂P) + ∫ ω, |Ω₁ ω * Q₁ ω| ∂P) := by
        rw [integral_const_mul, integral_add (hGExp_int.const_mul _) hΩQ_int, integral_const_mul]
    _ ≤ C * |ε| ^ 3 := by
        rw [mul_comm C (|ε| ^ 3)]
        exact mul_le_mul_of_nonneg_left (by dsimp only [C]; gcongr) (pow_nonneg (abs_nonneg _) 3)

/-- **Finite-time Girsanov perturbative expansion (Eq. (26) covariance / truncated form)**:
expresses `⟨Ω_ε(φ(t)) Z_ε(t)⟩₀ / ⟨Z_ε(t)⟩₀` in terms of `cov[Ω_ε, ΔF_ε; P]` and
`cov[Ω_ε, ∫ W₁₂₃,ε; P]` up to the mean-product discrepancy `(∫ Ω_ε)(∫ ΔF_ε + ∫ I₁₂₃,ε)`
and an `O(|ε|³)` remainder. -/
theorem exists_girsanov_perturb_cov_expansion_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam₀ : Fin N → Fin N → ℝ) (κ : ℝ)
    (α : Fin N) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      let P := multiWienerMeasure (Fin N)
      let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
      let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
      let Ωε : MultiWienerSpace (Fin N) → ℝ := fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)
      let ΔFε : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
        girsanovBoundaryF m ζ T lam κ (φ t ω) - girsanovBoundaryF m ζ T lam κ (φ 0 ω)
      let Iε : MultiWienerSpace (Fin N) → ℝ := fun ω ↦
        ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
          girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume
      let Zε : MultiWienerSpace (Fin N) → ℝ := rotorGirsanovRadonNikodym m M ζ T lam κ 0 t
      |(∫ ω, Ωε ω * Zε ω ∂P) / (∫ ω, Zε ω ∂P) -
          ((∫ ω, Ωε ω ∂P) - cov[Ωε, ΔFε; P] - cov[Ωε, Iε; P] -
            (∫ ω, Ωε ω ∂P) * ((∫ ω, ΔFε ω ∂P) + (∫ ω, Iε ω ∂P)))| ≤
        C * |ε| ^ 3 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_girsanov_perturb_expansion_bound (M := M) hpos lam₀ κ α t
  refine ⟨C, hC_nn, fun ε hε ↦ ?_⟩
  intro P lam φ Ωε ΔFε Iε Zε
  have hZ1 : ∫ ω, Zε ω ∂P = 1 :=
    integral_rotorGirsanovRadonNikodym_eq_one m M ζ T lam κ stronglyMeasurable_zero t
  obtain ⟨AΩ, hAΩ_nn, hAΩ⟩ := abs_bulkObservableOmega_le_quad m lam κ α
  obtain ⟨BΩ, _, hBΩ⟩ := exists_quad_lintegral_bound m M ζ T t 2 (by omega)
    (continuous_bulkObservableOmega m lam κ α) hAΩ_nn hAΩ
  have hΩ_L2 : MemLp Ωε 2 P := by simpa only [Nat.cast_ofNat] using (hBΩ t le_rfl).2.1
  obtain ⟨AF, hAF_nn, hAF⟩ := abs_girsanovBoundaryF_le_quad m ζ T lam κ
  obtain ⟨BF, _, hBF⟩ := exists_quad_lintegral_bound m M ζ T t 2 (by omega)
    (continuous_girsanovBoundaryF m ζ T lam κ) hAF_nn hAF
  have hFt_L2 : MemLp (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω)) 2 P := by
    simpa only [Nat.cast_ofNat] using (hBF t le_rfl).2.1
  have hF0_L2 : MemLp (fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ 0 ω)) 2 P := by
    simpa only [Nat.cast_ofNat] using (hBF 0 zero_le).2.1
  have hF_L2 : MemLp ΔFε 2 P := hFt_L2.sub hF0_L2
  obtain ⟨AW, hAW_nn, hAW⟩ := abs_girsanovW123_le_quad m M ζ T lam κ
  have hI_L2 : MemLp Iε 2 P := by
    simpa only [Nat.cast_ofNat] using (memLp_timeIntegral_of_quad_bound m M ζ T t 2 le_rfl
      (continuous_girsanovW123 m M ζ T lam κ) hAW_nn hAW).1
  rw [hZ1, div_one, covariance_eq_sub hΩ_L2 hF_L2, covariance_eq_sub hΩ_L2 hI_L2]
  have halg (a b c d e : ℝ) : a - (b - a * c) - (d - a * e) - a * (c + e) = a - b - d := by ring
  dsimp only [P, lam, φ, Ωε, ΔFε, Iε, Zε]
  simp only [Pi.mul_apply] at *
  rw [halg]
  exact hC ε hε

/-- **Coupled-SDE Eq. (26) perturbative expansion**: for any coupled rotor Langevin solution `ψ`
under the tilted Girsanov probability measure `Q_ε = rotorGirsanovMeasure ... t`, the observable
`bulkObservableOmega m (lam ε) κ α (ψ t ·)` is `Q_ε`-integrable and satisfies the Eq. (26)
`O(|ε|³)` expansion bound. -/
theorem exists_girsanov_perturb_coupled_expansion_bound {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hpos : ∀ j, 0 < 2 * m j * ζ j * T j) (lam₀ : Fin N → Fin N → ℝ) (κ : ℝ)
    (α : Fin N) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      let P := multiWienerMeasure (Fin N)
      let lam : Fin N → Fin N → ℝ := fun j l ↦ ε * lam₀ j l
      let Q := rotorGirsanovMeasure m M ζ T lam κ 0 t
      let φ := ouDuhamelProcess m M ζ T (fun j ↦ multiWienerCoord j) 0
      ∀ {hWQ : ∀ j : Fin N, IsFilteredPreBrownianReal (multiWienerFiltration (Fin N))
          (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ 0) t j) Q}
        {ψ : ℝ≥0 → MultiWienerSpace (Fin N) → PhaseSpace N},
        IsRotorLangevinSolution (multiWienerFiltration (Fin N))
          (multiGirsanovDrift (rotorGirsanovDrift m M ζ T lam κ 0) t)
          Q hWQ m M ζ T lam κ 0 ψ →
        Integrable (fun ω ↦ bulkObservableOmega m lam κ α (ψ t ω)) Q ∧
          |∫ ω, bulkObservableOmega m lam κ α (ψ t ω) ∂Q -
              ((∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) -
                cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
                  fun ω ↦ girsanovBoundaryF m ζ T lam κ (φ t ω) -
                    girsanovBoundaryF m ζ T lam κ (φ 0 ω); P] -
                cov[fun ω ↦ bulkObservableOmega m lam κ α (φ t ω),
                  fun ω ↦ ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
                    girsanovW2 m ζ T lam κ (φ s ω) + girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume; P] -
                (∫ ω, bulkObservableOmega m lam κ α (φ t ω) ∂P) *
                  ((∫ ω, girsanovBoundaryF m ζ T lam κ (φ t ω) -
                      girsanovBoundaryF m ζ T lam κ (φ 0 ω) ∂P) +
                    ∫ ω, ∫ s in Set.Ioc 0 t, girsanovW1 m M ζ T lam κ (φ s ω) +
                      girsanovW2 m ζ T lam κ (φ s ω) +
                      girsanovW3 m ζ T lam κ (φ s ω) ∂nnvolume ∂P))| ≤
            C * |ε| ^ 3 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_girsanov_perturb_cov_expansion_bound (M := M) hpos lam₀ κ α t
  refine ⟨C, hC_nn, fun ε hε ↦ ?_⟩
  intro P lam Q φ hWQ ψ hψ
  have := isProbabilityMeasure_rotorGirsanovMeasure m M ζ T lam κ stronglyMeasurable_zero t
  have hZ_ibp := rotorGirsanovRadonNikodym_eq_exp_ibp (M := M) hpos lam κ
    stronglyMeasurable_zero MemLp.zero
  have hint_ou : Integrable (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω) *
      rotorGirsanovRadonNikodym m M ζ T lam κ 0 t ω) P := by
    obtain ⟨AΩ, hAΩ_nn, hAΩ⟩ := abs_bulkObservableOmega_le_quad m lam κ α
    obtain ⟨BΩ, _, hBΩ⟩ := exists_quad_lintegral_bound m M ζ T t 2 (by omega)
      (continuous_bulkObservableOmega m lam κ α) hAΩ_nn hAΩ
    have hΩ_L2 : MemLp (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω)) 2 P := by
      simpa only [Nat.cast_ofNat] using (hBΩ t le_rfl).2.1
    have hZ_L2 : MemLp (rotorGirsanovRadonNikodym m M ζ T lam κ 0 t) 2 P := by
      simpa only [ENNReal.coe_ofNat] using
        memLp_rotorGirsanovRadonNikodym m M ζ T lam κ stronglyMeasurable_zero t 2
    exact hΩ_L2.integrable_mul hZ_L2
  have hint_exp : Integrable (fun ω ↦ bulkObservableOmega m lam κ α (φ t ω) *
      Real.exp (-(girsanovBoundaryF m ζ T lam κ (φ t ω) -
          girsanovBoundaryF m ζ T lam κ (φ 0 ω)) -
        ∫ s in Set.Ioc 0 t, girsanovTotalW m M ζ T lam κ (φ s ω) ∂nnvolume)) P :=
    hint_ou.congr (hZ_ibp.mono fun ω hω ↦ by dsimp only [φ]; rw [hω t])
  have hint_Q : Integrable (fun ω ↦ bulkObservableOmega m lam κ α (ψ t ω)) Q :=
    (integrable_coupled_iff_girsanov_ou hpos lam κ stronglyMeasurable_zero MemLp.zero t hψ
      (bulkObservableOmega m lam κ α)).mpr hint_exp
  have heq_Q : ∫ ω, bulkObservableOmega m lam κ α (ψ t ω) ∂Q =
      ∫ ω, bulkObservableOmega m lam κ α (φ t ω) *
        rotorGirsanovRadonNikodym m M ζ T lam κ 0 t ω ∂P := by
    rw [integral_coupled_eq_girsanov_ou hpos lam κ stronglyMeasurable_zero MemLp.zero t hψ]
    exact integral_congr_ae (hZ_ibp.mono fun ω hω ↦ by dsimp only [φ]; rw [hω t])
  have hZ1 : ∫ ω, rotorGirsanovRadonNikodym m M ζ T lam κ 0 t ω ∂P = 1 :=
    integral_rotorGirsanovRadonNikodym_eq_one m M ζ T lam κ stronglyMeasurable_zero t
  refine ⟨hint_Q, ?_⟩
  rw [heq_Q]
  have hCε := hC ε hε
  dsimp only at hCε ⊢
  dsimp only [P, lam] at hZ1
  rw [hZ1, div_one] at hCε
  exact hCε

end FiniteTimePerturbativeExpansion

end

end

end Papers.arxiv_2309_03328
