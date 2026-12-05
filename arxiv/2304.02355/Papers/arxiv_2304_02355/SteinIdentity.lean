module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2304_02355/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stein's Gaussian Integration-by-Parts Identity

Formalization of one-dimensional and multivariate Stein's lemma (Gaussian integration by parts)
used to analyze the zeroth-order Gaussian gradient estimators in Section III of Tatarenko and
Kamgarpour (`arXiv:2304.02355v2`).

## Main declarations

- `Papers.arxiv_2304_02355.integral_mul_id_gaussianReal_eq_integral_deriv`: one-dimensional Stein
  identity `∫ t, g t * t ∂(gaussianReal 0 1) = ∫ t, deriv g t ∂(gaussianReal 0 1)`.
- `Papers.arxiv_2304_02355.integral_mul_inner_stdGaussian_eq_integral_fderiv`: multivariate Stein
  identity `∫ z, f z * inner ℝ v z ∂(stdGaussian E) = ∫ z, fderiv ℝ f z v ∂(stdGaussian E)` on
  any finite-dimensional real inner product space `E`.

## Source correspondence

- `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`), Section III, supporting Lemma 1
  (`\label{lem:sample_grad}`, lines 427–432).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

/-! ### Stein's Gaussian Integration-by-Parts Identity -/

section SteinIdentity

private noncomputable def stdGauss1DPDF (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)

private lemma stdGauss1DPDF_eq_gaussianPDFReal (t : ℝ) :
    stdGauss1DPDF t = gaussianPDFReal 0 1 t := by
  simp [stdGauss1DPDF, gaussianPDFReal_def]

private lemma stdGauss1DPDF_nonneg (t : ℝ) : 0 ≤ stdGauss1DPDF t := by
  dsimp [stdGauss1DPDF]; positivity

private lemma hasDerivAt_stdGauss1DPDF (t : ℝ) :
    HasDerivAt stdGauss1DPDF (-t * stdGauss1DPDF t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-t) t := by
    convert (((hasDerivAt_id' t).pow 2).neg.div_const 2) using 1
    ring
  have h2 := (Real.hasDerivAt_exp _).comp t h1
  convert h2.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  · ext y; simp [stdGauss1DPDF, mul_comm (2 : ℝ) Real.pi]
  · dsimp [stdGauss1DPDF]; ring

private lemma integral_gaussianReal_eq_integral_mul_pdf (f : ℝ → ℝ) :
    ∫ t : ℝ, f t ∂(gaussianReal 0 1) = ∫ t : ℝ, stdGauss1DPDF t * f t := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  simp only [gaussianPDF_def]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  beta_reduce
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t),
    ← stdGauss1DPDF_eq_gaussianPDFReal, smul_eq_mul, mul_comm]

private lemma integrable_gaussianReal_iff_mul_pdf (f : ℝ → ℝ) :
    Integrable f (gaussianReal 0 1) ↔ Integrable (fun t : ℝ ↦ stdGauss1DPDF t * f t) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  simp only [gaussianPDF_def]
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ⟨fun h ↦ h.congr (ae_of_all _ fun t ↦ ?_), fun h ↦ h.congr (ae_of_all _ fun t ↦ ?_)⟩
  · beta_reduce
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t),
      ← stdGauss1DPDF_eq_gaussianPDFReal, mul_comm]
  · beta_reduce
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t),
      ← stdGauss1DPDF_eq_gaussianPDFReal, mul_comm]

private lemma tendsto_zero_of_tendsto_of_integrable_abs {h : ℝ → ℝ} (hh_int : Integrable h)
    {L : ℝ} (hh_lim : Tendsto h atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  have hpos : 0 < |L| / 2 := div_pos (abs_pos.mpr hL) two_pos
  have habs_lim : Tendsto (fun R : ℝ ↦ |h R|) atTop (𝓝 |L|) := hh_lim.abs
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp habs_lim (|L| / 2) hpos
  have hge : ∀ R ≥ max R₀ 0, |L| / 2 ≤ |h R| := fun R hR ↦ by
    have hd := hR₀ R ((le_max_left R₀ 0).trans hR)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  let A : ℝ := max R₀ 0
  let B : ℝ := A + (2 * (∫ R : ℝ, |h R|) / |L| + 1)
  have hAB : A ≤ B := by
    dsimp [B]
    have : 0 ≤ 2 * (∫ R : ℝ, |h R|) / |L| + 1 := by positivity
    linarith
  have h_int_ge : (B - A) * (|L| / 2) ≤ ∫ R in Set.Ioc A B, |h R| := by
    calc (B - A) * (|L| / 2)
        = ∫ _ in Set.Ioc A B, (|L| / 2) := by
          rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hAB), smul_eq_mul]
      _ ≤ ∫ R in Set.Ioc A B, |h R| :=
          setIntegral_mono_on (integrableOn_const (by simp)) hh_int.norm.integrableOn
            measurableSet_Ioc fun R hR ↦ hge R hR.1.le
  have h_int_le : ∫ R in Set.Ioc A B, |h R| ≤ ∫ R : ℝ, |h R| :=
    setIntegral_le_integral hh_int.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
  have h_gt : ∫ R : ℝ, |h R| < (B - A) * (|L| / 2) := by
    have hL_ne : |L| ≠ 0 := abs_ne_zero.mpr hL
    have heq : (B - A) * (|L| / 2) = (∫ R : ℝ, |h R|) + |L| / 2 := by
      dsimp [B]; field_simp; ring
    linarith
  linarith

/-- One-dimensional Stein's lemma (Gaussian integration by parts): for any everywhere
differentiable function `g : ℝ → ℝ` such that `t ↦ g t * t` and `deriv g` are integrable with
respect to `gaussianReal 0 1`,
`∫ t, g t * t ∂(gaussianReal 0 1) = ∫ t, deriv g t ∂(gaussianReal 0 1)`. -/
theorem integral_mul_id_gaussianReal_eq_integral_deriv {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g)
    (hg_mul : Integrable (fun t : ℝ ↦ g t * t) (gaussianReal 0 1))
    (hg_deriv : Integrable (deriv g) (gaussianReal 0 1)) :
    ∫ t : ℝ, g t * t ∂(gaussianReal 0 1) = ∫ t : ℝ, deriv g t ∂(gaussianReal 0 1) := by
  have hg_cont : Continuous g := hg_diff.continuous
  have hmul_leb : Integrable (fun t : ℝ ↦ stdGauss1DPDF t * (g t * t)) :=
    (integrable_gaussianReal_iff_mul_pdf _).mp hg_mul
  have hderiv_leb : Integrable (fun t : ℝ ↦ stdGauss1DPDF t * deriv g t) :=
    (integrable_gaussianReal_iff_mul_pdf _).mp hg_deriv
  let F : ℝ → ℝ := fun t ↦ g t * stdGauss1DPDF t
  have hF_int : Integrable F := by
    have hcore_cont : Continuous (fun t : ℝ ↦ |F t|) :=
      (hg_cont.mul (by unfold stdGauss1DPDF; fun_prop)).abs
    have hcore : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun t ↦ |F t|)) :=
      hcore_cont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    refine (hcore.add hmul_leb.norm).mono'
      (hg_cont.measurable.mul (by unfold stdGauss1DPDF; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Pi.add_apply, Set.indicator_of_mem ht]
      linarith [norm_nonneg (stdGauss1DPDF t * (g t * t))]
    · rw [Pi.add_apply, Set.indicator_of_notMem ht, zero_add, Real.norm_eq_abs]
      have ht1 : 1 ≤ |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have habs : |F t| ≤ |stdGauss1DPDF t * (g t * t)| := by
        dsimp [F]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (stdGauss1DPDF_nonneg t)]
        calc |g t| * stdGauss1DPDF t
            = stdGauss1DPDF t * (|g t| * 1) := by ring
          _ ≤ stdGauss1DPDF t * (|g t| * |t|) := by
              gcongr
              exact stdGauss1DPDF_nonneg t
      exact habs
  let F' : ℝ → ℝ := fun t ↦ stdGauss1DPDF t * deriv g t - stdGauss1DPDF t * (g t * t)
  have hF'_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    convert (hg_diff.differentiableAt.hasDerivAt.mul (hasDerivAt_stdGauss1DPDF t)) using 1
    dsimp [F']; ring
  have hF'_int : Integrable F' := hderiv_leb.sub hmul_leb
  have h_tendsto_int : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, F' t) atTop (𝓝 (∫ t : ℝ, F' t)) :=
    intervalIntegral_tendsto_integral hF'_int tendsto_neg_atTop_atBot tendsto_id
  have h_ftc : (fun R : ℝ ↦ ∫ t in (-R)..R, F' t) = fun R : ℝ ↦ F R - F (-R) := by
    funext R
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF'_deriv t)
      hF'_int.intervalIntegrable
  rw [h_ftc] at h_tendsto_int
  have h_bdry_int : Integrable (fun R : ℝ ↦ F R - F (-R)) := hF_int.sub hF_int.comp_neg
  have h_zero : ∫ t : ℝ, F' t = 0 :=
    tendsto_zero_of_tendsto_of_integrable_abs h_bdry_int h_tendsto_int
  rw [integral_gaussianReal_eq_integral_mul_pdf, integral_gaussianReal_eq_integral_mul_pdf]
  have hsub := integral_sub hderiv_leb hmul_leb
  change ∫ t : ℝ, F' t =
      (∫ t : ℝ, stdGauss1DPDF t * deriv g t) - ∫ t : ℝ, stdGauss1DPDF t * (g t * t) at hsub
  linarith

private lemma integral_mul_coord_pi_gaussianReal_eq_integral_fderiv {m : ℕ} (k : Fin m)
    {h : (Fin m → ℝ) → ℝ} (hh_diff : Differentiable ℝ h)
    (hh_mul : Integrable (fun x : Fin m → ℝ ↦ h x * x k)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
    (hh_deriv : Integrable (fun x : Fin m → ℝ ↦ fderiv ℝ h x (Pi.single k 1))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) :
    ∫ x : Fin m → ℝ, h x * x k ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      ∫ x : Fin m → ℝ, fderiv ℝ h x (Pi.single k 1)
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos k.pos).symm⟩
  let μ_prod := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have he : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
      μ_prod (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) k).symm
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
  have he_eq (t : ℝ) (y : Fin n → ℝ) : e (t, y) = k.insertNth t y := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
  have he_k (t : ℝ) (y : Fin n → ℝ) : e (t, y) k = t := by
    rw [he_eq, Fin.insertNth_apply_same]
  have he_line (t : ℝ) (y : Fin n → ℝ) : e (t, y) = e (0, y) + t • Pi.single k 1 := by
    ext j
    rcases eq_or_ne j k with rfl | hjk
    · simp [he_k]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
      simp [he_eq, Fin.insertNth_apply_succAbove, hjk]
  have h_mul_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ h (e p) * p.1) μ_prod := by
    have h1 := (he.integrable_comp_emb e.measurableEmbedding).mpr hh_mul
    exact h1.congr (ae_of_all _ fun ⟨t, y⟩ ↦ by
      change h (e (t, y)) * e (t, y) k = h (e (t, y)) * t
      rw [he_k])
  have h_deriv_prod :
      Integrable (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ h (e p) (Pi.single k 1)) μ_prod :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hh_deriv
  have hae_mul : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1),
      Integrable (fun t : ℝ ↦ h (e (t, y)) * t) (gaussianReal 0 1) :=
    h_mul_prod.prod_left_ae
  have hae_deriv : ∀ᵐ y ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1),
      Integrable (fun t : ℝ ↦ fderiv ℝ h (e (t, y)) (Pi.single k 1)) (gaussianReal 0 1) :=
    h_deriv_prod.prod_left_ae
  rw [← he.integral_comp' (fun x ↦ h x * x k),
    ← he.integral_comp' (fun x ↦ fderiv ℝ h x (Pi.single k 1))]
  have h_congr_lhs :
      (∫ p : ℝ × (Fin n → ℝ), h (e p) * e p k ∂μ_prod) =
        ∫ y : Fin n → ℝ, (∫ t : ℝ, h (e (t, y)) * t ∂(gaussianReal 0 1))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    have h_fn : (fun p : ℝ × (Fin n → ℝ) ↦ h (e p) * e p k) =
        fun p : ℝ × (Fin n → ℝ) ↦ h (e p) * p.1 :=
      funext fun ⟨t, y⟩ ↦ by dsimp only; rw [he_k]
    rw [h_fn, MeasureTheory.integral_prod_symm _ h_mul_prod]
  have h_congr_rhs :
      (∫ p : ℝ × (Fin n → ℝ), fderiv ℝ h (e p) (Pi.single k 1) ∂μ_prod) =
        ∫ y : Fin n → ℝ,
          (∫ t : ℝ, fderiv ℝ h (e (t, y)) (Pi.single k 1) ∂(gaussianReal 0 1))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    MeasureTheory.integral_prod_symm _ h_deriv_prod
  rw [h_congr_lhs, h_congr_rhs]
  refine integral_congr_ae ?_
  filter_upwards [hae_mul, hae_deriv] with y hy_mul hy_deriv
  let g_y : ℝ → ℝ := fun t ↦ h (e (t, y))
  have hg_y_diff : Differentiable ℝ g_y := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ e (s, y)) (Pi.single k 1) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ e (0, y) + s • (Pi.single k 1 : Fin (n + 1) → ℝ))
          (Pi.single k 1) t := by
        simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const (Pi.single k 1 : Fin (n + 1) → ℝ)).const_add (e (0, y))
      convert h0 using 1
      funext s; exact he_line s y
    exact ((hh_diff (e (t, y))).hasFDerivAt.comp_hasDerivAt t hline).differentiableAt
  have hderiv_gy : deriv g_y = fun t ↦ fderiv ℝ h (e (t, y)) (Pi.single k 1) := by
    funext t
    have hline : HasDerivAt (fun s : ℝ ↦ e (s, y)) (Pi.single k 1) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ e (0, y) + s • (Pi.single k 1 : Fin (n + 1) → ℝ))
          (Pi.single k 1) t := by
        simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const (Pi.single k 1 : Fin (n + 1) → ℝ)).const_add (e (0, y))
      convert h0 using 1
      funext s; exact he_line s y
    exact ((hh_diff (e (t, y))).hasFDerivAt.comp_hasDerivAt t hline).deriv
  have h1d := integral_mul_id_gaussianReal_eq_integral_deriv hg_y_diff hy_mul
    (by rwa [hderiv_gy])
  rwa [hderiv_gy] at h1d

/-- Multivariate Stein's lemma (Gaussian integration by parts) on any finite-dimensional real
inner product space `E`: for any everywhere Fréchet-differentiable function `f : E → ℝ` such that
`z ↦ ‖f z‖ * ‖z‖` and every directional derivative `z ↦ fderiv ℝ f z w` are integrable against
`stdGaussian E`, `∫ z, f z * ⟪v, z⟫_ℝ ∂(stdGaussian E) = ∫ z, fderiv ℝ f z v ∂(stdGaussian E)`. -/
theorem integral_mul_inner_stdGaussian_eq_integral_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_norm : Integrable (fun z : E ↦ ‖f z‖ * ‖z‖) (stdGaussian E))
    (hf_fderiv : ∀ w : E, Integrable (fun z : E ↦ fderiv ℝ f z w) (stdGaussian E)) (v : E) :
    ∫ z : E, f z * inner ℝ v z ∂(stdGaussian E) =
      ∫ z : E, fderiv ℝ f z v ∂(stdGaussian E) := by
  let b := stdOrthonormalBasis ℝ E
  let m := Module.finrank ℝ E
  let φ_lm : (Fin m → ℝ) →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ k, x k • b k
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] }
  let φ : (Fin m → ℝ) →L[ℝ] E := φ_lm.toContinuousLinearMap
  have hφ_single (k : Fin m) : φ (Pi.single k 1) = b k := by
    simp [φ, φ_lm, Pi.single_apply]
  have hφ_inner_basis (k : Fin m) (x : Fin m → ℝ) : inner ℝ (b k) (φ x) = x k := by
    rw [← b.repr_apply_apply (φ x) k]
    simp [φ, φ_lm, map_sum, map_smul, Pi.single_apply]
  have hπ : stdGaussian E = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map φ :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have h_mul_int (w : E) : Integrable (fun z : E ↦ f z * inner ℝ w z) (stdGaussian E) := by
    refine (hf_norm.const_mul ‖w‖).mono'
      (hf_diff.continuous.measurable.mul
        (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    calc ‖f z‖ * |inner ℝ w z|
        ≤ ‖f z‖ * (‖w‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w z) (norm_nonneg _)
      _ = ‖w‖ * (‖f z‖ * ‖z‖) := by ring
  have h_coord (k : Fin m) :
      ∫ z : E, f z * inner ℝ (b k) z ∂(stdGaussian E) =
        ∫ z : E, fderiv ℝ f z (b k) ∂(stdGaussian E) := by
    have h1 := h_mul_int (b k)
    have h2 := hf_fderiv (b k)
    rw [hπ] at h1 h2 ⊢
    rw [integral_map φ.continuous.measurable.aemeasurable h1.aestronglyMeasurable,
      integral_map φ.continuous.measurable.aemeasurable h2.aestronglyMeasurable]
    have h1_pi := (integrable_map_measure h1.aestronglyMeasurable
      φ.continuous.measurable.aemeasurable).mp h1
    have h2_pi := (integrable_map_measure h2.aestronglyMeasurable
      φ.continuous.measurable.aemeasurable).mp h2
    have h_fderiv_comp (x : Fin m → ℝ) :
        fderiv ℝ (f ∘ φ) x (Pi.single k 1) = fderiv ℝ f (φ x) (b k) := by
      rw [fderiv_comp x (hf_diff (φ x)) φ.differentiableAt, ContinuousLinearMap.comp_apply,
        φ.fderiv, hφ_single]
    have h1_congr :
        (fun x : Fin m → ℝ ↦ f (φ x) * inner ℝ (b k) (φ x)) =
          fun x : Fin m → ℝ ↦ (f ∘ φ) x * x k := by
      funext x; simp [hφ_inner_basis]
    have h2_congr :
        (fun x : Fin m → ℝ ↦ fderiv ℝ f (φ x) (b k)) =
          fun x : Fin m → ℝ ↦ fderiv ℝ (f ∘ φ) x (Pi.single k 1) := by
      funext x; exact (h_fderiv_comp x).symm
    rw [h1_congr, h2_congr]
    exact integral_mul_coord_pi_gaussianReal_eq_integral_fderiv k
      (hf_diff.comp φ.differentiable)
      (by rwa [← h1_congr]) (by rwa [← h2_congr])
  have hv_expand : v = ∑ k : Fin m, inner ℝ (b k) v • b k := by
    have hsum := (b.sum_repr v).symm
    refine hsum.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [b.repr_apply_apply]
  have h_lhs_expand :
      (fun z : E ↦ f z * inner ℝ v z) =
        fun z : E ↦ ∑ k : Fin m, inner ℝ (b k) v * (f z * inner ℝ (b k) z) := by
    funext z
    conv_lhs => rw [hv_expand]
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left]; ring
  have h_rhs_expand :
      (fun z : E ↦ fderiv ℝ f z v) =
        fun z : E ↦ ∑ k : Fin m, inner ℝ (b k) v * fderiv ℝ f z (b k) := by
    funext z
    conv_lhs => rw [hv_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [h_lhs_expand, h_rhs_expand,
    integral_finsetSum _ fun k _ ↦ (h_mul_int (b k)).const_mul _,
    integral_finsetSum _ fun k _ ↦ (hf_fderiv (b k)).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, h_coord k]

/-- Directional Stein identity on a finite-dimensional real inner product space `E` along a single
unit vector `u : E` (`‖u‖ = 1`): requires integrability of `z ↦ fderiv ℝ f z u` only along `u`. -/
theorem integral_mul_inner_stdGaussian_eq_integral_fderiv_of_norm_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_norm : Integrable (fun z : E ↦ ‖f z‖ * ‖z‖) (stdGaussian E))
    {u : E} (hu : ‖u‖ = 1)
    (hf_fderiv : Integrable (fun z : E ↦ fderiv ℝ f z u) (stdGaussian E)) :
    ∫ z : E, f z * inner ℝ u z ∂(stdGaussian E) =
      ∫ z : E, fderiv ℝ f z u ∂(stdGaussian E) := by
  have horth : Orthonormal ℝ ((↑) : ({u} : Set E) → E) := by
    rw [orthonormal_iff_ite]
    intro a b
    obtain rfl : a = ⟨u, Set.mem_singleton u⟩ := Subtype.ext a.2
    obtain rfl : b = ⟨u, Set.mem_singleton u⟩ := Subtype.ext b.2
    simp [hu]
  obtain ⟨U, b₀, huU, hb₀⟩ := horth.exists_orthonormalBasis_extension
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let b : OrthonormalBasis (Fin (Fintype.card U)) ℝ E := b₀.reindex e
  let k₀ : Fin (Fintype.card U) := e ⟨u, huU (Set.mem_singleton u)⟩
  have hbk₀ : b k₀ = u := by
    simp only [b, k₀, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
    exact congrFun hb₀ ⟨u, huU (Set.mem_singleton u)⟩
  let m := Fintype.card U
  let φ_lm : (Fin m → ℝ) →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ k, x k • b k
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] }
  let φ : (Fin m → ℝ) →L[ℝ] E := φ_lm.toContinuousLinearMap
  have hφ_single (k : Fin m) : φ (Pi.single k 1) = b k := by
    simp [φ, φ_lm, Pi.single_apply]
  have hφ_inner_basis (k : Fin m) (x : Fin m → ℝ) : inner ℝ (b k) (φ x) = x k := by
    rw [← b.repr_apply_apply (φ x) k]
    simp [φ, φ_lm, map_sum, map_smul, Pi.single_apply]
  have hπ : stdGaussian E = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map φ :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have h1 : Integrable (fun z : E ↦ f z * inner ℝ (b k₀) z) (stdGaussian E) := by
    refine (hf_norm.const_mul ‖b k₀‖).mono'
      (hf_diff.continuous.measurable.mul
        (continuous_const.inner continuous_id).measurable).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    calc ‖f z‖ * |inner ℝ (b k₀) z|
        ≤ ‖f z‖ * (‖b k₀‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (b k₀) z) (norm_nonneg _)
      _ = ‖b k₀‖ * (‖f z‖ * ‖z‖) := by ring
  have h2 : Integrable (fun z : E ↦ fderiv ℝ f z (b k₀)) (stdGaussian E) := by
    simpa only [hbk₀] using hf_fderiv
  rw [← hbk₀]
  rw [hπ] at h1 h2 ⊢
  rw [integral_map φ.continuous.measurable.aemeasurable h1.aestronglyMeasurable,
    integral_map φ.continuous.measurable.aemeasurable h2.aestronglyMeasurable]
  have h1_pi := (integrable_map_measure h1.aestronglyMeasurable
    φ.continuous.measurable.aemeasurable).mp h1
  have h2_pi := (integrable_map_measure h2.aestronglyMeasurable
    φ.continuous.measurable.aemeasurable).mp h2
  have h_fderiv_comp (x : Fin m → ℝ) :
      fderiv ℝ (f ∘ φ) x (Pi.single k₀ 1) = fderiv ℝ f (φ x) (b k₀) := by
    rw [fderiv_comp x (hf_diff (φ x)) φ.differentiableAt, ContinuousLinearMap.comp_apply,
      φ.fderiv, hφ_single]
  have h1_congr :
      (fun x : Fin m → ℝ ↦ f (φ x) * inner ℝ (b k₀) (φ x)) =
        fun x : Fin m → ℝ ↦ (f ∘ φ) x * x k₀ := by
    funext x; simp [hφ_inner_basis]
  have h2_congr :
      (fun x : Fin m → ℝ ↦ fderiv ℝ f (φ x) (b k₀)) =
        fun x : Fin m → ℝ ↦ fderiv ℝ (f ∘ φ) x (Pi.single k₀ 1) := by
    funext x; exact (h_fderiv_comp x).symm
  rw [h1_congr, h2_congr]
  exact integral_mul_coord_pi_gaussianReal_eq_integral_fderiv k₀
    (hf_diff.comp φ.differentiable)
    (by rwa [← h1_congr]) (by rwa [← h2_congr])

end SteinIdentity

end Papers.arxiv_2304_02355
