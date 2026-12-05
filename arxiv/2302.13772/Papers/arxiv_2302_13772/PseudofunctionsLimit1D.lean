module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.Pseudofunctions1D

/-!
# Distributional Boundary-Value Limit for `(x + i0)^λ` at All Real Exponents

This module extends the weak-`*` upper-half-plane boundary-value limit
`(x + i ε)^λ → (x + i0)^λ` in `𝓢'(ℝ, ℂ)` (`Section 2`, Eq. `\eqref{eq:xplusi0}`, lines 245–248)
from `λ > -1` (`tendsto_xPlusIEps`) to all real exponents `λ : ℝ` (`tendsto_xPlusIEps_all`) via
integration by parts and the logarithmic primitive at `λ = -1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section PseudofunctionsLimit1D

private lemma tendsto_mul_schwartz_zero {f : ℝ → ℂ} {C : ℝ} {M : ℕ} {l : Filter ℝ}
    (hC : 0 ≤ C) (hbf : ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x| ^ M)) (φ : 𝓢(ℝ, ℂ))
    (hl : Tendsto (fun x : ℝ ↦ |x|) l atTop) :
    Tendsto (fun x : ℝ ↦ f x * φ x) l (𝓝 0) := by
  obtain ⟨D, hD⟩ := φ.decay' (M + 1) 0
  have hdom : Tendsto (fun x : ℝ ↦ (2 * C * D) * |x|⁻¹) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * C * D)).mul hl.inv_tendsto_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hl.eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
  have h1 : 1 + |x| ^ M ≤ 2 * |x| ^ M := by linarith [one_le_pow₀ hx (n := M)]
  have hdec := hD x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdec
  change |x| ^ (M + 1) * ‖φ x‖ ≤ D at hdec
  rw [norm_mul]
  calc ‖f x‖ * ‖φ x‖ ≤ C * (2 * |x| ^ M) * ‖φ x‖ :=
        mul_le_mul_of_nonneg_right ((hbf x).trans (by gcongr)) (norm_nonneg _)
    _ = 2 * C * (|x| ^ (M + 1) * ‖φ x‖) * |x|⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ (2 * C * D) * |x|⁻¹ := by gcongr

private lemma integrable_mul_schwartz_of_poly_bound {f : ℝ → ℂ} {C : ℝ} {M : ℕ}
    (hf : Continuous f) (hbf : ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x| ^ M)) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ f x * φ x) volume := by
  have hint : Integrable (fun x : ℝ ↦ C * (‖φ x‖ + ‖x‖ ^ M * ‖φ x‖)) volume :=
    ((φ.integrable (μ := volume)).norm.add (φ.integrable_pow_mul volume M)).const_mul C
  refine hint.mono' (hf.mul φ.continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]
  calc ‖f x‖ * ‖φ x‖ ≤ C * (1 + |x| ^ M) * ‖φ x‖ :=
        mul_le_mul_of_nonneg_right (hbf x) (norm_nonneg _)
    _ = C * (‖φ x‖ + |x| ^ M * ‖φ x‖) := by ring

private lemma integral_mul_eq_neg_mul_deriv {f f' : ℝ → ℂ} (φ : 𝓢(ℝ, ℂ))
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf : Continuous f) (hf' : Continuous f')
    (hbf : ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x| ^ M))
    (hbf' : ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ x : ℝ, ‖f' x‖ ≤ C * (1 + |x| ^ M)) :
    (∫ x : ℝ, f' x * φ x) = -∫ x : ℝ, f x * (∂_{(1 : ℝ)} φ) x := by
  obtain ⟨C, hC, M, hM⟩ := hbf
  obtain ⟨C', _, M', hM'⟩ := hbf'
  have hφ : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ φ y) ((∂_{(1 : ℝ)} φ) x) x := fun x ↦ by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact φ.differentiableAt.hasFDerivAt.hasDerivAt
  have hf_int := integrable_mul_schwartz_of_poly_bound hf hM (∂_{(1 : ℝ)} φ)
  have hf'_int := integrable_mul_schwartz_of_poly_bound hf' hM' φ
  have h0 := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    (fun x ↦ (hderiv x).mul (hφ x)) (hf'_int.add hf_int)
    (tendsto_mul_schwartz_zero hC hM φ Filter.tendsto_abs_atBot_atTop)
    (tendsto_mul_schwartz_zero hC hM φ Filter.tendsto_abs_atTop_atTop)
  rw [sub_self, integral_add hf'_int hf_int] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma hasDerivAt_xPlusIEps (lam : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ xPlusIEps ((lam + 1 : ℝ) : ℂ) ε y)
      (((lam + 1 : ℝ) : ℂ) * xPlusIEps (lam : ℂ) ε x) x := by
  have hslit : (x : ℂ) + (ε : ℂ) * Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hε.ne']))
  have hc := (((hasDerivAt_id (x : ℂ)).add_const ((ε : ℂ) * Complex.I)).cpow_const
    (c := ((lam + 1 : ℝ) : ℂ)) hslit).comp_ofReal
  refine hc.congr_deriv ?_
  have hexp : ((lam + 1 : ℝ) : ℂ) - 1 = (lam : ℂ) := by push_cast; ring
  dsimp only [id_eq]; rw [xPlusIEps_def, hexp, mul_one]

private lemma poly_bound_xPlusIEps (lam : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ x : ℝ, ‖xPlusIEps (lam : ℂ) ε x‖ ≤ C * (1 + |x| ^ M) := by
  have hnorm : ∀ x : ℝ, ‖xPlusIEps (lam : ℂ) ε x‖ = (x ^ 2 + ε ^ 2) ^ (lam / 2) := fun x ↦ by
    rw [xPlusIEps_eq_polar (lam : ℂ) hε x, norm_mul, Complex.norm_exp]
    have him0 : (Complex.I * (lam : ℂ) *
        (Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I) : ℂ)).re = 0 := by simp [mul_comm]
    rw [him0, Real.exp_zero, mul_one, show ((lam : ℂ) / 2) = ((lam / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity) (lam / 2), Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  by_cases hlam : lam ≤ 0
  · refine ⟨(ε ^ 2) ^ (lam / 2), Real.rpow_nonneg (sq_nonneg ε) _, 0, fun x ↦ ?_⟩
    rw [hnorm, pow_zero]
    have h1 : (x ^ 2 + ε ^ 2) ^ (lam / 2) ≤ (ε ^ 2) ^ (lam / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by nlinarith [sq_nonneg x]) (by linarith)
    linarith [Real.rpow_nonneg (sq_nonneg ε) (lam / 2)]
  · push Not at hlam
    let M : ℕ := Nat.ceil lam
    refine ⟨(2 + ε) ^ M, by positivity, M, fun x ↦ ?_⟩
    rw [hnorm]
    have hsq : Real.sqrt (x ^ 2 + ε ^ 2) ≤ 1 + ε + |x| :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩
    have hpow1 : (x ^ 2 + ε ^ 2) ^ (lam / 2) = Real.sqrt (x ^ 2 + ε ^ 2) ^ lam := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hpow2 : (1 + ε + |x|) ^ lam ≤ (1 + ε + |x|) ^ M := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (Nat.le_ceil _)
    have hpow3 : (1 + ε + |x|) ^ M ≤ (2 + ε) ^ M * (1 + |x| ^ M) := by
      rcases le_or_gt |x| 1 with hx | hx
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ε + |x| ≤ 2 + ε) M).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg x) M]))
      · calc (1 + ε + |x|) ^ M ≤ ((2 + ε) * |x|) ^ M :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) M
          _ = (2 + ε) ^ M * |x| ^ M := mul_pow _ _ M
          _ ≤ (2 + ε) ^ M * (1 + |x| ^ M) := by gcongr; linarith
    exact hpow1 ▸ (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq hlam.le).trans (hpow2.trans hpow3)

private lemma integral_xPlusIEps_ibp {lam : ℝ} (hlam : lam ≠ -1) {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * φ x) =
      -(((lam + 1 : ℝ) : ℂ)⁻¹) *
        ∫ x : ℝ, xPlusIEps ((lam + 1 : ℝ) : ℂ) ε x * (∂_{(1 : ℝ)} φ) x := by
  have hne : ((lam + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ hlam (by linarith))
  have hcont : ∀ μ : ℝ, Continuous (xPlusIEps (μ : ℂ) ε) := fun μ ↦
    continuous_iff_continuousAt.mpr fun x ↦ by
      simpa [sub_add_cancel] using (hasDerivAt_xPlusIEps (μ - 1) hε x).continuousAt
  obtain ⟨C, _, M, hM⟩ := poly_bound_xPlusIEps lam hε
  have hbf' : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ M' : ℕ, ∀ x : ℝ,
      ‖((lam + 1 : ℝ) : ℂ) * xPlusIEps (lam : ℂ) ε x‖ ≤ C' * (1 + |x| ^ M') :=
    ⟨‖((lam + 1 : ℝ) : ℂ)‖ * C, by positivity, M, fun x ↦ by
      rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)⟩
  have hibp := integral_mul_eq_neg_mul_deriv φ (hasDerivAt_xPlusIEps lam hε)
    (hcont (lam + 1)) (continuous_const.mul (hcont lam))
    (poly_bound_xPlusIEps (lam + 1) hε) hbf'
  have hpull : (∫ x : ℝ, ((lam + 1 : ℝ) : ℂ) * xPlusIEps (lam : ℂ) ε x * φ x) =
      ((lam + 1 : ℝ) : ℂ) * ∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * φ x := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ mul_assoc _ _ _)
  rw [hpull] at hibp
  rw [← one_mul (∫ x : ℝ, _), ← inv_mul_cancel₀ hne, mul_assoc, hibp, mul_neg, neg_mul]

private lemma log_xPlusIEps_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Complex.log ((x : ℂ) + (ε : ℂ) * Complex.I) =
      ((Real.log (x ^ 2 + ε ^ 2) / 2 : ℝ) : ℂ) +
        ((Real.pi / 2 - Real.arctan (x / ε) : ℝ) : ℂ) * Complex.I := by
  have hnorm : ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + ε ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have harg : Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I) = Real.pi / 2 - Real.arctan (x / ε) := by
    rw [Complex.arg_of_im_pos (by simp [hε]), hnorm]
    have hcos : Real.cos (Real.pi / 2 - Real.arctan (x / ε)) = x / Real.sqrt (x ^ 2 + ε ^ 2) := by
      rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
      have hsq : Real.sqrt (1 + (x / ε) ^ 2) = Real.sqrt (x ^ 2 + ε ^ 2) / ε := by
        have h1 : 1 + (x / ε) ^ 2 = (x ^ 2 + ε ^ 2) / ε ^ 2 := by field_simp; ring
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hε.le]
      rw [hsq, div_div_div_cancel_right₀ hε.ne']
    rw [show ((x : ℂ) + (ε : ℂ) * Complex.I).re = x by simp, ← hcos, Real.arccos_cos] <;>
      linarith [Real.arctan_lt_pi_div_two (x / ε), Real.neg_pi_div_two_lt_arctan (x / ε)]
  rw [Complex.log, hnorm, Real.log_sqrt (by positivity), harg]

private lemma hasDerivAt_log_xPlusIEps {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.log ((y : ℂ) + (ε : ℂ) * Complex.I))
      (xPlusIEps ((-1 : ℝ) : ℂ) ε x) x := by
  have hsum : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hre : HasDerivAt (fun y : ℝ ↦ Real.log (y ^ 2 + ε ^ 2) / 2) (x / (x ^ 2 + ε ^ 2)) x := by
    refine ((((hasDerivAt_pow 2 x).add_const (ε ^ 2)).log hsum.ne').div_const 2).congr_deriv ?_
    field_simp; ring
  have him : HasDerivAt (fun y : ℝ ↦ Real.pi / 2 - Real.arctan (y / ε))
      (-ε / (x ^ 2 + ε ^ 2)) x := by
    refine (((Real.hasDerivAt_arctan (x / ε)).comp x
      ((hasDerivAt_id x).div_const ε)).const_sub (Real.pi / 2)).congr_deriv ?_
    have hden : 1 + (x / ε) ^ 2 = (x ^ 2 + ε ^ 2) / ε ^ 2 := by field_simp; ring
    rw [hden]; field_simp
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hre).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x him).mul_const Complex.I)
  rw [show (fun y : ℝ ↦ Complex.log ((y : ℂ) + (ε : ℂ) * Complex.I)) =
      fun y : ℝ ↦ ((Real.log (y ^ 2 + ε ^ 2) / 2 : ℝ) : ℂ) +
        ((Real.pi / 2 - Real.arctan (y / ε) : ℝ) : ℂ) * Complex.I from
    funext (log_xPlusIEps_eq hε)]
  refine hc.congr_deriv ?_
  rw [xPlusIEps_def]; push_cast; rw [Complex.cpow_neg_one]
  refine eq_inv_of_mul_eq_one_left ?_
  have hsumC : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hsum.ne'
  simp only [Complex.ofRealCLM_apply]; push_cast; field_simp [hsumC]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma tendsto_xPlusIEps_neg_one (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, xPlusIEps ((-1 : ℝ) : ℂ) ε x * φ x) (𝓝[>] 0)
      (𝓝 (xPlusI0Tempered (-1) φ)) := by
  let ψ : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} φ
  have htarget : xPlusI0Tempered (-1) φ = -∫ x : ℝ, logXPlusI0Fun x * ψ x := by
    rw [xPlusI0Tempered_neg_one, TemperedDistribution.lineDerivOp_apply_apply, map_neg,
      xPlusI0LogTempered_def, temperedOfPolyLocInt_apply]
    congr 1; exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [htarget]
  have hnorm_log (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
      ‖Complex.log ((x : ℂ) + (ε : ℂ) * Complex.I)‖ ≤
        |Real.log (x ^ 2 + ε ^ 2) / 2| + Real.pi := by
    rw [log_xPlusIEps_eq hε x]
    have htri := norm_add_le ((Real.log (x ^ 2 + ε ^ 2) / 2 : ℝ) : ℂ)
      (((Real.pi / 2 - Real.arctan (x / ε) : ℝ) : ℂ) * Complex.I)
    simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs] at htri
    have ha : |Real.pi / 2 - Real.arctan (x / ε)| ≤ Real.pi := by
      rw [abs_of_nonneg (by linarith [Real.arctan_lt_pi_div_two (x / ε)])]
      linarith [Real.neg_pi_div_two_lt_arctan (x / ε)]
    linarith
  have hlog_ibp : ∀ {ε : ℝ}, 0 < ε →
      (∫ x : ℝ, xPlusIEps ((-1 : ℝ) : ℂ) ε x * φ x) =
        -∫ x : ℝ, Complex.log ((x : ℂ) + (ε : ℂ) * Complex.I) * ψ x := by
    intro ε hε
    have hcont_log : Continuous fun x : ℝ ↦ Complex.log ((x : ℂ) + (ε : ℂ) * Complex.I) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_log_xPlusIEps hε x).continuousAt
    have hcont_m1 : Continuous (xPlusIEps ((-1 : ℝ) : ℂ) ε) :=
      continuous_iff_continuousAt.mpr fun x ↦ by
        simpa [show (-2 + 1 : ℝ) = -1 by norm_num] using
          (hasDerivAt_xPlusIEps (-2) hε x).continuousAt
    have hbf : ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ x : ℝ,
        ‖Complex.log ((x : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ C * (1 + |x| ^ M) := by
      refine ⟨(1 + ε ^ 2 + (ε ^ 2)⁻¹) / 2 + Real.pi, by positivity, 2, fun x ↦ ?_⟩
      have ht : 0 < x ^ 2 + ε ^ 2 := by positivity
      have hlog_le : |Real.log (x ^ 2 + ε ^ 2)| ≤ (x ^ 2 + ε ^ 2) + (x ^ 2 + ε ^ 2)⁻¹ := by
        rcases le_or_gt 1 (x ^ 2 + ε ^ 2) with h1 | h1
        · rw [abs_of_nonneg (Real.log_nonneg h1)]
          linarith [Real.log_le_sub_one_of_pos ht, inv_pos.mpr ht]
        · rw [abs_of_nonpos (Real.log_nonpos ht.le h1.le), ← Real.log_inv]
          linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht), ht]
      have hinv : (x ^ 2 + ε ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hε) (by nlinarith [sq_nonneg x])
      have h1 : |Real.log (x ^ 2 + ε ^ 2) / 2| ≤ (x ^ 2 + ε ^ 2 + (ε ^ 2)⁻¹) / 2 := by
        rw [abs_div, abs_two]; linarith
      have htri := hnorm_log ε hε x
      rw [sq_abs] at *
      nlinarith [sq_nonneg x, sq_nonneg ε, inv_nonneg.mpr (sq_nonneg ε), Real.pi_pos]
    exact integral_mul_eq_neg_mul_deriv φ (hasDerivAt_log_xPlusIEps hε)
      hcont_log hcont_m1 hbf (poly_bound_xPlusIEps (-1) hε)
  suffices hlim : Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ, Complex.log ((x : ℂ) + (ε : ℂ) * Complex.I) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, logXPlusI0Fun x * ψ x)) by
    refine hlim.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hlog_ibp hε).symm
  let bound : ℝ → ℝ := fun x ↦ (‖logXPlusI0Fun x‖ + Real.pi + |x|) * ‖ψ x‖
  have hbound_int : Integrable bound volume := by
    refine (((integrable_schwartz_mul_of_isPolyLocInt isPolyLocInt_logXPlusI0Fun ψ).norm.add
      (((ψ.integrable (μ := volume)).norm).const_mul Real.pi)).add
        (ψ.integrable_pow_mul volume 1)).congr (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply, bound]; rw [norm_mul, Real.norm_eq_abs, pow_one]; ring
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_log_xPlusIEps hε x).continuousAt).mul ψ.continuous).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards [ae_iff.mpr (by simp : volume ({x : ℝ | ¬x ≠ 0}) = 0)] with x hx0
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have htri := hnorm_log ε hε.1 x
    have hlog_est : |Real.log (x ^ 2 + ε ^ 2) / 2| ≤ ‖logXPlusI0Fun x‖ + |x| := by
      by_cases h1 : 1 ≤ x ^ 2 + ε ^ 2
      · rw [abs_of_nonneg (div_nonneg (Real.log_nonneg h1) zero_le_two)]
        have hlog1 : Real.log (x ^ 2 + ε ^ 2) ≤ 2 * Real.log (1 + |x|) := by
          calc Real.log (x ^ 2 + ε ^ 2) ≤ Real.log ((1 + |x|) ^ 2) :=
                Real.log_le_log (by positivity) (by nlinarith [sq_abs x, abs_nonneg x, hε.1, hε.2])
            _ = 2 * Real.log (1 + |x|) := by rw [Real.log_pow, Nat.cast_ofNat]
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |x|),
          norm_nonneg (logXPlusI0Fun x)]
      · push Not at h1
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) h1.le)
          zero_le_two)]
        have hlog1 : 2 * Real.log (|x|) ≤ Real.log (x ^ 2 + ε ^ 2) := by
          calc 2 * Real.log (|x|) = Real.log (x ^ 2) := by
                rw [← sq_abs x, Real.log_pow]; norm_num
            _ ≤ Real.log (x ^ 2 + ε ^ 2) :=
                Real.log_le_log (sq_pos_of_ne_zero hx0) (by nlinarith [sq_nonneg ε])
        have hre : (logXPlusI0Fun x).re = Real.log (|x|) := by
          rw [logXPlusI0Fun_def]
          rcases lt_or_gt_of_ne hx0 with h | h <;> simp [h, not_lt.mpr h.le, abs_of_neg, abs_of_pos]
        have hre_le : |Real.log (|x|)| ≤ ‖logXPlusI0Fun x‖ := by
          rw [← hre]; exact Complex.abs_re_le_norm _
        linarith [neg_le_abs (Real.log (|x|)), abs_nonneg x]
    linarith
  · filter_upwards [ae_iff.mpr (by simp : volume ({x : ℝ | ¬x ≠ 0}) = 0)] with x hx0
    refine Tendsto.mul ?_ tendsto_const_nhds
    have hre : Tendsto (fun ε : ℝ ↦ Real.log (x ^ 2 + ε ^ 2) / 2) (𝓝[>] 0)
        (𝓝 (Real.log (|x|))) := by
      have h0 : Tendsto (fun ε : ℝ ↦ x ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) := by
        simpa using (tendsto_const_nhds (x := x ^ 2)).add
          (((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      have h1 := ((Real.continuousAt_log (sq_pos_of_ne_zero hx0).ne').tendsto.comp h0).div_const 2
      rwa [show Real.log (x ^ 2) / 2 = Real.log (|x|) by rw [← sq_abs, Real.log_pow]; ring] at h1
    have him : Tendsto (fun ε : ℝ ↦ Real.pi / 2 - Real.arctan (x / ε)) (𝓝[>] 0)
        (𝓝 (if x < 0 then Real.pi else 0)) := by
      have hdiv_eq : (fun ε : ℝ ↦ x / ε) = fun ε : ℝ ↦ x * ε⁻¹ := funext (div_eq_mul_inv x)
      rcases lt_or_gt_of_ne hx0 with hn | hp
      · simp only [hn, ↓reduceIte]
        have hdiv : Tendsto (fun ε : ℝ ↦ x / ε) (𝓝[>] 0) atBot := by
          rw [hdiv_eq]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hn
        simpa [sub_neg_eq_add, add_halves] using (tendsto_const_nhds (x := Real.pi / 2)).sub
          ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv)
      · simp only [not_lt.mpr hp.le, ↓reduceIte]
        have hdiv : Tendsto (fun ε : ℝ ↦ x / ε) (𝓝[>] 0) atTop := by
          rw [hdiv_eq]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop hp
        simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub
          ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv)
    have hsum := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul
        (tendsto_const_nhds (x := Complex.I)))
    have hval : ((Real.log (|x|) : ℝ) : ℂ) +
        ((if x < 0 then Real.pi else 0 : ℝ) : ℂ) * Complex.I = logXPlusI0Fun x := by
      rw [logXPlusI0Fun_def]
      rcases lt_or_gt_of_ne hx0 with hn | hp
      · simp [hn, not_lt.mpr hn.le, abs_of_neg, mul_comm]
      · simp [hp, not_lt.mpr hp.le, abs_of_pos]
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (log_xPlusIEps_eq hε x).symm

/-- **Distributional upper-half-plane limit `\eqref{eq:xplusi0}` for all real exponents**:
For every `lam : ℝ`, `(x + i ε)^λ → (x + i0)^λ` in `𝓢'(ℝ, ℂ)` as `ε → 0⁺`. -/
theorem tendsto_xPlusIEps_all (lam : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * φ x) (𝓝[>] 0)
      (𝓝 (xPlusI0Tempered lam φ)) := by
  suffices h : ∀ n : ℕ, ∀ μ : ℝ, Nat.floor (-μ) + 1 ≤ n → ∀ ψ : 𝓢(ℝ, ℂ),
      Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, xPlusIEps (μ : ℂ) ε x * ψ x) (𝓝[>] 0)
        (𝓝 (xPlusI0Tempered μ ψ)) from
    h (Nat.floor (-lam) + 1) lam le_rfl φ
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ k ih =>
    intro μ hμ ψ
    by_cases hgt : -1 < μ
    · exact tendsto_xPlusIEps hgt ψ
    · by_cases heq : μ = -1
      · subst heq; exact tendsto_xPlusIEps_neg_one ψ
      · have hlt : μ < -1 := lt_of_le_of_ne (not_lt.mp hgt) heq
        have hfl : Nat.floor (-(μ + 1)) + 1 ≤ k := by
          have hadd : Nat.floor (-μ) = Nat.floor (-(μ + 1)) + 1 := by
            rw [show -μ = -(μ + 1) + 1 by ring, Nat.floor_add_one (by linarith)]
          omega
        have hlim := (ih (μ + 1) hfl (∂_{(1 : ℝ)} ψ)).const_mul (-(((μ + 1 : ℝ) : ℂ)⁻¹))
        have hval : -(((μ + 1 : ℝ) : ℂ)⁻¹) * xPlusI0Tempered (μ + 1) (∂_{(1 : ℝ)} ψ) =
            xPlusI0Tempered μ ψ := by
          have hderiv := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ)
            (lineDerivOp_xPlusI0Tempered (lam := μ + 1) (by linarith))
          simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
            smul_apply, smul_eq_mul, add_sub_cancel_right] at hderiv
          have hne : ((μ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          calc -(((μ + 1 : ℝ) : ℂ)⁻¹) * xPlusI0Tempered (μ + 1) (∂_{(1 : ℝ)} ψ)
              = ((μ + 1 : ℝ) : ℂ)⁻¹ * -(xPlusI0Tempered (μ + 1) (∂_{(1 : ℝ)} ψ)) := by ring
            _ = ((μ + 1 : ℝ) : ℂ)⁻¹ * (((μ + 1 : ℝ) : ℂ) * xPlusI0Tempered μ ψ) := by rw [hderiv]
            _ = xPlusI0Tempered μ ψ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        rw [hval] at hlim
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (integral_xPlusIEps_ibp heq hε ψ).symm


end PseudofunctionsLimit1D

end Papers.arxiv_2302_13772
