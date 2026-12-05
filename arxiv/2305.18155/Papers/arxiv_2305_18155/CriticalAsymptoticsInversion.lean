module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.CriticalAsymptoticsDenom
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Complex Bromwich Tauberian Inversion (`arXiv:2305.18155v1`, Appendix Part 6)

Right-half-plane Bromwich Fourier inversion for causal functions $g : \mathbb{R} \to \mathbb{R}$
whose complex Laplace derivative $\mathcal{L}\{g\}'(z)$ exhibits a fractional power-law singularity
$-c s \, z^{-(s + 1)}$ ($0 < s < 1$) at $z = 0$ and $O(\|z\|^{-2})$ decay along vertical strips:

- `tendsto_rpow_mul_of_deriv_laplaceTransform`
- `tendsto_rpow_mul_of_deriv_laplaceTransform_asymp`
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology FourierTransform RealInnerProductSpace

private lemma integrable_one_add_sq_rpow {q : ℝ} (hq : 1 / 2 < q) :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-q)) := by
  let f : ℝ → ℝ := fun u => (1 + u ^ 2) ^ (-q)
  have hf_cont : Continuous f :=
    (by fun_prop : Continuous fun u : ℝ => 1 + u ^ 2).rpow_const fun u => Or.inl (by positivity)
  have hf_Ioi : IntegrableOn f (Set.Ioi 0) := by
    refine ((integrableOn_add_rpow_Ioi_of_lt (a := -2 * q) (c := 0) (m := 1)
      (by linarith) (by norm_num)).const_mul ((2 : ℝ) ^ q)).mono'
      (hf_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    calc (1 + u ^ 2) ^ (-q)
        ≤ ((1 / 2 : ℝ) * (u + 1) ^ 2) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by nlinarith [sq_nonneg (u - 1)]) (by linarith)
      _ = (2 : ℝ) ^ q * (u + 1) ^ (-2 * q) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_two (u + 1),
            ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow (by positivity),
            Real.rpow_neg zero_le_two, inv_inv]
          ring_nf
  have hf_Iio : IntegrableOn f (Set.Iio 0) := by
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0) (f := f)).mpr hf_Ioi
    rw [show (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0 by ext u; simp] at hcomp
    exact hcomp.congr_fun (fun u _ => by simp [f]) measurableSet_Iio
  exact integrableOn_univ.mp
    (Set.Iic_union_Ici (a := (0 : ℝ)) ▸
      (hf_Iio.congr_set_ae Iio_ae_eq_Iic.symm).union (hf_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm))

private lemma integral_cexp_neg_mul_rpow_eq_gamma_pos {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t ^ (r - 1) : ℝ) : ℂ) =
      (Real.Gamma r : ℂ) * z ^ (-r : ℂ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w =>
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * ((t ^ (r - 1) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun w => (Real.Gamma r : ℂ) * w ^ (-r : ℂ)
  have hψ_meas : AEStronglyMeasurable (fun t : ℝ => t ^ (r - 1))
      (volume.restrict (Set.Ioi 0)) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ ht =>
      Or.inl (Set.mem_Ioi.mp ht).ne').aestronglyMeasurable measurableSet_Ioi
  have hψ_int : ∀ δ : ℝ, 0 < δ → IntegrableOn
      (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |t ^ (r - 1)|) (Set.Ioi 0) := fun δ hδ => by
    have h0 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * t ^ (r - 1)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi (α := r - 1) (x := δ) (by linarith) hδ).congr_fun
        (fun _ _ => by rw [neg_mul]) measurableSet_Ioi
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * t ^ r) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi (α := r) (x := δ) (by linarith) hδ).congr_fun
        (fun _ _ => by rw [neg_mul]) measurableSet_Ioi
    exact (h0.add h1).congr_fun (fun t (ht : 0 < t) => by
      simp only [Pi.add_apply]
      rw [abs_of_pos (Real.rpow_pos_of_pos ht _), show r = (r - 1) + 1 by ring,
        Real.rpow_add ht, Real.rpow_one]; ring) measurableSet_Ioi
  have hf_diff : DifferentiableOn ℂ f U := fun w hw =>
    (hasDerivAt_integral_cexp_neg_mul hψ_meas hψ_int hw).differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := fun w (hw : 0 < w.re) =>
    ((Complex.hasStrictDerivAt_cpow_const (c := (-r : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).hasDerivAt.const_mul
      (Real.Gamma r : ℂ)).differentiableAt.differentiableWithinAt
  have heq_real : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := fun x hx => by
    have hgam := integral_exp_neg_mul_rpow_Ioi (α := r - 1) (x := x) (by linarith) hx
    rw [sub_add_cancel] at hgam
    have hfg : f (x : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x * t)) * t ^ (r - 1) : ℝ) : ℂ) := by
      dsimp only [f]; rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
        rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
    rw [hfg, hgam, div_eq_mul_inv, ← Real.rpow_neg hx.le, Complex.ofReal_mul,
      Complex.ofReal_cpow hx.le, Complex.ofReal_neg]
  exact ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr
    hf_diff).eqOn_of_preconnected_of_frequently_eq
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr hg_diff)
    isPreconnected_rightHalfPlane (by simp)
    (mem_rightHalfPlane_frequently_ofReal.mono fun w ⟨x, hx, hwx⟩ => hwx ▸ heq_real x hx) hz

private lemma bromwich_gamma_integral_eq {s : ℝ} (hs : 0 < s) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ u : ℝ, Complex.exp (1 + Complex.I * (u : ℂ)) *
          ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ) =
      ((Real.Gamma (s + 1) : ℝ)⁻¹ : ℂ) := by
  let m : ℝ → ℂ := fun y => if 0 < y then ((Real.exp (-y) * y ^ s : ℝ) : ℂ) else 0
  have hm_eq_ind : m = Set.indicator (Set.Ioi 0)
      (fun y : ℝ => ((Real.exp (-y) * y ^ s : ℝ) : ℂ)) := by
    ext y; by_cases hy : 0 < y <;> simp [m, hy]
  have hm_cont : Continuous m := by
    have h1 : ContinuousOn m (Set.Ici 0) :=
      (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_neg).mul
        (Continuous.rpow_const continuous_id fun _ => Or.inr hs.le))).continuousOn.congr
        fun y (hy : 0 ≤ y) => by
          rcases eq_or_lt_of_le hy with rfl | hpos
          · simp [m, Real.zero_rpow hs.ne']
          · simp [m, hpos]
    have h2 : ContinuousOn m (Set.Iic 0) :=
      continuousOn_const.congr fun y (hy : y ≤ 0) => (by simp [m, not_lt.mpr hy] : m y = 0)
    exact continuousOn_univ.mp
      (Set.Iic_union_Ici (a := (0 : ℝ)) ▸ h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici)
  have hm_int : Integrable m := by
    rw [hm_eq_ind, integrable_indicator_iff measurableSet_Ioi]
    exact IntegrableOn.congr_fun
      (Complex.ofRealCLM.integrable_comp (Real.GammaIntegral_convergent (by linarith : 0 < s + 1)))
      (fun y _ => by simp) measurableSet_Ioi
  have hfm_eq : ∀ ξ : ℝ, 𝓕 m ξ =
      (Real.Gamma (s + 1) : ℂ) * ((1 : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)) ^ (-(s + 1) : ℂ) :=
    fun ξ => by
      rw [Real.fourier_real_eq_integral_exp_smul, hm_eq_ind]
      have hind : (fun y : ℝ => Complex.exp (((-2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I) •
          Set.indicator (Set.Ioi 0) (fun y : ℝ => ((Real.exp (-y) * y ^ s : ℝ) : ℂ)) y) =
          Set.indicator (Set.Ioi 0) (fun y : ℝ =>
            Complex.exp (-((1 : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)) * (y : ℂ)) *
              ((y ^ ((s + 1) - 1) : ℝ) : ℂ)) := by
        ext y
        by_cases hy : y ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul, add_sub_cancel_right,
            show -((1 : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)) * (y : ℂ) =
              ((-y : ℝ) : ℂ) + ((-2 * Real.pi * y * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_add, ← Complex.ofReal_exp]
          push_cast; ring
        · simp [hy]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi,
        show -(s + 1 : ℂ) = -((s + 1 : ℝ) : ℂ) by push_cast; rfl]
      exact integral_cexp_neg_mul_rpow_eq_gamma_pos (by linarith : 0 < s + 1)
        (by simp : 0 < ((1 : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)).re)
  have hfm_int : Integrable (𝓕 m) := by
    have hcont : Continuous (𝓕 m) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hm_int
    let κ : ℝ := min 1 (4 * Real.pi ^ 2)
    have hκ : 0 < κ := lt_min one_pos (by positivity)
    refine ((integrable_one_add_sq_rpow (by linarith : 1 / 2 < (s + 1) / 2)).const_mul
      (Real.Gamma (s + 1) * κ ^ (-((s + 1) / 2)))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [hfm_eq ξ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le,
      show -(s + 1 : ℂ) = (((-(s + 1) : ℝ) : ℂ)) by push_cast; rfl, Complex.norm_cpow_real]
    have hnorm : ‖(1 : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)‖ =
        (1 + (2 * Real.pi * ξ) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Complex.norm_def, Complex.normSq_apply]
      congr 1; simp; ring
    rw [hnorm, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * -(s + 1) = -((s + 1) / 2) by ring]
    have hle : κ * (1 + ξ ^ 2) ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
      have h1 : κ ≤ 1 := min_le_left _ _
      have h2 : κ ≤ 4 * Real.pi ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ξ]
    calc Real.Gamma (s + 1) * (1 + (2 * Real.pi * ξ) ^ 2) ^ (-((s + 1) / 2))
        ≤ Real.Gamma (s + 1) * (κ * (1 + ξ ^ 2)) ^ (-((s + 1) / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith))
            (Real.Gamma_pos_of_pos (by linarith)).le
      _ = Real.Gamma (s + 1) * κ ^ (-((s + 1) / 2)) * (1 + ξ ^ 2) ^ (-((s + 1) / 2)) := by
          rw [Real.mul_rpow hκ.le (by positivity), mul_assoc]
  have hinv := congrFun (hm_cont.fourierInv_fourier_eq hm_int hfm_int) 1
  rw [Real.fourierInv_eq'] at hinv
  have hm1 : m 1 = ((Real.exp (-1) : ℝ) : ℂ) := by simp [m]
  rw [hm1] at hinv
  let G : ℝ → ℂ := fun ξ =>
    Complex.exp (((2 * Real.pi * ⟪ξ, (1 : ℝ)⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 m ξ
  have hG_int : (∫ ξ : ℝ, G ξ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ, G ((2 * Real.pi)⁻¹ * u) := by
    have hcomp := Measure.integral_comp_mul_left G (2 * Real.pi)⁻¹
    rw [inv_inv, abs_of_pos (by positivity), Complex.real_smul] at hcomp
    rw [hcomp, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  have hint_eq : (∫ u : ℝ, G ((2 * Real.pi)⁻¹ * u)) =
      (Real.Gamma (s + 1) : ℂ) * ∫ u : ℝ, Complex.exp ((u : ℂ) * Complex.I) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ) := by
    rw [← integral_const_mul]; congr 1 with u
    dsimp only [G]
    rw [hfm_eq ((2 * Real.pi)⁻¹ * u), smul_eq_mul,
      show ⟪(2 * Real.pi)⁻¹ * u, (1 : ℝ)⟫ = (2 * Real.pi)⁻¹ * u by simp,
      show 2 * Real.pi * ((2 * Real.pi)⁻¹ * u) = u by field_simp [Real.pi_ne_zero],
      show 2 * Real.pi * Complex.I * (((2 * Real.pi)⁻¹ * u : ℝ) : ℂ) = Complex.I * (u : ℂ) by
        push_cast; field_simp [Real.pi_ne_zero]]
    ring
  have hmain : ((Real.exp (-1) : ℝ) : ℂ) = (Real.Gamma (s + 1) : ℂ) *
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ, Complex.exp ((u : ℂ) * Complex.I) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ)) := by
    calc ((Real.exp (-1) : ℝ) : ℂ) = ∫ ξ : ℝ, G ξ := hinv.symm
      _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ, G ((2 * Real.pi)⁻¹ * u) := hG_int
      _ = _ := by rw [hint_eq]; ring
  have hgam_ne : (Real.Gamma (s + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hexp_eq : (Real.exp 1 : ℂ) * ∫ u : ℝ, Complex.exp ((u : ℂ) * Complex.I) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ) =
      ∫ u : ℝ, Complex.exp (1 + Complex.I * (u : ℂ)) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ) := by
    rw [← integral_const_mul]; congr 1 with u
    rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_one,
      show (1 : ℂ) + (u : ℂ) * Complex.I = 1 + Complex.I * (u : ℂ) by ring]
  calc ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ u : ℝ, Complex.exp (1 + Complex.I * (u : ℂ)) *
          ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ)
      = (Real.exp 1 : ℂ) * (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ u : ℝ, Complex.exp ((u : ℂ) * Complex.I) *
            ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ)) := by
          rw [← hexp_eq]; ring
    _ = (Real.exp 1 : ℂ) * (((Real.Gamma (s + 1) : ℝ)⁻¹ : ℂ) * ((Real.exp (-1) : ℝ) : ℂ)) := by
          congr 1; exact (eq_inv_mul_iff_mul_eq₀ hgam_ne).mpr hmain.symm
    _ = ((Real.Gamma (s + 1) : ℝ)⁻¹ : ℂ) := by
          rw [show (Real.exp 1 : ℂ) * (((Real.Gamma (s + 1) : ℝ)⁻¹ : ℂ) *
              ((Real.exp (-1) : ℝ) : ℂ)) =
            ((Real.Gamma (s + 1) : ℝ)⁻¹ : ℂ) * (((Real.exp 1 * Real.exp (-1) : ℝ) : ℂ)) by
              push_cast; ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]

/-- Complex Tauberian Bromwich inversion theorem: if $g$ is continuous and non-negative on
$[0, \infty)$ with exponentially decaying Laplace integrals, and $\mathcal{L}\{g\}'(z)$
satisfies right-half-plane strip bounds and small-$z$ asymptotic
$\mathcal{L}\{g\}'(z) \sim -c s \, z^{-(s + 1)}$ for some $s \in (0, 1)$, then
$t^{1 - s} g(t) \to c / \Gamma(s)$ as $t \to +\infty$. -/
theorem tendsto_rpow_mul_of_deriv_laplaceTransform {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (hg_int : ∀ p : ℝ, 0 < p →
      IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioi 0))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (c : ℝ)
    {δ₀ r₀ C_lo C_hi : ℝ} (hδ₀ : 0 < δ₀) (hr₀ : 0 < r₀) (hC_lo : 0 < C_lo) (hC_hi : 0 < C_hi)
    (h_small : ∀ z : ℂ, 0 < z.re → z.re ≤ δ₀ → ‖z‖ ≤ r₀ →
      ‖deriv (LaplaceTransform.laplaceTransform g) z‖ ≤ C_lo * ‖z‖ ^ (-(s + 1)))
    (h_large : ∀ z : ℂ, 0 < z.re → z.re ≤ δ₀ → r₀ ≤ ‖z‖ →
      ‖deriv (LaplaceTransform.laplaceTransform g) z‖ ≤ C_hi / ‖z‖ ^ 2)
    (h_lim : ∀ u : ℝ, Tendsto (fun t : ℝ => (t : ℂ) ^ (-(s + 1) : ℂ) *
        (-deriv (LaplaceTransform.laplaceTransform g)
          (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ))))
      atTop (𝓝 ((c * s : ℂ) * ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ)))) :
    Tendsto (fun t : ℝ => t ^ (1 - s) * g t) atTop (𝓝 (c / Real.Gamma s)) := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
    (hg_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hg_exp_int : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun t : ℝ => Real.exp (-δ * t) * (1 + t) * |g t|) (Set.Ioi 0) :=
    fun δ hδ =>
      ((hg_int (δ / 2) (by positivity)).const_mul (1 + 2 / δ)).mono'
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.add continuous_id)).continuousOn.aestronglyMeasurable
            measurableSet_Ioi).mul hg_meas.norm)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
          have hte : t * Real.exp (-(δ / 2) * t) ≤ 2 / δ := by
            rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            calc t = (2 / δ) * ((δ / 2) * t) := by field_simp [hδ.ne']
              _ ≤ (2 / δ) * Real.exp ((δ / 2) * t) :=
                  mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((δ / 2) * t)])
                    (by positivity)
          have h1te : (1 + t) * Real.exp (-(δ / 2) * t) ≤ 1 + 2 / δ := by
            rw [add_mul, one_mul]
            exact add_le_add (Real.exp_le_one_iff.mpr (by nlinarith)) hte
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (by linarith : 0 < 1 + t), abs_abs, abs_of_nonneg (hg_nn t ht.le)]
          calc Real.exp (-δ * t) * (1 + t) * g t
              = ((1 + t) * Real.exp (-(δ / 2) * t)) * (Real.exp (-(δ / 2) * t) * g t) := by
                rw [show -δ * t = -(δ / 2) * t + -(δ / 2) * t by ring, Real.exp_add]; ring
            _ ≤ (1 + 2 / δ) * (Real.exp (-(δ / 2) * t) * g t) :=
                mul_le_mul_of_nonneg_right h1te
                  (mul_nonneg (Real.exp_pos _).le (hg_nn t ht.le)))
  have hderiv_lap : ∀ z : ℂ, 0 < z.re →
      deriv (LaplaceTransform.laplaceTransform g) z =
        -∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((t * g t : ℝ) : ℂ) :=
    fun z hz =>
      ((hasDerivAt_integral_cexp_neg_mul hg_meas hg_exp_int hz).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (LaplaceTransform.laplaceTransform_def g w).symm)).deriv
  let h : ℝ → ℝ → ℂ := fun σ u =>
    if 0 < u then ((Real.exp (-σ * u) * (u * g u) : ℝ) : ℂ) else 0
  have hh_eq_ind : ∀ σ : ℝ, h σ = Set.indicator (Set.Ioi 0)
      (fun u : ℝ => ((Real.exp (-σ * u) * (u * g u) : ℝ) : ℂ)) := fun σ => by
    ext u; by_cases hu : 0 < u <;> simp [h, hu]
  have hh_cont : ∀ σ : ℝ, Continuous (h σ) := fun σ => by
    have hc : ContinuousOn (fun u : ℝ => ((Real.exp (-σ * u) * (u * g u) : ℝ) : ℂ))
        (Set.Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (continuousOn_id.mul hg_cont))
    have h1 : ContinuousOn (h σ) (Set.Ici 0) := hc.congr fun u (hu : 0 ≤ u) => by
      rcases eq_or_lt_of_le hu with rfl | hpos
      · simp [h]
      · simp [h, hpos]
    have h2 : ContinuousOn (h σ) (Set.Iic 0) :=
      continuousOn_const.congr fun u (hu : u ≤ 0) => (by simp [h, not_lt.mpr hu] : h σ u = 0)
    exact continuousOn_univ.mp
      (Set.Iic_union_Ici (a := (0 : ℝ)) ▸ h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici)
  have hh_int : ∀ {σ : ℝ}, 0 < σ → Integrable (h σ) := fun {σ} hσ => by
    rw [hh_eq_ind σ, integrable_indicator_iff measurableSet_Ioi]
    have hm : AEStronglyMeasurable (fun u : ℝ => ((Real.exp (-σ * u) * (u * g u) : ℝ) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn.aestronglyMeasurable
          measurableSet_Ioi).mul ((continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul
            hg_meas))
    refine (hg_exp_int σ hσ).mono' hm
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos hu, abs_of_nonneg (hg_nn u hu.le)]
    nlinarith [Real.exp_pos (-σ * u), hg_nn u hu.le]
  have hfh_eq : ∀ {σ : ℝ}, 0 < σ → ∀ ξ : ℝ,
      𝓕 (h σ) ξ = -deriv (LaplaceTransform.laplaceTransform g)
        ((σ : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)) := fun {σ} hσ ξ => by
    let z : ℂ := (σ : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)
    have hz : 0 < z.re := by simp [z, hσ]
    rw [hderiv_lap z hz, neg_neg, Real.fourier_real_eq_integral_exp_smul, hh_eq_ind σ]
    have hind : (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) •
        Set.indicator (Set.Ioi 0) (fun u : ℝ => ((Real.exp (-σ * u) * (u * g u) : ℝ) : ℂ)) u) =
        Set.indicator (Set.Ioi 0) (fun u : ℝ =>
          Complex.exp (-z * (u : ℂ)) * ((u * g u : ℝ) : ℂ)) := by
      ext u
      by_cases hu : u ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, smul_eq_mul]
        rw [show -z * (u : ℂ) = ((-σ * u : ℝ) : ℂ) + ((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I
          by dsimp only [z]; push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp]
        push_cast; ring
      · simp [hu]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi]
  have hfh_int : ∀ {σ : ℝ}, 0 < σ → σ ≤ δ₀ → Integrable (𝓕 (h σ)) :=
    fun {σ} hσ0 hσδ => by
      have hcont : Continuous (𝓕 (h σ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (hh_int hσ0)
      let κ : ℝ := min (r₀ ^ 2) (4 * Real.pi ^ 2)
      have hκ : 0 < κ := lt_min (sq_pos_of_pos hr₀) (by positivity)
      let Mσ : ℝ := max (C_lo * σ ^ (-(s + 1)) * (1 + r₀ ^ 2 / (4 * Real.pi ^ 2)))
        (C_hi * (2 / κ))
      refine (integrable_inv_one_add_sq.const_mul Mσ).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      let z : ℂ := (σ : ℂ) + 2 * Real.pi * Complex.I * (ξ : ℂ)
      have hz_re : 0 < z.re := by simp [z, hσ0]
      have hz_le : z.re ≤ δ₀ := by simp [z, hσδ]
      rw [hfh_eq hσ0 ξ, norm_neg]
      have him : |2 * Real.pi * ξ| ≤ ‖z‖ := by
        simpa [z] using Complex.abs_im_le_norm z
      by_cases hzr : ‖z‖ ≤ r₀
      · have hσz : σ ≤ ‖z‖ := by
          simpa [z] using le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z)
        have hpow : ‖z‖ ^ (-(s + 1)) ≤ σ ^ (-(s + 1)) :=
          Real.rpow_le_rpow_of_nonpos hσ0 hσz (by linarith)
        have hξ : 1 + ξ ^ 2 ≤ 1 + r₀ ^ 2 / (4 * Real.pi ^ 2) := by
          have him2 : (2 * Real.pi * ξ) ^ 2 ≤ r₀ ^ 2 := by
            calc (2 * Real.pi * ξ) ^ 2 = |2 * Real.pi * ξ| ^ 2 := (sq_abs _).symm
              _ ≤ ‖z‖ ^ 2 := sq_le_sq.mpr (by
                  rw [abs_abs, abs_of_nonneg (norm_nonneg z)]; exact him)
              _ ≤ r₀ ^ 2 := sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg z), abs_of_pos hr₀]; exact hzr)
          rw [add_le_add_iff_left, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
          linarith
        calc ‖deriv (LaplaceTransform.laplaceTransform g) z‖
            ≤ C_lo * ‖z‖ ^ (-(s + 1)) := h_small z hz_re hz_le hzr
          _ ≤ C_lo * σ ^ (-(s + 1)) := mul_le_mul_of_nonneg_left hpow hC_lo.le
          _ ≤ (C_lo * σ ^ (-(s + 1)) * (1 + r₀ ^ 2 / (4 * Real.pi ^ 2))) * (1 + ξ ^ 2)⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
              exact mul_le_mul_of_nonneg_left hξ (by positivity)
          _ ≤ Mσ * (1 + ξ ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · push Not at hzr
        have hz_pos : 0 < ‖z‖ := hr₀.trans hzr
        have hlow : κ * (1 + ξ ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
          have h1 : κ ≤ r₀ ^ 2 := min_le_left _ _
          have h2 : κ ≤ 4 * Real.pi ^ 2 := min_le_right _ _
          have him2 : 4 * Real.pi ^ 2 * ξ ^ 2 ≤ ‖z‖ ^ 2 := by
            calc 4 * Real.pi ^ 2 * ξ ^ 2 = |2 * Real.pi * ξ| ^ 2 := by rw [sq_abs]; ring
              _ ≤ ‖z‖ ^ 2 := sq_le_sq.mpr (by
                  rw [abs_abs, abs_of_nonneg (norm_nonneg z)]; exact him)
          have hr2 : r₀ ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_pos hr₀, abs_of_pos hz_pos]; exact hzr.le)
          nlinarith [sq_nonneg ξ]
        have hinv : (‖z‖ ^ 2)⁻¹ ≤ (2 / κ) * (1 + ξ ^ 2)⁻¹ := by
          rw [inv_le_comm₀ (by positivity) (by positivity)]
          calc (2 / κ * (1 + ξ ^ 2)⁻¹)⁻¹ = (κ / 2) * (1 + ξ ^ 2) := by field_simp [hκ.ne']
            _ ≤ ‖z‖ ^ 2 := by linarith
        calc ‖deriv (LaplaceTransform.laplaceTransform g) z‖
            ≤ C_hi / ‖z‖ ^ 2 := h_large z hz_re hz_le hzr.le
          _ ≤ (C_hi * (2 / κ)) * (1 + ξ ^ 2)⁻¹ := by
              rw [div_eq_mul_inv]
              exact (mul_le_mul_of_nonneg_left hinv hC_hi.le).trans_eq (by ring)
          _ ≤ Mσ * (1 + ξ ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let F : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (1 + Complex.I * (u : ℂ)) * ((t : ℂ) ^ (-(s + 1) : ℂ) *
      (-deriv (LaplaceTransform.laplaceTransform g) (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ))))
  let T₀ : ℝ := max 1 δ₀⁻¹
  have hF_eq : ∀ t : ℝ, T₀ ≤ t → ((t ^ (1 - s) * g t : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ, F t u := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht)
    have hσ0 : 0 < 1 / t := by positivity
    have hσδ : 1 / t ≤ δ₀ := (one_div t ▸ inv_le_comm₀ ht0 hδ₀).mpr ((le_max_right _ _).trans ht)
    have hinv := congrFun ((hh_cont (1 / t)).fourierInv_fourier_eq
      (hh_int hσ0) (hfh_int hσ0 hσδ)) t
    rw [Real.fourierInv_eq'] at hinv
    have hht : h (1 / t) t = ((Real.exp (-1) * (t * g t) : ℝ) : ℂ) := by
      simp only [h, ht0, ↓reduceIte]; congr 2; field_simp [ht0.ne']
    rw [hht] at hinv
    let G : ℝ → ℂ := fun ξ =>
      Complex.exp (((2 * Real.pi * ⟪ξ, t⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 (h (1 / t)) ξ
    have hG_int : (∫ ξ : ℝ, G ξ) =
        ((2 * Real.pi * t : ℝ)⁻¹ : ℂ) * ∫ u : ℝ, G ((2 * Real.pi * t)⁻¹ * u) := by
      have hcomp := Measure.integral_comp_mul_left G (2 * Real.pi * t)⁻¹
      rw [inv_inv, abs_of_pos (by positivity), Complex.real_smul] at hcomp
      rw [hcomp, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
    have hG_pt : ∀ u : ℝ, G ((2 * Real.pi * t)⁻¹ * u) =
        Complex.exp ((u : ℂ) * Complex.I) * (-deriv (LaplaceTransform.laplaceTransform g)
          (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ))) := fun u => by
      dsimp only [G]
      rw [hfh_eq hσ0 ((2 * Real.pi * t)⁻¹ * u), smul_eq_mul,
        show ⟪(2 * Real.pi * t)⁻¹ * u, t⟫ = t * ((2 * Real.pi * t)⁻¹ * u) by
          simp [RCLike.inner_apply],
        show 2 * Real.pi * (t * ((2 * Real.pi * t)⁻¹ * u)) = u by
          field_simp [Real.pi_ne_zero, ht0.ne'],
        show ((1 / t : ℝ) : ℂ) +
            2 * Real.pi * Complex.I * (((2 * Real.pi * t)⁻¹ * u : ℝ) : ℂ) =
            ((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ) by
          push_cast; field_simp [Real.pi_ne_zero, ht0.ne']]
    have hmul_c : ((Real.exp 1 : ℂ) * ((t ^ (-s) : ℝ) : ℂ)) *
        ((2 * Real.pi * t : ℝ)⁻¹ : ℂ) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((Real.exp 1 : ℂ) * (t : ℂ) ^ (-(s + 1) : ℂ)) := by
      rw [show -(s + 1 : ℂ) = (((-(s + 1) : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [show t ^ (-(s + 1)) = t ^ (-s) * t⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring]
      ring
    have hint_F : ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (((Real.exp 1 : ℂ) * (t : ℂ) ^ (-(s + 1) : ℂ)) *
          ∫ u : ℝ, G ((2 * Real.pi * t)⁻¹ * u)) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ, F t u := by
      congr 1; rw [← integral_const_mul]; congr 1 with u
      rw [hG_pt u]; dsimp only [F]; rw [Complex.ofReal_exp, Complex.ofReal_one]
      rw [show Complex.exp 1 * (t : ℂ) ^ (-(s + 1) : ℂ) *
          (Complex.exp ((u : ℂ) * Complex.I) * (-deriv (LaplaceTransform.laplaceTransform g)
            (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ)))) =
          (Complex.exp 1 * Complex.exp ((u : ℂ) * Complex.I)) *
            ((t : ℂ) ^ (-(s + 1) : ℂ) * (-deriv (LaplaceTransform.laplaceTransform g)
              (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ)))) by ring,
        ← Complex.exp_add, show (1 : ℂ) + (u : ℂ) * Complex.I = 1 + Complex.I * (u : ℂ) by ring]
    have hlhs : ((Real.exp 1 : ℂ) * ((t ^ (-s) : ℝ) : ℂ)) *
        ((Real.exp (-1) * (t * g t) : ℝ) : ℂ) = ((t ^ (1 - s) * g t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      have hpow : t ^ (-s) * t = t ^ (1 - s) := by
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]; congr 1; ring
      calc Real.exp 1 * t ^ (-s) * (Real.exp (-1) * (t * g t))
          = (Real.exp 1 * Real.exp (-1)) * (t ^ (-s) * t * g t) := by ring
        _ = t ^ (1 - s) * g t := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hpow]
    calc ((t ^ (1 - s) * g t : ℝ) : ℂ)
        = ((Real.exp 1 : ℂ) * ((t ^ (-s) : ℝ) : ℂ)) * ∫ ξ : ℝ, G ξ := by rw [← hlhs, hinv]
      _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            (((Real.exp 1 : ℂ) * (t : ℂ) ^ (-(s + 1) : ℂ)) *
              ∫ u : ℝ, G ((2 * Real.pi * t)⁻¹ * u)) := by
          rw [hG_int, ← mul_assoc, hmul_c, mul_assoc]
      _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ, F t u := hint_F
  let M : ℝ := Real.exp 1 * max C_lo (C_hi * r₀ ^ (s - 1))
  let bound : ℝ → ℝ := fun u => M * (1 + u ^ 2) ^ (-((s + 1) / 2))
  have hF_meas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (F t) volume := by
    have hdiff : DifferentiableOn ℂ (LaplaceTransform.laplaceTransform g) {z : ℂ | 0 < z.re} :=
      fun z hz =>
        HasDerivAt.differentiableAt
          ((hasDerivAt_integral_cexp_neg_mul hg_meas hg_exp_int hz).congr_of_eventuallyEq
            (Eventually.of_forall fun w =>
              (LaplaceTransform.laplaceTransform_def g w).symm)) |>.differentiableWithinAt
    have hderiv_cont : ContinuousOn (deriv (LaplaceTransform.laplaceTransform g))
        {z : ℂ | 0 < z.re} :=
      ((Complex.analyticOnNhd_iff_differentiableOn isOpen_rightHalfPlane).mpr
        hdiff).deriv.continuousOn
    refine (eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_
    have hmap_mem : ∀ u : ℝ, (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ)) ∈
        {z : ℂ | 0 < z.re} := fun u => by
      rw [show (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ)) =
        ((1 / t : ℝ) : ℂ) + Complex.I * ((u / t : ℝ) : ℂ) by push_cast; ring]
      simp [ht]
    exact ((Complex.continuous_exp.comp (by fun_prop)).mul
      (continuous_const.mul (hderiv_cont.comp_continuous (by fun_prop)
        hmap_mem).neg)).aestronglyMeasurable
  have hF_bd : ∀ᶠ t : ℝ in atTop, ∀ᵐ u ∂volume, ‖F t u‖ ≤ bound u := by
    refine (eventually_ge_atTop T₀).mono fun t ht => Eventually.of_forall fun u => ?_
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht)
    let w : ℂ := ((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ)
    have hw_eq : w = ((1 / t : ℝ) : ℂ) + Complex.I * ((u / t : ℝ) : ℂ) := by
      dsimp only [w]; push_cast; ring
    have hw_re : 0 < w.re := by rw [hw_eq]; simp [ht0]
    have hw_le : w.re ≤ δ₀ := by
      rw [hw_eq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      exact (one_div t ▸ inv_le_comm₀ ht0 hδ₀).mpr ((le_max_right _ _).trans ht)
    have hw_norm : ‖w‖ = (1 + u ^ 2) ^ (1 / 2 : ℝ) / t := by
      have hu : ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ = (1 + u ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
      dsimp only [w]; rw [norm_div, hu, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.neg_re]
    have hderiv_bd : t ^ (-(s + 1)) * ‖deriv (LaplaceTransform.laplaceTransform g) w‖ ≤
        max C_lo (C_hi * r₀ ^ (s - 1)) * (1 + u ^ 2) ^ (-((s + 1) / 2)) := by
      by_cases hwr : ‖w‖ ≤ r₀
      · have hpow_w : ‖w‖ ^ (-(s + 1)) = (1 + u ^ 2) ^ (-((s + 1) / 2)) * t ^ (s + 1) := by
          rw [hw_norm, Real.div_rpow (by positivity) ht0.le, ← Real.rpow_mul (by positivity),
            div_eq_mul_inv, ← Real.rpow_neg ht0.le]
          congr 1 <;> ring
        calc t ^ (-(s + 1)) * ‖deriv (LaplaceTransform.laplaceTransform g) w‖
            ≤ t ^ (-(s + 1)) * (C_lo * ‖w‖ ^ (-(s + 1))) :=
              mul_le_mul_of_nonneg_left (h_small w hw_re hw_le hwr) (by positivity)
          _ = C_lo * (1 + u ^ 2) ^ (-((s + 1) / 2)) * (t ^ (-(s + 1)) * t ^ (s + 1)) := by
              rw [hpow_w]; ring
          _ = C_lo * (1 + u ^ 2) ^ (-((s + 1) / 2)) := by
              rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
          _ ≤ max C_lo (C_hi * r₀ ^ (s - 1)) * (1 + u ^ 2) ^ (-((s + 1) / 2)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · push Not at hwr
        have ht_le : t ≤ r₀⁻¹ * (1 + u ^ 2) ^ (1 / 2 : ℝ) := by
          rw [hw_norm, lt_div_iff₀ ht0] at hwr
          rw [← div_eq_inv_mul, le_div_iff₀ hr₀]; linarith
        have ht_pow : t ^ (1 - s) ≤ r₀ ^ (s - 1) * (1 + u ^ 2) ^ ((1 - s) / 2) :=
          (Real.rpow_le_rpow ht0.le ht_le (by linarith)).trans_eq (by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hr₀.le,
              ← Real.rpow_neg hr₀.le, ← Real.rpow_mul (by positivity)]
            congr 1 <;> ring)
        have hw_sq : ‖w‖ ^ 2 = (1 + u ^ 2) / t ^ 2 := by
          rw [hw_norm, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        calc t ^ (-(s + 1)) * ‖deriv (LaplaceTransform.laplaceTransform g) w‖
            ≤ t ^ (-(s + 1)) * (C_hi / ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (h_large w hw_re hw_le hwr.le) (by positivity)
          _ = C_hi * t ^ (1 - s) * (1 + u ^ 2) ^ (-1 : ℝ) := by
              rw [hw_sq, div_eq_mul_inv, inv_div, div_eq_mul_inv, ← Real.rpow_two,
                ← Real.rpow_neg_one, ← mul_assoc, ← mul_assoc, mul_comm (t ^ (-(s + 1))) C_hi,
                mul_assoc C_hi (t ^ (-(s + 1))), ← Real.rpow_add ht0,
                show -(s + 1) + 2 = 1 - s by ring]
          _ ≤ C_hi * (r₀ ^ (s - 1) * (1 + u ^ 2) ^ ((1 - s) / 2)) * (1 + u ^ 2) ^ (-1 : ℝ) := by
              gcongr
          _ = (C_hi * r₀ ^ (s - 1)) * (1 + u ^ 2) ^ (-((s + 1) / 2)) := by
              rw [← mul_assoc C_hi, mul_assoc (C_hi * r₀ ^ (s - 1)),
                ← Real.rpow_add (by positivity)]
              congr 2; ring
          _ ≤ max C_lo (C_hi * r₀ ^ (s - 1)) * (1 + u ^ 2) ^ (-((s + 1) / 2)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hderiv_bd (Real.exp_pos 1).le).trans_eq (by ring)
  have hint_tend : Tendsto (fun t : ℝ => ∫ u : ℝ, F t u) atTop
      (𝓝 ((c * s : ℂ) * ∫ u : ℝ, Complex.exp (1 + Complex.I * (u : ℂ)) *
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ))) := by
    rw [← integral_const_mul]
    exact tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bd
      ((integrable_one_add_sq_rpow (by linarith : 1 / 2 < (s + 1) / 2)).const_mul M)
      (ae_of_all _ fun u => ((h_lim u).const_mul (Complex.exp (1 + Complex.I * (u : ℂ)))).trans_eq
        (congrArg 𝓝 (by ring)))
  have hcomplex_tend : Tendsto (fun t : ℝ => ((t ^ (1 - s) * g t : ℝ) : ℂ)) atTop
      (𝓝 ((c / Real.Gamma s : ℝ) : ℂ)) := by
    have h1 := hint_tend.const_mul ((2 * Real.pi : ℝ)⁻¹ : ℂ)
    rw [show ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((c * s : ℂ) * ∫ u : ℝ,
        Complex.exp (1 + Complex.I * (u : ℂ)) *
          ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ)) =
        (c * s : ℂ) * (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ u : ℝ,
          Complex.exp (1 + Complex.I * (u : ℂ)) *
            ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ)) by ring,
      bromwich_gamma_integral_eq hs0,
      show (c * s : ℂ) * ((Real.Gamma (s + 1) : ℝ)⁻¹ : ℂ) = ((c / Real.Gamma s : ℝ) : ℂ) by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Real.Gamma_add_one hs0.ne',
          ← Complex.ofReal_mul]
        congr 1; field_simp [hs0.ne']] at h1
    exact h1.congr' ((eventually_ge_atTop T₀).mono fun t ht => (hF_eq t ht).symm)
  exact (Complex.continuous_re.continuousAt.tendsto.comp hcomplex_tend).congr fun t => by simp

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (w : ℂ) (y : ℝ) :
    ((r : ℂ) * w) ^ (y : ℂ) = ((r ^ y : ℝ) : ℂ) * w ^ (y : ℂ) := by
  rw [Complex.cpow_ofReal, Complex.cpow_ofReal, Complex.arg_real_mul w hr, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg w)]
  push_cast; ring

/-- Complex Tauberian Bromwich inversion theorem formulated directly with a small-$z$ remainder
estimate $\mathcal{L}\{g\}'(z) = -c s \, z^{-(s + 1)} + O(\|z\|^{\varepsilon - (s + 1)})$. -/
theorem tendsto_rpow_mul_of_deriv_laplaceTransform_asymp {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (hg_int : ∀ p : ℝ, 0 < p →
      IntegrableOn (fun t : ℝ => Real.exp (-p * t) * g t) (Set.Ioi 0))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (c : ℝ)
    {δ₀ r₀ ε C_err C_hi : ℝ} (hδ₀ : 0 < δ₀) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hε : 0 < ε) (hC_err : 0 < C_err) (hC_hi : 0 < C_hi)
    (h_asymp : ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ r₀ →
      ‖deriv (LaplaceTransform.laplaceTransform g) z +
        (c * s : ℂ) * z ^ (-(s + 1) : ℂ)‖ ≤ C_err * ‖z‖ ^ (ε - (s + 1)))
    (h_large : ∀ z : ℂ, 0 < z.re → z.re ≤ δ₀ → r₀ ≤ ‖z‖ →
      ‖deriv (LaplaceTransform.laplaceTransform g) z‖ ≤ C_hi / ‖z‖ ^ 2) :
    Tendsto (fun t : ℝ => t ^ (1 - s) * g t) atTop (𝓝 (c / Real.Gamma s)) := by
  have h_small : ∀ z : ℂ, 0 < z.re → z.re ≤ δ₀ → ‖z‖ ≤ r₀ →
      ‖deriv (LaplaceTransform.laplaceTransform g) z‖ ≤
        (|c * s| + C_err) * ‖z‖ ^ (-(s + 1)) := fun z hz _ hzr => by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 => by
      rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    have hpow : ‖z‖ ^ (ε - (s + 1)) ≤ ‖z‖ ^ (-(s + 1)) := by
      rw [show ε - (s + 1) = ε + -(s + 1) by ring, Real.rpow_add hz_pos]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one hz_pos.le (hzr.trans hr₀1) hε.le)
    calc ‖deriv (LaplaceTransform.laplaceTransform g) z‖
        = ‖(deriv (LaplaceTransform.laplaceTransform g) z +
            (c * s : ℂ) * z ^ (-(s + 1) : ℂ)) -
            (c * s : ℂ) * z ^ (-(s + 1) : ℂ)‖ := by ring_nf
      _ ≤ C_err * ‖z‖ ^ (ε - (s + 1)) + |c * s| * ‖z‖ ^ (-(s + 1)) := by
          refine (norm_sub_le _ _).trans (add_le_add (h_asymp z hz hzr) ?_)
          rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
            show -(s + 1 : ℂ) = (((-(s + 1) : ℝ) : ℂ)) by push_cast; rfl,
            Complex.norm_cpow_real]
      _ ≤ (|c * s| + C_err) * ‖z‖ ^ (-(s + 1)) := by nlinarith [hpow]
  have h_lim : ∀ u : ℝ, Tendsto (fun t : ℝ => (t : ℂ) ^ (-(s + 1) : ℂ) *
      (-deriv (LaplaceTransform.laplaceTransform g)
        (((1 : ℂ) + Complex.I * (u : ℂ)) / (t : ℂ))))
      atTop (𝓝 ((c * s : ℂ) * ((1 : ℂ) + Complex.I * (u : ℂ)) ^ (-(s + 1) : ℂ))) := fun u => by
    let w₀ : ℂ := (1 : ℂ) + Complex.I * (u : ℂ)
    have hw₀_pos : 0 < ‖w₀‖ := by
      have h := Complex.abs_re_le_norm w₀
      simp only [w₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        add_zero, abs_one] at h
      linarith
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop hε).const_mul
          (C_err * ‖w₀‖ ^ (ε - (s + 1))))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (‖w₀‖ / r₀)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    let z : ℂ := w₀ / (t : ℂ)
    have hz_eq : z = ((t⁻¹ : ℝ) : ℂ) * w₀ := by dsimp only [z]; push_cast; ring
    have hz_re : 0 < z.re := by rw [hz_eq]; simp [w₀, ht0]
    have hzr : ‖z‖ ≤ r₀ := by
      dsimp only [z]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
      rw [div_le_iff₀ hr₀] at ht; linarith
    have hcpow : (t : ℂ) ^ (-(s + 1) : ℂ) * z ^ (-(s + 1) : ℂ) = w₀ ^ (-(s + 1) : ℂ) := by
      rw [hz_eq, show -(s + 1 : ℂ) = (((-(s + 1) : ℝ) : ℂ)) by push_cast; rfl,
        ofReal_mul_cpow (inv_pos.mpr ht0), ← Complex.ofReal_cpow ht0.le, ← mul_assoc,
        ← Complex.ofReal_mul, Real.inv_rpow ht0.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos ht0 _).ne', Complex.ofReal_one, one_mul]
    rw [show (t : ℂ) ^ (-(s + 1) : ℂ) * (-deriv (LaplaceTransform.laplaceTransform g) z) -
        (c * s : ℂ) * w₀ ^ (-(s + 1) : ℂ) =
        -(t : ℂ) ^ (-(s + 1) : ℂ) * (deriv (LaplaceTransform.laplaceTransform g) z +
          (c * s : ℂ) * z ^ (-(s + 1) : ℂ)) by rw [← hcpow]; ring,
      norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    calc t ^ (-(s + 1)) * ‖deriv (LaplaceTransform.laplaceTransform g) z +
          (c * s : ℂ) * z ^ (-(s + 1) : ℂ)‖
        ≤ t ^ (-(s + 1)) * (C_err * ‖z‖ ^ (ε - (s + 1))) :=
          mul_le_mul_of_nonneg_left (h_asymp z hz_re hzr) (by positivity)
      _ = C_err * ‖w₀‖ ^ (ε - (s + 1)) * (t ^ (-(s + 1)) * t ^ (-(ε - (s + 1)))) := by
          rw [show ‖z‖ = ‖w₀‖ / t by
              dsimp only [z]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le],
            div_eq_mul_inv, Real.mul_rpow hw₀_pos.le (by positivity), Real.inv_rpow ht0.le,
            ← Real.rpow_neg ht0.le]; ring
      _ = C_err * ‖w₀‖ ^ (ε - (s + 1)) * t ^ (-ε) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  exact tendsto_rpow_mul_of_deriv_laplaceTransform hg_cont hg_nn hg_int hs0 hs1 c
    hδ₀ hr₀ (by positivity) hC_hi h_small h_large h_lim

end Papers.arxiv_2305_18155

end
