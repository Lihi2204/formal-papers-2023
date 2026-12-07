module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.EstimatorMSE
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Frequentist Minimax Lower Bounds and Gaussian Prior Ellipsoid Concentration

Minimax lower bounds for estimating the population function $g^*$ and the first subject's
function $f^{(1)}$ under the frequentist two-level Gaussian white noise model of
`arXiv:2310.02968v3`, together with a formal refutation of display `(S.24)`
(`\label{eq: UB:complement}`, `proofs_v5.tex:366-369`) and its finite-mode truncation repair,
under standard Lean axioms.

## Source correspondence
- Theorem 2 (`\label{thm:lbminimaxg}`, `bodytext.tex:139-146`, Section S.4) and Remark
  (`bodytext.tex:148-150`, Rademacher prior for constant-radius Sobolev balls): proved here via an
  elementary two-point product-Gaussian Bhattacharyya bound and dyadic Rademacher hypercube
  Assouad reduction (`minimax_lower_popFunc_of_radius`, `minimax_lower_popFunc`,
  `minimax_lower_popFunc_real`), avoiding the erroneous Gaussian prior tail step `(S.24)`
  (`\label{eq: UB:complement}`, `proofs_v5.tex:366-369`).
- Theorem 6 (`\label{thm:lbminimaxf}`, `bodytext.tex:234-241`, Section S.3): proved via exact
  Gaussian orthogonal decomposition of $f^{(1)}_k - \hat f^{(1)}_k$ around the conditional mean
  bridge and the dyadic Rademacher hypercube (`minimax_lower_subjOneFunc_of_radius`,
  `minimax_lower_subjOneFunc`, `minimax_lower_subjOneFunc_real`).
- Display `(S.24)` (`\label{eq: UB:complement}`, `proofs_v5.tex:366-369`): refuted in
  `bayesian_popFunc_notMem_sobolevEllipsoid_prob_eq_one` and `refute_eq_S11_complement_bound`, and
  repaired for finite-mode truncated Gaussian priors in
  `karhunenLoevePartial_notMem_sobolevEllipsoid_le_of_polyDecay`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Two-point product-Gaussian Bhattacharyya lower bound and hypercube lemma -/

private lemma measure_pi_gaussianReal_eq_withDensity (m : ℕ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin m ↦ gaussianReal μ v) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ j : Fin m, gaussianPDFReal μ v (x j))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind_eq : (Set.univ.pi s).indicator
      (fun x : Fin m → ℝ ↦ ENNReal.ofReal (∏ j : Fin m, gaussianPDFReal μ v (x j))) =
      fun x : Fin m → ℝ ↦ ∏ j : Fin m, (s j).indicator (gaussianPDF μ v) (x j) := by
    funext x; by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx,
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ gaussianPDFReal_nonneg μ v (x j)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Set.indicator_of_mem (hx j (Set.mem_univ j)), gaussianPDF_def]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      rcases hx with ⟨j₀, hj₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀)
        (Set.indicator_of_notMem (f := gaussianPDF μ v) hj₀)).symm
  have hpi_vol : (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m ↦ volume) := rfl
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind_eq, hpi_vol,
    TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin m ↦ volume)
      (fun j ↦ (measurable_gaussianPDF μ v).indicator (hs j))]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [lintegral_indicator (hs j), gaussianReal_of_var_ne_zero μ hv, withDensity_apply _ (hs j)]

private lemma sqrt_gaussianPDFReal_mul_neg (γ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    √(gaussianPDFReal γ v t * gaussianPDFReal (-γ) v t) =
      Real.exp (-γ ^ 2 / (2 * (v : ℝ))) * gaussianPDFReal 0 v t := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [Real.sqrt_eq_iff_mul_self_eq
      (mul_nonneg (gaussianPDFReal_nonneg γ v t) (gaussianPDFReal_nonneg (-γ) v t))
      (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg 0 v t)),
    gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  have hexp : Real.exp (-(t - γ) ^ 2 / (2 * (v : ℝ))) *
      Real.exp (-(t - -γ) ^ 2 / (2 * (v : ℝ))) =
      (Real.exp (-γ ^ 2 / (2 * (v : ℝ))) * Real.exp (-γ ^ 2 / (2 * (v : ℝ)))) *
        (Real.exp (-(t - 0) ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(t - 0) ^ 2 / (2 * (v : ℝ)))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_mul_mul_comm, hexp]; ring

/-- Elementary two-point product-Gaussian testing lower bound via the Bhattacharyya affinity
between product Gaussian laws `N(γ, v)^⊗m` and `N(-γ, v)^⊗m`. -/
theorem twoPoint_pi_gaussianReal_le (m : ℕ) (γ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {φ : (Fin m → ℝ) → ℝ} (hφ : Measurable φ) :
    ENNReal.ofReal (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (v : ℝ))) ≤
      ((∫⁻ x, ENNReal.ofReal ((φ x - γ) ^ 2) ∂Measure.pi (fun _ : Fin m ↦ gaussianReal γ v)) +
        (∫⁻ x, ENNReal.ofReal ((φ x + γ) ^ 2)
          ∂Measure.pi (fun _ : Fin m ↦ gaussianReal (-γ) v))) / 2 := by
  by_cases hsum :
      (∫⁻ x, ENNReal.ofReal ((φ x - γ) ^ 2) ∂Measure.pi (fun _ : Fin m ↦ gaussianReal γ v)) +
        (∫⁻ x, ENNReal.ofReal ((φ x + γ) ^ 2)
          ∂Measure.pi (fun _ : Fin m ↦ gaussianReal (-γ) v)) = ⊤
  · rw [hsum, ENNReal.top_div_of_ne_top (by norm_num)]; exact le_top
  have hint_sqp : Integrable (fun x ↦ (φ x - γ) ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal γ v) :=
    (lintegral_ofReal_ne_top_iff_integrable ((hφ.sub_const γ).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mp (ENNReal.add_ne_top.mp hsum).1
  have hint_sqm : Integrable (fun x ↦ (φ x + γ) ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal (-γ) v) :=
    (lintegral_ofReal_ne_top_iff_integrable ((hφ.add_const γ).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mp (ENNReal.add_ne_top.mp hsum).2
  let p : ℝ → (Fin m → ℝ) → ℝ := fun μ x ↦ ∏ j : Fin m, gaussianPDFReal μ v (x j)
  have hp_meas : ∀ μ, Measurable (p μ) := fun μ ↦ Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_gaussianPDFReal μ v).comp (measurable_pi_apply j)
  have hp_nn : ∀ μ x, 0 ≤ p μ x := fun μ x ↦
    Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg μ v (x j)
  have hμ_eq : ∀ μ, Measure.pi (fun _ : Fin m ↦ gaussianReal μ v) =
      (volume : Measure (Fin m → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p μ x)) :=
    fun μ ↦ measure_pi_gaussianReal_eq_withDensity m μ hv
  have hp_int : ∀ μ, Integrable (p μ) (volume : Measure (Fin m → ℝ)) := fun μ ↦
    integrable_of_eq_withDensity (hμ_eq μ) (hp_meas μ).aemeasurable (ae_of_all _ (hp_nn μ))
  have hp_one : ∀ μ, ∫ x, p μ x ∂(volume : Measure (Fin m → ℝ)) = 1 := fun μ ↦ by
    have h1 := integral_withDensity_ofReal (μ := (volume : Measure (Fin m → ℝ)))
      (hp_meas μ).aemeasurable (ae_of_all _ (hp_nn μ)) (fun _ ↦ (1 : ℝ))
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ gaussianReal μ v) := inferInstance
    simp only [smul_eq_mul, mul_one, ← hμ_eq μ, integral_const, probReal_univ] at h1
    exact h1.symm
  have hw_int : ∀ μ c, Integrable (fun x ↦ (φ x - c) ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal μ v) →
      Integrable (fun x ↦ p μ x * (φ x - c) ^ 2) volume := fun μ c h ↦ by
    rw [hμ_eq μ] at h
    simpa only [smul_eq_mul] using
      (integrable_withDensity_ofReal_iff (hp_meas μ).aemeasurable (ae_of_all _ (hp_nn μ))).mp h
  let q : (Fin m → ℝ) → ℝ := fun x ↦ √(p γ x * p (-γ) x)
  have hq_fn : q = fun x ↦ Real.exp (-(m : ℝ) * γ ^ 2 / (2 * (v : ℝ))) * p 0 x :=
    funext fun x ↦ by
      dsimp only [q, p]; rw [← Finset.prod_mul_distrib]
      have hsq : (∏ j : Fin m, √(gaussianPDFReal γ v (x j) * gaussianPDFReal (-γ) v (x j))) ^ 2 =
          ∏ j : Fin m, gaussianPDFReal γ v (x j) * gaussianPDFReal (-γ) v (x j) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt
          (mul_nonneg (gaussianPDFReal_nonneg γ v (x j)) (gaussianPDFReal_nonneg (-γ) v (x j)))
      rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun j _ ↦ Real.sqrt_nonneg _)]
      simp_rw [sqrt_gaussianPDFReal_mul_neg γ hv, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin, ← Real.exp_nat_mul]
      congr 2; ring
  have hq_int : Integrable q volume := hq_fn ▸ (hp_int 0).const_mul _
  have hq_val : ∫ x, q x = Real.exp (-(m : ℝ) * γ ^ 2 / (2 * (v : ℝ))) := by
    rw [hq_fn, integral_const_mul, hp_one 0, mul_one]
  have cs_bd : ∀ {pa pb g : (Fin m → ℝ) → ℝ}, Measurable pa → Measurable pb → Measurable g →
      (∀ x, 0 ≤ pa x) → (∀ x, 0 ≤ pb x) → Integrable pb volume → (∫ x, pb x = 1) →
      Integrable (fun x ↦ pa x * g x ^ 2) volume →
      Integrable (fun x ↦ √(pa x * pb x) * |g x|) volume ∧
        (∫ x, √(pa x * pb x) * |g x|) ^ 2 ≤ ∫ x, pa x * g x ^ 2 := by
    intro pa pb g hpa_m hpb_m hg hpa hpb hpb_int hpb_one hga_int
    have hident : ∀ x, √(pa x * pb x) * |g x| = (√(pa x) * |g x|) * √(pb x) :=
      fun x ↦ by rw [Real.sqrt_mul (hpa x)]; ring
    have ha2 : ∀ x, (√(pa x) * |g x|) ^ 2 = pa x * g x ^ 2 :=
      fun x ↦ by rw [mul_pow, Real.sq_sqrt (hpa x), sq_abs]
    have hq_g_int : Integrable (fun x ↦ √(pa x * pb x) * |g x|) volume :=
      Integrable.mono' ((hga_int.add hpb_int).div_const 2)
        (((hpa_m.mul hpb_m).sqrt.mul (continuous_abs.measurable.comp hg)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), hident x]
          dsimp only [Pi.add_apply]; have := ha2 x
          nlinarith [sq_nonneg (√(pa x) * |g x| - √(pb x)), Real.sq_sqrt (hpb x)])
    let c : ℝ := ∫ x, √(pa x * pb x) * |g x|
    have hint_c := integral_mono (hq_g_int.const_mul (2 * c))
      (hga_int.add (hpb_int.const_mul (c ^ 2))) fun x ↦ by
        have hb2 : (c * √(pb x)) ^ 2 = c ^ 2 * pb x := by rw [mul_pow, Real.sq_sqrt (hpb x)]
        dsimp only [Pi.add_apply]; rw [hident x]; have := ha2 x
        nlinarith [sq_nonneg (√(pa x) * |g x| - c * √(pb x))]
    dsimp only [Pi.add_apply] at hint_c
    rw [integral_const_mul, integral_add hga_int (hpb_int.const_mul (c ^ 2)),
      integral_const_mul, hpb_one, mul_one] at hint_c
    change 2 * c * c ≤ (∫ x, pa x * g x ^ 2) + c ^ 2 at hint_c
    exact ⟨hq_g_int, by nlinarith⟩
  have hint_sqm' : Integrable (fun x ↦ (φ x - -γ) ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal (-γ) v) := by
    simpa only [sub_neg_eq_add] using hint_sqm
  obtain ⟨hqp_int, hqp_cs⟩ := cs_bd (hp_meas γ) (hp_meas (-γ)) (hφ.sub_const γ)
    (hp_nn γ) (hp_nn (-γ)) (hp_int (-γ)) (hp_one (-γ)) (hw_int γ γ hint_sqp)
  obtain ⟨hqm_int, hqm_cs⟩ := cs_bd (hp_meas (-γ)) (hp_meas γ) (hφ.add_const γ)
    (hp_nn (-γ)) (hp_nn γ) (hp_int γ) (hp_one γ)
    (by simpa only [sub_neg_eq_add] using hw_int (-γ) (-γ) hint_sqm')
  have hq_symm : ∀ x, √(p (-γ) x * p γ x) = q x := fun x ↦ by dsimp [q]; rw [mul_comm]
  simp_rw [hq_symm] at hqm_int hqm_cs
  have hint_tri := integral_mono (hq_int.const_mul (2 * |γ|)) (hqp_int.add hqm_int) fun x ↦ by
    have habs : 2 * |γ| ≤ |φ x - γ| + |φ x + γ| := by
      rw [show 2 * |γ| = |(φ x + γ) - (φ x - γ)| by
        rw [show (φ x + γ) - (φ x - γ) = 2 * γ by ring, abs_mul,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]]
      exact (abs_sub (φ x + γ) (φ x - γ)).trans_eq (add_comm _ _)
    dsimp only [Pi.add_apply]; nlinarith [Real.sqrt_nonneg (p γ x * p (-γ) x)]
  dsimp only [Pi.add_apply] at hint_tri
  rw [integral_const_mul, integral_add hqp_int hqm_int, hq_val] at hint_tri
  let A : ℝ := ∫ x, q x * |φ x - γ|; let B : ℝ := ∫ x, q x * |φ x + γ|
  change 2 * |γ| * Real.exp (-(m : ℝ) * γ ^ 2 / (2 * (v : ℝ))) ≤ A + B at hint_tri
  have hreal_bd : γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (v : ℝ)) ≤
      ((∫ x, p γ x * (φ x - γ) ^ 2) + (∫ x, p (-γ) x * (φ x + γ) ^ 2)) / 2 := by
    have hsq_exp : (Real.exp (-(m : ℝ) * γ ^ 2 / (2 * (v : ℝ)))) ^ 2 =
        Real.exp (-(m : ℝ) * γ ^ 2 / (v : ℝ)) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h1 : 4 * γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (v : ℝ)) ≤ (A + B) ^ 2 :=
      (show 4 * γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (v : ℝ)) =
        (2 * |γ| * Real.exp (-(m : ℝ) * γ ^ 2 / (2 * (v : ℝ)))) ^ 2 by
        rw [mul_pow, mul_pow, sq_abs, hsq_exp]; ring).symm ▸
        pow_le_pow_left₀ (by positivity) hint_tri 2
    nlinarith [sq_nonneg (A - B), hqp_cs, hqm_cs]
  have hlint : ∀ μ c, Integrable (fun x ↦ (φ x - c) ^ 2)
      (Measure.pi fun _ : Fin m ↦ gaussianReal μ v) →
      ∫⁻ x, ENNReal.ofReal ((φ x - c) ^ 2) ∂Measure.pi (fun _ : Fin m ↦ gaussianReal μ v) =
        ENNReal.ofReal (∫ x, p μ x * (φ x - c) ^ 2) := fun μ c h ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ ↦ sq_nonneg _),
      hμ_eq μ, integral_withDensity_ofReal (hp_meas μ).aemeasurable (ae_of_all _ (hp_nn μ))]
    simp_rw [smul_eq_mul]
  rw [hlint γ γ hint_sqp,
    show (∫⁻ x, ENNReal.ofReal ((φ x + γ) ^ 2)
        ∂Measure.pi (fun _ : Fin m ↦ gaussianReal (-γ) v)) =
      ENNReal.ofReal (∫ x, p (-γ) x * (φ x + γ) ^ 2) by
      simpa only [sub_neg_eq_add] using hlint (-γ) (-γ) hint_sqm',
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ mul_nonneg (hp_nn γ _) (sq_nonneg _))
      (integral_nonneg fun _ ↦ mul_nonneg (hp_nn (-γ) _) (sq_nonneg _)),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_div_of_pos two_pos]
  exact ENNReal.ofReal_le_ofReal hreal_bd

private lemma inner_rademacherHypercube (ψ : HilbertBasis ℕ ℝ L2Unit) (I : Finset ℕ) (γ : ℝ)
    (ζ : I → Bool) (k : ℕ) :
    ⟪∑ i : I, (if ζ i then γ else -γ) • ψ i.1, ψ k⟫_ℝ =
      if hk : k ∈ I then (if ζ ⟨k, hk⟩ then γ else -γ) else 0 := by
  classical
  rw [sum_inner]
  simp_rw [fun i : I ↦ show ⟪(if ζ i then γ else -γ) • ψ i.1, ψ k⟫_ℝ =
    if i.1 = k then (if ζ i then γ else -γ) else 0 by
    rw [real_inner_smul_left, orthonormal_iff_ite.mp ψ.orthonormal i.1 k, mul_ite, mul_one,
      mul_zero]]
  by_cases hk : k ∈ I
  · simp only [hk, ↓reduceDIte]
    exact (Finset.sum_eq_single (⟨k, hk⟩ : I)
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hi)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ i.2) hk

private lemma twoPoint_coord_hypercube_le {m n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    (I : Finset ℕ) (γ : ℝ) {h : ℕ → (Fin m → ℕ → ℝ) → ℝ} (hh : ∀ k, Measurable (h k))
    (i₀ : I) (ζ : I → Bool) :
    let g : (I → Bool) → L2Unit := fun η ↦ ∑ i : I, (if η i then γ else -γ) • M.ψ i.1
    ENNReal.ofReal (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i₀.1 : ℝ))) ≤
      ((∫⁻ ω, ENNReal.ofReal ((h i₀.1 (M.obsMatrix n (g ζ) ω) - ⟪g ζ, M.ψ i₀.1⟫_ℝ) ^ 2) ∂P) +
        (∫⁻ ω, ENNReal.ofReal
          ((h i₀.1 (M.obsMatrix n (g (Function.update ζ i₀ (!ζ i₀))) ω) -
            ⟪g (Function.update ζ i₀ (!ζ i₀)), M.ψ i₀.1⟫_ℝ) ^ 2) ∂P)) / 2 := by
  classical
  have _ := M.isProbabilityMeasure
  intro g
  suffices htrue : ∀ η : I → Bool, η i₀ = true →
      ENNReal.ofReal (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i₀.1 : ℝ))) ≤
        ((∫⁻ ω, ENNReal.ofReal
            ((h i₀.1 (M.obsMatrix n (g η) ω) - ⟪g η, M.ψ i₀.1⟫_ℝ) ^ 2) ∂P) +
          (∫⁻ ω, ENNReal.ofReal
            ((h i₀.1 (M.obsMatrix n (g (Function.update η i₀ false)) ω) -
              ⟪g (Function.update η i₀ false), M.ψ i₀.1⟫_ℝ) ^ 2) ∂P)) / 2 by
    rcases Bool.eq_false_or_eq_true (ζ i₀) with hζ | hζ
    · rw [show Function.update ζ i₀ (!ζ i₀) = Function.update ζ i₀ false by simp [hζ]]
      exact htrue ζ hζ
    · let η := Function.update ζ i₀ true
      have hupd2 : Function.update η i₀ false = ζ := by
        ext i; by_cases hi : i = i₀ <;> simp [η, hi, hζ]
      rw [show Function.update ζ i₀ (!ζ i₀) = η by simp [η, hζ], add_comm]
      simpa only [hupd2] using htrue η (by simp [η])
  intro η hη
  let k₀ : ℕ := i₀.1
  let Z : Fin m × ℕ → Ω → ℝ := fun p ω ↦ M.rawObsNoise n p.1 p.2 ω
  have hZ_law : ∀ p, HasLaw (Z p) (gaussianReal 0 (M.obsVar n p.2)) P :=
    fun p ↦ M.rawObsNoise_hasLaw hn p.1 p.2
  let Z' : Fin m × ℕ → Ω → ℝ := fun p ↦ (hZ_law p).aemeasurable.mk (Z p)
  have hZ'_meas : ∀ p, Measurable (Z' p) := fun p ↦ (hZ_law p).aemeasurable.measurable_mk
  have hZ'_ae : ∀ p, Z p =ᵐ[P] Z' p := fun p ↦ (hZ_law p).aemeasurable.ae_eq_mk
  have hZ'_ind : iIndepFun Z' P := (M.rawObsNoise_iIndepFun n).congr hZ'_ae
  have hZ'_law : ∀ p, HasLaw (Z' p) (gaussianReal 0 (M.obsVar n p.2)) P :=
    fun p ↦ (hZ_law p).congr (hZ'_ae p).symm
  let Xcol : Ω → (Fin m → ℝ) := fun ω j ↦ Z' (j, k₀) ω
  let Xrest : Ω → ({p : Fin m × ℕ // p.2 ≠ k₀} → ℝ) := fun ω p ↦ Z' p.1 ω
  have hXcol_meas : Measurable Xcol := measurable_pi_iff.mpr fun j ↦ hZ'_meas (j, k₀)
  have hXrest_meas : Measurable Xrest := measurable_pi_iff.mpr fun p ↦ hZ'_meas p.1
  have hind_pair : IndepFun Xcol Xrest P := by
    let S : Set (Fin m × ℕ) := {p | p.2 = k₀}; let T : Set (Fin m × ℕ) := {p | p.2 ≠ k₀}
    have hS : Measurable[blockSigma Z' S] Xcol :=
      (@measurable_pi_iff Ω (Fin m) (fun _ ↦ ℝ) (blockSigma Z' S) _ Xcol).mpr fun j ↦
        measurable_blockSigma_of_mem (Z := Z') (S := S) (i := (j, k₀)) rfl
    have hT : Measurable[blockSigma Z' T] Xrest :=
      (@measurable_pi_iff Ω {p : Fin m × ℕ // p.2 ≠ k₀} (fun _ ↦ ℝ) (blockSigma Z' T) _
        Xrest).mpr fun p ↦ measurable_blockSigma_of_mem (Z := Z') (S := T) (i := p.1) p.2
    have hind_blk := indep_blockSigma_of_disjoint hZ'_ind hZ'_meas
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S) (h2 : _ ∈ T) ↦ h2 h1)
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB; rw [Indep_iff] at hind_blk; exact hind_blk _ _ (hS hA) (hT hB)
  let μ0 : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (M.obsVar n k₀))
  let ν : Measure ({p : Fin m × ℕ // p.2 ≠ k₀} → ℝ) := Measure.map Xrest P
  have hXcol_law : Measure.map Xcol P = μ0 := by
    have hind_col : iIndepFun (fun (j : Fin m) ω ↦ Z' (j, k₀) ω) P :=
      hZ'_ind.precomp (g := fun j : Fin m ↦ (j, k₀)) fun _ _ h1 ↦ (Prod.mk.inj h1).1
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hZ'_meas (j, k₀)).aemeasurable)] at hind_col
    exact hind_col.trans (congrArg Measure.pi (funext fun j ↦ (hZ'_law (j, k₀)).map_eq))
  have hjoint : Measure.map (fun ω ↦ (Xcol ω, Xrest ω)) P = μ0.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXcol_meas.aemeasurable
      hXrest_meas.aemeasurable).mp hind_pair, hXcol_law]
  let η' := Function.update η i₀ false
  have hinner_η : ⟪g η, M.ψ k₀⟫_ℝ = γ := by
    dsimp only [g, k₀]; rw [inner_rademacherHypercube]; simp [i₀.2, hη]
  have hinner_η' : ⟪g η', M.ψ k₀⟫_ℝ = -γ := by
    dsimp only [g, k₀]; rw [inner_rademacherHypercube]; simp [i₀.2, η']
  have hinner_ne : ∀ k : ℕ, k ≠ k₀ → ⟪g η', M.ψ k⟫_ℝ = ⟪g η, M.ψ k⟫_ℝ := fun k hk ↦ by
    dsimp only [g]; rw [inner_rademacherHypercube, inner_rademacherHypercube]
    by_cases hkI : k ∈ I
    · simp [hkI, η', show (⟨k, hkI⟩ : I) ≠ i₀ from fun h1 ↦ hk (congrArg Subtype.val h1)]
    · simp [hkI]
  let obsOf : ({p : Fin m × ℕ // p.2 ≠ k₀} → ℝ) → (Fin m → ℝ) → Fin m → ℕ → ℝ :=
    fun z y j k ↦ if hk : k = k₀ then y j else ⟪g η, M.ψ k⟫_ℝ + z ⟨(j, k), hk⟩
  have hobsOf_meas :
      Measurable (fun p : (Fin m → ℝ) × ({p : Fin m × ℕ // p.2 ≠ k₀} → ℝ) ↦ obsOf p.2 p.1) := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ ?_
    by_cases hk : k = k₀
    · simp only [obsOf, hk, ↓reduceDIte]; exact (measurable_pi_apply j).comp measurable_fst
    · simp only [obsOf, hk, ↓reduceDIte]
      exact measurable_const.add
        ((measurable_pi_apply (⟨(j, k), hk⟩ : {p : Fin m × ℕ // p.2 ≠ k₀})).comp measurable_snd)
  have hobs_ae : ∀ ω_g : I → Bool, (fun ω ↦ M.obsMatrix n (g ω_g) ω) =ᵐ[P]
      fun ω j k ↦ ⟪g ω_g, M.ψ k⟫_ℝ + Z' (j, k) ω := fun ω_g ↦ by
    filter_upwards [M.obsMatrix_ae_eq n (g ω_g), ae_all_iff.mpr hZ'_ae] with ω hobs hZω
    ext j k; rw [hobs j k, ← hZω (j, k)]; dsimp [Z]; rw [M.rawObsNoise_def, add_assoc]
  have hbranch : ∀ (s : ℝ) (ηs : I → Bool), ⟪g ηs, M.ψ k₀⟫_ℝ = s →
      (∀ k, k ≠ k₀ → ⟪g ηs, M.ψ k⟫_ℝ = ⟪g η, M.ψ k⟫_ℝ) →
      (∫⁻ ω, ENNReal.ofReal ((h k₀ (M.obsMatrix n (g ηs) ω) - ⟪g ηs, M.ψ k₀⟫_ℝ) ^ 2) ∂P) =
        ∫⁻ z, (∫⁻ y, ENNReal.ofReal ((h k₀ (obsOf z y) - s) ^ 2)
          ∂Measure.pi (fun _ : Fin m ↦ gaussianReal s (M.obsVar n k₀))) ∂ν := by
    intro s ηs hs hother
    have hobs_s : (fun ω ↦ M.obsMatrix n (g ηs) ω) =ᵐ[P]
        fun ω ↦ obsOf (Xrest ω) (fun j ↦ Xcol ω j + s) := by
      filter_upwards [hobs_ae ηs] with ω hω
      rw [hω]; ext j k; by_cases hk : k = k₀
      · subst hk; simp [obsOf, Xcol, hs, add_comm]
      · simp [obsOf, Xrest, hk, hother k hk]
    have hmap_s : μ0.map (fun x j ↦ x j + s) =
        Measure.pi (fun _ : Fin m ↦ gaussianReal s (M.obsVar n k₀)) := by
      rw [Measure.pi_map_pi (f := fun (_ : Fin m) (t : ℝ) ↦ t + s)
        (fun _ ↦ (measurable_id.add_const s).aemeasurable)]
      exact congrArg Measure.pi (funext fun j ↦ by
        simpa only [zero_add] using gaussianReal_map_add_const (μ := 0) (v := M.obsVar n k₀) s)
    have hshift_m : Measurable (fun x : Fin m → ℝ ↦ fun j ↦ x j + s) :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).add measurable_const
    have hF_meas : Measurable
        (fun p : (Fin m → ℝ) × ({p : Fin m × ℕ // p.2 ≠ k₀} → ℝ) ↦
          ENNReal.ofReal ((h k₀ (obsOf p.2 (fun j ↦ p.1 j + s)) - s) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((((hh k₀).comp
        (hobsOf_meas.comp ((hshift_m.comp measurable_fst).prodMk measurable_snd))).sub_const
        s).pow_const 2)
    have hae_int : (fun ω ↦ ENNReal.ofReal
        ((h k₀ (M.obsMatrix n (g ηs) ω) - ⟪g ηs, M.ψ k₀⟫_ℝ) ^ 2)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal ((h k₀ (obsOf (Xrest ω) (fun j ↦ Xcol ω j + s)) - s) ^ 2) :=
      hobs_s.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, hs]
    rw [lintegral_congr_ae hae_int, ← lintegral_map hF_meas (hXcol_meas.prodMk hXrest_meas),
      hjoint, lintegral_prod_symm _ hF_meas.aemeasurable]
    refine lintegral_congr fun z ↦ ?_; dsimp only; rw [← hmap_s]
    exact (lintegral_map (ENNReal.measurable_ofReal.comp ((((hh k₀).comp
      (hobsOf_meas.comp (measurable_id.prodMk measurable_const))).sub_const s).pow_const 2))
      hshift_m).symm
  have hleft_eq := hbranch γ η hinner_η (fun _ _ ↦ rfl)
  have hright_eq := hbranch (-γ) η' hinner_η' hinner_ne; simp_rw [sub_neg_eq_add] at hright_eq
  have hv_ne : M.obsVar n k₀ ≠ 0 := by
    have hpos : (0 : ℝ) < M.tlam k₀ := NNReal.coe_pos.mpr (M.htlam.pos k₀)
    rw [← NNReal.coe_ne_zero, M.coe_obsVar]; positivity
  have hz_meas : ∀ s : ℝ, Measurable
      (fun z ↦ ∫⁻ y, ENNReal.ofReal ((h k₀ (obsOf z y) - s) ^ 2)
        ∂Measure.pi (fun _ : Fin m ↦ gaussianReal s (M.obsVar n k₀))) := fun s ↦
    Measurable.lintegral_prod_left'
      (f := fun p : (Fin m → ℝ) × ({p : Fin m × ℕ // p.2 ≠ k₀} → ℝ) ↦
        ENNReal.ofReal ((h k₀ (obsOf p.2 p.1) - s) ^ 2))
      (ENNReal.measurable_ofReal.comp ((((hh k₀).comp hobsOf_meas).sub_const s).pow_const 2))
  have hz_sum : Measurable
      (fun z ↦ (∫⁻ y, ENNReal.ofReal ((h k₀ (obsOf z y) - γ) ^ 2)
          ∂Measure.pi (fun _ : Fin m ↦ gaussianReal γ (M.obsVar n k₀))) +
        (∫⁻ y, ENNReal.ofReal ((h k₀ (obsOf z y) + γ) ^ 2)
          ∂Measure.pi (fun _ : Fin m ↦ gaussianReal (-γ) (M.obsVar n k₀)))) :=
    (hz_meas γ).add (by simpa only [sub_neg_eq_add] using hz_meas (-γ))
  have hν_univ : ν Set.univ = 1 := by
    rw [Measure.map_apply hXrest_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n k₀ : ℝ)))
  calc c₀ = ∫⁻ _z, c₀ ∂ν := by rw [lintegral_const, hν_univ, mul_one]
    _ ≤ ∫⁻ z, ((∫⁻ y, ENNReal.ofReal ((h k₀ (obsOf z y) - γ) ^ 2)
          ∂Measure.pi (fun _ : Fin m ↦ gaussianReal γ (M.obsVar n k₀))) +
        (∫⁻ y, ENNReal.ofReal ((h k₀ (obsOf z y) + γ) ^ 2)
          ∂Measure.pi (fun _ : Fin m ↦ gaussianReal (-γ) (M.obsVar n k₀)))) / 2 ∂ν :=
        lintegral_mono fun z ↦ twoPoint_pi_gaussianReal_le m γ hv_ne
          ((hh k₀).comp (hobsOf_meas.comp (measurable_id.prodMk measurable_const)))
    _ = ((∫⁻ ω, ENNReal.ofReal ((h k₀ (M.obsMatrix n (g η) ω) - ⟪g η, M.ψ k₀⟫_ℝ) ^ 2) ∂P) +
        (∫⁻ ω, ENNReal.ofReal
          ((h k₀ (M.obsMatrix n (g η') ω) - ⟪g η', M.ψ k₀⟫_ℝ) ^ 2) ∂P)) / 2 := by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [lintegral_const_mul _ hz_sum, lintegral_add_left (hz_meas γ), hleft_eq, hright_eq]

/-- Rademacher hypercube Assouad-style lower bound for coordinatewise squared errors under the
two-level frequentist sampling channel. -/
theorem rademacherHypercube_lintegral_le {m n : ℕ} (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    (I : Finset ℕ) (γ : ℝ) (c : ℕ → ℝ)
    {h : ℕ → (Fin m → ℕ → ℝ) → ℝ} (hh : ∀ k, Measurable (h k)) :
    (∑ i ∈ I, ENNReal.ofReal
      (c i * (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i : ℝ))))) ≤
      ⨆ ζ : I → Bool,
        let g : L2Unit := ∑ i : I, (if ζ i then γ else -γ) • M.ψ i.1
        ∑ i ∈ I, ENNReal.ofReal (c i) *
          ∫⁻ ω, ENNReal.ofReal ((h i (M.obsMatrix n g ω) - ⟪g, M.ψ i⟫_ℝ) ^ 2) ∂P := by
  let g : (I → Bool) → L2Unit := fun ζ ↦ ∑ i : I, (if ζ i then γ else -γ) • M.ψ i.1
  let F : I → (I → Bool) → ℝ≥0∞ := fun i ζ ↦
    ∫⁻ ω, ENNReal.ofReal ((h i.1 (M.obsMatrix n (g ζ) ω) - ⟪g ζ, M.ψ i.1⟫_ℝ) ^ 2) ∂P
  let R : (I → Bool) → ℝ≥0∞ := fun ζ ↦ ∑ i : I, ENNReal.ofReal (c i.1) * F i ζ
  have hcard_eq : Fintype.card (I → Bool) = 2 ^ I.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
  have hcoord : ∀ i : I, ((2 ^ I.card : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i.1 : ℝ))) ≤
      ∑ ζ : I → Bool, F i ζ := fun i ↦ by
    let upd : (I → Bool) ≃ (I → Bool) :=
      { toFun := fun ζ ↦ Function.update ζ i (!ζ i), invFun := fun ζ ↦ Function.update ζ i (!ζ i)
        left_inv := fun ζ ↦ by ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun ζ ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
    have hsum_upd : ∑ ζ : I → Bool, F i (upd ζ) = ∑ ζ : I → Bool, F i ζ :=
      Fintype.sum_equiv upd _ (fun ζ ↦ F i ζ) (fun _ ↦ rfl)
    have hhalf_eq : ∑ ζ : I → Bool, (F i ζ + F i (upd ζ)) / 2 = ∑ ζ : I → Bool, F i ζ := by
      simp_rw [ENNReal.div_eq_inv_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_upd, ← two_mul, ← mul_assoc]
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [← hhalf_eq, ← hcard_eq, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ζ _ ↦ twoPoint_coord_hypercube_le hn M I γ hh i ζ
  have hsum_R : ((2 ^ I.card : ℕ) : ℝ≥0∞) * (∑ i : I, ENNReal.ofReal (c i.1) *
      ENNReal.ofReal (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i.1 : ℝ)))) ≤
      ∑ ζ : I → Bool, R ζ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by dsimp only [R]; rw [Finset.sum_comm])
    rw [mul_left_comm, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcoord i) (by positivity)
  have hsup_bd : ∑ ζ : I → Bool, R ζ ≤ ((2 ^ I.card : ℕ) : ℝ≥0∞) * ⨆ ζ : I → Bool, R ζ :=
    (Finset.sum_le_sum fun ζ _ ↦ le_iSup R ζ).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul])
  have hfinal := (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
    (ENNReal.natCast_ne_top _)).mp (hsum_R.trans hsup_bd)
  calc (∑ i ∈ I, ENNReal.ofReal
        (c i * (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i : ℝ)))))
      = ∑ i : I, ENNReal.ofReal (c i.1) *
          ENNReal.ofReal (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i.1 : ℝ))) := by
          rw [← Finset.sum_coe_sort I]
          exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_mul' (by positivity)
    _ ≤ ⨆ ζ : I → Bool, R ζ := hfinal
    _ = _ := iSup_congr fun ζ ↦ Finset.sum_coe_sort I fun i ↦ ENNReal.ofReal (c i) *
          ∫⁻ ω, ENNReal.ofReal ((h i (M.obsMatrix n (g ζ) ω) - ⟪g ζ, M.ψ i⟫_ℝ) ^ 2) ∂P

private lemma rademacherHypercube_mem_sobolevEllipsoid (ψ : HilbertBasis ℕ ℝ L2Unit)
    {K : ℕ} (γ : ℝ) {α R : ℝ} (hα : 0 ≤ α)
    (hbd : (K : ℝ) * γ ^ 2 * ((2 * (K : ℝ)) ^ (2 * α)) ≤ R ^ 2)
    (ζ : Finset.Ico K (2 * K) → Bool) :
    (∑ i : Finset.Ico K (2 * K), (if ζ i then γ else -γ) • ψ i.1) ∈
      ψ.sobolevEllipsoid α R := by
  classical
  let I : Finset ℕ := Finset.Ico K (2 * K)
  let c : ℕ → ℝ := fun k ↦ if hk : k ∈ I then (if ζ ⟨k, hk⟩ then γ else -γ) else 0
  have heq : (∑ i : I, (if ζ i then γ else -γ) • ψ i.1) = ∑ k ∈ I, c k • ψ k := by
    rw [← Finset.sum_coe_sort I]; exact Finset.sum_congr rfl fun i _ ↦ by simp [c, i.2]
  rw [heq]; refine ψ.finset_sum_smul_mem_sobolevEllipsoid I c ?_
  calc ∑ k ∈ I, c k ^ 2 * ((k + 1 : ℝ) ^ (2 * α))
      ≤ ∑ _k ∈ I, γ ^ 2 * ((2 * (K : ℝ)) ^ (2 * α)) := Finset.sum_le_sum fun k hk ↦ by
        have hck : c k ^ 2 = γ ^ 2 := by simp only [c, hk, ↓reduceDIte]; split_ifs <;> ring
        have hpow : ((k + 1 : ℝ) ^ (2 * α)) ≤ ((2 * (K : ℝ)) ^ (2 * α)) :=
          Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast (by have := (Finset.mem_Ico.mp hk).2; omega : k + 1 ≤ 2 * K))
            (by linarith)
        rw [hck]; exact mul_le_mul_of_nonneg_left hpow (sq_nonneg γ)
    _ = (K : ℝ) * γ ^ 2 * ((2 * (K : ℝ)) ^ (2 * α)) := by
        simp [I, Nat.card_Ico, show 2 * K - K = K by omega, mul_assoc]
    _ ≤ R ^ 2 := hbd

theorem hypercube_rate_exists_mem_sobolevEllipsoid
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {α R₀ R : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (hR : R₀ ≤ R)
    {h : ℕ → (Fin m → ℕ → ℝ) → ℝ} (hh : ∀ k, Measurable (h k))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ i ∈ Finset.Ico (Nat.floor (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))))
      (2 * Nat.floor (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)))), c₀ ≤ c i) :
    ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
      ENNReal.ofReal
        (c₀ * ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * Real.exp (-((2 : ℝ) ^ (1 + 2 * α)))) *
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
        ∑ i ∈ Finset.Ico (Nat.floor (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))))
            (2 * Nat.floor (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)))),
          ENNReal.ofReal (c i) *
            ∫⁻ ω, ENNReal.ofReal ((h i (M.obsMatrix n gStar ω) - ⟪gStar, M.ψ i⟫_ℝ) ^ 2) ∂P := by
  let y : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy_ge1 : 1 ≤ y :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos hn hm)) (by positivity)
  let K : ℕ := Nat.floor y
  have hK_ge1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hy_ge1)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_ge1
  have hK_le_y : (K : ℝ) ≤ y := Nat.floor_le (by positivity)
  have hy_lt_2K : y < 2 * (K : ℝ) := by
    linarith [Nat.lt_floor_add_one y, (Nat.one_le_cast.mpr hK_ge1 : (1 : ℝ) ≤ K)]
  let γ : ℝ := min R₀ 1 * (2 : ℝ) ^ (-α) * (K : ℝ) ^ (-(1 / 2 : ℝ) - α)
  have hγ_sq : γ ^ 2 = (min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * (K : ℝ) ^ (-1 - 2 * α) := by
    dsimp only [γ]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((K : ℝ) ^ (-(1 / 2 : ℝ) - α)) 2, ← Real.rpow_mul hK_pos.le,
      show -α * (2 : ℕ) = -2 * α by ring, show (-(1 / 2 : ℝ) - α) * (2 : ℕ) = -1 - 2 * α by ring]
  let I : Finset ℕ := Finset.Ico K (2 * K)
  have hexp_ge : ∀ k : ℕ, Real.exp (-((2 : ℝ) ^ (1 + 2 * α))) ≤
      Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n k : ℝ)) := fun k ↦ by
    rw [Real.exp_le_exp]
    have hvar_ge : (n : ℝ)⁻¹ ≤ (M.obsVar n k : ℝ) := by
      rw [M.coe_obsVar]; linarith [(M.tlam k).coe_nonneg]
    have hγ_le_K : γ ^ 2 ≤ (K : ℝ) ^ (-1 - 2 * α) := by
      rw [hγ_sq]
      have hmin1 : (min R₀ 1) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ min R₀ 1 := le_min hR₀.le zero_le_one; nlinarith [min_le_right R₀ 1]
      have h2p : (2 : ℝ) ^ (-2 * α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      exact mul_le_of_le_one_left (by positivity)
        ((mul_le_mul_of_nonneg_left h2p (sq_nonneg _)).trans (by linarith))
    have hnm_le : ((n * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 + 2 * α) * (K : ℝ) ^ (1 + 2 * α) := by
      rw [show ((n * m : ℕ) : ℝ) = y ^ (1 + 2 * α) by
        dsimp only [y]; rw [← Real.rpow_mul (by positivity),
          show 1 / (1 + 2 * α) * (1 + 2 * α) = 1 by field_simp [show 1 + 2 * α ≠ 0 by linarith],
          Real.rpow_one], ← Real.mul_rpow zero_le_two hK_pos.le]
      exact Real.rpow_le_rpow (by positivity) hy_lt_2K.le (by positivity)
    have hrat : (m : ℝ) * γ ^ 2 / (M.obsVar n k : ℝ) ≤ (2 : ℝ) ^ (1 + 2 * α) := by
      have h1 : (m : ℝ) * γ ^ 2 / (M.obsVar n k : ℝ) ≤ ((n * m : ℕ) : ℝ) * γ ^ 2 :=
        (div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hn_pos) hvar_ge).trans_eq
          (by rw [Nat.cast_mul, div_inv_eq_mul]; ring)
      refine h1.trans ((mul_le_mul_of_nonneg_left hγ_le_K (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hnm_le (by positivity)).trans_eq ?_))
      rw [mul_assoc, ← Real.rpow_add hK_pos, show 1 + 2 * α + (-1 - 2 * α) = 0 by ring,
        Real.rpow_zero, mul_one]
    rw [neg_mul, neg_div, neg_le_neg_iff]; exact hrat
  have hK_rate : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤ (K : ℝ) ^ (-2 * α) := by
    rw [show ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) = y ^ (-2 * α) by
      dsimp only [y]; rw [← Real.rpow_mul (by positivity)]; congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos hK_pos hK_le_y (by linarith)
  have hC2_le_sum : ENNReal.ofReal (c₀ * ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) *
        Real.exp (-((2 : ℝ) ^ (1 + 2 * α)))) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
      ∑ i ∈ I, ENNReal.ofReal
        (c i * (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i : ℝ)))) := by
    have hK_gam : (K : ℝ) * γ ^ 2 = (min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * (K : ℝ) ^ (-2 * α) := by
      rw [hγ_sq, show (K : ℝ) * ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * (K : ℝ) ^ (-1 - 2 * α)) =
        (min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * ((K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-1 - 2 * α)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hK_pos, show 1 + (-1 - 2 * α) = -2 * α by ring]
    have hreal : c₀ * ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))))
        * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        (K : ℝ) * (c₀ * (γ ^ 2 * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))))) :=
      calc c₀ * ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))))
            * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
          = c₀ * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))) *
              ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) *
                ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by ring
        _ ≤ c₀ * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))) * ((K : ℝ) * γ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (hK_gam.symm ▸ mul_le_mul_of_nonneg_left hK_rate (by positivity))
                (by positivity)
        _ = (K : ℝ) * (c₀ * (γ ^ 2 * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))))) := by ring
    calc ENNReal.ofReal _
        ≤ ∑ _i ∈ I, ENNReal.ofReal (c₀ * (γ ^ 2 * Real.exp (-((2 : ℝ) ^ (1 + 2 * α))))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * K - K = K by omega,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
            exact ENNReal.ofReal_le_ofReal hreal
      _ ≤ ∑ i ∈ I, ENNReal.ofReal
            (c i * (γ ^ 2 * Real.exp (-(m : ℝ) * γ ^ 2 / (M.obsVar n i : ℝ)))) :=
            Finset.sum_le_sum fun i hi ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul (hc i hi) (mul_le_mul_of_nonneg_left (hexp_ge i) (sq_nonneg γ))
                (by positivity) (by linarith [hc i hi]))
  let score : (I → Bool) → ℝ≥0∞ := fun ζ ↦
    let g : L2Unit := ∑ i : I, (if ζ i then γ else -γ) • M.ψ i.1
    ∑ i ∈ I, ENNReal.ofReal (c i) *
      ∫⁻ ω, ENNReal.ofReal ((h i (M.obsMatrix n g ω) - ⟪g, M.ψ i⟫_ℝ) ^ 2) ∂P
  obtain ⟨ζ₀, hζ₀⟩ := Finite.exists_max score
  refine ⟨∑ i : I, (if ζ₀ i then γ else -γ) • M.ψ i.1, ?_,
    (hC2_le_sum.trans (rademacherHypercube_lintegral_le hn M I γ c hh)).trans
      (iSup_le fun ζ ↦ hζ₀ ζ)⟩
  refine rademacherHypercube_mem_sobolevEllipsoid M.ψ γ hα.le ?_ ζ₀
  rw [hγ_sq, Real.mul_rpow zero_le_two hK_pos.le,
    show (K : ℝ) * ((min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * (K : ℝ) ^ (-1 - 2 * α)) *
      ((2 : ℝ) ^ (2 * α) * (K : ℝ) ^ (2 * α)) =
      (min R₀ 1) ^ 2 * ((2 : ℝ) ^ (-2 * α) * (2 : ℝ) ^ (2 * α)) *
        ((K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-1 - 2 * α) * (K : ℝ) ^ (2 * α)) by
      rw [Real.rpow_one]; ring,
    ← Real.rpow_add two_pos, show -2 * α + 2 * α = 0 by ring, Real.rpow_zero,
    ← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos, show 1 + (-1 - 2 * α) + 2 * α = 0 by ring,
    Real.rpow_zero, mul_one, mul_one]
  exact pow_le_pow_left₀ (le_min hR₀.le zero_le_one) ((min_le_left R₀ 1).trans hR) 2

/-! ### 2. Minimax lower bound for the population function `g*` (Theorem 2 & Remark) -/

private lemma minimax_lower_popFunc_exists_ennreal
    {α R₀ d₁ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ →
      ∀ {R : ℝ}, R₀ ≤ R →
      ∀ (ghat : (Fin m → ℕ → ℝ) → L2Unit), StronglyMeasurable ghat →
      ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ENNReal.ofReal (C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) ≤
          ∫⁻ ω, ENNReal.ofReal (‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2) ∂P := by
  let C1 : ℝ := min (R₀ ^ 2) 1 * Real.exp (-1 / d₁)
  let C2 : ℝ := (min R₀ 1) ^ 2 * (2 : ℝ) ^ (-2 * α) * Real.exp (-((2 : ℝ) ^ (1 + 2 * α)))
  let C : ℝ := min C1 C2 / 2
  refine ⟨C, by positivity, fun {m n} hm hn {Ω} _ {P} M hd₁_le {R} hR ghat hghat ↦ ?_⟩
  let err : L2Unit → ℝ≥0∞ := fun gStar ↦
    ∫⁻ ω, ENNReal.ofReal (‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2) ∂P
  have hparseval : ∀ gStar : L2Unit, ∀ I : Finset ℕ,
      (∑ i ∈ I, ∫⁻ ω, ENNReal.ofReal
        ((⟪ghat (M.obsMatrix n gStar ω), M.ψ i⟫_ℝ - ⟪gStar, M.ψ i⟫_ℝ) ^ 2) ∂P) ≤ err gStar := by
    intro gStar I
    rw [show err gStar = ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal
        ((⟪ghat (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ - ⟪gStar, M.ψ k⟫_ℝ) ^ 2) ∂P from
      hilbertBasis_lintegral_norm_sub_sq P M.ψ
        (hghat.aestronglyMeasurable.comp_aemeasurable (M.aemeasurable_obsMatrix n gStar)) gStar]
    exact sum_le_tsum I
  let h : ℕ → (Fin m → ℕ → ℝ) → ℝ := fun k Y ↦ ⟪ghat Y, M.ψ k⟫_ℝ
  have hh : ∀ k, Measurable (h k) := fun k ↦
    ((continuous_id.inner continuous_const).comp_stronglyMeasurable hghat).measurable
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpart1 : ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
      ENNReal.ofReal (C1 * (m : ℝ)⁻¹) ≤ err gStar := by
    let γ0 : ℝ := min R₀ ((m : ℝ) ^ (-(1 / 2 : ℝ)))
    have hγ0_nn : 0 ≤ γ0 := le_min hR₀.le (by positivity)
    have hγ0_sq : γ0 ^ 2 = min (R₀ ^ 2) ((m : ℝ)⁻¹) := by
      have hsq : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (m : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; norm_num
        exact Real.rpow_neg_one (m : ℝ)
      rcases le_total R₀ ((m : ℝ) ^ (-(1 / 2 : ℝ))) with hle | hle
      · rw [show γ0 = R₀ from min_eq_left hle, min_eq_left (hsq ▸ pow_le_pow_left₀ hR₀.le hle 2)]
      · rw [show γ0 = (m : ℝ) ^ (-(1 / 2 : ℝ)) from min_eq_right hle, hsq,
          min_eq_right (hsq ▸ pow_le_pow_left₀ (by positivity) hle 2)]
    have hC1_le : C1 * (m : ℝ)⁻¹ ≤
        γ0 ^ 2 * Real.exp (-(m : ℝ) * γ0 ^ 2 / (M.obsVar n 0 : ℝ)) := by
      have hmin_ge : min (R₀ ^ 2) 1 * (m : ℝ)⁻¹ ≤ γ0 ^ 2 := by
        rw [hγ0_sq]
        exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
            (mul_le_of_le_one_right (by positivity)
              (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm))))
          (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      have hvar0 : d₁ ≤ (M.obsVar n 0 : ℝ) := by
        rw [M.coe_obsVar]
        have h0 := (((isPolyDecay_iff _ _ _ _).mp M.htlam).2.2 0).1
        simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
        linarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]
      have hnum : (m : ℝ) * γ0 ^ 2 ≤ 1 := by
        rw [hγ0_sq]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hm_pos.le).trans_eq
          (mul_inv_cancel₀ hm_pos.ne')
      have hratio : (m : ℝ) * γ0 ^ 2 / (M.obsVar n 0 : ℝ) ≤ 1 / d₁ :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one hd₁ hvar0)
      have hexp : Real.exp (-1 / d₁) ≤ Real.exp (-(m : ℝ) * γ0 ^ 2 / (M.obsVar n 0 : ℝ)) := by
        rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]; exact hratio
      dsimp only [C1]; rw [mul_right_comm]
      exact mul_le_mul hmin_ge hexp (Real.exp_pos _).le (sq_nonneg _)
    have hcube := rademacherHypercube_lintegral_le hn M ({0} : Finset ℕ) γ0 (fun _ ↦ 1) hh
    simp only [Finset.sum_singleton, one_mul, ENNReal.ofReal_one] at hcube
    have hle_sup : ENNReal.ofReal (C1 * (m : ℝ)⁻¹) ≤ ⨆ ζ : ({0} : Finset ℕ) → Bool,
        err (∑ i : ({0} : Finset ℕ), (if ζ i then γ0 else -γ0) • M.ψ i.1) :=
      (ENNReal.ofReal_le_ofReal hC1_le).trans (hcube.trans (iSup_mono fun ζ ↦ by
        simpa only [Finset.sum_singleton] using hparseval _ {0}))
    obtain ⟨ζ₀, hζ₀⟩ := Finite.exists_max (fun ζ : ({0} : Finset ℕ) → Bool ↦
      err (∑ i : ({0} : Finset ℕ), (if ζ i then γ0 else -γ0) • M.ψ i.1))
    refine ⟨∑ i : ({0} : Finset ℕ), (if ζ₀ i then γ0 else -γ0) • M.ψ i.1, ?_,
      hle_sup.trans (iSup_le fun ζ ↦ hζ₀ ζ)⟩
    let c0 : ℝ := if ζ₀ ⟨0, Finset.mem_singleton_self 0⟩ then γ0 else -γ0
    rw [show (∑ i : ({0} : Finset ℕ), (if ζ₀ i then γ0 else -γ0) • M.ψ i.1) = c0 • M.ψ 0 by
      rw [Finset.univ_unique, Finset.sum_singleton]; rfl]
    refine M.ψ.single_smul_mem_sobolevEllipsoid 0 ?_
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one,
      show c0 ^ 2 = γ0 ^ 2 by dsimp [c0]; split_ifs <;> ring]
    exact (pow_le_pow_left₀ hγ0_nn (min_le_left _ _) 2).trans (pow_le_pow_left₀ hR₀.le hR 2)
  have hpart2 : ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
      ENNReal.ofReal (C2 * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤ err gStar := by
    obtain ⟨gStar, hgStar, hbd⟩ := hypercube_rate_exists_mem_sobolevEllipsoid hm hn M hα hR₀ hR hh
      (c := fun _ ↦ 1) (c₀ := 1) zero_lt_one (fun _ _ ↦ le_rfl)
    refine ⟨gStar, hgStar, ?_⟩
    simp only [one_mul, ENNReal.ofReal_one] at hbd; exact hbd.trans (hparseval gStar _)
  rcases hpart1 with ⟨g1, hg1, hbd1⟩; rcases hpart2 with ⟨g2, hg2, hbd2⟩
  have h1 : C * (m : ℝ)⁻¹ ≤ (C1 * (m : ℝ)⁻¹) / 2 := by
    dsimp only [C]; nlinarith [min_le_left C1 C2, show (0 : ℝ) ≤ (m : ℝ)⁻¹ by positivity]
  have h2 : C * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (C2 * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) / 2 := by
    dsimp only [C]; nlinarith [min_le_right C1 C2,
      Real.rpow_nonneg (Nat.cast_nonneg (n * m)) (-(2 * α) / (1 + 2 * α))]
  by_cases hcmp : C1 * (m : ℝ)⁻¹ ≤ C2 * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))
  · exact ⟨g2, hg2, (ENNReal.ofReal_le_ofReal (by linarith)).trans hbd2⟩
  · push Not at hcmp; exact ⟨g1, hg1, (ENNReal.ofReal_le_ofReal (by linarith)).trans hbd1⟩

/-- Constant-radius frequentist minimax lower bound for estimating the population function `g*`
over a Sobolev ellipsoid `M.ψ.sobolevEllipsoid α R` with `R ≥ R₀ > 0`. -/
theorem minimax_lower_popFunc_of_radius
    {α R₀ d₁ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ →
      ∀ {R : ℝ}, R₀ ≤ R →
      ∀ (ghat : (Fin m → ℕ → ℝ) → L2Unit), StronglyMeasurable ghat →
      ENNReal.ofReal (C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) ≤
        ⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫⁻ ω, ENNReal.ofReal (‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2) ∂P := by
  obtain ⟨C, hC, h⟩ := minimax_lower_popFunc_exists_ennreal hα hR₀ hd₁
  refine ⟨C, hC, fun {m n} hm hn {Ω} _ {P} M hd₁_le {R} hR ghat hghat ↦ ?_⟩
  obtain ⟨gStar, hgStar, hbd⟩ := h hm hn M hd₁_le hR ghat hghat
  exact hbd.trans (le_biSup (fun gStar ↦
    ∫⁻ ω, ENNReal.ofReal (‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2) ∂P) hgStar)

/-- Frequentist minimax lower bound for estimating the population function `g*` over the
logarithmic-radius Sobolev ellipsoid `M.ψ.sobolevEllipsoid α (2 * √(Real.log n))`. -/
theorem minimax_lower_popFunc {α d₁ : ℝ} (hα : 0 < α) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ →
      ENNReal.ofReal (C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)))) ≤
        ⨅ ghat : {ghat : (Fin m → ℕ → ℝ) → L2Unit // StronglyMeasurable ghat},
          ⨆ gStar ∈ M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))),
            ∫⁻ ω, ENNReal.ofReal (‖ghat.1 (M.obsMatrix n gStar ω) - gStar‖ ^ 2) ∂P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC, h⟩ :=
    minimax_lower_popFunc_of_radius hα (by positivity : 0 < 2 * √(Real.log 2)) hd₁
  refine ⟨C, hC, fun {m n} hm hn {Ω} _ {P} M hd₁_le ↦ le_iInf fun ghat ↦ ?_⟩
  have hR : 2 * √(Real.log 2) ≤ 2 * √(Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log two_pos (by exact_mod_cast hn)))
      zero_le_two
  exact h hm (le_trans (by decide : 1 ≤ 2) hn) M hd₁_le hR ghat.1 ghat.2

/-- Real-valued finite-witness minimax lower bound for square-integrable estimators of the
population function `g*`. -/
theorem minimax_lower_popFunc_exists_real
    {α R₀ d₁ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ →
      ∀ {R : ℝ}, R₀ ≤ R →
      ∀ (ghat : (Fin m → ℕ → ℝ) → L2Unit), StronglyMeasurable ghat →
      (∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        Integrable (fun ω ↦ ‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2) P) →
      ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
        C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
          ∫ ω, ‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P := by
  obtain ⟨C, hC, h⟩ := minimax_lower_popFunc_exists_ennreal hα hR₀ hd₁
  refine ⟨C, hC, fun {m n} hm hn {Ω} _ {P} M hd₁_le {R} hR ghat hghat hint ↦ ?_⟩
  obtain ⟨gStar, hgStar, hbd⟩ := h hm hn M hd₁_le hR ghat hghat
  refine ⟨gStar, hgStar, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hint gStar hgStar)
    (ae_of_all _ fun _ ↦ sq_nonneg _)] at hbd
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hbd

private lemma le_biSup_real_of_bddAbove {α : Type*} {s : Set α} {f : α → ℝ}
    (hbdd : BddAbove (f '' s)) {x₀ : α} (hx₀ : x₀ ∈ s) :
    f x₀ ≤ ⨆ x ∈ s, f x := by
  classical
  have hrange : BddAbove (Set.range fun x ↦ ⨆ (_ : x ∈ s), f x) := by
    obtain ⟨U, hU⟩ := hbdd
    refine ⟨max U 0, ?_⟩; rintro _ ⟨x, rfl⟩; by_cases hx : x ∈ s
    · dsimp only; rw [ciSup_pos hx]; exact (hU ⟨x, hx, rfl⟩).trans (le_max_left U 0)
    · dsimp only; rw [ciSup_neg hx, Real.sSup_empty]; exact le_max_right U 0
  have hle := le_ciSup hrange x₀; rwa [ciSup_pos hx₀] at hle

theorem norm_sq_le_sq_of_mem_sobolevEllipsoid (ψ : HilbertBasis ℕ ℝ L2Unit)
    {α R : ℝ} (hα : 0 ≤ α) {g : L2Unit} (hg : g ∈ ψ.sobolevEllipsoid α R) :
    ‖g‖ ^ 2 ≤ R ^ 2 := by
  have hnorm : ‖g‖ ^ 2 = ∑' k : ℕ, ⟪ψ k, g⟫_ℝ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm g (ψ _), ← sq] using
      (ψ.hasSum_inner_mul_inner g g).tsum_eq.symm
  have hdrop := (ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα hg 0).2
  simpa only [add_zero, Nat.cast_zero, zero_add, Real.one_rpow, one_mul, ← hnorm] using hdrop

/-- Real-valued frequentist minimax lower bound for estimating the population function `g*` over
the logarithmic-radius Sobolev ellipsoid, guarded over square-integrable uniformly-bounded-risk
estimators so the real-valued supremum is finite. -/
theorem minimax_lower_popFunc_real {α d₁ : ℝ} (hα : 0 < α) (hd₁ : 0 < d₁) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        (M : TwoLevelFreqSetup m Ω P), d₁ ≤ M.d₁ →
      C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) ≤
        ⨅ ghat : {ghat : (Fin m → ℕ → ℝ) → L2Unit //
          StronglyMeasurable ghat ∧
          (∀ gStar ∈ M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))),
            Integrable (fun ω ↦ ‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2) P) ∧
          BddAbove ((fun gStar ↦ ∫ ω, ‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ''
            M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))))},
          ⨆ gStar ∈ M.ψ.sobolevEllipsoid α (2 * √(Real.log (n : ℝ))),
            ∫ ω, ‖ghat.1 (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C, hC, h⟩ :=
    minimax_lower_popFunc_exists_real hα (by positivity : 0 < 2 * √(Real.log 2)) hd₁
  refine ⟨C, hC, fun {m n} hm hn {Ω} _ {P} M hd₁_le ↦ ?_⟩
  have := M.isProbabilityMeasure
  let R : ℝ := 2 * √(Real.log (n : ℝ))
  have hR : 2 * √(Real.log 2) ≤ R :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log two_pos (by exact_mod_cast hn)))
      zero_le_two
  have hnonempty : Nonempty {ghat : (Fin m → ℕ → ℝ) → L2Unit //
      StronglyMeasurable ghat ∧
      (∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        Integrable (fun ω ↦ ‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2) P) ∧
      BddAbove ((fun gStar ↦ ∫ ω, ‖ghat (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ''
        M.ψ.sobolevEllipsoid α R)} := by
    refine ⟨⟨fun _ ↦ 0, stronglyMeasurable_const, fun _ _ ↦ integrable_const _, ⟨R ^ 2, ?_⟩⟩⟩
    rintro _ ⟨gStar, hgStar, rfl⟩
    simp only [zero_sub, norm_neg, integral_const, probReal_univ, one_smul]
    exact norm_sq_le_sq_of_mem_sobolevEllipsoid M.ψ hα.le hgStar
  refine le_ciInf fun ghat ↦ ?_
  obtain ⟨gStar, hgStar, hbd⟩ := h hm (le_trans (by decide : 1 ≤ 2) hn) M hd₁_le hR
    ghat.1 ghat.2.1 ghat.2.2.1
  exact hbd.trans (le_biSup_real_of_bddAbove ghat.2.2.2 hgStar)


end Papers.arxiv_2310_02968
