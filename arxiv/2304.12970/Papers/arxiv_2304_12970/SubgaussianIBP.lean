module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "On plurisubharmonic Gaussian
   correlation of Barthe and Cordero-Erausquin", arXiv:2304.12970,
   https://arxiv.org/abs/2304.12970v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12970.IntegrationByParts
public import Papers.arxiv_2304_12970.Growth

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Sub-Gaussian Complex Gaussian Integration by Parts

This module extends the first- and second-order complex Gaussian integration-by-parts identities
from `IntegrationByParts.lean` to functions on $\mathbb{C}^n$ whose iterated real Fréchet
derivatives satisfy `HasSubgaussianBound` (sub-Gaussian growth $|D^k f(z)| \le C_k e^{c_k |z|^2}$
with $c_k < 1/2$), matching the smooth mollified plurisubharmonic potentials produced in
`PshRegularization.lean` and evolved along the Ornstein–Uhlenbeck semigroup.

## Main declarations

* `Papers.arxiv_2304_12970.integral_re_coord_mul_eq_subgaussian`,
  `Papers.arxiv_2304_12970.integral_im_coord_mul_eq_subgaussian`: real and imaginary coordinate
  Stein identities under `HasSubgaussianBound`.
* `Papers.arxiv_2304_12970.integral_complexL_mul_eq_neg_dotProduct_subgaussian`,
  `Papers.arxiv_2304_12970.integral_complexL_mul_eq_mul_conjComplexL_subgaussian`: first-order
  and adjoint integration by parts for $L$ and $\overline{L}$ under sub-Gaussian derivative bounds.
* `Papers.arxiv_2304_12970.integral_complexL_sq_mul_eq_integral_trace_subgaussian`: second-order
  integration by parts $\int (L^2 f) g\,d\gamma = \int \mathrm{Tr}(D^2_{\mathbb{C}} f\,
  D^2_{\mathbb{C}} g)\,d\gamma$ for circular-symmetric smooth $f$ and smooth $g$ with sub-Gaussian
  derivatives.

## Source correspondence

In `Hua-ComplexGaussCorr.ltx` (`arXiv:2304.12970v1`):
* Section 2, Lemma 2.1 (`\label{l:2ibp}`, lines 376–383), specialized to the smooth sub-Gaussian
  regularity class used in Section 1 and Section 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2304_12970

section SubgaussianHelpers

variable {n : ℕ}

lemma HasSubgaussianBound.mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : (Fin n → ℂ) → E} {h : (Fin n → ℂ) → F} (hg : HasSubgaussianBound g)
    (hgh : ∀ z, ‖h z‖ ≤ ‖g z‖) : HasSubgaussianBound h := by
  obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hg
  exact ⟨C, c, hC, hc0, hc, fun z ↦ (hgh z).trans (hbd z)⟩

lemma HasSubgaussianBound.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : (Fin n → ℂ) → E}
    (hg : HasSubgaussianBound g) : HasSubgaussianBound (fun z ↦ L (g z)) := by
  obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hg
  refine ⟨‖L‖ * C, c, mul_nonneg (norm_nonneg L) hC, hc0, hc, fun z ↦ ?_⟩
  calc ‖L (g z)‖ ≤ ‖L‖ * ‖g z‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * Real.exp (c * ∑ j, ‖z j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbd z) (norm_nonneg L)
    _ = (‖L‖ * C) * Real.exp (c * ∑ j, ‖z j‖ ^ 2) := by ring

lemma integrable_exp_mul_sum_norm_sq_std {a : ℝ} (ha : a < 1) :
    Integrable (fun z : Fin n → ℂ ↦ Real.exp (a * ∑ j : Fin n, ‖z j‖ ^ 2))
      (stdComplexGaussian n) := by
  have hsub : HasSubgaussianBound
      (fun z : Fin n → ℂ ↦ Real.exp ((a / 2) * ∑ j : Fin n, ‖z j‖ ^ 2)) := by
    refine ⟨1, max (a / 2) 0, zero_le_one, le_max_right _ _,
      max_lt (by linarith) (by norm_num), fun z ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have h2 := (hsub.memLp_two (by fun_prop : Continuous _).aestronglyMeasurable).integrable_sq
  refine h2.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma hasSubgaussianBound_exp_rate {C c : ℝ} (hC : 0 ≤ C) (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    HasSubgaussianBound (fun z : Fin n → ℂ ↦ C * Real.exp (c * ∑ j : Fin n, ‖z j‖ ^ 2)) :=
  ⟨C, c, hC, hc0, hc, fun z ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg hC (Real.exp_nonneg _))]⟩

lemma hasSubgaussianBound_norm_mul_poly {E : Type*} [NormedAddCommGroup E]
    {g : (Fin n → ℂ) → E} (hg : HasSubgaussianBound g) (m : ℕ) :
    HasSubgaussianBound (fun z : Fin n → ℂ ↦ (1 + ∑ j : Fin n, ‖z j‖) ^ m * ‖g z‖) := by
  obtain ⟨C, c, hC, hc0, hc, hgb⟩ := hg
  let η : ℝ := (1 / 2 - c) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let A : ℝ := (n + 1 : ℝ) * max 1 ((m : ℝ) / η)
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨C, c, hC, hc0, hc, fun z ↦ ?_⟩
    simp only [pow_zero, one_mul, Real.norm_of_nonneg (norm_nonneg _)]
    exact hgb z
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
    have hA_pos : 0 < A := by positivity
    refine ⟨A ^ m * C, c + η, mul_nonneg (pow_nonneg hA_pos.le m) hC,
      by positivity, by dsimp [η]; linarith, fun z ↦ ?_⟩
    let T : ℝ := ∑ j : Fin n, ‖z j‖ ^ 2
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_le : 1 + ∑ j : Fin n, ‖z j‖ ≤ (n + 1 : ℝ) * (1 + T) := by
      have hcoord : ∑ j : Fin n, ‖z j‖ ≤ ∑ j : Fin n, (1 + ‖z j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (‖z j‖ - 1)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        at hcoord
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have h1T : 1 + T ≤ max 1 ((m : ℝ) / η) * (1 + η * T / m) := by
      have h1 : (1 : ℝ) ≤ max 1 ((m : ℝ) / η) := le_max_left _ _
      have h2 : ((m : ℝ) / η) ≤ max 1 ((m : ℝ) / η) := le_max_right _ _
      have hge1 : 1 ≤ max 1 ((m : ℝ) / η) * (η / m) := by
        calc (1 : ℝ) = ((m : ℝ) / η) * (η / m) := by field_simp [hη.ne', hm_pos.ne']
          _ ≤ max 1 ((m : ℝ) / η) * (η / m) := mul_le_mul_of_nonneg_right h2 (by positivity)
      calc 1 + T ≤ max 1 ((m : ℝ) / η) + (max 1 ((m : ℝ) / η) * (η / m)) * T :=
            add_le_add h1 (le_mul_of_one_le_left hT_nn hge1)
        _ = max 1 ((m : ℝ) / η) * (1 + η * T / m) := by ring
    have hpow_exp : (1 + ∑ j : Fin n, ‖z j‖) ^ m ≤ A ^ m * Real.exp (η * T) := by
      have hbase : 1 + ∑ j : Fin n, ‖z j‖ ≤ A * Real.exp (η * T / m) := by
        calc 1 + ∑ j : Fin n, ‖z j‖ ≤ (n + 1 : ℝ) * (1 + T) := hsum_le
          _ ≤ (n + 1 : ℝ) * (max 1 ((m : ℝ) / η) * (1 + η * T / m)) :=
              mul_le_mul_of_nonneg_left h1T (by positivity)
          _ = A * (1 + η * T / m) := by ring
          _ ≤ A * Real.exp (η * T / m) :=
              mul_le_mul_of_nonneg_left
                (by linarith [Real.add_one_le_exp (η * T / m)]) hA_pos.le
      calc (1 + ∑ j : Fin n, ‖z j‖) ^ m ≤ (A * Real.exp (η * T / m)) ^ m :=
            pow_le_pow_left₀ (by positivity) hbase m
        _ = A ^ m * (Real.exp (η * T / m)) ^ m := mul_pow _ _ _
        _ = A ^ m * Real.exp ((m : ℝ) * (η * T / m)) := by rw [← Real.exp_nat_mul]
        _ = A ^ m * Real.exp (η * T) := by congr 2; field_simp [hm_pos.ne']
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + ∑ j : Fin n, ‖z j‖) ^ m * ‖g z‖
        ≤ (A ^ m * Real.exp (η * T)) * (C * Real.exp (c * T)) :=
          mul_le_mul hpow_exp (hgb z) (norm_nonneg _) (by positivity)
      _ = (A ^ m * C) * (Real.exp (c * T) * Real.exp (η * T)) := by ring
      _ = (A ^ m * C) * Real.exp ((c + η) * T) := by rw [← Real.exp_add]; congr 2; ring

lemma integrable_mul_subgaussian_pair {𝕜 : Type*} [NormedField 𝕜]
    {u v : (Fin n → ℂ) → 𝕜}
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_sub : HasSubgaussianBound u) (hv_sub : HasSubgaussianBound v) :
    Integrable (fun z ↦ u z * v z) (stdComplexGaussian n) := by
  have hmul := hu_sub.integrable_pow_mul_norm_mul 0 hu_cont.aestronglyMeasurable
    hv_cont.aestronglyMeasurable hv_sub
  refine hmul.mono' (hu_cont.mul hv_cont).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [pow_zero, one_mul, norm_mul]

lemma integrable_coord_mul_subgaussian_pair {u v : (Fin n → ℂ) → ℂ}
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_sub : HasSubgaussianBound u) (hv_sub : HasSubgaussianBound v) (j : Fin n) :
    Integrable (fun z ↦ ‖z j‖ * ‖u z * v z‖) (stdComplexGaussian n) := by
  have hmul := hu_sub.integrable_pow_mul_norm_mul 1 hu_cont.aestronglyMeasurable
    hv_cont.aestronglyMeasurable hv_sub
  refine hmul.mono' (((continuous_apply j).norm.mul
    (hu_cont.mul hv_cont).norm).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), pow_one, norm_mul, ← mul_assoc]
  have hle : ‖z j‖ ≤ 1 + ∑ k : Fin n, ‖z k‖ := by
    calc ‖z j‖ ≤ ∑ k : Fin n, ‖z k‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      _ ≤ 1 + ∑ k : Fin n, ‖z k‖ := by linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _)

end SubgaussianHelpers

section RealStein

variable {n : ℕ}

lemma integral_coord_smul_pi_gaussianReal_half_real
    (a : Fin n ⊕ Fin n) {G : (Fin n ⊕ Fin n → ℝ) → ℝ}
    (hG_cont : Continuous G)
    (hxG_int : Integrable (fun x ↦ x a * G x)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)))
    (hdG : ∀ x t, HasDerivAt (fun s ↦ G (Function.update x a s))
      (deriv (fun s ↦ G (Function.update x a s)) t) t)
    (hdG_cont : Continuous (fun x ↦ deriv (fun s ↦ G (Function.update x a s)) (x a)))
    (hdG_int : Integrable (fun x ↦ deriv (fun s ↦ G (Function.update x a s)) (x a))
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0))) :
    ∫ x, x a * G x ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      (2 : ℝ)⁻¹ * ∫ x, deriv (fun s ↦ G (Function.update x a s)) (x a)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
  set γ : Measure ℝ := gaussianReal 0 (2⁻¹ : ℝ≥0)
  set μ : Measure (Fin n ⊕ Fin n → ℝ) := Measure.pi fun _ ↦ γ
  have hmp : MeasurePreserving
      (fun q : (Fin n ⊕ Fin n → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ⊕ Fin n ↦ γ) a
  have hLHS_prod : Integrable
      (fun q : (Fin n ⊕ Fin n → ℝ) × ℝ ↦ q.2 * G (Function.update q.1 a q.2)) (μ.prod γ) := by
    simpa only [Function.comp_def, Function.update_self] using
      hmp.integrable_comp_of_integrable hxG_int
  have hRHS_prod : Integrable
      (fun q : (Fin n ⊕ Fin n → ℝ) × ℝ ↦
        deriv (fun s ↦ G (Function.update q.1 a s)) q.2) (μ.prod γ) := by
    refine (hmp.integrable_comp_of_integrable hdG_int).congr (ae_of_all _ fun q ↦ ?_)
    simp only [Function.comp_def, Function.update_self]; congr 1; ext s; rw [Function.update_idem]
  have hae1 := (integrable_prod_iff hLHS_prod.aestronglyMeasurable).mp hLHS_prod |>.1
  have hae2 := (integrable_prod_iff hRHS_prod.aestronglyMeasurable).mp hRHS_prod |>.1
  have hca : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ x a * G x) :=
    (continuous_apply a).mul hG_cont
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hca.aestronglyMeasurable,
    integral_map hmp.measurable.aemeasurable hdG_cont.aestronglyMeasurable]
  simp only [Function.update_self]
  have hRHS_eq : ∫ z, deriv (fun s ↦ G (Function.update (Function.update z.1 a z.2) a s)) z.2
      ∂(μ.prod γ) = ∫ z, deriv (fun s ↦ G (Function.update z.1 a s)) z.2 ∂(μ.prod γ) :=
    integral_congr_ae (ae_of_all _ fun q ↦ by
      dsimp only
      rw [show (fun s ↦ G (Function.update (Function.update q.1 a q.2) a s)) =
          fun s ↦ G (Function.update q.1 a s) from funext fun s ↦ by rw [Function.update_idem]])
  rw [hRHS_eq, integral_prod _ hLHS_prod, integral_prod _ hRHS_prod, ← integral_const_mul]
  refine integral_congr_ae ((hae1.and hae2).mono fun x ⟨hx1, hx2⟩ ↦ ?_)
  dsimp only
  have h1d := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 (2⁻¹ : ℝ≥0) (fun s ↦ G (Function.update x a s))
    (fun t ↦ (hdG x t).differentiableAt)
    (by simpa only [sub_zero] using hx1) hx2
  simpa only [sub_zero, NNReal.coe_inv, NNReal.coe_ofNat] using h1d

/-- Real-coordinate Stein identity under `stdComplexGaussian n` for $C^1$ functions with
sub-Gaussian bounds:
$\int \mathrm{Re}(w_j)\,\Phi(w)\,d\gamma(w) =
\frac{1}{2} \int \partial_{x_j} \Phi(w)\,d\gamma(w)$. -/
theorem integral_re_coord_mul_eq_subgaussian {Φ : (Fin n → ℂ) → ℝ}
    (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_sub : HasSubgaussianBound Φ)
    (hΦ'_sub : HasSubgaussianBound (fderiv ℝ Φ))
    (j : Fin n) :
    ∫ w : Fin n → ℂ, (w j).re * Φ w ∂(stdComplexGaussian n) =
      2⁻¹ * ∫ w : Fin n → ℂ, fderiv ℝ Φ w (coordBasis n j) ∂(stdComplexGaussian n) := by
  let e := complexToRealPi (Fin n)
  let G : (Fin n ⊕ Fin n → ℝ) → ℝ := Φ ∘ e.symm
  have hre_deriv (x : Fin n ⊕ Fin n → ℝ) (t : ℝ) :
      HasDerivAt (fun s ↦ G (Function.update x (Sum.inl j) s))
        (fderiv ℝ Φ (e.symm (Function.update x (Sum.inl j) t)) (coordBasis n j)) t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ e.symm (Function.update x (Sum.inl j) s))
        (coordBasis n j) t := by
      have hlin (s : ℝ) : e.symm (Function.update x (Sum.inl j) s) =
          e.symm (Function.update x (Sum.inl j) t) + (s - t) • coordBasis n j := by
        funext k
        simp only [e, complexToRealPi_symm_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply,
          Complex.real_smul]
        by_cases hkj : k = j
        · subst hkj; apply Complex.ext <;> simp
        · have h1 : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inl j := fun h ↦ hkj (Sum.inl.inj h)
          have h2 : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inl j := Sum.inr_ne_inl
          apply Complex.ext <;> simp [hkj, h1, h2]
      rw [funext hlin]
      simpa using (((hasDerivAt_id t).sub_const t).smul_const (coordBasis n j)).const_add
        (e.symm (Function.update x (Sum.inl j) t))
    exact ((hΦ_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve)
  have hre_eq (x : Fin n ⊕ Fin n → ℝ) :
      deriv (fun s ↦ G (Function.update x (Sum.inl j) s)) (x (Sum.inl j)) =
        fderiv ℝ Φ (e.symm x) (coordBasis n j) := by
    simpa [Function.update_eq_self] using (hre_deriv x (x (Sum.inl j))).deriv
  have hmp : MeasurePreserving e (stdComplexGaussian n)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) :=
    ⟨e.continuous.measurable, map_complexToRealPi_stdComplexGaussian n⟩
  have hmp_symm := hmp.symm e.toHomeomorph.toMeasurableEquiv
  have hre_cont : Continuous (fun w : Fin n → ℂ ↦ fderiv ℝ Φ w (coordBasis n j)) :=
    (hΦ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hre_sub : HasSubgaussianBound (fun w : Fin n → ℂ ↦ fderiv ℝ Φ w (coordBasis n j)) := by
    obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hΦ'_sub
    refine ⟨C * ‖coordBasis n j‖, c, by positivity, hc0, hc, fun w ↦ ?_⟩
    rw [Real.norm_eq_abs]
    calc |fderiv ℝ Φ w (coordBasis n j)|
        ≤ ‖fderiv ℝ Φ w‖ * ‖coordBasis n j‖ := (fderiv ℝ Φ w).le_opNorm _
      _ ≤ (C * Real.exp (c * ∑ k, ‖w k‖ ^ 2)) * ‖coordBasis n j‖ :=
          mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _)
      _ = C * ‖coordBasis n j‖ * Real.exp (c * ∑ k, ‖w k‖ ^ 2) := by ring
  have hcoord_sub : HasSubgaussianBound (fun w : Fin n → ℂ ↦ (w j).re) := by
    refine hasSubgaussianBound_of_polyGrowth ⟨1, 1, zero_le_one, fun w ↦ ?_⟩
    rw [one_mul, pow_one, Real.norm_eq_abs]
    calc |(w j).re| ≤ ‖w j‖ := Complex.abs_re_le_norm (w j)
      _ ≤ ∑ k, ‖w k‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      _ ≤ 1 + ∑ k, ‖w k‖ := by linarith
  have hint_re_Φ : Integrable (fun w : Fin n → ℂ ↦ (w j).re * Φ w) (stdComplexGaussian n) := by
    have hmul_int := hcoord_sub.integrable_pow_mul_norm_mul 0
      (Complex.continuous_re.comp (continuous_apply j)).aestronglyMeasurable
      hΦ_cd.continuous.aestronglyMeasurable hΦ_sub
    have hc_prod : Continuous (fun w : Fin n → ℂ ↦ (w j).re * Φ w) :=
      (Complex.continuous_re.comp (continuous_apply j)).mul hΦ_cd.continuous
    refine hmul_int.mono' hc_prod.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rfl
  have hint_re_d : Integrable (fun w : Fin n → ℂ ↦ fderiv ℝ Φ w (coordBasis n j))
      (stdComplexGaussian n) :=
    hre_sub.integrable hre_cont.aestronglyMeasurable
  have h1 := integral_coord_smul_pi_gaussianReal_half_real (Sum.inl j)
    (hΦ_cd.continuous.comp e.symm.continuous)
    ((hmp_symm.integrable_comp_of_integrable hint_re_Φ).congr (ae_of_all _ fun x ↦ by
      simp [e, complexToRealPi_symm_apply]))
    (fun x t ↦ (hre_deriv x t).congr_deriv ((hre_deriv x t).deriv.symm))
    (by rw [funext hre_eq]; exact hre_cont.comp e.symm.continuous)
    (by rw [funext hre_eq]; exact hmp_symm.integrable_comp_of_integrable hint_re_d)
  rw [integral_congr_ae (ae_of_all _ hre_eq)] at h1
  have hpull1 : ∫ x, x (Sum.inl j) * G x
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ w, (w j).re * Φ w ∂(stdComplexGaussian n) := by
    have hc : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ x (Sum.inl j) * G x) :=
      (continuous_apply (Sum.inl j)).mul (hΦ_cd.continuous.comp e.symm.continuous)
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [G, e]; simp)
  have hpull_d : ∫ x, fderiv ℝ Φ (e.symm x) (coordBasis n j)
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ w, fderiv ℝ Φ w (coordBasis n j) ∂(stdComplexGaussian n) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (f := fun x ↦ fderiv ℝ Φ (e.symm x) (coordBasis n j))
      (hre_cont.comp e.symm.continuous).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [e])
  rwa [hpull1, hpull_d] at h1

/-- Imaginary-coordinate Stein identity under `stdComplexGaussian n` for $C^1$ functions with
sub-Gaussian bounds:
$\int \mathrm{Im}(w_j)\,\Phi(w)\,d\gamma(w) =
\frac{1}{2} \int \partial_{y_j} \Phi(w)\,d\gamma(w)$. -/
theorem integral_im_coord_mul_eq_subgaussian {Φ : (Fin n → ℂ) → ℝ}
    (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_sub : HasSubgaussianBound Φ)
    (hΦ'_sub : HasSubgaussianBound (fderiv ℝ Φ))
    (j : Fin n) :
    ∫ w : Fin n → ℂ, (w j).im * Φ w ∂(stdComplexGaussian n) =
      2⁻¹ * ∫ w : Fin n → ℂ, fderiv ℝ Φ w (Complex.I • coordBasis n j) ∂(stdComplexGaussian n) := by
  let e := complexToRealPi (Fin n)
  let G : (Fin n ⊕ Fin n → ℝ) → ℝ := Φ ∘ e.symm
  have him_deriv (x : Fin n ⊕ Fin n → ℝ) (t : ℝ) :
      HasDerivAt (fun s ↦ G (Function.update x (Sum.inr j) s))
        (fderiv ℝ Φ (e.symm (Function.update x (Sum.inr j) t))
          (Complex.I • coordBasis n j)) t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ e.symm (Function.update x (Sum.inr j) s))
        (Complex.I • coordBasis n j) t := by
      have hlin (s : ℝ) : e.symm (Function.update x (Sum.inr j) s) =
          e.symm (Function.update x (Sum.inr j) t) + (s - t) • (Complex.I • coordBasis n j) := by
        funext k
        simp only [e, complexToRealPi_symm_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply,
          Complex.real_smul]
        by_cases hkj : k = j
        · subst hkj; apply Complex.ext <;> simp
        · have h1 : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inr j := Sum.inl_ne_inr
          have h2 : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h ↦ hkj (Sum.inr.inj h)
          apply Complex.ext <;> simp [hkj, h1, h2]
      rw [funext hlin]
      simpa using (((hasDerivAt_id t).sub_const t).smul_const
        (Complex.I • coordBasis n j)).const_add (e.symm (Function.update x (Sum.inr j) t))
    exact ((hΦ_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve)
  have him_eq (x : Fin n ⊕ Fin n → ℝ) :
      deriv (fun s ↦ G (Function.update x (Sum.inr j) s)) (x (Sum.inr j)) =
        fderiv ℝ Φ (e.symm x) (Complex.I • coordBasis n j) := by
    simpa [Function.update_eq_self] using (him_deriv x (x (Sum.inr j))).deriv
  have hmp : MeasurePreserving e (stdComplexGaussian n)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) :=
    ⟨e.continuous.measurable, map_complexToRealPi_stdComplexGaussian n⟩
  have hmp_symm := hmp.symm e.toHomeomorph.toMeasurableEquiv
  have him_cont : Continuous (fun w : Fin n → ℂ ↦ fderiv ℝ Φ w (Complex.I • coordBasis n j)) :=
    (hΦ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have him_sub : HasSubgaussianBound
      (fun w : Fin n → ℂ ↦ fderiv ℝ Φ w (Complex.I • coordBasis n j)) := by
    obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hΦ'_sub
    refine ⟨C * ‖Complex.I • coordBasis n j‖, c, by positivity, hc0, hc, fun w ↦ ?_⟩
    rw [Real.norm_eq_abs]
    calc |fderiv ℝ Φ w (Complex.I • coordBasis n j)|
        ≤ ‖fderiv ℝ Φ w‖ * ‖Complex.I • coordBasis n j‖ := (fderiv ℝ Φ w).le_opNorm _
      _ ≤ (C * Real.exp (c * ∑ k, ‖w k‖ ^ 2)) * ‖Complex.I • coordBasis n j‖ :=
          mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _)
      _ = C * ‖Complex.I • coordBasis n j‖ * Real.exp (c * ∑ k, ‖w k‖ ^ 2) := by ring
  have hcoord_sub : HasSubgaussianBound (fun w : Fin n → ℂ ↦ (w j).im) := by
    refine hasSubgaussianBound_of_polyGrowth ⟨1, 1, zero_le_one, fun w ↦ ?_⟩
    rw [one_mul, pow_one, Real.norm_eq_abs]
    calc |(w j).im| ≤ ‖w j‖ := Complex.abs_im_le_norm (w j)
      _ ≤ ∑ k, ‖w k‖ := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      _ ≤ 1 + ∑ k, ‖w k‖ := by linarith
  have hint_im_Φ : Integrable (fun w : Fin n → ℂ ↦ (w j).im * Φ w) (stdComplexGaussian n) := by
    have hmul_int := hcoord_sub.integrable_pow_mul_norm_mul 0
      (Complex.continuous_im.comp (continuous_apply j)).aestronglyMeasurable
      hΦ_cd.continuous.aestronglyMeasurable hΦ_sub
    have hc_prod : Continuous (fun w : Fin n → ℂ ↦ (w j).im * Φ w) :=
      (Complex.continuous_im.comp (continuous_apply j)).mul hΦ_cd.continuous
    refine hmul_int.mono' hc_prod.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rfl
  have hint_im_d : Integrable (fun w : Fin n → ℂ ↦ fderiv ℝ Φ w (Complex.I • coordBasis n j))
      (stdComplexGaussian n) :=
    him_sub.integrable him_cont.aestronglyMeasurable
  have h2 := integral_coord_smul_pi_gaussianReal_half_real (Sum.inr j)
    (hΦ_cd.continuous.comp e.symm.continuous)
    ((hmp_symm.integrable_comp_of_integrable hint_im_Φ).congr (ae_of_all _ fun x ↦ by
      simp [e, complexToRealPi_symm_apply]))
    (fun x t ↦ (him_deriv x t).congr_deriv ((him_deriv x t).deriv.symm))
    (by rw [funext him_eq]; exact him_cont.comp e.symm.continuous)
    (by rw [funext him_eq]; exact hmp_symm.integrable_comp_of_integrable hint_im_d)
  rw [integral_congr_ae (ae_of_all _ him_eq)] at h2
  have hpull2 : ∫ x, x (Sum.inr j) * G x
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ w, (w j).im * Φ w ∂(stdComplexGaussian n) := by
    have hc : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ x (Sum.inr j) * G x) :=
      (continuous_apply (Sum.inr j)).mul (hΦ_cd.continuous.comp e.symm.continuous)
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [G, e]; simp)
  have hpull_d : ∫ x, fderiv ℝ Φ (e.symm x) (Complex.I • coordBasis n j)
      ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
      ∫ w, fderiv ℝ Φ w (Complex.I • coordBasis n j) ∂(stdComplexGaussian n) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (f := fun x ↦ fderiv ℝ Φ (e.symm x) (Complex.I • coordBasis n j))
      (him_cont.comp e.symm.continuous).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [e])
  rwa [hpull2, hpull_d] at h2

end RealStein

section ComplexSubgaussianIBP

variable {n : ℕ}

lemma hasSubgaussianBound_fderiv_apply {k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_cd : ContDiff ℝ (k + 1 : ℕ) f)
    (hf_sub : ∀ m ≤ k + 1, HasSubgaussianBound (iteratedFDeriv ℝ m f))
    (v : Fin n → ℂ) :
    ContDiff ℝ k (fun z ↦ fderiv ℝ f z v) ∧
      ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m (fun z ↦ fderiv ℝ f z v)) := by
  have hdf : ContDiff ℝ k (fderiv ℝ f) := hf_cd.fderiv_right (by push_cast; exact le_rfl)
  refine ⟨hdf.clm_apply contDiff_const, fun m hm ↦ ?_⟩
  obtain ⟨C, c, hC, hc0, hc, hbd⟩ :=
    (hf_sub (m + 1) (by omega)).mono (h := iteratedFDeriv ℝ m (fderiv ℝ f))
      fun _ ↦ norm_iteratedFDeriv_fderiv.le
  refine ⟨C * ‖v‖, c, by positivity, hc0, hc, fun z ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ f y v) z‖
      ≤ ‖v‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ f) z‖ :=
        norm_iteratedFDeriv_clm_apply_const (hdf.contDiffAt (x := z)) (by exact_mod_cast hm)
    _ ≤ ‖v‖ * (C * Real.exp (c * ∑ j, ‖z j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbd z) (norm_nonneg v)
    _ = (C * ‖v‖) * Real.exp (c * ∑ j, ‖z j‖ ^ 2) := by ring

lemma hasSubgaussianBound_const_mul_ck {k : ℕ} (a : ℂ) {g : (Fin n → ℂ) → ℂ}
    (hg_cd : ContDiff ℝ k g)
    (hg_sub : ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m g)) :
    ContDiff ℝ k (fun z ↦ a * g z) ∧
      ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m (fun z ↦ a * g z)) := by
  refine ⟨contDiff_const.mul hg_cd, fun m hm ↦ ?_⟩
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ a 1
  obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hg_sub m hm
  refine ⟨‖L‖ * C, c, by positivity, hc0, hc, fun z ↦ ?_⟩
  have heq : (fun y ↦ a * g y) = L ∘ g := by ext y; simp [L]
  rw [heq]
  calc ‖iteratedFDeriv ℝ m (L ∘ g) z‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ m g z‖ :=
        L.norm_iteratedFDeriv_comp_left (hg_cd.contDiffAt (x := z)) (by exact_mod_cast hm)
    _ ≤ ‖L‖ * (C * Real.exp (c * ∑ j, ‖z j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbd z) (norm_nonneg L)
    _ = (‖L‖ * C) * Real.exp (c * ∑ j, ‖z j‖ ^ 2) := by ring

lemma hasSubgaussianBound_wirtingerCoord_of_ck {k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_cd : ContDiff ℝ (k + 1 : ℕ) f)
    (hf_sub : ∀ m ≤ k + 1, HasSubgaussianBound (iteratedFDeriv ℝ m f))
    (j : Fin n) :
    ContDiff ℝ k (wirtingerCoord f j) ∧
      ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m (wirtingerCoord f j)) := by
  obtain ⟨h1_cd, h1_sub⟩ := hasSubgaussianBound_fderiv_apply hf_cd hf_sub (coordBasis n j)
  obtain ⟨h2_cd, h2_sub⟩ :=
    hasSubgaussianBound_fderiv_apply hf_cd hf_sub (Complex.I • coordBasis n j)
  obtain ⟨h2I_cd, h2I_sub⟩ := hasSubgaussianBound_const_mul_ck Complex.I h2_cd h2_sub
  have hdiff_cd : ContDiff ℝ k
      (fun z ↦ fderiv ℝ f z (coordBasis n j) -
        Complex.I * fderiv ℝ f z (Complex.I • coordBasis n j)) :=
    h1_cd.sub h2I_cd
  have hdiff_sub : ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m
      (fun z ↦ fderiv ℝ f z (coordBasis n j) -
        Complex.I * fderiv ℝ f z (Complex.I • coordBasis n j))) := fun m hm ↦ by
    refine ((h1_sub m hm).add ((h2I_sub m hm).const_smul (-1 : ℝ))).mono fun z ↦ ?_
    have hsub := iteratedFDeriv_sub_apply
      ((h1_cd.contDiffAt (x := z)).of_le (by exact_mod_cast hm))
      ((h2I_cd.contDiffAt (x := z)).of_le (by exact_mod_cast hm))
    change ‖iteratedFDeriv ℝ m ((fun y ↦ fderiv ℝ f y (coordBasis n j)) -
        fun y ↦ Complex.I * fderiv ℝ f y (Complex.I • coordBasis n j)) z‖ ≤ _
    rw [hsub, sub_eq_add_neg, ← neg_one_smul ℝ (iteratedFDeriv ℝ m _ z)]
  have heq : wirtingerCoord f j = fun z ↦ (2 : ℂ)⁻¹ *
      (fderiv ℝ f z (coordBasis n j) - Complex.I * fderiv ℝ f z (Complex.I • coordBasis n j)) :=
    funext fun z ↦ wirtingerCoord_eq_realPart_sub_imagPart f j z
  rw [heq]
  exact hasSubgaussianBound_const_mul_ck (2 : ℂ)⁻¹ hdiff_cd hdiff_sub

lemma hasSubgaussianBound_conjWirtingerCoord_of_ck {k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_cd : ContDiff ℝ (k + 1 : ℕ) f)
    (hf_sub : ∀ m ≤ k + 1, HasSubgaussianBound (iteratedFDeriv ℝ m f))
    (j : Fin n) :
    ContDiff ℝ k (conjWirtingerCoord f j) ∧
      ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m (conjWirtingerCoord f j)) := by
  obtain ⟨h1_cd, h1_sub⟩ := hasSubgaussianBound_fderiv_apply hf_cd hf_sub (coordBasis n j)
  obtain ⟨h2_cd, h2_sub⟩ :=
    hasSubgaussianBound_fderiv_apply hf_cd hf_sub (Complex.I • coordBasis n j)
  obtain ⟨h2I_cd, h2I_sub⟩ := hasSubgaussianBound_const_mul_ck Complex.I h2_cd h2_sub
  have hadd_cd : ContDiff ℝ k
      (fun z ↦ fderiv ℝ f z (coordBasis n j) +
        Complex.I * fderiv ℝ f z (Complex.I • coordBasis n j)) :=
    h1_cd.add h2I_cd
  have hadd_sub : ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m
      (fun z ↦ fderiv ℝ f z (coordBasis n j) +
        Complex.I * fderiv ℝ f z (Complex.I • coordBasis n j))) := fun m hm ↦ by
    refine ((h1_sub m hm).add (h2I_sub m hm)).mono fun z ↦ ?_
    have hadd := iteratedFDeriv_add_apply
      ((h1_cd.contDiffAt (x := z)).of_le (by exact_mod_cast hm))
      ((h2I_cd.contDiffAt (x := z)).of_le (by exact_mod_cast hm))
    change ‖iteratedFDeriv ℝ m ((fun y ↦ fderiv ℝ f y (coordBasis n j)) +
        fun y ↦ Complex.I * fderiv ℝ f y (Complex.I • coordBasis n j)) z‖ ≤ _
    rw [hadd]
  have heq : conjWirtingerCoord f j = fun z ↦ (2 : ℂ)⁻¹ *
      (fderiv ℝ f z (coordBasis n j) + Complex.I * fderiv ℝ f z (Complex.I • coordBasis n j)) :=
    funext fun z ↦ conjWirtingerCoord_eq_realPart_add_imagPart f j z
  rw [heq]
  exact hasSubgaussianBound_const_mul_ck (2 : ℂ)⁻¹ hadd_cd hadd_sub

lemma hasSubgaussianBound_mixedWirtinger_of_ck {k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_cd : ContDiff ℝ (k + 2 : ℕ) f)
    (hf_sub : ∀ m ≤ k + 2, HasSubgaussianBound (iteratedFDeriv ℝ m f))
    (j l : Fin n) :
    ContDiff ℝ k (mixedWirtinger f j l) ∧
      ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m (mixedWirtinger f j l)) := by
  obtain ⟨hc1, hs1⟩ := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := k + 1)
    hf_cd hf_sub l
  exact hasSubgaussianBound_wirtingerCoord_of_ck hc1 hs1 j

lemma hasSubgaussianBound_complexL_of_ck {k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_cd : ContDiff ℝ (k + 2 : ℕ) f)
    (hf_sub : ∀ m ≤ k + 2, HasSubgaussianBound (iteratedFDeriv ℝ m f)) :
    ContDiff ℝ k (complexL f) ∧
      ∀ m ≤ k, HasSubgaussianBound (iteratedFDeriv ℝ m (complexL f)) := by
  have hterm_cd (j : Fin n) : ContDiff ℝ k (fun z ↦
      mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) := by
    obtain ⟨hm_cd, _⟩ := hasSubgaussianBound_mixedWirtinger_of_ck hf_cd hf_sub j j
    obtain ⟨hc_cd, _⟩ := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := k)
      (hf_cd.of_le (by exact_mod_cast Nat.le_add_right (k + 1) 1))
      (fun m hm ↦ hf_sub m (hm.trans (Nat.le_add_right (k + 1) 1))) j
    have hconj_cd : ContDiff ℝ k (fun z : Fin n → ℂ ↦ star (z j)) :=
      Complex.conjCLE.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).contDiff
    exact hm_cd.sub (hconj_cd.mul hc_cd)
  have hcd : ContDiff ℝ k (complexL f) := by
    rw [show complexL f = fun z ↦ ∑ j : Fin n,
        (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) from
      funext fun z ↦ complexL_def f z]
    exact ContDiff.sum fun j _ ↦ hterm_cd j
  refine ⟨hcd, fun m hm ↦ ?_⟩
  have hterm_sub (j : Fin n) : HasSubgaussianBound (iteratedFDeriv ℝ m
      (fun z ↦ mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z)) := by
    obtain ⟨hm_cd, hm_sub⟩ := hasSubgaussianBound_mixedWirtinger_of_ck hf_cd hf_sub j j
    obtain ⟨hc_cd, hc_sub⟩ := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := k)
      (hf_cd.of_le (by exact_mod_cast Nat.le_add_right (k + 1) 1))
      (fun m hm ↦ hf_sub m (hm.trans (Nat.le_add_right (k + 1) 1))) j
    have hconj_m : ContDiff ℝ m (fun z : Fin n → ℂ ↦ star (z j)) :=
      Complex.conjCLE.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).contDiff
    have hleib (z : Fin n → ℂ) :
        ‖iteratedFDeriv ℝ m (fun y ↦ star (y j) * conjWirtingerCoord f j y) z‖ ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ star (y j)) z‖ *
            ‖iteratedFDeriv ℝ (m - i) (conjWirtingerCoord f j) z‖ :=
      norm_iteratedFDeriv_mul_le hconj_m (hc_cd.of_le (by exact_mod_cast hm)) z le_rfl
    have hprod_sub (i : ℕ) (hi : i ≤ m) : HasSubgaussianBound (fun z ↦
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ star (y j)) z‖ *
          ‖iteratedFDeriv ℝ (m - i) (conjWirtingerCoord f j) z‖) := by
      obtain ⟨C1, c1, hC1, hc10, hc1, hb1⟩ := hc_sub (m - i) ((Nat.sub_le m i).trans hm)
      rcases eq_or_ne i 0 with rfl | hi0
      · obtain ⟨C', c', hC', hc'0, hc', hbd'⟩ :=
          hasSubgaussianBound_norm_mul_poly (hc_sub m hm) 1
        refine ⟨C', c', hC', hc'0, hc', fun z ↦ ?_⟩
        dsimp only
        rw [Real.norm_of_nonneg (by positivity), Nat.choose_zero_right, Nat.cast_one, one_mul,
          Nat.sub_zero, norm_iteratedFDeriv_zero, norm_star]
        have hnz : ‖z j‖ ≤ 1 + ∑ l : Fin n, ‖z l‖ := by
          calc ‖z j‖ ≤ ∑ l : Fin n, ‖z l‖ :=
                Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
            _ ≤ 1 + ∑ l : Fin n, ‖z l‖ := by linarith
        have hbdz := hbd' z
        dsimp only at hbdz
        rw [Real.norm_of_nonneg (by positivity), pow_one] at hbdz
        calc ‖z j‖ * ‖iteratedFDeriv ℝ m (conjWirtingerCoord f j) z‖
            ≤ (1 + ∑ l, ‖z l‖) * ‖iteratedFDeriv ℝ m (conjWirtingerCoord f j) z‖ :=
              mul_le_mul_of_nonneg_right hnz (norm_nonneg _)
          _ ≤ C' * Real.exp (c' * ∑ l, ‖z l‖ ^ 2) := hbdz
      · have h_der_le : ∀ z : Fin n → ℂ, ‖iteratedFDeriv ℝ i (fun y ↦ star (y j)) z‖ ≤ 1 := by
          intro z
          let L : (Fin n → ℂ) →L[ℝ] ℂ :=
            Complex.conjCLE.toContinuousLinearMap.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)
          have hL_norm : ‖L‖ ≤ 1 := by
            refine L.opNorm_le_bound zero_le_one fun u ↦ ?_
            change ‖star (u j)‖ ≤ 1 * ‖u‖
            rw [norm_star, one_mul]
            exact norm_le_pi_norm u j
          have heq_L : (fun y : Fin n → ℂ ↦ star (y j)) = ⇑L := rfl
          rw [heq_L]
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          rcases r with _ | r
          · rw [norm_iteratedFDeriv_one, L.fderiv]
            exact hL_norm
          · rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
              show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv,
              iteratedFDeriv_succ_const]
            simp
        refine ⟨(m.choose i : ℝ) * C1, c1, by positivity, hc10, hc1, fun z ↦ ?_⟩
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]
        calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ star (y j)) z‖ *
              ‖iteratedFDeriv ℝ (m - i) (conjWirtingerCoord f j) z‖
            ≤ (m.choose i : ℝ) * 1 * (C1 * Real.exp (c1 * ∑ l, ‖z l‖ ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (h_der_le z) (Nat.cast_nonneg _))
                (hb1 z) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have hmul_sub : HasSubgaussianBound
        (iteratedFDeriv ℝ m (fun y ↦ star (y j) * conjWirtingerCoord f j y)) := by
      have hsum_bd : HasSubgaussianBound (fun z ↦ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ star (y j)) z‖ *
            ‖iteratedFDeriv ℝ (m - i) (conjWirtingerCoord f j) z‖) := by
        clear hleib
        have haux : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ m) →
            HasSubgaussianBound (fun z ↦ ∑ i ∈ s,
              (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ star (y j)) z‖ *
                ‖iteratedFDeriv ℝ (m - i) (conjWirtingerCoord f j) z‖) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simpa using hasSubgaussianBound_const (0 : ℝ)
          | @insert a s has ih =>
            intro hs
            simp_rw [Finset.sum_insert has]
            exact (hprod_sub a (hs a (Finset.mem_insert_self a s))).add
              (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
        exact haux (Finset.range (m + 1)) fun i hi ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact hsum_bd.mono fun z ↦ (hleib z).trans (Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.le
    refine ((hm_sub m hm).add (hmul_sub.const_smul (-1 : ℝ))).mono fun z ↦ ?_
    have hsub := iteratedFDeriv_sub_apply
      ((hm_cd.contDiffAt (x := z)).of_le (by exact_mod_cast hm))
      ((hconj_m.mul (hc_cd.of_le (by exact_mod_cast hm))).contDiffAt (x := z))
    change ‖iteratedFDeriv ℝ m (mixedWirtinger f j j -
        fun y ↦ star (y j) * conjWirtingerCoord f j y) z‖ ≤ _
    rw [hsub, sub_eq_add_neg, ← neg_one_smul ℝ (iteratedFDeriv ℝ m _ z)]
  have hsum_eq (z : Fin n → ℂ) : iteratedFDeriv ℝ m (complexL f) z =
      ∑ j : Fin n, iteratedFDeriv ℝ m
        (fun y ↦ mixedWirtinger f j j y - star (y j) * conjWirtingerCoord f j y) z := by
    rw [show complexL f = fun y ↦ ∑ j : Fin n,
        (mixedWirtinger f j j y - star (y j) * conjWirtingerCoord f j y) from
      funext fun y ↦ complexL_def f y]
    exact iteratedFDeriv_fun_sum_apply (u := Finset.univ) fun j _ ↦
      ((hterm_cd j).of_le (by exact_mod_cast hm)).contDiffAt
  have hsum_sub : HasSubgaussianBound (fun z ↦ ∑ j : Fin n, iteratedFDeriv ℝ m
      (fun y ↦ mixedWirtinger f j j y - star (y j) * conjWirtingerCoord f j y) z) := by
    clear hsum_eq
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using hasSubgaussianBound_const (0 : (Fin n → ℂ) [×m]→L[ℝ] ℂ)
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hterm_sub a).add ih
  exact hsum_sub.mono fun z ↦ by rw [hsum_eq z]

private lemma integral_conj_coord_mul_eq_wirtingerCoord_of_integrable
    {Φ : (Fin n → ℂ) → ℂ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hre_int : ∀ j : Fin n, Integrable (fun z ↦ (z j).re * (Φ z).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (z j).re * (Φ z).im) (stdComplexGaussian n))
    (him_int : ∀ j : Fin n, Integrable (fun z ↦ (z j).im * (Φ z).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (z j).im * (Φ z).im) (stdComplexGaussian n))
    (hdre_int : ∀ j : Fin n,
      Integrable (fun z ↦ (fderiv ℝ Φ z (coordBasis n j)).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (fderiv ℝ Φ z (coordBasis n j)).im) (stdComplexGaussian n))
    (hdim_int : ∀ j : Fin n,
      Integrable (fun z ↦ (fderiv ℝ Φ z (Complex.I • coordBasis n j)).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (fderiv ℝ Φ z (Complex.I • coordBasis n j)).im) (stdComplexGaussian n))
    (j : Fin n) :
    ∫ z, star (z j) * Φ z ∂(stdComplexGaussian n) =
      ∫ z, wirtingerCoord Φ j z ∂(stdComplexGaussian n) := by
  let e := complexToRealPi (Fin n)
  have hmp : MeasurePreserving e (stdComplexGaussian n)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) :=
    ⟨e.continuous.measurable, map_complexToRealPi_stdComplexGaussian n⟩
  have hmp_symm := hmp.symm e.toHomeomorph.toMeasurableEquiv
  let Φre : (Fin n → ℂ) → ℝ := fun z ↦ (Φ z).re
  let Φim : (Fin n → ℂ) → ℝ := fun z ↦ (Φ z).im
  have hΦre_cd : ContDiff ℝ 1 Φre := Complex.reCLM.contDiff.comp hΦ_cd
  have hΦim_cd : ContDiff ℝ 1 Φim := Complex.imCLM.contDiff.comp hΦ_cd
  have hstep (Ψ : (Fin n → ℂ) → ℝ) (hΨ_cd : ContDiff ℝ 1 Ψ)
      (hre_Ψ : Integrable (fun z ↦ (z j).re * Ψ z) (stdComplexGaussian n))
      (him_Ψ : Integrable (fun z ↦ (z j).im * Ψ z) (stdComplexGaussian n))
      (hd_re : Integrable (fun z ↦ fderiv ℝ Ψ z (coordBasis n j)) (stdComplexGaussian n))
      (hd_im : Integrable (fun z ↦ fderiv ℝ Ψ z (Complex.I • coordBasis n j))
        (stdComplexGaussian n)) :
      ∫ z, (z j).re * Ψ z ∂(stdComplexGaussian n) =
        2⁻¹ * ∫ z, fderiv ℝ Ψ z (coordBasis n j) ∂(stdComplexGaussian n) ∧
      ∫ z, (z j).im * Ψ z ∂(stdComplexGaussian n) =
        2⁻¹ * ∫ z, fderiv ℝ Ψ z (Complex.I • coordBasis n j) ∂(stdComplexGaussian n) := by
    let G : (Fin n ⊕ Fin n → ℝ) → ℝ := Ψ ∘ e.symm
    have hre_deriv (x : Fin n ⊕ Fin n → ℝ) (t : ℝ) :
        HasDerivAt (fun s ↦ G (Function.update x (Sum.inl j) s))
          (fderiv ℝ Ψ (e.symm (Function.update x (Sum.inl j) t)) (coordBasis n j)) t := by
      have hcurve : HasDerivAt (fun s : ℝ ↦ e.symm (Function.update x (Sum.inl j) s))
          (coordBasis n j) t := by
        have hlin (s : ℝ) : e.symm (Function.update x (Sum.inl j) s) =
            e.symm (Function.update x (Sum.inl j) t) + (s - t) • coordBasis n j := by
          funext k
          simp only [e, complexToRealPi_symm_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply,
            Complex.real_smul]
          by_cases hkj : k = j
          · subst hkj; apply Complex.ext <;> simp
          · have h1 : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inl j := fun h ↦ hkj (Sum.inl.inj h)
            have h2 : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inl j := Sum.inr_ne_inl
            apply Complex.ext <;> simp [hkj, h1, h2]
        rw [funext hlin]
        simpa using (((hasDerivAt_id t).sub_const t).smul_const (coordBasis n j)).const_add
          (e.symm (Function.update x (Sum.inl j) t))
      exact ((hΨ_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve)
    have him_deriv (x : Fin n ⊕ Fin n → ℝ) (t : ℝ) :
        HasDerivAt (fun s ↦ G (Function.update x (Sum.inr j) s))
          (fderiv ℝ Ψ (e.symm (Function.update x (Sum.inr j) t))
            (Complex.I • coordBasis n j)) t := by
      have hcurve : HasDerivAt (fun s : ℝ ↦ e.symm (Function.update x (Sum.inr j) s))
          (Complex.I • coordBasis n j) t := by
        have hlin (s : ℝ) : e.symm (Function.update x (Sum.inr j) s) =
            e.symm (Function.update x (Sum.inr j) t) + (s - t) • (Complex.I • coordBasis n j) := by
          funext k
          simp only [e, complexToRealPi_symm_apply, Pi.add_apply, Pi.smul_apply, coordBasis_apply,
            Complex.real_smul]
          by_cases hkj : k = j
          · subst hkj; apply Complex.ext <;> simp
          · have h1 : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inr j := Sum.inl_ne_inr
            have h2 : (Sum.inr k : Fin n ⊕ Fin n) ≠ Sum.inr j := fun h ↦ hkj (Sum.inr.inj h)
            apply Complex.ext <;> simp [hkj, h1, h2]
        rw [funext hlin]
        simpa using (((hasDerivAt_id t).sub_const t).smul_const
          (Complex.I • coordBasis n j)).const_add (e.symm (Function.update x (Sum.inr j) t))
      exact ((hΨ_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve)
    have hre_eq (x : Fin n ⊕ Fin n → ℝ) :
        deriv (fun s ↦ G (Function.update x (Sum.inl j) s)) (x (Sum.inl j)) =
          fderiv ℝ Ψ (e.symm x) (coordBasis n j) := by
      simpa [Function.update_eq_self] using (hre_deriv x (x (Sum.inl j))).deriv
    have him_eq (x : Fin n ⊕ Fin n → ℝ) :
        deriv (fun s ↦ G (Function.update x (Sum.inr j) s)) (x (Sum.inr j)) =
          fderiv ℝ Ψ (e.symm x) (Complex.I • coordBasis n j) := by
      simpa [Function.update_eq_self] using (him_deriv x (x (Sum.inr j))).deriv
    have hre_cont : Continuous (fun z ↦ fderiv ℝ Ψ z (coordBasis n j)) :=
      (hΨ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have him_cont : Continuous (fun z ↦ fderiv ℝ Ψ z (Complex.I • coordBasis n j)) :=
      (hΨ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h1 := integral_coord_smul_pi_gaussianReal_half_real (Sum.inl j)
      (hΨ_cd.continuous.comp e.symm.continuous)
      ((hmp_symm.integrable_comp_of_integrable hre_Ψ).congr (ae_of_all _ fun x ↦ by
        simp [e, complexToRealPi_symm_apply]))
      (fun x t ↦ (hre_deriv x t).congr_deriv ((hre_deriv x t).deriv.symm))
      (by rw [funext hre_eq]; exact hre_cont.comp e.symm.continuous)
      (by rw [funext hre_eq]; exact hmp_symm.integrable_comp_of_integrable hd_re)
    have h2 := integral_coord_smul_pi_gaussianReal_half_real (Sum.inr j)
      (hΨ_cd.continuous.comp e.symm.continuous)
      ((hmp_symm.integrable_comp_of_integrable him_Ψ).congr (ae_of_all _ fun x ↦ by
        simp [e, complexToRealPi_symm_apply]))
      (fun x t ↦ (him_deriv x t).congr_deriv ((him_deriv x t).deriv.symm))
      (by rw [funext him_eq]; exact him_cont.comp e.symm.continuous)
      (by rw [funext him_eq]; exact hmp_symm.integrable_comp_of_integrable hd_im)
    rw [integral_congr_ae (ae_of_all _ hre_eq)] at h1
    rw [integral_congr_ae (ae_of_all _ him_eq)] at h2
    have hpull1 : ∫ x, x (Sum.inl j) * G x
        ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
        ∫ w, (w j).re * Ψ w ∂(stdComplexGaussian n) := by
      have hc : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ x (Sum.inl j) * G x) :=
        (continuous_apply (Sum.inl j)).mul (hΨ_cd.continuous.comp e.symm.continuous)
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [G, e]; simp)
    have hpull2 : ∫ x, x (Sum.inr j) * G x
        ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
        ∫ w, (w j).im * Ψ w ∂(stdComplexGaussian n) := by
      have hc : Continuous (fun x : Fin n ⊕ Fin n → ℝ ↦ x (Sum.inr j) * G x) :=
        (continuous_apply (Sum.inr j)).mul (hΨ_cd.continuous.comp e.symm.continuous)
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [G, e]; simp)
    have hpull_d1 : ∫ x, fderiv ℝ Ψ (e.symm x) (coordBasis n j)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
        ∫ w, fderiv ℝ Ψ w (coordBasis n j) ∂(stdComplexGaussian n) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (f := fun x ↦ fderiv ℝ Ψ (e.symm x) (coordBasis n j))
        (hre_cont.comp e.symm.continuous).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [e])
    have hpull_d2 : ∫ x, fderiv ℝ Ψ (e.symm x) (Complex.I • coordBasis n j)
        ∂(Measure.pi fun _ : Fin n ⊕ Fin n ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) =
        ∫ w, fderiv ℝ Ψ w (Complex.I • coordBasis n j) ∂(stdComplexGaussian n) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (f := fun x ↦ fderiv ℝ Ψ (e.symm x) (Complex.I • coordBasis n j))
        (him_cont.comp e.symm.continuous).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [e])
    rw [hpull1, hpull_d1] at h1; rw [hpull2, hpull_d2] at h2
    exact ⟨h1, h2⟩
  have hfd_re (z v : Fin n → ℂ) : fderiv ℝ Φre z v = (fderiv ℝ Φ z v).re := by
    have hd : HasFDerivAt Φre (Complex.reCLM.comp (fderiv ℝ Φ z)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hΦ_cd.differentiable one_ne_zero z).hasFDerivAt
    rw [hd.fderiv]; rfl
  have hfd_im (z v : Fin n → ℂ) : fderiv ℝ Φim z v = (fderiv ℝ Φ z v).im := by
    have hd : HasFDerivAt Φim (Complex.imCLM.comp (fderiv ℝ Φ z)) z :=
      Complex.imCLM.hasFDerivAt.comp z (hΦ_cd.differentiable one_ne_zero z).hasFDerivAt
    rw [hd.fderiv]; rfl
  obtain ⟨hre1, him1⟩ := hstep Φre hΦre_cd (hre_int j).1 (him_int j).1
    (by simp_rw [hfd_re]; exact (hdre_int j).1) (by simp_rw [hfd_re]; exact (hdim_int j).1)
  obtain ⟨hre2, him2⟩ := hstep Φim hΦim_cd (hre_int j).2 (him_int j).2
    (by simp_rw [hfd_im]; exact (hdre_int j).2) (by simp_rw [hfd_im]; exact (hdim_int j).2)
  simp_rw [hfd_re, hfd_im] at hre1 him1 hre2 him2
  have hlhs_decomp (z : Fin n → ℂ) : star (z j) * Φ z =
      (((z j).re * Φre z + (z j).im * Φim z : ℝ) : ℂ) +
        Complex.I * (((z j).re * Φim z - (z j).im * Φre z : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Φre, Φim]; ring
  have hrhs_decomp (z : Fin n → ℂ) : wirtingerCoord Φ j z =
      (((2 : ℝ)⁻¹ * ((fderiv ℝ Φ z (coordBasis n j)).re +
          (fderiv ℝ Φ z (Complex.I • coordBasis n j)).im) : ℝ) : ℂ) +
        Complex.I * (((2 : ℝ)⁻¹ * ((fderiv ℝ Φ z (coordBasis n j)).im -
          (fderiv ℝ Φ z (Complex.I • coordBasis n j)).re) : ℝ) : ℂ) := by
    rw [wirtingerCoord_eq_realPart_sub_imagPart, realPartCoord_def, imagPartCoord_def]
    apply Complex.ext <;> simp
  have hlhs_int1 : Integrable (fun z ↦ (((z j).re * Φre z + (z j).im * Φim z : ℝ) : ℂ))
      (stdComplexGaussian n) :=
    Complex.ofRealCLM.integrable_comp ((hre_int j).1.add (him_int j).2)
  have hlhs_int2 : Integrable
      (fun z ↦ Complex.I * (((z j).re * Φim z - (z j).im * Φre z : ℝ) : ℂ))
      (stdComplexGaussian n) :=
    (Complex.ofRealCLM.integrable_comp ((hre_int j).2.sub (him_int j).1)).const_mul Complex.I
  have hrhs_int1 : Integrable (fun z ↦ (((2 : ℝ)⁻¹ * ((fderiv ℝ Φ z (coordBasis n j)).re +
      (fderiv ℝ Φ z (Complex.I • coordBasis n j)).im) : ℝ) : ℂ)) (stdComplexGaussian n) :=
    Complex.ofRealCLM.integrable_comp (((hdre_int j).1.add (hdim_int j).2).const_mul _)
  have hrhs_int2 : Integrable (fun z ↦ Complex.I * (((2 : ℝ)⁻¹ *
      ((fderiv ℝ Φ z (coordBasis n j)).im -
        (fderiv ℝ Φ z (Complex.I • coordBasis n j)).re) : ℝ) : ℂ))
      (stdComplexGaussian n) :=
    (Complex.ofRealCLM.integrable_comp
      (((hdre_int j).2.sub (hdim_int j).1).const_mul _)).const_mul _
  simp_rw [hlhs_decomp, hrhs_decomp]
  rw [integral_add hlhs_int1 hlhs_int2, integral_add hrhs_int1 hrhs_int2,
    integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_add (hre_int j).1 (him_int j).2, integral_sub (hre_int j).2 (him_int j).1,
    integral_const_mul, integral_const_mul,
    integral_add (hdre_int j).1 (hdim_int j).2, integral_sub (hdre_int j).2 (hdim_int j).1,
    hre1, him1, hre2, him2]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  ring

private lemma integral_coord_mul_eq_conjWirtingerCoord_of_integrable
    {Φ : (Fin n → ℂ) → ℂ} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hre_int : ∀ j : Fin n, Integrable (fun z ↦ (z j).re * (Φ z).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (z j).re * (Φ z).im) (stdComplexGaussian n))
    (him_int : ∀ j : Fin n, Integrable (fun z ↦ (z j).im * (Φ z).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (z j).im * (Φ z).im) (stdComplexGaussian n))
    (hdre_int : ∀ j : Fin n,
      Integrable (fun z ↦ (fderiv ℝ Φ z (coordBasis n j)).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (fderiv ℝ Φ z (coordBasis n j)).im) (stdComplexGaussian n))
    (hdim_int : ∀ j : Fin n,
      Integrable (fun z ↦ (fderiv ℝ Φ z (Complex.I • coordBasis n j)).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (fderiv ℝ Φ z (Complex.I • coordBasis n j)).im) (stdComplexGaussian n))
    (j : Fin n) :
    ∫ z, z j * Φ z ∂(stdComplexGaussian n) =
      ∫ z, conjWirtingerCoord Φ j z ∂(stdComplexGaussian n) := by
  let Φstar : (Fin n → ℂ) → ℂ := fun z ↦ star (Φ z)
  have hΦstar_cd : ContDiff ℝ 1 Φstar := Complex.conjCLE.contDiff.comp hΦ_cd
  have hfd_star (z v : Fin n → ℂ) : fderiv ℝ Φstar z v = star (fderiv ℝ Φ z v) := by
    have hd : HasFDerivAt Φstar (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ Φ z)) z :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
        (hΦ_cd.differentiable one_ne_zero z).hasFDerivAt
    rw [hd.fderiv]; rfl
  have hre_star (k : Fin n) : Integrable (fun z ↦ (z k).re * (Φstar z).im)
      (stdComplexGaussian n) := by
    refine (hre_int k).2.neg.congr (ae_of_all _ fun z ↦ ?_)
    simp [Φstar]
  have him_star (k : Fin n) : Integrable (fun z ↦ (z k).im * (Φstar z).im)
      (stdComplexGaussian n) := by
    refine (him_int k).2.neg.congr (ae_of_all _ fun z ↦ ?_)
    simp [Φstar]
  have hdre_star (k : Fin n) : Integrable
      (fun z ↦ (fderiv ℝ Φstar z (coordBasis n k)).im) (stdComplexGaussian n) := by
    refine (hdre_int k).2.neg.congr (ae_of_all _ fun z ↦ ?_)
    simp [hfd_star]
  have hdim_star (k : Fin n) : Integrable
      (fun z ↦ (fderiv ℝ Φstar z (Complex.I • coordBasis n k)).im) (stdComplexGaussian n) := by
    refine (hdim_int k).2.neg.congr (ae_of_all _ fun z ↦ ?_)
    simp [hfd_star]
  have hconj := congrArg (starRingEnd ℂ)
    (integral_conj_coord_mul_eq_wirtingerCoord_of_integrable hΦstar_cd
      (fun k ↦ ⟨(hre_int k).1, hre_star k⟩)
      (fun k ↦ ⟨(him_int k).1, him_star k⟩)
      (fun k ↦ ⟨by simp_rw [hfd_star]; exact (hdre_int k).1, hdre_star k⟩)
      (fun k ↦ ⟨by simp_rw [hfd_star]; exact (hdim_int k).1, hdim_star k⟩) j)
  rw [← integral_conj, ← integral_conj] at hconj
  refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans
    (hconj.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_)))
  · change z j * Φ z = (starRingEnd ℂ) ((starRingEnd ℂ) (z j) * (starRingEnd ℂ) (Φ z))
    simp
  · change (starRingEnd ℂ) (wirtingerCoord (fun w ↦ star (Φ w)) j z) = conjWirtingerCoord Φ j z
    rw [wirtingerCoord_conj, Complex.star_def, starRingEnd_self_apply]

private lemma integrable_mul_stein_hypotheses
    {u v : (Fin n → ℂ) → ℂ} (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v)
    (hu_sub : ∀ m ≤ 1, HasSubgaussianBound (iteratedFDeriv ℝ m u))
    (hv_sub : ∀ m ≤ 1, HasSubgaussianBound (iteratedFDeriv ℝ m v)) :
    (∀ j : Fin n, Integrable (fun z ↦ (z j).re * (u z * v z).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (z j).re * (u z * v z).im) (stdComplexGaussian n)) ∧
    (∀ j : Fin n, Integrable (fun z ↦ (z j).im * (u z * v z).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (z j).im * (u z * v z).im) (stdComplexGaussian n)) ∧
    (∀ j : Fin n,
      Integrable (fun z ↦ (fderiv ℝ (fun y ↦ u y * v y) z (coordBasis n j)).re)
        (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (fderiv ℝ (fun y ↦ u y * v y) z (coordBasis n j)).im)
        (stdComplexGaussian n)) ∧
    (∀ j : Fin n,
      Integrable (fun z ↦ (fderiv ℝ (fun y ↦ u y * v y) z (Complex.I • coordBasis n j)).re)
        (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (fderiv ℝ (fun y ↦ u y * v y) z (Complex.I • coordBasis n j)).im)
        (stdComplexGaussian n)) := by
  have hu0 : HasSubgaussianBound u :=
    (hu_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hv0 : HasSubgaussianBound v :=
    (hv_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hcoord_prod (j : Fin n) :
      Integrable (fun z ↦ ‖z j‖ * ‖u z * v z‖) (stdComplexGaussian n) :=
    integrable_coord_mul_subgaussian_pair hu_cd.continuous hv_cd.continuous hu0 hv0 j
  have hprod_re_im (j : Fin n) (proj : (Fin n → ℂ) → ℝ) (hproj_c : Continuous proj)
      (hproj_le : ∀ z, |proj z| ≤ ‖z j‖) :
      Integrable (fun z ↦ proj z * (u z * v z).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ proj z * (u z * v z).im) (stdComplexGaussian n) := by
    constructor
    · refine (hcoord_prod j).mono'
        ((hproj_c.mul (Complex.continuous_re.comp
          (hu_cd.continuous.mul hv_cd.continuous))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hproj_le z) (Complex.abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _)
    · refine (hcoord_prod j).mono'
        ((hproj_c.mul (Complex.continuous_im.comp
          (hu_cd.continuous.mul hv_cd.continuous))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hproj_le z) (Complex.abs_im_le_norm _) (abs_nonneg _) (norm_nonneg _)
  have hderiv_dir (w : Fin n → ℂ) :
      Integrable (fun z ↦ (fderiv ℝ (fun y ↦ u y * v y) z w).re) (stdComplexGaussian n) ∧
      Integrable (fun z ↦ (fderiv ℝ (fun y ↦ u y * v y) z w).im) (stdComplexGaussian n) := by
    have hdu_c : Continuous (fun z ↦ fderiv ℝ u z w) :=
      (hu_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdv_c : Continuous (fun z ↦ fderiv ℝ v z w) :=
      (hv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdu_s : HasSubgaussianBound (fun z ↦ fderiv ℝ u z w) :=
      (hasSubgaussianBound_fderiv_apply (k := 0) hu_cd hu_sub w).2 0 le_rfl |>.mono fun _ ↦ by
        rw [norm_iteratedFDeriv_zero]
    have hdv_s : HasSubgaussianBound (fun z ↦ fderiv ℝ v z w) :=
      (hasSubgaussianBound_fderiv_apply (k := 0) hv_cd hv_sub w).2 0 le_rfl |>.mono fun _ ↦ by
        rw [norm_iteratedFDeriv_zero]
    have h1 : Integrable (fun z ↦ fderiv ℝ u z w * v z) (stdComplexGaussian n) :=
      integrable_mul_subgaussian_pair hdu_c hv_cd.continuous hdu_s hv0
    have h2 : Integrable (fun z ↦ u z * fderiv ℝ v z w) (stdComplexGaussian n) :=
      integrable_mul_subgaussian_pair hu_cd.continuous hdv_c hu0 hdv_s
    have heq : (fun z ↦ fderiv ℝ (fun y ↦ u y * v y) z w) =
        fun z ↦ fderiv ℝ u z w * v z + u z * fderiv ℝ v z w := by
      ext z
      have hd := (hu_cd.differentiable one_ne_zero z).hasFDerivAt.mul
        (hv_cd.differentiable one_ne_zero z).hasFDerivAt
      change fderiv ℝ (u * v) z w = _
      rw [hd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hint : Integrable (fun z ↦ fderiv ℝ (fun y ↦ u y * v y) z w) (stdComplexGaussian n) := by
      rw [heq]; exact h1.add h2
    exact ⟨Complex.reCLM.integrable_comp hint, Complex.imCLM.integrable_comp hint⟩
  exact ⟨fun j ↦ hprod_re_im j (fun z ↦ (z j).re) (Complex.continuous_re.comp (continuous_apply j))
      (fun z ↦ Complex.abs_re_le_norm (z j)),
    fun j ↦ hprod_re_im j (fun z ↦ (z j).im) (Complex.continuous_im.comp (continuous_apply j))
      (fun z ↦ Complex.abs_im_le_norm (z j)),
    fun j ↦ hderiv_dir (coordBasis n j),
    fun j ↦ hderiv_dir (Complex.I • coordBasis n j)⟩

theorem integral_wirtingerCoord_sub_conj_coord_mul_subgaussian
    {u v : (Fin n → ℂ) → ℂ}
    (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v)
    (hu_sub : ∀ m ≤ 1, HasSubgaussianBound (iteratedFDeriv ℝ m u))
    (hv_sub : ∀ m ≤ 1, HasSubgaussianBound (iteratedFDeriv ℝ m v)) (j : Fin n) :
    ∫ z, (wirtingerCoord u j z - star (z j) * u z) * v z ∂(stdComplexGaussian n) =
      -∫ z, u z * wirtingerCoord v j z ∂(stdComplexGaussian n) := by
  have hu0 : HasSubgaussianBound u :=
    (hu_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hv0 : HasSubgaussianBound v :=
    (hv_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  obtain ⟨hwu_cd, hwu_sub⟩ := hasSubgaussianBound_wirtingerCoord_of_ck (k := 0) hu_cd hu_sub j
  obtain ⟨hwv_cd, hwv_sub⟩ := hasSubgaussianBound_wirtingerCoord_of_ck (k := 0) hv_cd hv_sub j
  have hwu0 : HasSubgaussianBound (wirtingerCoord u j) :=
    (hwu_sub 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hwv0 : HasSubgaussianBound (wirtingerCoord v j) :=
    (hwv_sub 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hint_uwv : Integrable (fun z ↦ u z * wirtingerCoord v j z) (stdComplexGaussian n) :=
    integrable_mul_subgaussian_pair hu_cd.continuous hwv_cd.continuous hu0 hwv0
  have hint_wuv : Integrable (fun z ↦ wirtingerCoord u j z * v z) (stdComplexGaussian n) :=
    integrable_mul_subgaussian_pair hwu_cd.continuous hv_cd.continuous hwu0 hv0
  have hint_zuv : Integrable (fun z ↦ star (z j) * (u z * v z)) (stdComplexGaussian n) := by
    refine (integrable_coord_mul_subgaussian_pair hu_cd.continuous hv_cd.continuous hu0 hv0 j).mono'
      ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((continuous_star.comp (continuous_apply j)).mul
        (hu_cd.continuous.mul hv_cd.continuous)).aestronglyMeasurable
    · rw [norm_mul, norm_star]
  obtain ⟨h1, h2, h3, h4⟩ := integrable_mul_stein_hypotheses hu_cd hv_cd hu_sub hv_sub
  have hstein :=
    integral_conj_coord_mul_eq_wirtingerCoord_of_integrable (hu_cd.mul hv_cd) h1 h2 h3 h4 j
  have hleib : (fun z ↦ wirtingerCoord (fun w ↦ u w * v w) j z) =
      fun z ↦ u z * wirtingerCoord v j z + wirtingerCoord u j z * v z :=
    funext fun z ↦ wirtingerCoord_mul (hu_cd.differentiable one_ne_zero z)
      (hv_cd.differentiable one_ne_zero z) j
  rw [hleib, integral_add hint_uwv hint_wuv] at hstein
  rw [show (fun z ↦ (wirtingerCoord u j z - star (z j) * u z) * v z) =
      fun z ↦ wirtingerCoord u j z * v z - star (z j) * (u z * v z) by ext z; ring,
    integral_sub hint_wuv hint_zuv, hstein]
  ring

theorem integral_conjWirtingerCoord_sub_coord_mul_subgaussian
    {u v : (Fin n → ℂ) → ℂ}
    (hu_cd : ContDiff ℝ 1 u) (hv_cd : ContDiff ℝ 1 v)
    (hu_sub : ∀ m ≤ 1, HasSubgaussianBound (iteratedFDeriv ℝ m u))
    (hv_sub : ∀ m ≤ 1, HasSubgaussianBound (iteratedFDeriv ℝ m v)) (j : Fin n) :
    ∫ z, (conjWirtingerCoord u j z - z j * u z) * v z ∂(stdComplexGaussian n) =
      -∫ z, u z * conjWirtingerCoord v j z ∂(stdComplexGaussian n) := by
  have hu0 : HasSubgaussianBound u :=
    (hu_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hv0 : HasSubgaussianBound v :=
    (hv_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  obtain ⟨hwu_cd, hwu_sub⟩ := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 0) hu_cd hu_sub j
  obtain ⟨hwv_cd, hwv_sub⟩ := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 0) hv_cd hv_sub j
  have hwu0 : HasSubgaussianBound (conjWirtingerCoord u j) :=
    (hwu_sub 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hwv0 : HasSubgaussianBound (conjWirtingerCoord v j) :=
    (hwv_sub 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hint_uwv : Integrable (fun z ↦ u z * conjWirtingerCoord v j z) (stdComplexGaussian n) :=
    integrable_mul_subgaussian_pair hu_cd.continuous hwv_cd.continuous hu0 hwv0
  have hint_wuv : Integrable (fun z ↦ conjWirtingerCoord u j z * v z) (stdComplexGaussian n) :=
    integrable_mul_subgaussian_pair hwu_cd.continuous hv_cd.continuous hwu0 hv0
  have hint_zuv : Integrable (fun z ↦ z j * (u z * v z)) (stdComplexGaussian n) := by
    refine (integrable_coord_mul_subgaussian_pair hu_cd.continuous hv_cd.continuous hu0 hv0 j).mono'
      ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((continuous_apply j).mul
        (hu_cd.continuous.mul hv_cd.continuous)).aestronglyMeasurable
    · rw [norm_mul]
  obtain ⟨h1, h2, h3, h4⟩ := integrable_mul_stein_hypotheses hu_cd hv_cd hu_sub hv_sub
  have hstein :=
    integral_coord_mul_eq_conjWirtingerCoord_of_integrable (hu_cd.mul hv_cd) h1 h2 h3 h4 j
  have hleib : (fun z ↦ conjWirtingerCoord (fun w ↦ u w * v w) j z) =
      fun z ↦ u z * conjWirtingerCoord v j z + conjWirtingerCoord u j z * v z :=
    funext fun z ↦ conjWirtingerCoord_mul (hu_cd.differentiable one_ne_zero z)
      (hv_cd.differentiable one_ne_zero z) j
  rw [hleib, integral_add hint_uwv hint_wuv] at hstein
  rw [show (fun z ↦ (conjWirtingerCoord u j z - z j * u z) * v z) =
      fun z ↦ conjWirtingerCoord u j z * v z - z j * (u z * v z) by ext z; ring,
    integral_sub hint_wuv hint_zuv, hstein]
  ring

/-- First-order complex Gaussian integration by parts for $L$ under sub-Gaussian derivative
bounds: $\int (L f)(z) g(z)\,d\gamma(z) = -\int (\partial_{\overline{z}} f(z) \cdot
\partial_z g(z))\,d\gamma(z)$. -/
theorem integral_complexL_mul_eq_neg_dotProduct_subgaussian
    {f g : (Fin n → ℂ) → ℂ}
    (hf_cd : ContDiff ℝ 2 f) (hg_cd : ContDiff ℝ 1 g)
    (hf_sub : ∀ m ≤ 2, HasSubgaussianBound (iteratedFDeriv ℝ m f))
    (hg_sub : ∀ m ≤ 1, HasSubgaussianBound (iteratedFDeriv ℝ m g)) :
    ∫ z, complexL f z * g z ∂(stdComplexGaussian n) =
      -∫ z, (conjWirtingerGrad f z ⬝ᵥ wirtingerGrad g z) ∂(stdComplexGaussian n) := by
  have hterm_int (j : Fin n) : Integrable
      (fun z ↦ (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) * g z)
      (stdComplexGaussian n) := by
    have h1 := hasSubgaussianBound_mixedWirtinger_of_ck (k := 0) hf_cd hf_sub j j
    have h2 := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 1) hf_cd hf_sub j
    have hg0 : HasSubgaussianBound g :=
      (hg_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
    have hm_int : Integrable (fun z ↦ mixedWirtinger f j j z * g z) (stdComplexGaussian n) :=
      integrable_mul_subgaussian_pair h1.1.continuous hg_cd.continuous
        ((h1.2 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]) hg0
    have hz_int : Integrable (fun z ↦ star (z j) * (conjWirtingerCoord f j z * g z))
        (stdComplexGaussian n) := by
      refine (integrable_coord_mul_subgaussian_pair h2.1.continuous hg_cd.continuous
        ((h2.2 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]) hg0 j).mono'
        ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ((continuous_star.comp (continuous_apply j)).mul
          (h2.1.continuous.mul hg_cd.continuous)).aestronglyMeasurable
      · rw [norm_mul, norm_star]
    refine (hm_int.sub hz_int).congr (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring)
  have hrhs_int (j : Fin n) : Integrable
      (fun z ↦ conjWirtingerCoord f j z * wirtingerCoord g j z) (stdComplexGaussian n) := by
    have h1 := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 1) hf_cd hf_sub j
    have h2 := hasSubgaussianBound_wirtingerCoord_of_ck (k := 0) hg_cd hg_sub j
    exact integrable_mul_subgaussian_pair h1.1.continuous h2.1.continuous
      ((h1.2 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
      ((h2.2 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
  rw [show (fun z ↦ complexL f z * g z) =
      fun z ↦ ∑ j : Fin n,
        (mixedWirtinger f j j z - star (z j) * conjWirtingerCoord f j z) * g z by
      ext z; rw [complexL_def, Finset.sum_mul],
    integral_finsetSum Finset.univ fun j _ ↦ hterm_int j,
    show (fun z ↦ conjWirtingerGrad f z ⬝ᵥ wirtingerGrad g z) =
      fun z ↦ ∑ j : Fin n, conjWirtingerCoord f j z * wirtingerCoord g j z from rfl,
    integral_finsetSum Finset.univ fun j _ ↦ hrhs_int j, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcj := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 1) hf_cd hf_sub j
  exact integral_wirtingerCoord_sub_conj_coord_mul_subgaussian hcj.1 hg_cd hcj.2 hg_sub j

/-- Adjoint integration by parts between $L$ and $\overline{L}$ under sub-Gaussian derivative
bounds: $\int (L f)(z) g(z)\,d\gamma(z) = \int f(z) (\overline{L} g)(z)\,d\gamma(z)$. -/
theorem integral_complexL_mul_eq_mul_conjComplexL_subgaussian
    {f g : (Fin n → ℂ) → ℂ}
    (hf_cd : ContDiff ℝ 2 f) (hg_cd : ContDiff ℝ 2 g)
    (hf_sub : ∀ m ≤ 2, HasSubgaussianBound (iteratedFDeriv ℝ m f))
    (hg_sub : ∀ m ≤ 2, HasSubgaussianBound (iteratedFDeriv ℝ m g)) :
    ∫ z, complexL f z * g z ∂(stdComplexGaussian n) =
      ∫ z, f z * conjComplexL g z ∂(stdComplexGaussian n) := by
  rw [integral_complexL_mul_eq_neg_dotProduct_subgaussian hf_cd (hg_cd.of_le (by norm_num))
    hf_sub (fun m hm ↦ hg_sub m (by omega))]
  have hf0 : HasSubgaussianBound f :=
    (hf_sub 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]
  have hrhs_int (j : Fin n) : Integrable
      (fun z ↦ conjWirtingerCoord f j z * wirtingerCoord g j z) (stdComplexGaussian n) := by
    have h1 := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 1) hf_cd hf_sub j
    have h2 := hasSubgaussianBound_wirtingerCoord_of_ck (k := 1) hg_cd hg_sub j
    exact integrable_mul_subgaussian_pair h1.1.continuous h2.1.continuous
      ((h1.2 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
      ((h2.2 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
  have hadj_int (j : Fin n) : Integrable
      (fun z ↦ f z * (mixedWirtinger g j j z - z j * wirtingerCoord g j z))
      (stdComplexGaussian n) := by
    have h1 := hasSubgaussianBound_mixedWirtinger_of_ck (k := 0) hg_cd hg_sub j j
    have h2 := hasSubgaussianBound_wirtingerCoord_of_ck (k := 1) hg_cd hg_sub j
    have hm_int : Integrable (fun z ↦ f z * mixedWirtinger g j j z) (stdComplexGaussian n) :=
      integrable_mul_subgaussian_pair hf_cd.continuous h1.1.continuous hf0
        ((h1.2 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
    have hz_int : Integrable (fun z ↦ z j * (f z * wirtingerCoord g j z))
        (stdComplexGaussian n) := by
      refine (integrable_coord_mul_subgaussian_pair hf_cd.continuous h2.1.continuous hf0
        ((h2.2 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero]) j).mono'
        ?_ (ae_of_all _ fun z ↦ ?_)
      · exact ((continuous_apply j).mul (hf_cd.continuous.mul h2.1.continuous)).aestronglyMeasurable
      · rw [norm_mul]
    refine (hm_int.sub hz_int).congr (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring)
  rw [show (fun z ↦ conjWirtingerGrad f z ⬝ᵥ wirtingerGrad g z) =
      fun z ↦ ∑ j : Fin n, conjWirtingerCoord f j z * wirtingerCoord g j z from rfl,
    integral_finsetSum Finset.univ fun j _ ↦ hrhs_int j, ← Finset.sum_neg_distrib,
    show (fun z ↦ f z * conjComplexL g z) =
      fun z ↦ ∑ j : Fin n, f z * (mixedWirtinger g j j z - z j * wirtingerCoord g j z) by
        ext z; rw [conjComplexL_def, Finset.mul_sum],
    integral_finsetSum Finset.univ fun j _ ↦ hadj_int j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwg := hasSubgaussianBound_wirtingerCoord_of_ck (k := 1) hg_cd hg_sub j
  have hibp := integral_conjWirtingerCoord_sub_coord_mul_subgaussian hwg.1
    (hf_cd.of_le (by norm_num)) hwg.2 (fun m hm ↦ hf_sub m (by omega)) j
  have hcomm_g (z : Fin n → ℂ) :
      conjWirtingerCoord (wirtingerCoord g j) j z = mixedWirtinger g j j z :=
    (wirtingerCoord_conjWirtingerCoord_comm (hg_cd.contDiffAt (x := z)) j j).symm
  rw [show (fun z ↦ (conjWirtingerCoord (wirtingerCoord g j) j z -
        z j * wirtingerCoord g j z) * f z) =
      fun z ↦ f z * (mixedWirtinger g j j z - z j * wirtingerCoord g j z) by
      ext z; rw [hcomm_g z]; ring,
    show (fun z ↦ wirtingerCoord g j z * conjWirtingerCoord f j z) =
      fun z ↦ conjWirtingerCoord f j z * wirtingerCoord g j z by ext z; ring] at hibp
  exact hibp.symm

/-- Second-order complex Gaussian integration by parts in trace form under sub-Gaussian derivative
bounds: for smooth circular-symmetric $f$ and smooth $g$,
$\int (L^2 f)(z) g(z)\,d\gamma(z) = \int \mathrm{Tr}(D^2_{\mathbb{C}} f(z) D^2_{\mathbb{C}} g(z))\,
d\gamma(z)$. -/
theorem integral_complexL_sq_mul_eq_integral_trace_subgaussian {f g : (Fin n → ℂ) → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hg_smooth : ContDiff ℝ ∞ g)
    (hf_circ : IsCircularSymmetric f)
    (hf_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k f))
    (hg_sub : ∀ k : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ k g)) :
    ∫ z, complexL (complexL (fun w ↦ (f w : ℂ))) z * (g z : ℂ) ∂(stdComplexGaussian n) =
      ∫ z, (complexHessian f z * complexHessian g z).trace ∂(stdComplexGaussian n) := by
  let fC : (Fin n → ℂ) → ℂ := fun w ↦ (f w : ℂ)
  let gC : (Fin n → ℂ) → ℂ := fun w ↦ (g w : ℂ)
  have hfC_cd : ContDiff ℝ 4 fC := Complex.ofRealCLM.contDiff.comp (hf_smooth.of_le (by simp))
  have hgC_cd : ContDiff ℝ 2 gC := Complex.ofRealCLM.contDiff.comp (hg_smooth.of_le (by simp))
  have hfC_circ : IsCircularSymmetric fC := fun θ hθ w ↦ congrArg Complex.ofReal (hf_circ θ hθ w)
  have hcomp_ofReal (h : (Fin n → ℂ) → ℝ) (hh : ContDiff ℝ ∞ h)
      (hh_sub : ∀ m : ℕ, HasSubgaussianBound (iteratedFDeriv ℝ m h)) (m : ℕ) :
      HasSubgaussianBound (iteratedFDeriv ℝ m (fun w ↦ (h w : ℂ))) := by
    obtain ⟨C, c, hC, hc0, hc, hbd⟩ := hh_sub m
    refine ⟨‖Complex.ofRealCLM‖ * C, c, by positivity, hc0, hc, fun z ↦ ?_⟩
    calc ‖iteratedFDeriv ℝ m (Complex.ofRealCLM ∘ h) z‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ m h z‖ :=
          Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hh.contDiffAt (x := z)) (by simp)
      _ ≤ ‖Complex.ofRealCLM‖ * (C * Real.exp (c * ∑ j, ‖z j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbd z) (norm_nonneg _)
      _ = _ := by ring
  have hfC_sub : ∀ m ≤ 4, HasSubgaussianBound (iteratedFDeriv ℝ m fC) :=
    fun m _ ↦ hcomp_ofReal f hf_smooth hf_sub m
  have hgC_sub : ∀ m ≤ 2, HasSubgaussianBound (iteratedFDeriv ℝ m gC) :=
    fun m _ ↦ hcomp_ofReal g hg_smooth hg_sub m
  obtain ⟨hLf_cd, hLf_sub⟩ := hasSubgaussianBound_complexL_of_ck (k := 2) hfC_cd hfC_sub
  rw [complexL_sq_eq_conjComplexL_complexL_of_isCircularSymmetric hfC_cd hfC_circ]
  have hstep1 : ∫ z, conjComplexL (complexL fC) z * gC z ∂(stdComplexGaussian n) =
      ∫ z, complexL gC z * complexL fC z ∂(stdComplexGaussian n) :=
    (integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)).trans
      (integral_complexL_mul_eq_mul_conjComplexL_subgaussian hgC_cd hLf_cd hgC_sub hLf_sub).symm
  rw [hstep1, integral_complexL_mul_eq_neg_dotProduct_subgaussian hgC_cd
    (hLf_cd.of_le (by norm_num)) hgC_sub (fun m hm ↦ hLf_sub m (by omega))]
  have hjk_int (j k : Fin n) : Integrable
      (fun z ↦ mixedWirtinger fC j k z * mixedWirtinger gC k j z) (stdComplexGaussian n) := by
    have h1 := hasSubgaussianBound_mixedWirtinger_of_ck (k := 0) (hfC_cd.of_le (by norm_num))
      (fun m hm ↦ hfC_sub m (by omega)) j k
    have h2 := hasSubgaussianBound_mixedWirtinger_of_ck (k := 0) hgC_cd hgC_sub k j
    exact integrable_mul_subgaussian_pair h1.1.continuous h2.1.continuous
      ((h1.2 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
      ((h2.2 0 le_rfl).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
  have hsum_int (j : Fin n) : Integrable
      (fun z ↦ conjWirtingerCoord gC j z * wirtingerCoord (complexL fC) j z)
      (stdComplexGaussian n) := by
    have h1 := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 1) hgC_cd hgC_sub j
    have h2 := hasSubgaussianBound_wirtingerCoord_of_ck (k := 1) hLf_cd hLf_sub j
    exact integrable_mul_subgaussian_pair h1.1.continuous h2.1.continuous
      ((h1.2 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
      ((h2.2 0 (Nat.zero_le _)).mono fun _ ↦ by rw [norm_iteratedFDeriv_zero])
  rw [show (fun z ↦ conjWirtingerGrad gC z ⬝ᵥ wirtingerGrad (complexL fC) z) =
      fun z ↦ ∑ j : Fin n, conjWirtingerCoord gC j z * wirtingerCoord (complexL fC) j z from rfl,
    integral_finsetSum Finset.univ fun j _ ↦ hsum_int j, ← Finset.sum_neg_distrib]
  have hsum_step : ∑ j : Fin n,
        (-∫ z, conjWirtingerCoord gC j z * wirtingerCoord (complexL fC) j z
          ∂(stdComplexGaussian n)) =
      ∑ j : Fin n, ∑ k : Fin n,
        ∫ z, mixedWirtinger fC j k z * mixedWirtinger gC k j z ∂(stdComplexGaussian n) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwf := hasSubgaussianBound_wirtingerCoord_of_ck (k := 2) (hfC_cd.of_le (by norm_num))
      (fun m hm ↦ hfC_sub m (by omega)) j
    have hcg := hasSubgaussianBound_conjWirtingerCoord_of_ck (k := 1) hgC_cd hgC_sub j
    rw [integral_congr_ae (ae_of_all _ fun z ↦ by
        rw [wirtingerCoord_complexL_comm (hfC_cd.of_le (by norm_num)) j z, mul_comm]),
      integral_complexL_mul_eq_neg_dotProduct_subgaussian hwf.1 hcg.1 hwf.2 hcg.2, neg_neg]
    have hk_eq : (fun z ↦ conjWirtingerGrad (wirtingerCoord fC j) z ⬝ᵥ
          wirtingerGrad (conjWirtingerCoord gC j) z) =
        fun z ↦ ∑ k : Fin n, mixedWirtinger fC j k z * mixedWirtinger gC k j z := by
      ext z
      simp only [dotProduct, conjWirtingerGrad_apply, wirtingerGrad_apply, mixedWirtinger_def]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← wirtingerCoord_conjWirtingerCoord_comm
          ((hfC_cd.of_le (by norm_num)).contDiffAt (x := z)) j k]
    rw [hk_eq, integral_finsetSum Finset.univ fun k _ ↦ hjk_int j k]
  rw [hsum_step]
  have hsum_combine :
      ∑ j : Fin n, ∑ k : Fin n,
        ∫ z, mixedWirtinger fC j k z * mixedWirtinger gC k j z ∂(stdComplexGaussian n) =
      ∫ z, ∑ j : Fin n, ∑ k : Fin n, mixedWirtinger fC j k z * mixedWirtinger gC k j z
        ∂(stdComplexGaussian n) := by
    trans ∑ j : Fin n,
      ∫ z, ∑ k : Fin n, mixedWirtinger fC j k z * mixedWirtinger gC k j z ∂(stdComplexGaussian n)
    · exact Finset.sum_congr rfl fun j _ ↦
        (integral_finsetSum Finset.univ fun k _ ↦ hjk_int j k).symm
    · exact (integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hjk_int j k).symm
  rw [hsum_combine]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  exact sum_mul_eq_trace_mul (complexHessian f z) (complexHessian g z)

end ComplexSubgaussianIBP

end Papers.arxiv_2304_12970

end
