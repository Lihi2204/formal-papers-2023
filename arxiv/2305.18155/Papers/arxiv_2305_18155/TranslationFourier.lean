module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Spatial Translation Fourier Identity for `arXiv:2305.18155v2` (Sec. 5)

Formalization of the spatial translation-invariance Fourier delta-function identity used in
Section 5 (`sec:cov-2point`) of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Physics-convention Fourier transforms `physFourier` and `physFourierTest`.
2. Change-of-variables reduction `spatialTranslation_changeVar`.
3. Distributional Fourier delta identity `spatialTranslation_fourier_delta`.

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open MeasureTheory Set Complex
open scoped Topology FourierTransform RealInnerProductSpace

section SpatialTranslationFourier

private abbrev snocL2 {m : ℕ} (q' : Fin m → ℝ) (w : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) q' w)
private abbrev cisNeg (r : ℝ) : ℂ := exp (-I * (r : ℂ))
private lemma norm_cisNeg (r : ℝ) : ‖cisNeg r‖ = 1 := by
  rw [show cisNeg r = exp (((-r : ℝ) : ℂ) * I) by dsimp [cisNeg]; congr 1; push_cast; ring]
  exact norm_exp_ofReal_mul_I (-r)
private lemma cont_cisNeg {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous fun a => cisNeg (f a) :=
  continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp hf))

/-- Physics-convention Fourier transform on $m = n - 1$ difference coordinates. -/
def physFourier (m : ℕ) (F : (Fin m → ℝ) → ℂ) (q' : Fin m → ℝ) : ℂ :=
  ∫ η : Fin m → ℝ, Complex.exp (-Complex.I * ((∑ i, η i * q' i : ℝ) : ℂ)) * F η
theorem physFourier_def (m : ℕ) (F : (Fin m → ℝ) → ℂ) (q' : Fin m → ℝ) :
    physFourier m F q' = ∫ η : Fin m → ℝ,
      Complex.exp (-Complex.I * ((∑ i, η i * q' i : ℝ) : ℂ)) * F η := by rfl

/-- Physics-convention Fourier transform of an $n$-point Schwartz momentum test function
$\varphi \in \mathcal{S}(\mathbb{R}^{m+1}, \mathbb{C})$. -/
def physFourierTest (m : ℕ) (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ)
    (x : Fin (m + 1) → ℝ) : ℂ :=
  ∫ q : EuclideanSpace ℝ (Fin (m + 1)),
    Complex.exp (-Complex.I * ((∑ i, x i * q i : ℝ) : ℂ)) * φ q
theorem physFourierTest_def (m : ℕ) (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ)
    (x : Fin (m + 1) → ℝ) :
    physFourierTest m φ x = ∫ q : EuclideanSpace ℝ (Fin (m + 1)),
      Complex.exp (-Complex.I * ((∑ i, x i * q i : ℝ) : ℂ)) * φ q := by rfl

private lemma physFourierTest_eq_fourier (m : ℕ)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) (x : Fin (m + 1) → ℝ) :
    physFourierTest m φ x = (𝓕 φ) ((2 * Real.pi)⁻¹ • WithLp.toLp 2 x) := by
  rw [physFourierTest_def, SchwartzMap.fourier_coe, Real.fourier_eq']; congr 1 with q
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  rw [show -I * ((∑ i : Fin (m + 1), x i * q i : ℝ) : ℂ) = ((-2 * Real.pi * ∑ i : Fin (m + 1),
      (2 * Real.pi)⁻¹ * x i * q i : ℝ) : ℂ) * I by
    push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]]

private lemma integrable_physFourierTest_bound (m : ℕ)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) : ∃ C : ℝ, 0 < C ∧
      ∀ x : Fin (m + 1) → ℝ, ‖physFourierTest m φ x‖ ≤ C * (1 + (x (Fin.last m)) ^ 2)⁻¹ := by
  obtain ⟨C₀, _, h0⟩ := (𝓕 φ).decay 0 0; obtain ⟨C₂, _, h2⟩ := (𝓕 φ).decay 2 0
  refine ⟨2 * max C₀ ((2 * Real.pi) ^ 2 * C₂), by positivity, fun x => ?_⟩
  rw [physFourierTest_eq_fourier]; set y := (2 * Real.pi)⁻¹ • WithLp.toLp 2 x
  have hsq := pow_le_pow_left₀ (by positivity) (by
    simpa [y, PiLp.smul_apply, abs_mul, abs_inv, abs_of_pos Real.pi_pos, div_eq_inv_mul] using
      PiLp.norm_apply_le y (Fin.last m) : |x (Fin.last m)| / (2 * Real.pi) ≤ ‖y‖) 2
  rw [div_pow, sq_abs, div_le_iff₀ (by positivity)] at hsq
  rw [le_mul_inv_iff₀ (by positivity), mul_one_add]
  linarith [show ‖(𝓕 φ) y‖ ≤ C₀ by simpa using h0 y,
    show ‖(𝓕 φ) y‖ * (x (Fin.last m)) ^ 2 ≤ (2 * Real.pi) ^ 2 * C₂ by
      nlinarith [norm_nonneg ((𝓕 φ) y), show ‖y‖ ^ 2 * ‖(𝓕 φ) y‖ ≤ C₂ by simpa using h2 y],
    le_max_left C₀ ((2 * Real.pi) ^ 2 * C₂), le_max_right C₀ ((2 * Real.pi) ^ 2 * C₂)]

private lemma sum_snoc_mul_eq (m : ℕ) (η : Fin m → ℝ) (xₙ : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ j : Fin (m + 1), Fin.snoc (α := fun _ => ℝ) (fun i => η i + xₙ) xₙ j * q j =
      ∑ i : Fin m, η i * q i.castSucc + xₙ * ∑ j : Fin (m + 1), q j := by
  simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, add_mul,
    Finset.sum_add_distrib]
  rw [← Finset.mul_sum]; ring

private def shiftLastCLE (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q =>
        snocL2 (fun i => q i.castSucc) (q (Fin.last m) - ∑ i : Fin m, q i.castSucc)
      invFun := fun z =>
        snocL2 (fun i => z i.castSucc) (z (Fin.last m) + ∑ i : Fin m, z i.castSucc)
      map_add' := fun _ _ => by
        ext j; exact Fin.lastCases (by simp [Finset.sum_add_distrib]; ring) (fun _ => by simp) j
      map_smul' := fun _ _ => by
        ext j; exact Fin.lastCases (by simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring)
          (fun _ => by simp) j
      left_inv := fun _ => by ext j; exact Fin.lastCases (by simp) (fun _ => by simp) j
      right_inv := fun _ => by ext j; exact Fin.lastCases (by simp) (fun _ => by simp) j }

private lemma shiftLastCLE_snoc (m : ℕ) (q' : Fin m → ℝ) (w : ℝ) :
    shiftLastCLE m (snocL2 q' w) = snocL2 q' (w - ∑ i : Fin m, q' i) := by
  ext j; exact Fin.lastCases (by simp [shiftLastCLE]) (fun _ => by simp [shiftLastCLE]) j

private lemma schwartz_snoc_bound (m : ℕ)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) : ∃ C : ℝ, 0 < C ∧ ∀ (q' : Fin m → ℝ)
      (w : ℝ), ‖ψ (snocL2 q' w)‖ ≤ C * (1 + ‖WithLp.toLp 2 q'‖) ^ (-((m : ℝ) + 1)) := by
  obtain ⟨C₀, _, h0⟩ := ψ.decay 0 0; obtain ⟨C₁, _, h1⟩ := ψ.decay (m + 1) 0
  refine ⟨(2 : ℝ) ^ (m + 1) * max C₀ C₁, by positivity, fun q' w => ?_⟩; set z := snocL2 q' w
  have hq : ‖WithLp.toLp 2 q'‖ ≤ ‖z‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) (by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, snocL2, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, le_add_iff_nonneg_right, z]
    exact sq_nonneg w)
  have hp : (1 + ‖WithLp.toLp 2 q'‖) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * max 1 ‖z‖ ^ (m + 1) := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity)
      (by linarith [le_max_left 1 ‖z‖, le_max_right 1 ‖z‖] :
        1 + ‖WithLp.toLp 2 q'‖ ≤ 2 * max 1 ‖z‖) (m + 1)
  have hm : max 1 ‖z‖ ^ (m + 1) * ‖ψ z‖ ≤ max C₀ C₁ := by
    rcases le_total 1 ‖z‖ with h | h
    · rw [max_eq_right h]; exact (by simpa using h1 z : _ ≤ C₁).trans (le_max_right _ _)
    · rw [max_eq_left h, one_pow, one_mul]
      exact (by simpa using h0 z : _ ≤ C₀).trans (le_max_left _ _)
  rw [Real.rpow_neg (by positivity), le_mul_inv_iff₀ (by positivity),
    show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))

private lemma cont_snoc {m : ℕ} {α : Type*} [TopologicalSpace α] {f : α → Fin m → ℝ}
    {g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => Fin.snoc (α := fun _ => ℝ) (f a) (g a) :=
  continuous_pi fun j => Fin.lastCases (by simpa using hg)
    (fun i => by simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp hf) j

private lemma cont_schwartz_snoc {m : ℕ} {α : Type*} [TopologicalSpace α]
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) {f : α → Fin m → ℝ} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => ψ (snocL2 (f a) (g a)) :=
  ψ.continuous.comp ((PiLp.continuous_toLp 2 _).comp (cont_snoc hf hg))

private lemma piFinSuccAbove_last_symm_eq (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm p =
      Fin.snoc (α := fun _ => ℝ) p.2 p.1 := by
  ext j; exact Fin.lastCases (by simp [MeasurableEquiv.piFinSuccAbove])
    (fun _ => by simp [MeasurableEquiv.piFinSuccAbove]) j

private lemma snoc_toLp_mp (m : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => snocL2 p.2 p.1) volume volume := by
  rw [show (fun p : ℝ × (Fin m → ℝ) => snocL2 p.2 p.1) = (MeasurableEquiv.toLp 2 (Fin (m + 1) →
      ℝ)) ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm from
    funext fun _ => by dsimp only [Function.comp_apply]; rw [piFinSuccAbove_last_symm_eq]; rfl]
  exact (PiLp.volume_preserving_toLp (ι := Fin (m + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm

private def shearLastEquiv (m : ℕ) : (ℝ × (Fin m → ℝ)) ≃ᵐ (ℝ × (Fin m → ℝ)) where
  toFun p := (p.1, p.2 - fun _ => p.1); invFun q := (q.1, q.2 + fun _ => q.1)
  left_inv _ := Prod.ext rfl (by ext; simp); right_inv _ := Prod.ext rfl (by ext; simp)
  measurable_toFun :=
    measurable_fst.prodMk (measurable_snd.sub (measurable_pi_iff.mpr fun _ => measurable_fst))
  measurable_invFun :=
    measurable_fst.prodMk (measurable_snd.add (measurable_pi_iff.mpr fun _ => measurable_fst))

private lemma shearLast_mp (m : ℕ) : MeasurePreserving (shearLastEquiv m) volume volume := by
  refine ⟨(shearLastEquiv m).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (shearLastEquiv m).measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply ((shearLastEquiv m).measurable hs), Measure.prod_apply hs]
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun xₙ =>
    (measurePreserving_sub_right (volume : Measure (Fin m → ℝ)) (fun _ => xₙ)).measure_preimage
      (measurable_prodMk_left hs).nullMeasurableSet)

private lemma continuous_physFourierTest (m : ℕ)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) : Continuous (physFourierTest m φ) := by
  rw [funext (physFourierTest_eq_fourier m φ)]
  exact (𝓕 φ).continuous.comp ((continuous_const_smul _).comp (PiLp.continuous_toLp 2 _))

private lemma integrable_exp_schwartz_snoc (m : ℕ)
    (ψ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) {phase : ℝ × (Fin m → ℝ) → ℝ}
    (hph : Continuous phase) :
    Integrable (fun p : ℝ × (Fin m → ℝ) => cisNeg (phase p) * ψ (snocL2 p.2 p.1)) volume :=
  Integrable.mono' ((snoc_toLp_mp m).integrable_comp_of_integrable ψ.integrable.norm)
    (((cont_cisNeg hph).mul
      (cont_schwartz_snoc ψ continuous_snd continuous_fst)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => by simp [norm_cisNeg])

/-- Change-of-variables identity for spatial translation-invariant kernels
$F(x_1 - x_n, \dots, x_{n-1} - x_n)$ paired against `physFourierTest`. -/
theorem spatialTranslation_changeVar (m : ℕ) {F : (Fin m → ℝ) → ℂ} (hF : Integrable F)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) :
    (∫ x : Fin (m + 1) → ℝ,
        F (fun i => x i.castSucc - x (Fin.last m)) * physFourierTest m φ x) =
      ∫ η : Fin m → ℝ, F η * ∫ xₙ : ℝ, ∫ q : EuclideanSpace ℝ (Fin (m + 1)),
        Complex.exp (-Complex.I *
          ((∑ i : Fin m, η i * q i.castSucc + xₙ * ∑ j : Fin (m + 1), q j : ℝ) : ℂ)) * φ q := by
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
    (Fin.last m)).symm.integral_comp']; simp_rw [piFinSuccAbove_last_symm_eq]
  let G : ℝ × (Fin m → ℝ) → ℂ := fun q =>
    F q.2 * physFourierTest m φ (Fin.snoc (α := fun _ => ℝ) (fun i => q.2 i + q.1) q.1)
  rw [show (fun p : ℝ × (Fin m → ℝ) => F (fun i => Fin.snoc (α := fun _ => ℝ) p.2 p.1
        i.castSucc - Fin.snoc (α := fun _ => ℝ) p.2 p.1 (Fin.last m)) *
      physFourierTest m φ (Fin.snoc (α := fun _ => ℝ) p.2 p.1)) =
      fun p => G (shearLastEquiv m p) from funext fun p => by
        dsimp only [G, shearLastEquiv, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply, sub_add_cancel]; rfl,
    (shearLast_mp m).integral_comp', Measure.volume_eq_prod]
  obtain ⟨C, _, hbd⟩ := integrable_physFourierTest_bound m φ
  rw [integral_prod_symm _ (by
    rw [← Measure.volume_eq_prod]
    exact Integrable.mono' ((integrable_inv_one_add_sq.const_mul C).mul_prod hF.norm)
      ((hF.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        ((continuous_physFourierTest m φ).comp (cont_snoc (continuous_pi fun i =>
          ((continuous_apply i).comp continuous_snd).add continuous_fst)
          continuous_fst)).aestronglyMeasurable) (Filter.Eventually.of_forall fun q => by
        rw [norm_mul, mul_comm (C * (1 + q.1 ^ 2)⁻¹)]; gcongr
        simpa using hbd (Fin.snoc (fun i => q.2 i + q.1) q.1)))]
  congr 1 with η; dsimp only [G]; rw [integral_const_mul]; congr 2 with xₙ
  rw [physFourierTest_def]; congr 1 with q; rw [sum_snoc_mul_eq]

private lemma shiftedSchwartz_fourier_eq (m : ℕ)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) (η : Fin m → ℝ) (xₙ : ℝ) :
    let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shiftLastCLE m) φ
    let Ψ : ℝ → ℂ := fun w => ∫ q' : Fin m → ℝ, cisNeg (∑ i, η i * q' i) * ψ (snocL2 q' w)
    (𝓕 Ψ) ((2 * Real.pi)⁻¹ * xₙ) = ∫ q : EuclideanSpace ℝ (Fin (m + 1)),
      cisNeg (∑ i : Fin m, η i * q i.castSucc + xₙ * ∑ j : Fin (m + 1), q j) * φ q := by
  intro ψ Ψ; rw [Real.fourier_eq']
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp_rw [show ∀ w : ℝ, exp (((-2 * Real.pi * ⟪w, (2 * Real.pi)⁻¹ * xₙ⟫ : ℝ) : ℂ) * I) • Ψ w =
      ∫ q' : Fin m → ℝ, cisNeg (∑ i, η i * q' i + xₙ * w) * φ (snocL2 q' (w - ∑ i, q' i)) from
    fun w => by
      rw [show exp (((-2 * Real.pi * ⟪w, (2 * Real.pi)⁻¹ * xₙ⟫ : ℝ) : ℂ) * I) • Ψ w =
          exp (((-2 * Real.pi * (w * ((2 * Real.pi)⁻¹ * xₙ)) : ℝ) : ℂ) * I) * Ψ w by
          rw [smul_eq_mul]; congr 2; push_cast; simp [RCLike.inner_apply]; ring,
        ← integral_const_mul]; congr 1 with q'; rw [← mul_assoc, ← exp_add]; congr 1
      · congr 2; push_cast; field_simp [hpi]; ring
      · exact shiftLastCLE_snoc m q' w ▸ rfl]
  have hint_w : Integrable (fun p : (Fin m → ℝ) × ℝ => cisNeg (∑ i : Fin m, η i * p.1 i +
      xₙ * p.2) * φ (snocL2 p.1 (p.2 - ∑ i : Fin m, p.1 i))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap.integrable_comp_of_integrable
      (integrable_exp_schwartz_snoc m ψ (phase := fun p : ℝ × (Fin m → ℝ) =>
        ∑ i, η i * p.2 i + xₙ * p.1) (by fun_prop))).congr
      (Filter.Eventually.of_forall fun p => by
        dsimp only [Function.comp_apply, Prod.swap]; congr 1
        exact shiftLastCLE_snoc m p.1 p.2 ▸ rfl)
  rw [← integral_prod_symm _ hint_w]; symm
  rw [← (PiLp.volume_preserving_toLp (ι := Fin (m + 1))).integral_comp
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding,
    ← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
      (Fin.last m)).symm.integral_comp']
  simp_rw [piFinSuccAbove_last_symm_eq, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  change (∫ p : ℝ × (Fin m → ℝ), cisNeg (∑ i, η i * p.2 i + xₙ * (∑ i, p.2 i + p.1)) *
    φ (snocL2 p.2 p.1)) = _
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]; exact integrable_exp_schwartz_snoc m φ (by fun_prop)),
    integral_prod _ hint_w]
  congr 1 with q'; rw [← integral_sub_right_eq_self _ (∑ i : Fin m, q' i)]
  congr 1 with w; congr 2; ring_nf

/-- Spatial translation delta-function identity in Fourier space: for
$F \in L^1(\mathbb{R}^{n-1})$ and Schwartz $\varphi \in \mathcal{S}(\mathbb{R}^n, \mathbb{C})$
($n = m + 1$). -/
theorem spatialTranslation_fourier_delta (m : ℕ) {F : (Fin m → ℝ) → ℂ} (hF : Integrable F)
    (φ : SchwartzMap (EuclideanSpace ℝ (Fin (m + 1))) ℂ) :
    (∫ x : Fin (m + 1) → ℝ,
        F (fun i => x i.castSucc - x (Fin.last m)) * physFourierTest m φ x) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∫ q' : Fin m → ℝ,
          φ (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) q' (-∑ i : Fin m, q' i))) *
            physFourier m F q' := by
  rw [spatialTranslation_changeVar m hF φ]
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shiftLastCLE m) φ
  obtain ⟨C₀, _, hψbd⟩ := schwartz_snoc_bound m ψ
  obtain ⟨C₁, _, hφbd⟩ := integrable_physFourierTest_bound m φ
  have hint_q_bd : Integrable (fun q' : Fin m → ℝ =>
      C₀ * (1 + ‖WithLp.toLp 2 q'‖) ^ (-((m : ℝ) + 1))) :=
    ((PiLp.volume_preserving_toLp (ι := Fin m)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding).mpr
      ((integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C₀)
  have hinner_eval : ∀ η : Fin m → ℝ, (∫ xₙ : ℝ, ∫ q : EuclideanSpace ℝ (Fin (m + 1)),
        cisNeg (∑ i : Fin m, η i * q i.castSucc + xₙ * ∑ j : Fin (m + 1), q j) * φ q) =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ q' : Fin m → ℝ, cisNeg (∑ i, η i * q' i) * ψ (snocL2 q' 0) :=
    fun η => by
      let Ψ : ℝ → ℂ := fun w => ∫ q' : Fin m → ℝ, cisNeg (∑ i, η i * q' i) * ψ (snocL2 q' w)
      simp_rw [fun xₙ => (shiftedSchwartz_fourier_eq m φ η xₙ).symm]
      rw [Measure.integral_comp_mul_left (𝓕 Ψ) (2 * Real.pi)⁻¹, inv_inv,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), real_smul]; congr 1
      have heq_f : ∀ ξ : ℝ, (𝓕 Ψ) ξ = physFourierTest m φ (Fin.snoc (α := fun _ => ℝ)
          (fun i => η i + 2 * Real.pi * ξ) (2 * Real.pi * ξ)) := fun ξ => by
        have h := shiftedSchwartz_fourier_eq m φ η (2 * Real.pi * ξ)
        rw [show (2 * Real.pi)⁻¹ * (2 * Real.pi * ξ) = ξ by field_simp [Real.pi_ne_zero]] at h
        rw [h, physFourierTest_def]; congr 1 with q; rw [sum_snoc_mul_eq]
      have hcontΨ : Continuous (𝓕 Ψ) := by
        rw [funext heq_f]; exact (continuous_physFourierTest m φ).comp (cont_snoc
          (continuous_pi fun _ => continuous_const.add (continuous_const.mul continuous_id))
          (continuous_const.mul continuous_id))
      have hΨcont : Continuous Ψ := continuous_of_dominated
        (F := fun w q' => cisNeg (∑ i, η i * q' i) * ψ (snocL2 q' w))
        (fun w => ((cont_cisNeg (by fun_prop)).mul
          (cont_schwartz_snoc ψ continuous_id continuous_const)).aestronglyMeasurable)
        (fun w => Filter.Eventually.of_forall fun q' => by
          rw [norm_mul, norm_cisNeg, one_mul]; exact hψbd q' w) hint_q_bd
        (Filter.Eventually.of_forall fun q' =>
          continuous_const.mul (cont_schwartz_snoc ψ continuous_const continuous_id))
      simpa [Real.fourierInv_eq, Ψ] using
        ((integrable_exp_schwartz_snoc m ψ (phase := fun p : ℝ × (Fin m → ℝ) =>
          ∑ i, η i * p.2 i) (by fun_prop)).integral_prod_left).fourierInv_fourier_eq
          (Integrable.mono' ((integrable_inv_one_add_sq.comp_mul_left'
            (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul C₁) hcontΨ.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ => by
              rw [heq_f]
              simpa using hφbd (Fin.snoc (fun i => η i + 2 * Real.pi * ξ) (2 * Real.pi * ξ))))
          (hΨcont.continuousAt (x := 0))
  have hψ0 : ∀ q' : Fin m → ℝ, ψ (snocL2 q' 0) = φ (snocL2 q' (-∑ i : Fin m, q' i)) :=
    fun _ => by change φ (shiftLastCLE m (snocL2 _ 0)) = _; rw [shiftLastCLE_snoc]; simp
  simp_rw [hinner_eval, hψ0, fun η => mul_left_comm (F η) (((2 * Real.pi : ℝ) : ℂ))]
  rw [integral_const_mul]; congr 1; simp_rw [← integral_const_mul]
  have hswap : Integrable (Function.uncurry fun η q' : Fin m → ℝ =>
      F η * (cisNeg (∑ i, η i * q' i) * φ (snocL2 q' (-∑ i, q' i)))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact Integrable.mono' (hF.norm.mul_prod hint_q_bd)
      ((hF.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        ((cont_cisNeg (f := fun p : (Fin m → ℝ) × (Fin m → ℝ) => ∑ i, p.1 i * p.2 i)
          (by fun_prop)).mul (cont_schwartz_snoc φ continuous_snd (continuous_neg.comp
            (continuous_finsetSum _ fun i _ =>
              (continuous_apply i).comp continuous_snd)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => by
        dsimp only [Function.uncurry]; rw [norm_mul, norm_mul, norm_cisNeg, one_mul]
        gcongr; rw [← hψ0 p.2]; exact hψbd p.2 0)
  rw [integral_integral_swap hswap]; congr 1 with q'
  rw [physFourier_def, ← integral_const_mul]; congr 1 with η; ring

end SpatialTranslationFourier

end Papers.arxiv_2305_18155

end
