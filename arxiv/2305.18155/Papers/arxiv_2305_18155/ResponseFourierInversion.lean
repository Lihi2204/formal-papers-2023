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

public import Papers.arxiv_2305_18155.ScalingLimitsResponse
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Direct-Space Response Fourier Inversions & Eq. (22) Repair (`arXiv:2305.18155v1`, Sec. 3.1)

Formalization of the direct-space Schwartz Fourier inversions and Case-1 erratum from Section 3
(`sec:reponse-corr`) of Henkel and Stoimenov, *Dynamical symmetries in the non-equilibrium dynamics
of the directed spherical model* (`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Direct-space Schwartz pairing and coordinate-rescaling Jacobian for `mcRespFourier` (`eq. (20)`).
2. Transverse Gaussian integral and full Schwartz pairing for `msRespFourier` (`eq. (22)`).
3. Case-1 erratum in eq. (22) (L492) proving the printed prefactor $\pi^{1/2}/v$ should be
   $2\pi/v$.

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology FourierTransform RealInnerProductSpace SchwartzMap

section ResponseSchwartzInversion

/-- Direct-space Schwartz pairing of the meta-conformal response `mcRespFourier` (`eq. (20)`). -/
theorem mcRespFourier_schwartz_pairing {d : ℕ} [NeZero d] (v digamma t s : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ((2 * Real.pi : ℝ)⁻¹ ^ d : ℂ) * ∫ q : EuclideanSpace ℝ (Fin d),
        mcRespFourier v digamma t s (q 0) *
          (∫ r : EuclideanSpace ℝ (Fin d), Complex.exp (Complex.I * (⟪r, q⟫ : ℂ)) * φ r) =
      (((s / t) ^ (digamma / 2) : ℝ) : ℂ) *
        φ (WithLp.toLp 2 (preferredBias d (2 * v * (t - s)))) := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (preferredBias d (2 * v * (t - s)))
  have hwq : ∀ q : EuclideanSpace ℝ (Fin d), ⟪w, q⟫ = 2 * v * (t - s) * q 0 := fun q => by
    rw [PiLp.inner_apply, Finset.sum_eq_single 0]
    · simp only [w, RCLike.inner_apply, conj_trivial, preferredBias_apply, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, ↓reduceIte]; ring
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      simp [w, hb0]
    · intro h; exact False.elim (h (Finset.mem_univ 0))
  have hinner : ∀ q : EuclideanSpace ℝ (Fin d),
      (∫ r : EuclideanSpace ℝ (Fin d), Complex.exp (Complex.I * (⟪r, q⟫ : ℂ)) * φ r) =
        (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ((2 * Real.pi)⁻¹ • q) := fun q => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only; rw [real_inner_smul_right, smul_eq_mul]
    congr 2; push_cast; field_simp [Real.pi_ne_zero]
  simp_rw [hinner]
  have hmc : ∀ q : EuclideanSpace ℝ (Fin d),
      mcRespFourier v digamma t s (q 0) =
        (((s / t) ^ (digamma / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪w, q⟫ : ℂ)) := fun q => by
    rw [mcRespFourier_def, hwq q, mul_comm]; congr 2; push_cast; ring
  simp_rw [hmc, mul_assoc, integral_const_mul]
  rw [mul_left_comm]
  congr 1
  have hcomp := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun q : EuclideanSpace ℝ (Fin d) => Complex.exp (-Complex.I * (⟪w, q⟫ : ℂ)) *
      (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ((2 * Real.pi)⁻¹ • q))
    (2 * Real.pi) (hR := by positivity)
  rw [finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv] at hcomp
  have hinv_eq : ∀ ξ : EuclideanSpace ℝ (Fin d), ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ)) = ξ :=
    fun ξ => by rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  simp_rw [hinv_eq] at hcomp
  rw [show ((2 * Real.pi : ℝ)⁻¹ ^ d : ℂ) = (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ by
      rw [Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, ← Complex.ofReal_pow],
    ← hcomp]
  have hinv : (𝓕 (𝓕⁻ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)) w = φ w := by
    rw [FourierTransform.fourier_fourierInv_eq]
  have hw_eq : WithLp.toLp 2 (preferredBias d (2 * (v * (t - s)))) = w := by
    dsimp only [w]; rw [mul_assoc]
  rw [hw_eq, ← hinv, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only; rw [real_inner_smul_right, smul_eq_mul, real_inner_comm w ξ]
  congr 2; push_cast; ring

private def coordEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => (u 0, WithLp.toLp 2 (fun i : Fin m => u i.succ))
      invFun := fun p => WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) p.1 (fun i : Fin m => p.2 i))
      map_add' := fun _ _ => Prod.ext rfl (by ext i; simp)
      map_smul' := fun _ _ => Prod.ext rfl (by ext i; simp)
      left_inv := fun u => by ext j; exact Fin.cases rfl (fun _ => rfl) j
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (by ext i; simp) }

private lemma coordEquiv_symm_apply (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m))
    (j : Fin (m + 1)) :
    (coordEquiv m).symm p j = Fin.cons (α := fun _ => ℝ) p.1 (fun i => p.2 i) j := rfl

private lemma coordEquiv_symm_inner (m : ℕ) (x₁ x₂ : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪(coordEquiv m).symm (x₁, w₁), (coordEquiv m).symm (x₂, w₂)⟫ = x₁ * x₂ + ⟪w₁, w₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, coordEquiv_symm_apply,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  congr 1; ring

private lemma coordEquiv_measurePreserving (m : ℕ) :
    MeasurePreserving (coordEquiv m).toHomeomorph.toMeasurableEquiv volume volume := by
  let e1 : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let e3 : ℝ × (Fin m → ℝ) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))
  have hcomp : ((coordEquiv m).toHomeomorph.toMeasurableEquiv :
      EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin m)) = e3 ∘ e2 ∘ e1 := by
    ext u
    · rfl
    · simp [e1, e2, e3, coordEquiv]; rfl
  rw [hcomp]
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp _)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).comp
      (PiLp.volume_preserving_toLp _).symm)

private lemma coordEquiv_symm_integral (m : ℕ) (f : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) :
    ∫ u : EuclideanSpace ℝ (Fin (m + 1)), f u =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin m), f ((coordEquiv m).symm p) :=
  ((coordEquiv_measurePreserving m).symm.integral_comp' f).symm

private lemma integral_prod_smul_eq (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (G : ℝ × EuclideanSpace ℝ (Fin m) → ℂ) :
    ∫ p : ℝ × EuclideanSpace ℝ (Fin m), G (a * p.1, b • p.2) =
      (((a * b ^ m)⁻¹ : ℝ) : ℂ) * ∫ q : ℝ × EuclideanSpace ℝ (Fin m), G q := by
  let e : (ℝ × EuclideanSpace ℝ (Fin m)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin m)) :=
    ((Homeomorph.smul (Units.mk0 a ha.ne')).toMeasurableEquiv).prodCongr
      ((Homeomorph.smul (Units.mk0 b hb.ne')).toMeasurableEquiv)
  have he : ∀ p, e p = (a * p.1, b • p.2) := fun _ => rfl
  simp_rw [← he]
  rw [← integral_map_equiv e G]
  have hmap : Measure.map e (volume : Measure (ℝ × EuclideanSpace ℝ (Fin m))) =
      ENNReal.ofReal ((a * b ^ m)⁻¹) • volume := by
    rw [Measure.volume_eq_prod]
    have he' : (e : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m)) =
        Prod.map (a • ·) (b • ·) := rfl
    rw [he', ← Measure.map_prod_map volume volume
        (measurable_const_smul a) (measurable_const_smul b),
      Measure.map_addHaar_smul volume ha.ne', Measure.map_addHaar_smul volume hb.ne',
      Module.finrank_self, pow_one, finrank_euclideanSpace_fin, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      abs_of_pos (inv_pos.mpr ha), abs_of_pos (inv_pos.mpr (pow_pos hb m)), mul_inv]
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

/-- Coordinate-rescaling Jacobian identity explaining the factor
$(2v)^{-1} (t - s)^{-d} (t / s)^{-\digamma / 2}$ in eq. (20). -/
theorem mcRespFourier_rescaled_jacobian {d : ℕ} [NeZero d] {v t s : ℝ} (hv : 0 < v)
    (hs : 0 < s) (hst : s < t) (digamma : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let rescaled : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun r => WithLp.toLp 2 (fun a => if a.1 = 0 then r a / (2 * v * (t - s)) else r a / (t - s))
    let unscaled : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun u => WithLp.toLp 2 (fun a => if a.1 = 0 then 2 * v * (t - s) * u a else (t - s) * u a)
    (((2 * v)⁻¹ * (t - s) ^ (-(d : ℝ)) * (t / s) ^ (-digamma / 2) : ℝ) : ℂ) *
        ∫ r : EuclideanSpace ℝ (Fin d), F (rescaled r) * φ r =
      (((s / t) ^ (digamma / 2) : ℝ) : ℂ) *
        ∫ u : EuclideanSpace ℝ (Fin d), F u * φ (unscaled u) ∧
      unscaled (WithLp.toLp 2 (preferredBias d 1)) =
        WithLp.toLp 2 (preferredBias d (2 * v * (t - s))) := by
  intro rescaled unscaled
  have hts : 0 < t - s := sub_pos.mpr hst
  have ht0 : 0 < t := hs.trans hst
  have h2v : 0 < 2 * v * (t - s) := mul_pos (mul_pos two_pos hv) hts
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    subst hm
    have hpow : (((s / t) ^ (digamma / 2) : ℝ) : ℂ) = (((t / s) ^ (-digamma / 2) : ℝ) : ℂ) := by
      congr 1; rw [show -digamma / 2 = -(digamma / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
    rw [hpow]
    let G : ℝ × EuclideanSpace ℝ (Fin m) → ℂ := fun p =>
      F ((coordEquiv m).symm p) * φ (unscaled ((coordEquiv m).symm p))
    have heq1 : (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        F (rescaled ((coordEquiv m).symm p)) * φ ((coordEquiv m).symm p)) =
        fun p => G ((2 * v * (t - s))⁻¹ * p.1, (t - s)⁻¹ • p.2) := by
      ext p; dsimp only [G]
      have hu1 : rescaled ((coordEquiv m).symm p) =
          (coordEquiv m).symm ((2 * v * (t - s))⁻¹ * p.1, (t - s)⁻¹ • p.2) := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j
        · simp only [rescaled, coordEquiv_symm_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
          field_simp [h2v.ne', hts.ne', hv.ne']
        · simp [rescaled, coordEquiv_symm_apply]; ring
      have hu2 : unscaled ((coordEquiv m).symm ((2 * v * (t - s))⁻¹ * p.1, (t - s)⁻¹ • p.2)) =
          (coordEquiv m).symm p := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j
        · simp only [unscaled, coordEquiv_symm_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
          field_simp [h2v.ne', hts.ne', hv.ne']
        · simp [unscaled, coordEquiv_symm_apply]; field_simp [hts.ne']
      rw [hu1, hu2]
    have hJ : ∫ r : EuclideanSpace ℝ (Fin (m + 1)), F (rescaled r) * φ r =
        (((2 * v * (t - s) ^ (m + 1) : ℝ)) : ℂ) *
          ∫ u : EuclideanSpace ℝ (Fin (m + 1)), F u * φ (unscaled u) := by
      rw [coordEquiv_symm_integral m (fun r => F (rescaled r) * φ r),
        coordEquiv_symm_integral m (fun u => F u * φ (unscaled u)), heq1,
        integral_prod_smul_eq m (inv_pos.mpr h2v) (inv_pos.mpr hts) G]
      congr 1; push_cast; rw [inv_pow, ← mul_inv, inv_inv, pow_succ']; ring
    rw [hJ, ← mul_assoc, ← Complex.ofReal_mul]; congr 1
    rw [Real.rpow_neg hts.le, show ((m.succ : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
      Real.rpow_add hts, Real.rpow_one, Real.rpow_natCast]
    congr 1; rw [pow_succ']; field_simp [hv.ne', hts.ne']
  · ext a; simp only [unscaled, preferredBias_apply]; split_ifs <;> ring

/-- Transverse Gaussian Fourier integral for the meta-Schrödinger response (`eq. (22)`). -/
theorem msResp_perp_gaussian_integral {d : ℕ} (hd : 1 ≤ d) {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (rPerp : EuclideanSpace ℝ (Fin (d - 1))) :
    ((2 * Real.pi : ℝ)⁻¹ ^ (d - 1) : ℂ) *
        ∫ qPerp : EuclideanSpace ℝ (Fin (d - 1)),
          Complex.exp (Complex.I * (⟪rPerp, qPerp⟫ : ℂ) -
            (((t - s) * ‖qPerp‖ ^ 2 : ℝ) : ℂ)) =
      (((4 * Real.pi * s) ^ (-(d - 1 : ℝ) / 2) * (t / s - 1) ^ (-(d - 1 : ℝ) / 2) *
        Real.exp (-‖rPerp‖ ^ 2 / (4 * (t - s))) : ℝ) : ℂ) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hts_s : 0 < t / s - 1 := by
    rw [show t / s - 1 = (t - s) / s by field_simp [hs.ne']]; positivity
  have hb : 0 < (((t - s : ℝ) : ℂ)).re := hts
  have hG := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb Complex.I rPerp
  have heq : (fun qPerp : EuclideanSpace ℝ (Fin (d - 1)) =>
        Complex.exp (Complex.I * (⟪rPerp, qPerp⟫ : ℂ) - (((t - s) * ‖qPerp‖ ^ 2 : ℝ) : ℂ))) =
      fun v => Complex.exp (-(((t - s : ℝ) : ℂ)) * (‖v‖ : ℂ) ^ 2 + Complex.I * ⟪rPerp, v⟫) := by
    ext v; congr 1; push_cast; ring
  rw [heq, hG, Fintype.card_fin]
  have hm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_pred hd]
  have hre : (2 * Real.pi)⁻¹ ^ (d - 1) * (Real.pi / (t - s)) ^ ((d - 1 : ℝ) / 2) =
      (4 * Real.pi * s) ^ (-(d - 1 : ℝ) / 2) * (t / s - 1) ^ (-(d - 1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 * Real.pi)⁻¹ (d - 1), hm, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    have h4 : (2 * Real.pi) ^ (-(d - 1 : ℝ)) =
        (4 : ℝ) ^ (-(d - 1 : ℝ) / 2) * Real.pi ^ (-(d - 1 : ℝ)) := by
      rw [Real.mul_rpow zero_le_two Real.pi_pos.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two,
        show (2 : ℝ) * (-(d - 1 : ℝ) / 2) = -(d - 1 : ℝ) by ring]
    rw [h4, Real.div_rpow Real.pi_pos.le hts.le,
      Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by norm_num) Real.pi_pos.le]
    have hpi : Real.pi ^ (-(d - 1 : ℝ)) * Real.pi ^ (((d : ℝ) - 1) / 2) =
        Real.pi ^ (-(d - 1 : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
    have ht_inv : ((t - s) ^ (((d : ℝ) - 1) / 2))⁻¹ = (t - s) ^ (-(d - 1 : ℝ) / 2) := by
      rw [← Real.rpow_neg hts.le]; congr 1; ring
    have ht_eq2 : (t - s) ^ (-(d - 1 : ℝ) / 2) =
        s ^ (-(d - 1 : ℝ) / 2) * (t / s - 1) ^ (-(d - 1 : ℝ) / 2) := by
      rw [← Real.mul_rpow hs.le hts_s.le]; congr 1; field_simp [hs.ne']
    calc (4 ^ (-(d - 1 : ℝ) / 2) * Real.pi ^ (-(d - 1 : ℝ))) *
          (Real.pi ^ (((d : ℝ) - 1) / 2) / (t - s) ^ (((d : ℝ) - 1) / 2))
      _ = 4 ^ (-(d - 1 : ℝ) / 2) * (Real.pi ^ (-(d - 1 : ℝ)) * Real.pi ^ (((d : ℝ) - 1) / 2)) *
          ((t - s) ^ (((d : ℝ) - 1) / 2))⁻¹ := by ring
      _ = 4 ^ (-(d - 1 : ℝ) / 2) * Real.pi ^ (-(d - 1 : ℝ) / 2) *
          (s ^ (-(d - 1 : ℝ) / 2) * (t / s - 1) ^ (-(d - 1 : ℝ) / 2)) := by
          rw [hpi, ht_inv, ht_eq2]
      _ = (4 ^ (-(d - 1 : ℝ) / 2) * Real.pi ^ (-(d - 1 : ℝ) / 2)) * s ^ (-(d - 1 : ℝ) / 2) *
          (t / s - 1) ^ (-(d - 1 : ℝ) / 2) := by ring
  have hpow_c : ((Real.pi : ℂ) / ((t - s : ℝ) : ℂ)) ^ (((d - 1 : ℕ) : ℂ) / 2) =
      (((Real.pi / (t - s)) ^ ((d - 1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show ((d - 1 : ℕ) : ℂ) / 2 = (((d - 1 : ℝ) / 2 : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, hm]; push_cast; rfl,
      Complex.ofReal_cpow (by positivity)]
  have hexp_c : Complex.exp (Complex.I ^ 2 * (‖rPerp‖ : ℂ) ^ 2 / (4 * ((t - s : ℝ) : ℂ))) =
      ((Real.exp (-‖rPerp‖ ^ 2 / (4 * (t - s))) : ℝ) : ℂ) := by
    rw [Complex.I_sq, show (-1 : ℂ) * (‖rPerp‖ : ℂ) ^ 2 / (4 * ((t - s : ℝ) : ℂ)) =
        ((-‖rPerp‖ ^ 2 / (4 * (t - s)) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rw [hpow_c, hexp_c, ← Complex.ofReal_pow, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, hre]

private lemma msRespFourier_schwartz_pairing_succ (m : ℕ) (v digamma : ℝ) {t s : ℝ} (hs : 0 < s)
    (hst : s < t) (φ : 𝓢(ℝ × EuclideanSpace ℝ (Fin m), ℂ)) :
    ((2 * Real.pi : ℝ)⁻¹ ^ (m + 1) : ℂ) * ∫ q₁ : ℝ, ∫ qPerp : EuclideanSpace ℝ (Fin m),
        msRespFourier v digamma t s q₁ (‖qPerp‖ ^ 2) *
          (∫ r₁ : ℝ, ∫ rPerp : EuclideanSpace ℝ (Fin m), Complex.exp (Complex.I *
            ((q₁ * r₁ + ⟪rPerp, qPerp⟫ : ℝ) : ℂ)) * φ (r₁, rPerp)) =
      (((s / t) ^ (digamma / 2) * (4 * Real.pi * s) ^ (-(m : ℝ) / 2) *
        (t / s - 1) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        ∫ rPerp : EuclideanSpace ℝ (Fin m),
          ((Real.exp (-‖rPerp‖ ^ 2 / (4 * (t - s))) : ℝ) : ℂ) * φ (2 * v * (t - s), rPerp) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hts_s : 0 < t / s - 1 := by
    rw [show t / s - 1 = (t - s) / s by field_simp [hs.ne']]; positivity
  let ψ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coordEquiv m) φ
  let χ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := 𝓕⁻ ψ
  have hχ_eq : 𝓕 χ = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have hinner : ∀ q₁ (qPerp : EuclideanSpace ℝ (Fin m)),
      (∫ r₁ : ℝ, ∫ rPerp : EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * ((q₁ * r₁ + ⟪rPerp, qPerp⟫ : ℝ) : ℂ)) * φ (r₁, rPerp)) =
      χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm (q₁, qPerp)) := fun q₁ qPerp => by
    have hφ_norm : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => ‖φ p‖)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((coordEquiv_measurePreserving m).symm.integrable_comp_of_integrable
        ψ.integrable.norm).congr (Eventually.of_forall fun p => by
          dsimp only [Function.comp_apply, ψ]
          change ‖φ (coordEquiv m ((coordEquiv m).symm p))‖ = ‖φ p‖
          simp)
    have hint_r : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        Complex.exp (Complex.I * ((q₁ * p.1 + ⟪p.2, qPerp⟫ : ℝ) : ℂ)) * φ p)
        (volume.prod volume) := by
      refine hφ_norm.mono'
        (((Complex.continuous_exp.comp (by fun_prop)).mul φ.continuous).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun p => ?_
      rw [norm_mul, show Complex.I * ((q₁ * p.1 + ⟪p.2, qPerp⟫ : ℝ) : ℂ) =
          ((q₁ * p.1 + ⟪p.2, qPerp⟫ : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← integral_prod _ hint_r, ← Measure.volume_eq_prod]
    have heq_int : ∫ p : ℝ × EuclideanSpace ℝ (Fin m),
        Complex.exp (Complex.I * ((q₁ * p.1 + ⟪p.2, qPerp⟫ : ℝ) : ℂ)) * φ p =
        ∫ u : EuclideanSpace ℝ (Fin (m + 1)), Complex.exp (Complex.I *
          ((⟪u, (coordEquiv m).symm (q₁, qPerp)⟫ : ℝ) : ℂ)) * ψ u := by
      rw [coordEquiv_symm_integral m]; congr 1 with p
      rw [coordEquiv_symm_inner, mul_comm q₁ p.1]; congr 1
    rw [heq_int, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    congr 1 with u
    rw [real_inner_smul_right, smul_eq_mul]; congr 2; push_cast; field_simp [Real.pi_ne_zero]
  simp_rw [hinner]
  let b : ℂ := ((4 * Real.pi ^ 2 * (t - s) : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp [b]; positivity
  let u : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) := SchwartzMap.gaussian hb
  have hint_q : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      msRespFourier v digamma t s p.1 (‖p.2‖ ^ 2) *
        χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm (p.1, p.2))) (volume.prod volume) := by
    have hχ_p : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have h1 : Integrable (fun w : EuclideanSpace ℝ (Fin (m + 1)) =>
          χ ((2 * Real.pi)⁻¹ • w)) volume :=
        χ.integrable.comp_smul (inv_ne_zero (by positivity : 2 * Real.pi ≠ 0))
      exact (coordEquiv_measurePreserving m).symm.integrable_comp_of_integrable h1
    refine (hχ_p.norm.const_mul ((s / t) ^ (digamma / 2))).mono' ?_ ?_
    · refine ((Continuous.aestronglyMeasurable ?_)).mul hχ_p.1
      rw [funext fun p : ℝ × EuclideanSpace ℝ (Fin m) => msRespFourier_def v digamma t s p.1 _]
      fun_prop
    · refine Eventually.of_forall fun p => ?_
      have hre_eq : (-2 * Complex.I * ((v * p.1 * (t - s) : ℝ) : ℂ) -
          ((‖p.2‖ ^ 2 * (t - s) : ℝ) : ℂ)).re = -(‖p.2‖ ^ 2 * (t - s)) := by
        have h1 : (-2 * Complex.I * ((v * p.1 * (t - s) : ℝ) : ℂ)).re = 0 := by
          rw [show (-2 : ℂ) * Complex.I * ((v * p.1 * (t - s) : ℝ) : ℂ) =
            ((-2 * (v * p.1 * (t - s)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          simp
        rw [Complex.sub_re, h1, zero_sub, Complex.ofReal_re]
      have ht : 0 < t := hs.trans hst
      have hrpow : 0 ≤ (s / t) ^ (digamma / 2) := Real.rpow_nonneg (div_nonneg hs.le ht.le) _
      rw [norm_mul, msRespFourier_def, norm_mul, Complex.norm_exp, hre_eq,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrpow]
      have hexp1 : Real.exp (-(‖p.2‖ ^ 2 * (t - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.2‖, hts])
      calc Real.exp (-(‖p.2‖ ^ 2 * (t - s))) * (s / t) ^ (digamma / 2) *
            ‖χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm (p.1, p.2))‖
        _ ≤ 1 * (s / t) ^ (digamma / 2) * ‖χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm p)‖ := by
            gcongr
        _ = (s / t) ^ (digamma / 2) * ‖χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm p)‖ := by ring
  rw [← integral_prod _ hint_q, ← Measure.volume_eq_prod]
  have hq_scale : (∫ p : ℝ × EuclideanSpace ℝ (Fin m),
      msRespFourier v digamma t s p.1 (‖p.2‖ ^ 2) *
        χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm (p.1, p.2))) =
      (((2 * Real.pi) ^ (m + 1) : ℝ) : ℂ) *
        ((((s / t) ^ (digamma / 2) : ℝ) : ℂ) *
          ∫ ξ : ℝ × EuclideanSpace ℝ (Fin m),
            Complex.exp (-2 * Real.pi * Complex.I * ((2 * v * (t - s) * ξ.1 : ℝ) : ℂ)) *
              u ξ.2 * χ ((coordEquiv m).symm ξ)) := by
    let G : ℝ × EuclideanSpace ℝ (Fin m) → ℂ := fun p =>
      msRespFourier v digamma t s ((2 * Real.pi) * p.1) (‖(2 * Real.pi) • p.2‖ ^ 2) *
        χ ((coordEquiv m).symm p)
    have hG_sc : (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        msRespFourier v digamma t s p.1 (‖p.2‖ ^ 2) *
          χ ((2 * Real.pi)⁻¹ • (coordEquiv m).symm (p.1, p.2))) =
        fun p => G ((2 * Real.pi)⁻¹ * p.1, (2 * Real.pi)⁻¹ • p.2) := by
      ext p; dsimp only [G]
      rw [show (2 * Real.pi) * ((2 * Real.pi)⁻¹ * p.1) = p.1 by field_simp [Real.pi_ne_zero],
        smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      congr 2; rw [← map_smul]; rfl
    rw [hG_sc, integral_prod_smul_eq m (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))
      (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)) G]
    have hinv_c : ((((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ ^ m)⁻¹ : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (m + 1) : ℝ) : ℂ) := by
      congr 1; rw [inv_pow, ← mul_inv, inv_inv, pow_succ']
    rw [hinv_c]; congr 1
    rw [← integral_const_mul]; congr 1 with ξ
    dsimp only [G]
    rw [msRespFourier_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow, SchwartzMap.gaussian_apply hb]
    have hexp : Complex.exp (-2 * Complex.I * ((v * (2 * Real.pi * ξ.1) * (t - s) : ℝ) : ℂ) -
          ((((2 * Real.pi) ^ 2 * ‖ξ.2‖ ^ 2) * (t - s) : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ((2 * v * (t - s) * ξ.1 : ℝ) : ℂ)) *
          Complex.exp (-b * (‖ξ.2‖ : ℂ) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [b]; push_cast; ring
    rw [hexp]; ring
  rw [hq_scale, ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero (m + 1) (by positivity)), Complex.ofReal_one, one_mul,
    show (((s / t) ^ (digamma / 2) * (4 * Real.pi * s) ^ (-(m : ℝ) / 2) *
        (t / s - 1) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        (∫ rPerp : EuclideanSpace ℝ (Fin m),
          ((Real.exp (-‖rPerp‖ ^ 2 / (4 * (t - s))) : ℝ) : ℂ) * φ (2 * v * (t - s), rPerp)) =
      (((s / t) ^ (digamma / 2) : ℝ) : ℂ) *
        ((((4 * Real.pi * s) ^ (-(m : ℝ) / 2) * (t / s - 1) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
          ∫ rPerp : EuclideanSpace ℝ (Fin m),
            ((Real.exp (-‖rPerp‖ ^ 2 / (4 * (t - s))) : ℝ) : ℂ) * φ (2 * v * (t - s), rPerp)) by
      push_cast; ring]
  congr 1
  have hswap : ∫ rPerp : EuclideanSpace ℝ (Fin m), (𝓕⁻ u : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) rPerp *
      φ (2 * v * (t - s), rPerp) =
      ∫ ξ : ℝ × EuclideanSpace ℝ (Fin m),
        Complex.exp (-2 * Real.pi * Complex.I * ((2 * v * (t - s) * ξ.1 : ℝ) : ℂ)) *
          u ξ.2 * χ ((coordEquiv m).symm ξ) := by
    have hφ_eq : ∀ rPerp : EuclideanSpace ℝ (Fin m), φ (2 * v * (t - s), rPerp) =
        ∫ ξ : ℝ × EuclideanSpace ℝ (Fin m),
          Complex.exp (-2 * Real.pi * Complex.I *
            ((2 * v * (t - s) * ξ.1 + ⟪rPerp, ξ.2⟫ : ℝ) : ℂ)) *
            χ ((coordEquiv m).symm ξ) := fun rPerp => by
      have h1 : φ (2 * v * (t - s), rPerp) =
          (𝓕 χ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
            ((coordEquiv m).symm (2 * v * (t - s), rPerp)) := by
        rw [hχ_eq]; dsimp only [ψ]
        rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]; simp
      rw [h1, SchwartzMap.fourier_coe, Real.fourier_eq', coordEquiv_symm_integral m]
      congr 1 with ξ
      change Complex.exp _ * _ = _; rw [coordEquiv_symm_inner, real_inner_comm rPerp ξ.2]
      congr 2; push_cast; ring
    simp_rw [hφ_eq, ← integral_const_mul]
    have hFub : Integrable (Function.uncurry fun (rPerp : EuclideanSpace ℝ (Fin m))
        (ξ : ℝ × EuclideanSpace ℝ (Fin m)) =>
        (𝓕⁻ u : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) rPerp *
          (Complex.exp (-2 * Real.pi * Complex.I *
            ((2 * v * (t - s) * ξ.1 + ⟪rPerp, ξ.2⟫ : ℝ) : ℂ)) *
            χ ((coordEquiv m).symm ξ))) (volume.prod volume) := by
      have hχ_p : Integrable (fun ξ : ℝ × EuclideanSpace ℝ (Fin m) =>
          χ ((coordEquiv m).symm ξ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (coordEquiv_measurePreserving m).symm.integrable_comp_of_integrable χ.integrable
      refine (((𝓕⁻ u : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)).integrable.norm).mul_prod
        hχ_p.norm).mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable
          ((𝓕⁻ u : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)).continuous.comp continuous_fst)).mul
          (Continuous.aestronglyMeasurable ((Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul (continuous_fst.comp continuous_snd)).add
                (continuous_fst.inner (continuous_snd.comp continuous_snd)))))).mul
            (χ.continuous.comp ((coordEquiv m).symm.continuous.comp continuous_snd))))
      · refine Eventually.of_forall fun ⟨rPerp, ξ⟩ => ?_
        dsimp only [Function.uncurry]; rw [norm_mul, norm_mul,
          show -2 * Real.pi * Complex.I * ((2 * v * (t - s) * ξ.1 + ⟪rPerp, ξ.2⟫ : ℝ) : ℂ) =
            ((-2 * Real.pi * (2 * v * (t - s) * ξ.1 + ⟪rPerp, ξ.2⟫) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [integral_integral_swap hFub]
    congr 1 with ξ
    have hu_inv : (∫ rPerp : EuclideanSpace ℝ (Fin m), Complex.exp (-2 * Real.pi * Complex.I *
        ((⟪rPerp, ξ.2⟫ : ℝ) : ℂ)) * (𝓕⁻ u : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) rPerp) = u ξ.2 := by
      rw [← (by rw [FourierTransform.fourier_fourierInv_eq u] : 𝓕 (𝓕⁻ u :
        𝓢(EuclideanSpace ℝ (Fin m), ℂ)) ξ.2 = u ξ.2), SchwartzMap.fourier_coe, Real.fourier_eq']
      congr 1 with rPerp; congr 2; push_cast; ring
    rw [← hu_inv, ← integral_const_mul, ← integral_mul_const]
    congr 1 with rPerp
    rw [show -2 * Real.pi * Complex.I * ((2 * v * (t - s) * ξ.1 + ⟪rPerp, ξ.2⟫ : ℝ) : ℂ) =
      (-2 * Real.pi * Complex.I * ((2 * v * (t - s) * ξ.1 : ℝ) : ℂ)) +
      (-2 * Real.pi * Complex.I * ((⟪rPerp, ξ.2⟫ : ℝ) : ℂ)) by push_cast; ring, Complex.exp_add]
    ring
  rw [← hswap, ← integral_const_mul]
  congr 1 with rPerp
  rw [SchwartzMap.fourierInv_gaussian hb rPerp, finrank_euclideanSpace_fin,
    show (m / 2 : ℂ) = ((m / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div (Real.pi), ← Complex.ofReal_cpow (by positivity)]
  have hre_pow : (Real.pi / (4 * Real.pi ^ 2 * (t - s))) ^ ((m : ℝ) / 2) =
      (4 * Real.pi * s) ^ (-(m : ℝ) / 2) * (t / s - 1) ^ (-(m : ℝ) / 2) := by
    rw [show Real.pi / (4 * Real.pi ^ 2 * (t - s)) = (4 * Real.pi * (t - s))⁻¹ by
      field_simp [Real.pi_ne_zero],
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show 4 * Real.pi * (t - s) = (4 * Real.pi * s) * (t / s - 1) by field_simp [hs.ne'],
      Real.mul_rpow (by positivity) hts_s.le, show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring]
  have hexp_r : Complex.exp (-Real.pi ^ 2 * (‖rPerp‖ : ℂ) ^ 2 / b) =
      ((Real.exp (-‖rPerp‖ ^ 2 / (4 * (t - s))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; field_simp [Real.pi_ne_zero]
  rw [show (-Real.pi ^ 2 * ‖rPerp‖ ^ 2 / b : ℂ) = -Real.pi ^ 2 * (‖rPerp‖ : ℂ) ^ 2 / b by
    ring, hexp_r, hre_pow]; ring

/-- Direct-space Schwartz pairing of the meta-Schrödinger response `msRespFourier` (`eq. (22)`). -/
theorem msRespFourier_schwartz_pairing {d : ℕ} (hd : 1 ≤ d) (v digamma : ℝ) {t s : ℝ}
    (hs : 0 < s) (hst : s < t) (φ : 𝓢(ℝ × EuclideanSpace ℝ (Fin (d - 1)), ℂ)) :
    ((2 * Real.pi : ℝ)⁻¹ ^ d : ℂ) * ∫ q₁ : ℝ, ∫ qPerp : EuclideanSpace ℝ (Fin (d - 1)),
        msRespFourier v digamma t s q₁ (‖qPerp‖ ^ 2) *
          (∫ r₁ : ℝ, ∫ rPerp : EuclideanSpace ℝ (Fin (d - 1)), Complex.exp (Complex.I *
            ((q₁ * r₁ + ⟪rPerp, qPerp⟫ : ℝ) : ℂ)) * φ (r₁, rPerp)) =
      (((s / t) ^ (digamma / 2) * (4 * Real.pi * s) ^ (-(d - 1 : ℝ) / 2) *
        (t / s - 1) ^ (-(d - 1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ rPerp : EuclideanSpace ℝ (Fin (d - 1)),
          ((Real.exp (-‖rPerp‖ ^ 2 / (4 * (t - s))) : ℝ) : ℂ) * φ (2 * v * (t - s), rPerp) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  subst hm
  simpa using msRespFourier_schwartz_pairing_succ m v digamma hs hst φ

/-- Corrected Case-1 prefactor identity for `msAutoResp` in eq. (22):
$(2\pi/v) R^{[\mathrm{ms}]}(t, s)$ reproduces the exact amplitude from line (489). -/
theorem msAutoResp_prefactor_repair (d digamma : ℝ) {v t s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (hst : s < t) :
    (2 * Real.pi / v) * msAutoResp d digamma t s =
      (2 * v * (t - s))⁻¹ * (4 * Real.pi * s) ^ (-(d - 1) / 2) *
        (t / s - 1) ^ (-(d - 1) / 2) * (t / s) ^ (-digamma / 2) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hts_s : 0 < t / s - 1 := by
    rw [show t / s - 1 = (t - s) / s by field_simp [hs.ne']]; positivity
  have h1 : (4 * Real.pi * s) ^ (-(d - 1) / 2) =
      (4 * Real.pi * s) * (4 * Real.pi * s) ^ (-(d + 1) / 2) := by
    conv_lhs => rw [show -(d - 1) / 2 = 1 + -(d + 1) / 2 by ring,
      Real.rpow_add (by positivity : 0 < 4 * Real.pi * s), Real.rpow_one]
  have h2 : (t / s - 1) ^ (-(d - 1) / 2) = (t / s - 1) * (t / s - 1) ^ (-(d + 1) / 2) := by
    conv_lhs => rw [show -(d - 1) / 2 = 1 + -(d + 1) / 2 by ring,
      Real.rpow_add hts_s, Real.rpow_one]
  rw [msAutoResp_def, h1, h2]
  have hcancel : (2 * v * (t - s))⁻¹ * (4 * Real.pi * s) * (t / s - 1) = 2 * Real.pi / v := by
    field_simp [hv.ne', hs.ne', hts.ne']; ring
  rw [← hcancel]; ring

/-- Case-1 erratum: the printed prefactor $\sqrt{\pi}/v$ in eq. (22) (L492) is strictly unequal
to the true prefactor $2\pi/v$ for every $v \ne 0$. -/
theorem eq22_prefactor_ne {v : ℝ} (hv : v ≠ 0) : Real.sqrt Real.pi / v ≠ 2 * Real.pi / v := by
  intro h
  have heq : Real.sqrt Real.pi = 2 * Real.pi := mul_right_cancel₀ (inv_ne_zero hv) h
  have hsq : Real.pi = 4 * Real.pi ^ 2 := by
    have := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt Real.pi_pos.le] at this; linarith
  nlinarith [Real.two_le_pi]

/-- Explicit counterexample falsifying the printed eq. (22) prefactor identity on `msAutoResp`. -/
theorem eq22_erratum_counterexample (d digamma : ℝ) {v t s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (hst : s < t) :
    (Real.sqrt Real.pi / v) * msAutoResp d digamma t s ≠
      (2 * v * (t - s))⁻¹ * (4 * Real.pi * s) ^ (-(d - 1) / 2) *
        (t / s - 1) ^ (-(d - 1) / 2) * (t / s) ^ (-digamma / 2) := by
  rw [← msAutoResp_prefactor_repair d digamma hv hs hst]
  have ht : 0 < t := hs.trans hst
  have hpos : 0 < msAutoResp d digamma t s := by
    rw [msAutoResp_def]
    have hts_s : 0 < t / s - 1 := by
      rw [show t / s - 1 = (t - s) / s by field_simp [hs.ne']]; positivity
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos hts_s _)) (Real.rpow_pos_of_pos (by positivity) _)
  exact fun h => eq22_prefactor_ne hv.ne' (mul_right_cancel₀ hpos.ne' h)

end ResponseSchwartzInversion

end Papers.arxiv_2305_18155

end
