module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.IntervalResolvent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Finite-Interval Constant Nonlocal Potential Operator $A(V, 0, \pi)$

Formalization of Section 6 (`paper_DN_en_05.tex` lines 1359–1429) of `arXiv:2312.15775v1` for
$v(x) \equiv V \in \mathbb{C}$ and $\alpha = \pi$:
`unitConstPot`, `unitConstPiOp`, `spectralChar` (`S(V)`), `unitConstCharExplicit` (`(3.11)`),
`(3.12)`, isospectrality, `sincTanFun` (`(3.13)` & `(6.15)`), symmetry, and resonant `V = 2i`.

## Source correspondence
* `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, L1359–1429).
-/

public section
namespace Papers.arxiv_2312_15775
noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap Matrix

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
  simpa only [mul_comm _ c, Complex.ofReal_one, mul_one] using
    ((hasDerivAt_id' t).ofReal_comp.const_mul c).cexp
private lemma star_mul_eq_normSq (V : ℂ) : star V * V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-! ### Constant potential `unitConstPot` and operator `unitConstPiOp` (`A(V, 0, π)`) -/
/-- Constant nonlocal potential `v(x) ≡ V` in `L²((0, 1); ℂ)`. -/
def unitConstPot (V : ℂ) : L2Unit := Lp.const 2 unitMeasure V
/-- Definitional unfolding of `unitConstPot`. -/
theorem unitConstPot_def (V : ℂ) : unitConstPot V = Lp.const 2 unitMeasure V := by rfl
/-- Almost-everywhere pointwise value of `unitConstPot V` on `(0, 1)`. -/
theorem coeFn_unitConstPot (V : ℂ) : (unitConstPot V : ℝ → ℂ) =ᵐ[unitMeasure] fun _ ↦ V :=
  have : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  unitConstPot_def V ▸ Lp.coeFn_const 2 unitMeasure V
@[simp, grind =] theorem unitConstPot_zero : unitConstPot 0 = 0 := by
  rw [unitConstPot_def, map_zero]
/-- Sesquilinear pairing `⟪unitConstPot V, ψ⟫_ℂ = star V * ∫₀¹ ψ(x) dx`. -/
theorem inner_unitConstPot_left (V : ℂ) (ψ : L2Unit) :
    ⟪unitConstPot V, ψ⟫_ℂ = star V * ∫ x in (0 : ℝ)..1, (ψ : ℝ → ℂ) x := by
  rw [← unitIntegral_mul_star_eq_inner ψ (unitConstPot V), integral_of_le zero_le_one,
    integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  exact integral_congr_ae <| by filter_upwards [coeFn_unitConstPot V] with x hx; rw [hx, mul_comm]
/-- Self-pairing `⟪unitConstPot V, unitConstPot V⟫_ℂ = |V|²`. -/
theorem inner_unitConstPot_self (V : ℂ) :
    ⟪unitConstPot V, unitConstPot V⟫_ℂ = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∫ x in (0 : ℝ)..1, (unitConstPot V : ℝ → ℂ) x = V := by
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (coeFn_unitConstPot V), MeasureTheory.integral_const]
    simp [Measure.real, Real.volume_Ioo]
  rw [inner_unitConstPot_left, h1, star_mul_eq_normSq]
/-- Constant-potential momentum operator `A(V, 0, π)` on `L²((0, 1); ℂ)`. -/
def unitConstPiOp (V : ℂ) : L2Unit →ₗ.[ℂ] L2Unit := unitNonlocalOp (unitConstPot V) 0 Real.pi
/-- Definitional unfolding of `unitConstPiOp`. -/
theorem unitConstPiOp_def (V : ℂ) :
    unitConstPiOp V = unitNonlocalOp (unitConstPot V) 0 Real.pi := by rfl
@[simp, grind =] theorem unitConstPiOp_zero : unitConstPiOp 0 = unitAlphaOp Real.pi := by
  rw [unitConstPiOp_def, unitConstPot_zero, unitAlphaOp_def]
/-- Self-adjointness of `unitConstPiOp V` (`A(V, 0, π)`). -/
theorem isSelfAdjoint_unitConstPiOp (V : ℂ) : IsSelfAdjoint (unitConstPiOp V) :=
  unitConstPiOp_def V ▸ isSelfAdjoint_unitNonlocalOp _ 0 Real.pi
/-- Empty non-discrete (essential) spectrum of `unitConstPiOp V`. -/
theorem nonDiscreteSpectrum_unitConstPiOp_eq_empty (V : ℂ) :
    (unitConstPiOp V).nonDiscreteSpectrum = ∅ :=
  unitConstPiOp_def V ▸ nonDiscreteSpectrum_unitNonlocalOp_eq_empty _ 0 Real.pi
/-- Purely point spectrum: `σ(A(V, 0, π)) = σ_p(A(V, 0, π))`. -/
theorem spectrum_unitConstPiOp_eq_pointSpectrum (V : ℂ) :
    (unitConstPiOp V).spectrum = (unitConstPiOp V).pointSpectrum := by
  refine Subset.antisymm (fun z hz ↦ ?_) (LinearPMap.pointSpectrum_subset_spectrum _)
  have hun := LinearPMap.discreteSpectrum_union_nonDiscreteSpectrum (unitConstPiOp V)
  rw [nonDiscreteSpectrum_unitConstPiOp_eq_empty V, Set.union_empty] at hun
  exact LinearPMap.discreteSpectrum_subset_pointSpectrum _ (hun.symm ▸ hz)
/-- Every spectral value of `unitConstPiOp V` is real. -/
theorem im_eq_zero_of_mem_spectrum_unitConstPiOp (V : ℂ) {z : ℂ}
    (hz : z ∈ (unitConstPiOp V).spectrum) : z.im = 0 := by
  by_contra him; exact (LinearPMap.mem_spectrum_iff _ z).1 hz
    ((isSelfAdjoint_unitConstPiOp V).mem_resolventSet_of_im_ne_zero him)
/-- The spectrum of `unitConstPiOp V` is the real-embedded set of real eigenvalues. -/
theorem spectrum_unitConstPiOp_eq_ofReal (V : ℂ) : (unitConstPiOp V).spectrum =
    Complex.ofReal '' {lam : ℝ | (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum} := by
  ext z; rw [spectrum_unitConstPiOp_eq_pointSpectrum]
  refine ⟨fun hz ↦ ?_, by rintro ⟨lam, hlam, rfl⟩; exact hlam⟩
  have him := im_eq_zero_of_mem_spectrum_unitConstPiOp V
    ((spectrum_unitConstPiOp_eq_pointSpectrum V).symm ▸ hz)
  exact ⟨z.re, (Complex.ext rfl (by simp [him]) : (z.re : ℂ) = z).symm ▸ hz,
    Complex.ext rfl (by simp [him])⟩

/-! ### Spectral characteristic `S(V)` and its basic lemmas (`lines 1387–1398`) -/
/-- Spectral characteristic `S(V) = Im V - (1/4) |V|²` of a constant nonlocal potential `V`. -/
def spectralChar (V : ℂ) : ℝ := V.im - (1 / 4) * ‖V‖ ^ 2
/-- Definitional unfolding of `spectralChar`. -/
theorem spectralChar_def (V : ℂ) : spectralChar V = V.im - (1 / 4) * ‖V‖ ^ 2 := by rfl
/-- Sum-of-squares identity `1 - S(V) = (1/4) (Re(V)² + (Im(V) - 2)²)`. -/
theorem one_sub_spectralChar_eq (V : ℂ) :
    1 - spectralChar V = (1 / 4) * (V.re ^ 2 + (V.im - 2) ^ 2) := by
  rw [spectralChar_def, Complex.sq_norm, Complex.normSq_apply]; ring
@[simp, grind =] theorem spectralChar_zero : spectralChar 0 = 0 := by simp [spectralChar_def]
@[simp, grind =] theorem spectralChar_four_mul_I : spectralChar (4 * I) = 0 := by
  rw [spectralChar_def]; norm_num
@[simp, grind =] theorem spectralChar_two_mul_I : spectralChar (2 * I) = 1 := by
  rw [spectralChar_def]; norm_num
/-- **Lemma (lines 1392–1394)**: `S(V) ≤ 1` for every `V ∈ ℂ`. -/
theorem spectralChar_le_one (V : ℂ) : spectralChar V ≤ 1 := by
  linarith [one_sub_spectralChar_eq V, show 0 ≤ (1 / 4 : ℝ) * (V.re ^ 2 + (V.im - 2) ^ 2) by
    positivity]
/-- Characterization `S(V) = 1 ↔ V = 2i`. -/
theorem spectralChar_eq_one_iff (V : ℂ) : spectralChar V = 1 ↔ V = 2 * I := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact spectralChar_two_mul_I⟩
  have h0 : V.re ^ 2 + (V.im - 2) ^ 2 = 0 := by linarith [one_sub_spectralChar_eq V]
  exact Complex.ext (by simp; nlinarith [sq_nonneg V.re, sq_nonneg (V.im - 2)])
    (by simp; nlinarith [sq_nonneg V.re, sq_nonneg (V.im - 2)])
/-- **Lemma (lines 1395–1398)**: `S(V) = 0` iff `V = 2 sin(2φ) + 4i sin²(φ)` for `φ ∈ [0, π]`. -/
theorem spectralChar_eq_zero_iff (V : ℂ) :
    spectralChar V = 0 ↔ ∃ φ ∈ Icc (0 : ℝ) Real.pi,
      V = (2 * Real.sin (2 * φ) : ℝ) + I * (4 * Real.sin φ ^ 2 : ℝ) := by
  have hre (a b : ℝ) : ((a : ℂ) + I * (b : ℂ)).re = a := by simp
  have him (a b : ℝ) : ((a : ℂ) + I * (b : ℂ)).im = b := by simp
  have htwo (φ : ℝ) : 4 * Real.sin φ ^ 2 = 2 - 2 * Real.cos (2 * φ) := by
    linarith [Real.cos_two_mul' φ, Real.sin_sq_add_cos_sq φ]
  refine ⟨fun hS ↦ ?_, ?_⟩
  · have hc : (V.re / 2) ^ 2 + ((2 - V.im) / 2) ^ 2 = 1 := by linarith [one_sub_spectralChar_eq V]
    set x := (2 - V.im) / 2; set y := V.re / 2; set θ := Real.arccos x
    have hx : |x| ≤ 1 := abs_le.2 ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
    have hcos := Real.cos_arccos (abs_le.1 hx).1 (abs_le.1 hx).2
    have hsin2 : Real.sin θ ^ 2 = y ^ 2 := by
      rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
    have hθ0 := Real.arccos_nonneg x; have hθpi := Real.arccos_le_pi x
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
    by_cases hy : 0 ≤ y
    · refine ⟨θ / 2, ⟨by linarith, by linarith⟩, Complex.ext ?_ ?_⟩
      · rw [hre, show 2 * (θ / 2) = θ by ring, show Real.sin θ = y by nlinarith]; dsimp [y]; ring
      · rw [him, htwo, show 2 * (θ / 2) = θ by ring, hcos]; dsimp [x]; ring
    · push Not at hy
      exact ⟨Real.pi - θ / 2, ⟨by linarith, by linarith⟩, Complex.ext
        (by rw [hre, show 2 * (Real.pi - θ / 2) = 2 * Real.pi - θ by ring, Real.sin_two_pi_sub,
          show Real.sin θ = -y by nlinarith]; dsimp [y]; ring)
        (by rw [him, htwo, show 2 * (Real.pi - θ / 2) = 2 * Real.pi - θ by ring,
          Real.cos_two_pi_sub, hcos]; dsimp [x]; ring)⟩
  · rintro ⟨φ, _, rfl⟩
    have h1 := one_sub_spectralChar_eq ((2 * Real.sin (2 * φ) : ℝ) + I * (4 * Real.sin φ ^ 2 : ℝ))
    rw [hre, him, (show 4 * Real.sin φ ^ 2 - 2 = -2 * Real.cos (2 * φ) by linarith [htwo φ])]
      at h1
    linarith [Real.sin_sq_add_cos_sq (2 * φ)]

/-! ### Characteristic function `(3.11)`, direct eigenvalue criterion, and `(3.12)` -/
/-- Explicit characteristic function `χ(λ)` (`(3.11)`), extended to `λ = 0` by `4(1 - S(V))`. -/
def unitConstCharExplicit (V : ℂ) (lam : ℝ) : ℂ :=
  if lam = 0 then 4 * (1 - (spectralChar V : ℂ))
  else 4 + 2 * ((Complex.exp (-I * (lam : ℂ)) - 1) / (lam : ℂ)) *
    ((lam : ℂ) + star V - V + (I / 2) * (‖V‖ ^ 2 : ℂ))
/-- Definitional unfolding of `unitConstCharExplicit`. -/
theorem unitConstCharExplicit_def (V : ℂ) (lam : ℝ) :
    unitConstCharExplicit V lam = if lam = 0 then 4 * (1 - (spectralChar V : ℂ))
      else 4 + 2 * ((Complex.exp (-I * (lam : ℂ)) - 1) / (lam : ℂ)) *
        ((lam : ℂ) + star V - V + (I / 2) * (‖V‖ ^ 2 : ℂ)) := by rfl
@[simp, grind =] theorem unitConstCharExplicit_zero (V : ℂ) :
    unitConstCharExplicit V 0 = 4 * (1 - (spectralChar V : ℂ)) := by
  simp [unitConstCharExplicit_def]
/-- Nonzero-frequency formula for `unitConstCharExplicit`. -/
theorem unitConstCharExplicit_of_ne_zero (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) :
    unitConstCharExplicit V lam = 4 + 2 * ((Complex.exp (-I * (lam : ℂ)) - 1) / (lam : ℂ)) *
      ((lam : ℂ) + star V - V + (I / 2) * (‖V‖ ^ 2 : ℂ)) := by
  simp [unitConstCharExplicit_def, hlam]
/-- Rewriting `unitConstCharExplicit` in terms of `spectralChar V` for `lam ≠ 0`. -/
theorem unitConstCharExplicit_eq (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) :
    unitConstCharExplicit V lam = 4 + 2 * ((Complex.exp (-I * (lam : ℂ)) - 1) / (lam : ℂ)) *
      ((lam : ℂ) - 2 * I * (spectralChar V : ℂ)) := by
  have hsv : star V - V = -2 * I * (V.im : ℂ) := Complex.ext (by simp) (by simp; ring)
  rw [unitConstCharExplicit_of_ne_zero V hlam, add_sub_assoc, hsv, spectralChar_def]
  push_cast; ring
/-- Conjugate symmetry `χ(-λ) = star (χ(λ))`. -/
theorem unitConstCharExplicit_neg (V : ℂ) (lam : ℝ) :
    unitConstCharExplicit V (-lam) = star (unitConstCharExplicit V lam) := by
  by_cases hlam : lam = 0; · subst hlam; simp
  · rw [unitConstCharExplicit_eq V (neg_ne_zero.2 hlam), unitConstCharExplicit_eq V hlam]
    have hst : star (Complex.exp (-I * (lam : ℂ))) = Complex.exp (I * (lam : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
    simp only [star_add, star_mul, star_div₀, star_sub, star_one, star_ofNat, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, hst]; push_cast; ring_nf
/-- Continuity of `unitConstCharExplicit V` on all of `ℝ` (including `λ = 0`). -/
theorem continuous_unitConstCharExplicit (V : ℂ) : Continuous (unitConstCharExplicit V) := by
  rw [continuous_iff_continuousAt]; intro lam
  by_cases hlam : lam = 0
  · subst hlam; rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have htend : Tendsto (fun t : ℝ ↦ (Complex.exp (-I * (t : ℂ)) - 1) / (t : ℂ))
        (𝓝[≠] 0) (𝓝 (-I)) :=
      (hasDerivAt_iff_tendsto_slope_zero.1 (by simpa using hasDerivAt_cexp_const_mul (-I) 0))
        |>.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ by simp [Complex.real_smul,
          div_eq_inv_mul])
    have hlim : (4 : ℂ) + 2 * (-I) * ((0 : ℂ) - 2 * I * (spectralChar V : ℂ)) =
        unitConstCharExplicit V 0 := by
      rw [unitConstCharExplicit_zero]; linear_combination 4 * (spectralChar V : ℂ) * Complex.I_sq
    exact (hlim ▸ tendsto_const_nhds.add ((tendsto_const_nhds.mul htend).mul
      ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
        tendsto_const_nhds))).congr' (eventually_nhdsWithin_of_forall fun _ ht ↦
          (unitConstCharExplicit_eq V ht).symm)
  · have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam
    exact ((by fun_prop (disch := assumption) : ContinuousAt (fun t : ℝ ↦ 4 + 2 *
      ((Complex.exp (-I * (t : ℂ)) - 1) / (t : ℂ)) * ((t : ℂ) + star V - V + (I / 2) *
        (‖V‖ ^ 2 : ℂ))) lam)).congr_of_eventuallyEq ((eventually_ne_nhds hlam).mono fun _ ht ↦
          unitConstCharExplicit_of_ne_zero V ht)

private structure H1Seed where
  (f f' : ℝ → ℂ) (cont : Continuous f) (cont' : Continuous f') (hd : ∀ t, HasDerivAt f (f' t) t)
private def H1Seed.toH1 (s : H1Seed) : h1UnitSubmodule :=
  ⟨(unitMemLp_of_continuousOn s.cont.continuousOn).toLp s.f,
    isInH1Unit_of_hasDerivAt_off_countable s.cont.continuousOn countable_empty (fun t _ ↦ s.hd t)
      (unitMemLp_of_continuousOn s.cont'.continuousOn)⟩
private lemma H1Seed.coeFn (s : H1Seed) : ((s.toH1 : L2Unit) : ℝ → ℂ) =ᵐ[unitMeasure] s.f :=
  (unitMemLp_of_continuousOn s.cont.continuousOn).coeFn_toLp
private lemma H1Seed.trace0 (s : H1Seed) : unitTrace0 s.toH1 = s.f 0 :=
  unitTrace0_eq_of_continuousOn_ae_eq _ s.cont.continuousOn s.coeFn
private lemma H1Seed.trace1 (s : H1Seed) : unitTrace1 s.toH1 = s.f 1 :=
  unitTrace1_eq_of_continuousOn_ae_eq _ s.cont.continuousOn s.coeFn
private lemma H1Seed.weakDeriv (s : H1Seed) :
    unitWeakDeriv s.toH1 = (unitMemLp_of_continuousOn s.cont'.continuousOn).toLp s.f' :=
  unitWeakDeriv_of_hasDerivAt_off_countable s.cont.continuousOn countable_empty
    (fun t _ ↦ s.hd t) (unitMemLp_of_continuousOn s.cont'.continuousOn)

private lemma constPiOp_apply {V : ℂ} (ψ : (unitConstPiOp V).domain)
    (h1 : (ψ : L2Unit) ∈ h1UnitSubmodule := (mem_unitNonlocalOp_domain_iff.1 ψ.2).1) :
    unitConstPiOp V ψ = unitMaxOp (unitConstPot V) 0 ⟨(ψ : L2Unit), h1⟩ :=
  unitNonlocalOp_apply ψ h1
private lemma constDomain_iff (V : ℂ) (ψH : h1UnitSubmodule) :
    (ψH : L2Unit) ∈ (unitConstPiOp V).domain ↔
      unitTrace1 ψH + unitTrace0 ψH - I * ⟪unitConstPot V, (ψH : L2Unit)⟫_ℂ = 0 := by
  rw [unitConstPiOp_def, mem_unitNonlocalOp_domain_iff]
  have hex : Complex.exp (I * Real.pi) = -1 := by rw [mul_comm]; exact Complex.exp_pi_mul_I
  simp only [inner_zero_left, mul_zero, add_zero, hex, neg_mul, one_mul]
  exact ⟨fun ⟨_, hbc⟩ ↦ by linear_combination hbc, fun h0 ↦ ⟨ψH.2, by linear_combination h0⟩⟩
private lemma constPsi1_iff (V c₂ : ℂ) (ψH : h1UnitSubmodule) :
    c₂ = -unitPsi1 (unitConstPot V) ψH ↔
      2 * c₂ + 2 * unitTrace0 ψH - I * ⟪unitConstPot V, (ψH : L2Unit)⟫_ℂ = 0 := by
  rw [unitPsi1_def, eq_neg_iff_add_eq_zero]
  have hm : (2 : ℂ) * (c₂ + (unitTrace0 ψH - I / 2 * ⟪unitConstPot V, (ψH : L2Unit)⟫_ℂ)) =
      2 * c₂ + 2 * unitTrace0 ψH - I * ⟪unitConstPot V, (ψH : L2Unit)⟫_ℂ := by ring
  exact ⟨fun h ↦ by rw [← hm, h, mul_zero],
    fun h ↦ mul_left_cancel₀ two_ne_zero (by rw [hm, h]; simp)⟩
private lemma const_maxOp_eq_smul_iff (V lam c₂ : ℂ) (ψH : h1UnitSubmodule)
    (hpsi : c₂ = -unitPsi1 (unitConstPot V) ψH) :
    unitMaxOp (unitConstPot V) 0 ψH = lam • (ψH : L2Unit) ↔
      I • unitWeakDeriv ψH = lam • (ψH : L2Unit) + c₂ • unitConstPot V := by
  rw [unitMaxOp_eq_unitPsi, unitPsi2_zero, smul_zero, add_zero, hpsi, neg_smul]
  exact ⟨fun h ↦ by linear_combination (norm := module) h,
    fun h ↦ by linear_combination (norm := module) h⟩
private lemma h1_eq_of_weakDeriv_eq {V lam c₂ : ℂ} (ψH solH : h1UnitSubmodule)
    (h1 : I • unitWeakDeriv ψH = lam • (ψH : L2Unit) + c₂ • unitConstPot V)
    (h2 : I • unitWeakDeriv solH = lam • (solH : L2Unit) + c₂ • unitConstPot V)
    (htr : unitTrace0 ψH = unitTrace0 solH) : (ψH : L2Unit) = (solH : L2Unit) := by
  have hwd : I • unitWeakDeriv (ψH - solH) = lam • ((ψH - solH : h1UnitSubmodule) : L2Unit) := by
    rw [map_sub, smul_sub, h1, h2, Submodule.coe_sub]; module
  refine sub_eq_zero.1 <| Lp.ext ?_
  filter_upwards [unitRep_ae_eq (ψH - solH), Lp.coeFn_zero ℂ 2 unitMeasure,
    ae_restrict_mem measurableSet_Ioo] with t ht hz0 hIoo
  have hsub : ((ψH - solH : h1UnitSubmodule) : L2Unit) = (ψH : L2Unit) - (solH : L2Unit) :=
    Submodule.coe_sub _ ψH solH
  rw [← hsub, ← ht, unitRep_eq_mul_exp_of_weakDeriv_eq hwd hIoo.1.le hIoo.2.le,
    show unitTrace0 (ψH - solH) = 0 by rw [map_sub, htr, sub_self], zero_mul]
  exact hz0.symm

private def linSolSeed (V c₁ c₂ : ℂ) : H1Seed :=
  { f := fun x ↦ c₁ - I * c₂ * V * x, f' := fun _ ↦ -I * c₂ * V, cont := by fun_prop,
    cont' := continuous_const, hd := fun t ↦ (((hasDerivAt_id' t).ofReal_comp.const_mul
      (I * c₂ * V)).const_sub c₁).congr_deriv (by simp) }
private lemma unitWeakDeriv_linSolH1 (V c₁ c₂ : ℂ) :
    I • unitWeakDeriv (linSolSeed V c₁ c₂).toH1 = c₂ • unitConstPot V := by
  have hd := unitMemLp_of_continuousOn (linSolSeed V c₁ c₂).cont'.continuousOn
  rw [H1Seed.weakDeriv]; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul I (hd.toLp _), hd.coeFn_toLp,
    Lp.coeFn_smul c₂ (unitConstPot V), coeFn_unitConstPot V] with x h1 h2 h3 h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, h4]; dsimp [linSolSeed]
  rw [← mul_assoc, ← mul_assoc, mul_comm I (-I)]; simp [Complex.I_mul_I]
private lemma inner_constPot_linSolH1 (V c₁ c₂ : ℂ) :
    ⟪unitConstPot V, ((linSolSeed V c₁ c₂).toH1 : L2Unit)⟫_ℂ =
      c₁ * star V - (I / 2) * c₂ * ((‖V‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_unitConstPot_left, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae (linSolSeed V c₁ c₂).coeFn, ← integral_Ioc_eq_integral_Ioo,
    ← integral_of_le zero_le_one]; dsimp [linSolSeed]
  rw [integral_sub intervalIntegrable_const ((by fun_prop : Continuous fun x : ℝ ↦
      I * c₂ * V * x).intervalIntegrable 0 1), intervalIntegral.integral_const, sub_zero,
    Complex.real_smul, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_id]; norm_num; rw [← Complex.ofReal_pow, ← star_mul_eq_normSq V, Complex.star_def]
  ring
private lemma resonant_linSol_spec (c₁ c₂ : ℂ) :
    ((linSolSeed (2 * I) c₁ c₂).toH1 : L2Unit) ∈ (unitConstPiOp (2 * I)).domain ∧
      ∀ h, unitConstPiOp (2 * I) ⟨((linSolSeed (2 * I) c₁ c₂).toH1 : L2Unit), h⟩ = 0 := by
  have hs2I : star ((2 : ℂ) * I) = -2 * I := by simp
  have h2I : ‖(2 : ℂ) * I‖ ^ 2 = 4 := by norm_num
  have hdom : ((linSolSeed (2 * I) c₁ c₂).toH1 : L2Unit) ∈ (unitConstPiOp (2 * I)).domain := by
    rw [constDomain_iff, H1Seed.trace0, H1Seed.trace1, inner_constPot_linSolH1, hs2I, h2I]
    dsimp [linSolSeed]; ring_nf; simp [Complex.I_sq]
  refine ⟨hdom, fun h ↦ ?_⟩
  have hpsi : c₂ = -unitPsi1 (unitConstPot (2 * I)) (linSolSeed (2 * I) c₁ c₂).toH1 := by
    rw [constPsi1_iff, H1Seed.trace0, inner_constPot_linSolH1, hs2I, h2I]
    dsimp [linSolSeed]; ring_nf; simp [Complex.I_sq]
  rw [constPiOp_apply _ (linSolSeed (2 * I) c₁ c₂).toH1.2, unitMaxOp_eq_unitPsi, unitPsi2_zero,
    smul_zero, add_zero, neg_eq_iff_eq_neg.1 hpsi.symm, neg_smul, unitWeakDeriv_linSolH1,
    add_neg_cancel]
private lemma eigvec_zero_eq_linSol {V : ℂ} {ψ : (unitConstPiOp V).domain}
    (hψ : unitConstPiOp V ψ = 0) : ∃ c₁ c₂ : ℂ, (ψ : L2Unit) =
      ((linSolSeed V c₁ c₂).toH1 : L2Unit) ∧
      c₂ = -unitPsi1 (unitConstPot V) (linSolSeed V c₁ c₂).toH1 := by
  let ψH : h1UnitSubmodule := ⟨(ψ : L2Unit), (mem_unitNonlocalOp_domain_iff.1 ψ.2).1⟩
  let c₁ := unitTrace0 ψH; let c₂ := -unitPsi1 (unitConstPot V) ψH
  have hwd := (const_maxOp_eq_smul_iff V 0 c₂ ψH rfl).1
    (by rw [← constPiOp_apply ψ (mem_unitNonlocalOp_domain_iff.1 ψ.2).1, hψ, zero_smul])
  have hψ_eq := h1_eq_of_weakDeriv_eq ψH (linSolSeed V c₁ c₂).toH1 hwd
    (by rw [zero_smul, zero_add, unitWeakDeriv_linSolH1])
    (by rw [H1Seed.trace0]; simp [linSolSeed, c₁])
  exact ⟨c₁, c₂, hψ_eq, by rw [← (Subtype.ext hψ_eq : ψH = (linSolSeed V c₁ c₂).toH1)]⟩

private def expSolFun (V : ℂ) (lam : ℝ) (c₁ c₂ : ℂ) (x : ℝ) : ℂ :=
  c₁ * Complex.exp (-I * lam * x) + (c₂ * V / lam) * (Complex.exp (-I * lam * x) - 1)
private def expSolSeed (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) (c₁ c₂ : ℂ) : H1Seed :=
  { f := expSolFun V lam c₁ c₂, f' := fun t ↦ -I * ((lam : ℂ) * expSolFun V lam c₁ c₂ t + c₂ * V),
    cont := by unfold expSolFun; fun_prop, cont' := by unfold expSolFun; fun_prop,
    hd := fun t ↦ (((hasDerivAt_cexp_const_mul (-I * lam) t).const_mul c₁).add
      (((hasDerivAt_cexp_const_mul (-I * lam) t).sub_const 1).const_mul (c₂ * V / lam)))
      |>.congr_deriv (by dsimp [expSolFun]; field_simp [Complex.ofReal_ne_zero.2 hlam]; ring) }
private lemma unitWeakDeriv_expSolH1 (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) (c₁ c₂ : ℂ) :
    I • unitWeakDeriv (expSolSeed V hlam c₁ c₂).toH1 =
      (lam : ℂ) • ((expSolSeed V hlam c₁ c₂).toH1 : L2Unit) + c₂ • unitConstPot V := by
  have hd := unitMemLp_of_continuousOn (expSolSeed V hlam c₁ c₂).cont'.continuousOn
  conv_lhs => rw [H1Seed.weakDeriv]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul I (hd.toLp _), hd.coeFn_toLp, Lp.coeFn_add ((lam : ℂ) •
      ((expSolSeed V hlam c₁ c₂).toH1 : L2Unit)) (c₂ • unitConstPot V), Lp.coeFn_smul (lam : ℂ)
      ((expSolSeed V hlam c₁ c₂).toH1 : L2Unit), Lp.coeFn_smul c₂ (unitConstPot V),
      (expSolSeed V hlam c₁ c₂).coeFn, coeFn_unitConstPot V] with x h1 h2 ha hs1 hs2 hf hv
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, ha, Pi.add_apply, hs1, hs2, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hf, hv]; dsimp [expSolSeed]
  rw [← mul_assoc, mul_comm I (-I)]; simp [Complex.I_mul_I]
private lemma inner_constPot_expSolH1 (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) (c₁ c₂ : ℂ) :
    ⟪unitConstPot V, ((expSolSeed V hlam c₁ c₂).toH1 : L2Unit)⟫_ℂ =
      c₁ * I * star V * ((Complex.exp (-I * lam) - 1) / lam) +
        c₂ * (((‖V‖ ^ 2 : ℝ) : ℂ) / lam) * (I * ((Complex.exp (-I * lam) - 1) / lam) - 1) := by
  have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam
  have hinte : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-I * lam * x)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hexp : ∫ x in (0 : ℝ)..1, Complex.exp (-I * lam * x) =
      I * ((Complex.exp (-I * lam) - 1) / lam) := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ ((hasDerivAt_cexp_const_mul (-I * lam)
      x).div_const _).congr_deriv (mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
        hlc))) hinte]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hlc, I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring
  rw [inner_unitConstPot_left, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae (expSolSeed V hlam c₁ c₂).coeFn, ← integral_Ioc_eq_integral_Ioo,
    ← integral_of_le zero_le_one]; dsimp [expSolSeed, expSolFun]
  rw [integral_add (hinte.const_mul c₁) ((hinte.sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sub hinte
    intervalIntegrable_const, hexp, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    Complex.ofReal_one, ← star_mul_eq_normSq V]; field_simp [hlc]; rw [Complex.star_def]; ring

private def expSysMatrix (V : ℂ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let q := (Complex.exp (-I * (lam : ℂ)) - 1) / (lam : ℂ)
  !![2 + ((lam : ℂ) + star V) * q, V * q + (((‖V‖ ^ 2 : ℝ) : ℂ) / lam) * (q + I);
     2 + star V * q, 2 + (((‖V‖ ^ 2 : ℝ) : ℂ) / lam) * (q + I)]
private lemma det_expSysMatrix (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) :
    (expSysMatrix V lam).det = unitConstCharExplicit V lam := by
  rw [expSysMatrix, unitConstCharExplicit_of_ne_zero V hlam]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← Complex.ofReal_pow, ← star_mul_eq_normSq V]
  field_simp [Complex.ofReal_ne_zero.2 hlam]; ring
private lemma expSolH1_sys_iff (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) (c₁ c₂ : ℂ) :
    (((expSolSeed V hlam c₁ c₂).toH1 : L2Unit) ∈ (unitConstPiOp V).domain ∧
        c₂ = -unitPsi1 (unitConstPot V) (expSolSeed V hlam c₁ c₂).toH1) ↔
      expSysMatrix V lam *ᵥ ![c₁, c₂] = 0 := by
  have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam
  rw [constDomain_iff, constPsi1_iff, funext_iff, Fin.forall_fin_two]
  have hrow : (expSysMatrix V lam *ᵥ ![c₁, c₂]) 0 = unitTrace1 (expSolSeed V hlam c₁ c₂).toH1 +
      unitTrace0 (expSolSeed V hlam c₁ c₂).toH1 -
      I * ⟪unitConstPot V, ((expSolSeed V hlam c₁ c₂).toH1 : L2Unit)⟫_ℂ ∧
    (expSysMatrix V lam *ᵥ ![c₁, c₂]) 1 = 2 * c₂ + 2 * unitTrace0 (expSolSeed V hlam c₁ c₂).toH1 -
      I * ⟪unitConstPot V, ((expSolSeed V hlam c₁ c₂).toH1 : L2Unit)⟫_ℂ := by
    constructor <;> (try rw [H1Seed.trace1]) <;>
      (rw [H1Seed.trace0, inner_constPot_expSolH1, expSysMatrix]; dsimp [expSolSeed, expSolFun]
       simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
       field_simp [hlc]; ring_nf; simp [Complex.I_sq]; ring)
  simp only [Pi.zero_apply, hrow.1, hrow.2]

private lemma mem_pointSpectrum_zero_iff (V : ℂ) :
    (0 : ℂ) ∈ (unitConstPiOp V).pointSpectrum ↔ V = 2 * I := by
  refine ⟨fun ⟨ψ, hψ_ne, hψ⟩ ↦ ?_, fun hV ↦ ?_⟩
  · rw [zero_smul] at hψ; obtain ⟨c₁, c₂, hψ_eq, hpsi⟩ := eigvec_zero_eq_linSol hψ
    have hbc := (constDomain_iff V (linSolSeed V c₁ c₂).toH1).1 (hψ_eq ▸ ψ.2)
    have hps := (constPsi1_iff V c₂ (linSolSeed V c₁ c₂).toH1).1 hpsi
    rw [H1Seed.trace0, H1Seed.trace1, inner_constPot_linSolH1] at hbc
    rw [H1Seed.trace0, inner_constPot_linSolH1] at hps; dsimp [linSolSeed] at hbc hps
    by_cases hV : V = 2 * I; · exact hV
    · have hc2 : c₂ = 0 := (mul_eq_zero.1 (by linear_combination hps - hbc :
        (I * V + 2) * c₂ = 0)).resolve_left fun h0 ↦
        hV <| by linear_combination -I * h0 + V * Complex.I_sq
      have hc1 : c₁ = 0 := (mul_eq_zero.1 (by rw [hc2] at hps; linear_combination hps :
        (2 - I * starRingEnd ℂ V) * c₁ = 0)).resolve_left fun h0 ↦ hV <| by
        have h2 : starRingEnd ℂ (2 : ℂ) = 2 := Complex.ext (by simp) (by simp)
        have hs : 2 + I * V = 0 := by
          simpa [Complex.conj_I, h2] using congrArg (starRingEnd ℂ) h0
        linear_combination -I * hs + V * Complex.I_sq
      exfalso; apply hψ_ne; rw [hψ_eq, hc1, hc2]; refine Lp.ext ?_; filter_upwards
        [(linSolSeed V 0 0).coeFn, Lp.coeFn_zero ℂ 2 unitMeasure] with t ht hz
      rw [ht, hz]; simp [linSolSeed]
  · subst hV; refine ⟨⟨((linSolSeed (2 * I) 1 0).toH1 : L2Unit), (resonant_linSol_spec 1 0).1⟩,
      fun h0 ↦ ?_, by simpa using (resonant_linSol_spec 1 0).2 _⟩
    have h := congrArg (unitTrace0 ·) (Subtype.ext h0 : (linSolSeed (2 * I) 1 0).toH1 = 0)
    rw [map_zero, H1Seed.trace0] at h; simp [linSolSeed] at h

/-- **Eigenvalue criterion**: `λ ∈ σ_p(A(V, 0, π)) ↔ unitConstCharExplicit V λ = 0`. -/
theorem mem_pointSpectrum_unitConstPiOp_iff (V : ℂ) (lam : ℝ) :
    (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum ↔ unitConstCharExplicit V lam = 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simp only [Complex.ofReal_zero, mem_pointSpectrum_zero_iff,
      unitConstCharExplicit_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero,
      ← spectralChar_eq_one_iff]
    exact ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ (congrArg Complex.re h).symm⟩
  · refine ⟨fun ⟨ψ, hψ_ne, hψ⟩ ↦ ?_, fun hchi ↦ ?_⟩
    · let ψH : h1UnitSubmodule := ⟨(ψ : L2Unit), (mem_unitNonlocalOp_domain_iff.1 ψ.2).1⟩
      let c₁ := unitTrace0 ψH; let c₂ := -unitPsi1 (unitConstPot V) ψH
      have hwd := (const_maxOp_eq_smul_iff V (lam : ℂ) c₂ ψH rfl).1
        ((constPiOp_apply ψ (mem_unitNonlocalOp_domain_iff.1 ψ.2).1).symm.trans hψ)
      have hψ_eq := h1_eq_of_weakDeriv_eq ψH (expSolSeed V hlam c₁ c₂).toH1 hwd
        (unitWeakDeriv_expSolH1 V hlam c₁ c₂)
        (by rw [H1Seed.trace0]; simp [expSolSeed, expSolFun, c₁])
      have hsys := (expSolH1_sys_iff V hlam c₁ c₂).1
        ⟨hψ_eq ▸ ψ.2, by rw [← (Subtype.ext hψ_eq : ψH = (expSolSeed V hlam c₁ c₂).toH1)]⟩
      rw [← det_expSysMatrix V hlam]
      exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨![c₁, c₂], fun hc0 ↦ hψ_ne <| by
        rw [hψ_eq, show c₁ = 0 by simpa using congrFun hc0 0,
          show c₂ = 0 by simpa using congrFun hc0 1]
        refine Lp.ext ?_; filter_upwards [(expSolSeed V hlam 0 0).coeFn,
          Lp.coeFn_zero ℂ 2 unitMeasure] with t ht hz; rw [ht, hz]; simp [expSolSeed, expSolFun],
        hsys⟩
    · rw [← det_expSysMatrix V hlam] at hchi
      obtain ⟨c, hc_ne, hsys⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hchi
      rw [← (by ext i; fin_cases i <;> rfl : ![c 0, c 1] = c)] at hsys
      obtain ⟨hdom, hpsi⟩ := (expSolH1_sys_iff V hlam (c 0) (c 1)).2 hsys
      refine ⟨⟨((expSolSeed V hlam (c 0) (c 1)).toH1 : L2Unit), hdom⟩, fun h0 ↦ ?_, ?_⟩
      · have hH0 : (expSolSeed V hlam (c 0) (c 1)).toH1 = 0 := Subtype.ext h0
        have hc0 : c 0 = 0 := by
          have h := congrArg (unitTrace0 ·) hH0; rw [map_zero, H1Seed.trace0] at h
          simpa [expSolSeed, expSolFun] using h
        refine hc_ne (funext fun i ↦ ?_); fin_cases i
        · exact hc0
        · change c 1 = 0; rw [hpsi, hH0, map_zero, neg_zero]
      · rw [constPiOp_apply _ (expSolSeed V hlam (c 0) (c 1)).toH1.2,
          const_maxOp_eq_smul_iff V (lam : ℂ) (c 1) _ hpsi, unitWeakDeriv_expSolH1]

/-- **Equation `(3.12)`**: for `λ ≠ 0`, `χ(λ) = 0 ↔ (e^{-iλ} - 1)/λ = -2 / (λ - 2i S(V))`. -/
theorem unitConstCharExplicit_eq_zero_iff_div (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) :
    unitConstCharExplicit V lam = 0 ↔ (Complex.exp (-I * (lam : ℂ)) - 1) / (lam : ℂ) =
      -2 / ((lam : ℂ) - 2 * I * (spectralChar V : ℂ)) := by
  have hden : (lam : ℂ) - 2 * I * (spectralChar V : ℂ) ≠ 0 := fun h0 ↦
    hlam (by simpa using congrArg Complex.re h0)
  rw [unitConstCharExplicit_eq V hlam]
  exact ⟨fun h ↦ eq_div_of_mul_eq hden (mul_left_cancel₀ two_ne_zero <| by linear_combination h),
    fun h ↦ by linear_combination 2 * (eq_div_iff hden).1 h⟩

/-- Real trigonometric form of `χ(λ) = 0` for `λ ≠ 0`: `S(V) sin(λ/2) = (λ/2) cos(λ/2)`. -/
theorem unitConstCharExplicit_eq_zero_iff_sin_cos (V : ℂ) {lam : ℝ} (hlam : lam ≠ 0) :
    unitConstCharExplicit V lam = 0 ↔
      spectralChar V * Real.sin (lam / 2) = (lam / 2) * Real.cos (lam / 2) := by
  set t := lam / 2
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero hlam two_ne_zero)
  have hexp_mul : Complex.exp (I * (t : ℂ)) * (Complex.exp (-I * (2 * (t : ℂ))) - 1) =
      Complex.exp (-I * (t : ℂ)) - Complex.exp (I * (t : ℂ)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  have hexp_pos : Complex.exp (I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
    simpa [mul_comm I] using Complex.exp_mul_I (t : ℂ)
  have hexp_neg : Complex.exp (-I * (t : ℂ)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * I := by
    simpa [mul_comm I, sub_eq_add_neg, Complex.cos_neg, Complex.sin_neg] using
      Complex.exp_mul_I ((-t : ℝ) : ℂ)
  have hmul : (t : ℂ) * Complex.exp (I * (t : ℂ)) * unitConstCharExplicit V lam =
      4 * (((t * Real.cos t - spectralChar V * Real.sin t : ℝ) : ℂ)) := by
    rw [unitConstCharExplicit_eq V hlam,
      show (lam : ℂ) = 2 * (t : ℂ) by dsimp [t]; push_cast; ring]
    calc (t : ℂ) * Complex.exp (I * (t : ℂ)) * (4 + 2 * ((Complex.exp (-I * (2 * (t : ℂ))) - 1) /
            (2 * (t : ℂ))) * (2 * (t : ℂ) - 2 * I * (spectralChar V : ℂ)))
        = 4 * (t : ℂ) * Complex.exp (I * (t : ℂ)) + 2 * (Complex.exp (I * (t : ℂ)) *
            (Complex.exp (-I * (2 * (t : ℂ))) - 1)) * ((t : ℂ) - I * (spectralChar V : ℂ)) := by
          field_simp [htc]
      _ = 4 * (((t * Real.cos t - spectralChar V * Real.sin t : ℝ) : ℂ)) := by
          rw [hexp_mul, hexp_pos, hexp_neg]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [← mul_eq_zero_iff_left (mul_ne_zero htc (Complex.exp_ne_zero _)), hmul, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero, sub_eq_zero]; exact eq_comm

/-! ### Isospectrality (`lines 1379–1386`) -/
/-- Potentials with equal spectral characteristics generate the same point spectrum. -/
theorem pointSpectrum_unitConstPiOp_eq_of_spectralChar_eq {V₁ V₂ : ℂ}
    (hS : spectralChar V₁ = spectralChar V₂) :
    (unitConstPiOp V₁).pointSpectrum = (unitConstPiOp V₂).pointSpectrum := by
  ext z; by_cases him : z.im = 0
  · obtain ⟨lam, rfl⟩ : ∃ lam : ℝ, z = (lam : ℂ) := ⟨z.re, Complex.ext rfl (by simp [him])⟩
    rw [mem_pointSpectrum_unitConstPiOp_iff, mem_pointSpectrum_unitConstPiOp_iff]
    by_cases hlam : lam = 0
    · subst hlam; simp [unitConstCharExplicit_zero, hS]
    · simp [unitConstCharExplicit_eq _ hlam, hS]
  · exact ⟨fun h ↦ False.elim (him (im_eq_zero_of_mem_spectrum_unitConstPiOp _
        ((spectrum_unitConstPiOp_eq_pointSpectrum _).symm ▸ h))),
      fun h ↦ False.elim (him (im_eq_zero_of_mem_spectrum_unitConstPiOp _
        ((spectrum_unitConstPiOp_eq_pointSpectrum _).symm ▸ h)))⟩
/-- Potentials with equal spectral characteristics are isospectral. -/
theorem spectrum_unitConstPiOp_eq_of_spectralChar_eq {V₁ V₂ : ℂ}
    (hS : spectralChar V₁ = spectralChar V₂) :
    (unitConstPiOp V₁).spectrum = (unitConstPiOp V₂).spectrum := by
  rw [spectrum_unitConstPiOp_eq_pointSpectrum, spectrum_unitConstPiOp_eq_pointSpectrum]
  exact pointSpectrum_unitConstPiOp_eq_of_spectralChar_eq hS
/-- Whenever `S(V) = 0`, `σ_p(A(V, 0, π)) = {(2n - 1)π | n ∈ ℤ}`. -/
theorem pointSpectrum_unitConstPiOp_of_spectralChar_eq_zero {V : ℂ} (hS : spectralChar V = 0) :
    (unitConstPiOp V).pointSpectrum =
      Set.range fun n : ℤ ↦ (((2 * n - 1 : ℤ) * Real.pi : ℝ) : ℂ) := by
  rw [pointSpectrum_unitConstPiOp_eq_of_spectralChar_eq (V₁ := V) (V₂ := 0)
    (hS.trans spectralChar_zero.symm), ← spectrum_unitConstPiOp_eq_pointSpectrum,
    unitConstPiOp_zero, spectrum_unitAlphaOp_eq]
  ext z; refine exists_congr fun n ↦ ?_; dsimp only
  rw [show ((unitAlphaEigval Real.pi n : ℝ) : ℂ) = (((2 * n - 1 : ℤ) * Real.pi : ℝ) : ℂ) by
    rw [unitAlphaEigval_def]; push_cast; ring]
/-- Whenever `S(V) = 0`, `σ(A(V, 0, π)) = {(2n - 1)π | n ∈ ℤ}`. -/
theorem spectrum_unitConstPiOp_of_spectralChar_eq_zero {V : ℂ} (hS : spectralChar V = 0) :
    (unitConstPiOp V).spectrum = Set.range fun n : ℤ ↦ (((2 * n - 1 : ℤ) * Real.pi : ℝ) : ℂ) :=
  spectrum_unitConstPiOp_eq_pointSpectrum V ▸
    pointSpectrum_unitConstPiOp_of_spectralChar_eq_zero hS
/-- Spectrum of `A(0, 0, π)`: `σ(A(0, 0, π)) = {(2n - 1)π | n ∈ ℤ}`. -/
theorem spectrum_unitConstPiOp_zero_eq :
    (unitConstPiOp 0).spectrum = Set.range fun n : ℤ ↦ (((2 * n - 1 : ℤ) * Real.pi : ℝ) : ℂ) :=
  spectrum_unitConstPiOp_of_spectralChar_eq_zero spectralChar_zero
/-- Isospectrality example (`lines 1383–1386`): `σ(A(4i, 0, π)) = {(2n - 1)π | n ∈ ℤ}`. -/
theorem spectrum_unitConstPiOp_four_mul_I_eq :
    (unitConstPiOp (4 * I)).spectrum =
      Set.range fun n : ℤ ↦ (((2 * n - 1 : ℤ) * Real.pi : ℝ) : ℂ) :=
  spectrum_unitConstPiOp_of_spectralChar_eq_zero spectralChar_four_mul_I

/-! ### Trigonometric characteristic function `F(ξ)` (`(3.13)` and `(6.15)`) -/
/-- Normalized tangent-sinc `F(ξ) = tan((π/4)ξ) / ((π/4)ξ)` (`(3.13)`), extended by `F(0) = 1`. -/
def sincTanFun (ξ : ℝ) : ℝ :=
  if ξ = 0 then 1 else Real.tan (Real.pi / 4 * ξ) / (Real.pi / 4 * ξ)
/-- Definitional unfolding of `sincTanFun`. -/
theorem sincTanFun_def (ξ : ℝ) :
    sincTanFun ξ = if ξ = 0 then 1 else Real.tan (Real.pi / 4 * ξ) / (Real.pi / 4 * ξ) := by rfl
@[simp, grind =] theorem sincTanFun_zero : sincTanFun 0 = 1 := by simp [sincTanFun_def]
/-- Evaluation of `sincTanFun` at `ξ ≠ 0`. -/
theorem sincTanFun_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    sincTanFun ξ = Real.tan (Real.pi / 4 * ξ) / (Real.pi / 4 * ξ) := by simp [sincTanFun_def, hξ]
/-- Evenness `F(-ξ) = F(ξ)`. -/
@[simp, grind =] theorem sincTanFun_neg (ξ : ℝ) : sincTanFun (-ξ) = sincTanFun ξ := by
  by_cases hξ : ξ = 0; · subst hξ; simp
  · rw [sincTanFun_of_ne_zero (neg_ne_zero.2 hξ), sincTanFun_of_ne_zero hξ]
    simp only [mul_neg, Real.tan_neg, div_neg]; ring
/-- Continuity of `sincTanFun` at `ξ = 0`. -/
theorem continuousAt_sincTanFun_zero : ContinuousAt sincTanFun 0 := by
  have ht : Tendsto (fun t : ℝ ↦ Real.tan t / t) (𝓝[≠] 0) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 (by simpa using Real.hasDerivAt_tan (x := 0) (by simp)))
      |>.congr' (eventually_nhdsWithin_of_forall fun t _ ↦ by
        simp [Real.tan_zero, div_eq_inv_mul])
  have hmul : Tendsto (fun ξ : ℝ ↦ Real.pi / 4 * ξ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
        simpa using ((continuous_const_mul (Real.pi / 4)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))),
      eventually_nhdsWithin_of_forall fun _ hξ ↦ mul_ne_zero (by positivity) hξ⟩
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, sincTanFun_zero]
  exact (ht.comp hmul).congr' (eventually_nhdsWithin_of_forall fun _ hξ ↦
    (sincTanFun_of_ne_zero hξ).symm)
/-- Continuity of `sincTanFun` wherever `cos((π/4) ξ) ≠ 0`. -/
theorem continuousAt_sincTanFun {ξ : ℝ} (hcos : Real.cos (Real.pi / 4 * ξ) ≠ 0) :
    ContinuousAt sincTanFun ξ := by
  by_cases hξ : ξ = 0; · subst hξ; exact continuousAt_sincTanFun_zero
  · have hmul : Real.pi / 4 * ξ ≠ 0 := mul_ne_zero (by positivity) hξ
    exact (((Real.hasDerivAt_tan hcos).continuousAt.comp (by fun_prop : ContinuousAt
      (fun t : ℝ ↦ Real.pi / 4 * t) ξ)).div (by fun_prop) hmul).congr_of_eventuallyEq
      ((eventually_ne_nhds hξ).mono fun _ ht ↦ sincTanFun_of_ne_zero ht)
/-- **Equation `(3.13)`**: for `S(V) ≠ 0`, `λ ∈ σ_p(A(V, 0, π))` iff `cos(λ/2) ≠ 0` and
`F((2/π) λ) = S(V)⁻¹`. -/
theorem mem_pointSpectrum_unitConstPiOp_iff_sincTanFun {V : ℂ} (hS : spectralChar V ≠ 0)
    (lam : ℝ) : (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum ↔
      Real.cos (lam / 2) ≠ 0 ∧ sincTanFun (2 / Real.pi * lam) = (spectralChar V)⁻¹ := by
  rw [mem_pointSpectrum_unitConstPiOp_iff]
  by_cases hlam : lam = 0
  · subst hlam; simp only [unitConstCharExplicit_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
      sub_eq_zero, mul_zero, zero_div, Real.cos_zero, ne_eq, one_ne_zero, not_false_eq_true,
      sincTanFun_zero, true_and]
    exact ⟨fun h ↦ by simp [show spectralChar V = 1 by simpa [Complex.ext_iff, eq_comm] using h],
      fun h ↦ by simp [show spectralChar V = 1 by simpa using (congrArg (· ⁻¹) h).symm]⟩
  · rw [unitConstCharExplicit_eq_zero_iff_sin_cos V hlam, sincTanFun_of_ne_zero (mul_ne_zero
      (by positivity) hlam), show Real.pi / 4 * (2 / Real.pi * lam) = lam / 2 by
      field_simp [Real.pi_ne_zero]; ring, Real.tan_eq_sin_div_cos]
    have ht : lam / 2 ≠ 0 := div_ne_zero hlam two_ne_zero
    refine ⟨fun h ↦ ?_, fun ⟨hc, heq⟩ ↦ by field_simp [hc, ht, hS] at heq; linarith⟩
    have hc : Real.cos (lam / 2) ≠ 0 := fun hc0 ↦ by
      rw [hc0, mul_zero] at h; have h1 := Real.sin_sq_add_cos_sq (lam / 2)
      rw [(mul_eq_zero.1 h).resolve_left hS, hc0] at h1; norm_num at h1
    exact ⟨hc, by field_simp [hc, ht, hS]; linarith⟩
/-- **Equation `(6.15)`**: for `S(V) ≠ 0`, `λ ≠ 0`, `λ ∈ σ_p(A(V, 0, π))` iff `cos(λ/2) ≠ 0`
and `tan(λ/2) / (λ/2) = S(V)⁻¹`. -/
theorem mem_pointSpectrum_unitConstPiOp_iff_tan_div {V : ℂ} (hS : spectralChar V ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) : (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum ↔
      Real.cos (lam / 2) ≠ 0 ∧ Real.tan (lam / 2) / (lam / 2) = (spectralChar V)⁻¹ := by
  rw [mem_pointSpectrum_unitConstPiOp_iff_sincTanFun hS lam,
    sincTanFun_of_ne_zero (mul_ne_zero (by positivity) hlam),
    show Real.pi / 4 * (2 / Real.pi * lam) = lam / 2 by field_simp [Real.pi_ne_zero]; ring]
/-- Spectral symmetry (`lines 1411–1416`, `line 1448`). -/
theorem neg_mem_pointSpectrum_unitConstPiOp_iff (V : ℂ) (lam : ℝ) :
    (-lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum ↔
      (lam : ℂ) ∈ (unitConstPiOp V).pointSpectrum := by
  rw [show (-lam : ℂ) = ((-lam : ℝ) : ℂ) by push_cast; rfl, mem_pointSpectrum_unitConstPiOp_iff,
    mem_pointSpectrum_unitConstPiOp_iff, unitConstCharExplicit_neg]; exact star_eq_zero

/-! ### Resonant potential `V = 2i` and double zero eigenvalue (`lines 1417–1429`) -/
/-- Resonant constant nonlocal potential `V = 2i` (`Definition line 1428`). -/
def resonantConstPot : ℂ := 2 * I
/-- Definitional unfolding of `resonantConstPot`. -/
theorem resonantConstPot_def : resonantConstPot = 2 * I := by rfl
/-- Predicate identifying the resonant constant potential `V = 2i`. -/
def IsResonantConstPot (V : ℂ) : Prop := V = 2 * I
/-- Definitional unfolding of `IsResonantConstPot`. -/
theorem isResonantConstPot_def (V : ℂ) : IsResonantConstPot V = (V = 2 * I) := by rfl
@[simp, grind =] theorem isResonantConstPot_iff {V : ℂ} : IsResonantConstPot V ↔ V = 2 * I :=
  Iff.rfl
/-- `F(0) = S(V)⁻¹` holds iff `V = 2i` (`Statement lines 1417–1421`). -/
theorem sincTanFun_zero_eq_inv_spectralChar_iff (V : ℂ) :
    (spectralChar V ≠ 0 ∧ sincTanFun 0 = (spectralChar V)⁻¹) ↔ V = 2 * I := by
  rw [sincTanFun_zero, ← spectralChar_eq_one_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using (congrArg (· ⁻¹) h).symm,
    fun h ↦ ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩⟩
/-- **Statement (`lines 1417–1421`)**: `0 ∈ σ_p(A(V, 0, π))` if and only if `V = 2i`. -/
theorem zero_mem_pointSpectrum_unitConstPiOp_iff (V : ℂ) :
    (0 : ℂ) ∈ (unitConstPiOp V).pointSpectrum ↔ V = 2 * I := mem_pointSpectrum_zero_iff V
/-- First zero eigenfunction `ψ₁(x) = 1` for `V = 2i` (`line 1425`). -/
def resonantEigenfun1 : L2Unit := unitConstPot 1
/-- Definitional unfolding of `resonantEigenfun1`. -/
theorem resonantEigenfun1_def : resonantEigenfun1 = unitConstPot 1 := by rfl
/-- Almost-everywhere value of `resonantEigenfun1` on `(0, 1)`. -/
theorem coeFn_resonantEigenfun1 :
    (resonantEigenfun1 : ℝ → ℂ) =ᵐ[unitMeasure] fun _ ↦ (1 : ℂ) := coeFn_unitConstPot 1
private lemma resFun2_cont : Continuous fun x : ℝ ↦ (x : ℂ) - 1 / 2 := by fun_prop
/-- Second zero eigenfunction `ψ₂(x) = x - 1/2` for `V = 2i` (`line 1425`). -/
def resonantEigenfun2 : L2Unit :=
  (unitMemLp_of_continuousOn resFun2_cont.continuousOn).toLp fun x : ℝ ↦ (x : ℂ) - 1 / 2
/-- Almost-everywhere value of `resonantEigenfun2` on `(0, 1)`. -/
theorem coeFn_resonantEigenfun2 :
    (resonantEigenfun2 : ℝ → ℂ) =ᵐ[unitMeasure] fun x ↦ (x : ℂ) - 1 / 2 :=
  (unitMemLp_of_continuousOn resFun2_cont.continuousOn).coeFn_toLp
private lemma resonantEigenfun1_eq_linSol :
    resonantEigenfun1 = ((linSolSeed (2 * I) 1 0).toH1 : L2Unit) := by
  refine Lp.ext ?_; filter_upwards [coeFn_resonantEigenfun1, (linSolSeed (2 * I) 1 0).coeFn]
    with x h1 h2; rw [h1, h2]; simp [linSolSeed]
private lemma resonantEigenfun2_eq_linSol :
    resonantEigenfun2 = ((linSolSeed (2 * I) (-1 / 2) (1 / 2)).toH1 : L2Unit) := by
  refine Lp.ext ?_; filter_upwards [coeFn_resonantEigenfun2,
    (linSolSeed (2 * I) (-1 / 2) (1 / 2)).coeFn] with x h1 h2
  rw [h1, h2]; dsimp [linSolSeed]; ring_nf; simp [Complex.I_sq]
private lemma res_spec {ψ : L2Unit} {c₁ c₂ : ℂ}
    (h : ψ = ((linSolSeed (2 * I) c₁ c₂).toH1 : L2Unit)) :
    ψ ∈ (unitConstPiOp (2 * I)).domain ∧ ∀ hd, unitConstPiOp (2 * I) ⟨ψ, hd⟩ = 0 := by
  subst h; exact resonant_linSol_spec c₁ c₂
/-- `resonantEigenfun1` belongs to `(unitConstPiOp (2 * I)).domain`. -/
theorem resonantEigenfun1_mem_domain : resonantEigenfun1 ∈ (unitConstPiOp (2 * I)).domain :=
  (res_spec resonantEigenfun1_eq_linSol).1
/-- `resonantEigenfun2` belongs to `(unitConstPiOp (2 * I)).domain`. -/
theorem resonantEigenfun2_mem_domain : resonantEigenfun2 ∈ (unitConstPiOp (2 * I)).domain :=
  (res_spec resonantEigenfun2_eq_linSol).1
/-- Eigenvalue equation `A(2i, 0, π) ψ₁ = 0`. -/
theorem unitConstPiOp_resonantEigenfun1 :
    unitConstPiOp (2 * I) ⟨resonantEigenfun1, resonantEigenfun1_mem_domain⟩ = 0 :=
  (res_spec resonantEigenfun1_eq_linSol).2 _
/-- Eigenvalue equation `A(2i, 0, π) ψ₂ = 0`. -/
theorem unitConstPiOp_resonantEigenfun2 :
    unitConstPiOp (2 * I) ⟨resonantEigenfun2, resonantEigenfun2_mem_domain⟩ = 0 :=
  (res_spec resonantEigenfun2_eq_linSol).2 _
/-- Orthogonality `⟪ψ₁, ψ₂⟫_{L²} = 0` (`line 1424`). -/
theorem inner_resonantEigenfun1_resonantEigenfun2 :
    ⟪resonantEigenfun1, resonantEigenfun2⟫_ℂ = 0 := by
  rw [resonantEigenfun1_def, inner_unitConstPot_left, star_one, one_mul, integral_of_le
    zero_le_one, integral_Ioc_eq_integral_Ioo, integral_congr_ae coeFn_resonantEigenfun2,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one, integral_sub ((by fun_prop :
      Continuous fun x : ℝ ↦ (x : ℂ)).intervalIntegrable 0 1) intervalIntegrable_const,
    integral_ofReal, integral_id, intervalIntegral.integral_const]; norm_num
/-- Nonvanishing of `resonantEigenfun1`. -/
theorem resonantEigenfun1_ne_zero : resonantEigenfun1 ≠ 0 := fun h0 ↦ by
  have h := congrArg (⟪resonantEigenfun1, ·⟫_ℂ) h0
  rw [inner_zero_right, resonantEigenfun1_def, inner_unitConstPot_self] at h; norm_num at h
/-- Nonvanishing of `resonantEigenfun2`. -/
theorem resonantEigenfun2_ne_zero : resonantEigenfun2 ≠ 0 := fun h0 ↦ by
  have h := congrArg (unitTrace0 ·) (Subtype.ext (resonantEigenfun2_eq_linSol.symm.trans h0) :
    (linSolSeed (2 * I) (-1 / 2) (1 / 2)).toH1 = 0)
  rw [map_zero, H1Seed.trace0] at h; simp [linSolSeed] at h
/-- Exact `0`-eigenspace characterization: `ker(A(2i, 0, π) - 0 I) = span {ψ₁, ψ₂}`. -/
theorem ker_smulSub_unitConstPiOp_resonant_eq :
    LinearMap.ker ((unitConstPiOp (2 * I)).smulSub 0) = Submodule.span ℂ
      {⟨resonantEigenfun1, resonantEigenfun1_mem_domain⟩,
       ⟨resonantEigenfun2, resonantEigenfun2_mem_domain⟩} := by
  refine le_antisymm (fun ψ hψ ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero] at hψ
    obtain ⟨c₁, c₂, hψ_eq, _⟩ := eigvec_zero_eq_linSol hψ
    have hlin : (ψ : L2Unit) = (c₁ + c₂) • resonantEigenfun1 + (2 * c₂) • resonantEigenfun2 := by
      rw [hψ_eq]; refine Lp.ext ?_; filter_upwards [(linSolSeed (2 * I) c₁ c₂).coeFn,
        Lp.coeFn_add ((c₁ + c₂) • resonantEigenfun1) ((2 * c₂) • resonantEigenfun2),
        Lp.coeFn_smul (c₁ + c₂) resonantEigenfun1, Lp.coeFn_smul (2 * c₂) resonantEigenfun2,
        coeFn_resonantEigenfun1, coeFn_resonantEigenfun2] with x hx ha hs1 hs2 he1 he2
      rw [hx, ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        he1, he2]; dsimp [linSolSeed]; ring_nf; simp [Complex.I_sq]
    rw [show ψ = (c₁ + c₂) • ⟨resonantEigenfun1, resonantEigenfun1_mem_domain⟩ +
      (2 * c₂) • ⟨resonantEigenfun2, resonantEigenfun2_mem_domain⟩ from Subtype.ext hlin]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro x (rfl | rfl) <;> exact LinearMap.mem_ker.2 <| by simp only [LinearPMap.smulSub_apply,
      zero_smul, zero_sub, neg_eq_zero, unitConstPiOp_resonantEigenfun1,
      unitConstPiOp_resonantEigenfun2]
/-- **Statement (`lines 1422–1423`)**: `λ = 0` has multiplicity `2` for `V = 2i`. -/
theorem finrank_ker_smulSub_unitConstPiOp_resonant :
    Module.finrank ℂ (LinearMap.ker ((unitConstPiOp (2 * I)).smulSub 0)) = 2 := by
  let v : Fin 2 → (unitConstPiOp (2 * I)).domain := ![⟨resonantEigenfun1,
    resonantEigenfun1_mem_domain⟩, ⟨resonantEigenfun2, resonantEigenfun2_mem_domain⟩]
  have hsp : Submodule.span ℂ (Set.range v) = Submodule.span ℂ {⟨resonantEigenfun1,
      resonantEigenfun1_mem_domain⟩, ⟨resonantEigenfun2, resonantEigenfun2_mem_domain⟩} := by
    congr 1; ext x; simp [v]; tauto
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have hv : a 0 • resonantEigenfun1 + a 1 • resonantEigenfun2 = 0 := by
      simpa [v, Fin.sum_univ_two] using congrArg Subtype.val ha
    have h0 : a 0 = 0 := by
      have h := congrArg (⟪resonantEigenfun1, ·⟫_ℂ) hv
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right,
        inner_resonantEigenfun1_resonantEigenfun2, mul_zero, add_zero, resonantEigenfun1_def,
        inner_unitConstPot_self] at h; norm_num at h; exact h
    have h1 : a 1 = 0 := (smul_eq_zero.1 <| by simpa [h0] using hv).resolve_right
      resonantEigenfun2_ne_zero
    intro i; fin_cases i <;> [exact h0; exact h1]
  rw [ker_smulSub_unitConstPiOp_resonant_eq, ← hsp, finrank_span_eq_card hli, Fintype.card_fin]

end
end Papers.arxiv_2312_15775
