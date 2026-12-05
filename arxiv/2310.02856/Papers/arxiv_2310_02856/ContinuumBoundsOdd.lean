module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ContinuumBoundsEven

/-!
# Odd-$\alpha$ Multi-Dimensional Continuum Low-Energy Velocity Bounds

This module formalizes the odd-$\alpha$ continuum low-energy velocity bounds of Section 2.2
(`\label{sec:nd}`, lines 332–369) of Andrew Osborne, Chao Yin, and Andrew Lucas,
*Locality bounds for quantum dynamics at low energy* (`arXiv:2310.02856v1`), in Lean with standard
axioms.

## Main declarations

* **Mixed pair momentum operators and Plancherel sum**: `momCoordPairTotPowOp`,
  `momCoordPairTotPowOp_def`, `mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp`,
  `schwartz_mem_momCoordPairTotPowOp_domain`, `sum_norm_sq_momCoordPairTotPowOp_eq`.
* **Odd-$\alpha$ velocity commutator, sesquilinear form, and Ehrenfest identity**:
  `schwartzVelOdd`, `schwartzVelOdd_apply`, `commutator_posOp_schwartzHamOdd`,
  `velocityFormOdd`, `velocityFormOdd_schwartz_eq`, `ehrenfest_posOp_schwartzHamOdd`,
  `lowEnergyVelExpOdd`.
* **Headline odd-$\alpha$ coordinate velocity bound and intended-domain witness**:
  `norm_oddCrossTerm_lowEnergy_le`, `norm_oddDiagTerm_lowEnergy_le`,
  `norm_lowEnergyVelExpOdd_le`, `exists_continuumOdd_witness`.

## Source correspondence

* `main.tex`, Subsection 2.2 (`\label{sec:nd}`, lines 332–369):
  `\label{eqn:ddjen}`, and
  line 366.

## Formalization Notes

None in the odd-$\alpha$ derivation (see `ContinuumBoundsEven.lean` for the even-$\alpha$
commutator erratum).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv
  LinearPMap NNReal

namespace Papers.arxiv_2310_02856

section OddAlpha

private lemma linearPMap_eq_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A B : E →ₗ.[ℂ] E} (h : A = B) (x : E) (hx : x ∈ A.domain) (hx' : x ∈ B.domain) :
    A ⟨x, hx⟩ = B ⟨x, hx'⟩ := by
  subst h; rfl

private lemma totMomPowOp_eq_of_eq {d m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : u ∈ (totMomPowOp d m₁).domain) (h₂ : u ∈ (totMomPowOp d m₂).domain) :
    totMomPowOp d m₁ ⟨u, h₁⟩ = totMomPowOp d m₂ ⟨u, h₂⟩ := by
  subst hm; rfl

private lemma momCoordTotPowOp_eq_of_eq {d m₁ m₂ : ℕ} (i : Fin d) (hm : m₁ = m₂)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : u ∈ (momCoordTotPowOp d i m₁).domain) (h₂ : u ∈ (momCoordTotPowOp d i m₂).domain) :
    momCoordTotPowOp d i m₁ ⟨u, h₁⟩ = momCoordTotPowOp d i m₂ ⟨u, h₂⟩ := by
  subst hm; rfl

private lemma inner_l2BoundedRealMul_conj {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (u w : Lp ℂ 2 μ) :
    ⟪w, l2BoundedRealMul μ f hf_meas ha hfa hfb u⟫_ℂ =
      starRingEnd ℂ ⟪u, l2BoundedRealMul μ f hf_meas ha hfa hfb w⟫_ℂ := by
  set F := l2BoundedRealMul μ f hf_meas ha hfa hfb
  have hF_adj := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_l2BoundedRealMul μ f hf_meas ha hfa hfb)
  calc ⟪w, F u⟫_ℂ = ⟪F.adjoint w, u⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left F u w).symm
    _ = ⟪F w, u⟫_ℂ := by rw [hF_adj]
    _ = starRingEnd ℂ ⟪u, F w⟫_ℂ := (inner_conj_symm _ _).symm

/-- Mixed two-coordinate and total momentum power operator `p_i p_j p^m` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`, defined via unitary Fourier conjugation of
multiplication by `(2π ξ_i) (2π ξ_j) (2π ‖ξ‖)^m`. -/
def momCoordPairTotPowOp (d : ℕ) (i j : Fin d) (m : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
    (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m))

/-- Definitional unfolding of `momCoordPairTotPowOp`. -/
theorem momCoordPairTotPowOp_def (d : ℕ) (i j : Fin d) (m : ℕ) :
    momCoordPairTotPowOp d i j m =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m)) := by rfl

private lemma momCoordPairTotPowOp_eq_of_eq {d m₁ m₂ : ℕ} (i j : Fin d) (hm : m₁ = m₂)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : u ∈ (momCoordPairTotPowOp d i j m₁).domain)
    (h₂ : u ∈ (momCoordPairTotPowOp d i j m₂).domain) :
    momCoordPairTotPowOp d i j m₁ ⟨u, h₁⟩ = momCoordPairTotPowOp d i j m₂ ⟨u, h₂⟩ := by
  subst hm; rfl

private lemma abs_coord_le_norm_eucl {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |ξ i| ≤ ‖ξ‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i

/-- Every vector in `dom(totMomPowOp d (m + 2))` belongs to `dom(momCoordPairTotPowOp d i j m)`. -/
theorem mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp {d m : ℕ} (i j : Fin d)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (totMomPowOp d (m + 2)).domain) :
    u ∈ (momCoordPairTotPowOp d i j m).domain := by
  rw [totMomPowOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    mem_mulRealLp_domain_iff] at hu
  rw [momCoordPairTotPowOp_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, mem_mulRealLp_domain_iff]
  set v := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) u
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) *
          v ξ) volume :=
    ((Complex.continuous_ofReal.comp
      (((continuous_const.mul (EuclideanSpace.proj i).continuous).mul
        (continuous_const.mul (EuclideanSpace.proj j).continuous)).mul
          (by fun_prop))).aestronglyMeasurable).mul (Lp.aestronglyMeasurable v)
  refine hu.norm.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  change ‖(((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
      (2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) * v ξ‖ ≤
    ‖(((2 * Real.pi * ‖ξ‖) ^ (m + 2) : ℝ) : ℂ) * v ξ‖
  have hpos_pow : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ m := pow_nonneg (by positivity) m
  have hpos_p2 : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (m + 2) := pow_nonneg (by positivity) (m + 2)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpos_pow, abs_of_nonneg hpos_p2]
  have h2pi_i : |2 * Real.pi * ξ i| ≤ 2 * Real.pi * ‖ξ‖ := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_norm_eucl ξ i) Real.two_pi_pos.le
  have h2pi_j : |2 * Real.pi * ξ j| ≤ 2 * Real.pi * ‖ξ‖ := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_norm_eucl ξ j) Real.two_pi_pos.le
  have hmul : |2 * Real.pi * ξ i| * |2 * Real.pi * ξ j| * (2 * Real.pi * ‖ξ‖) ^ m ≤
      (2 * Real.pi * ‖ξ‖) ^ (m + 2) := by
    rw [show (2 * Real.pi * ‖ξ‖) ^ (m + 2) =
        (2 * Real.pi * ‖ξ‖) * (2 * Real.pi * ‖ξ‖) * (2 * Real.pi * ‖ξ‖) ^ m by
      rw [pow_add, pow_two]; ring]
    gcongr
  exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- Every Schwartz function belongs to `dom(momCoordPairTotPowOp d i j m)`. -/
theorem schwartz_mem_momCoordPairTotPowOp_domain (d : ℕ) (i j : Fin d) (m : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈ (momCoordPairTotPowOp d i j m).domain :=
  mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j
    (schwartz_mem_totMomPowOp_domain d (m + 2) φ)

private lemma norm_sq_lp_eq_integral_nd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ x, ⟪(u : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ := L2.inner_def u u
    _ = ∫ x, ((‖(u : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]

/-- Plancherel sum over `j`:
`∑ j, ‖p_i p_j p^m u‖² = ‖p_i p^(m + 1) u‖²` on `dom(totMomPowOp d (m + 2))`. -/
theorem sum_norm_sq_momCoordPairTotPowOp_eq {d m : ℕ} (i : Fin d)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (totMomPowOp d (m + 2)).domain) :
    ∑ j : Fin d,
        ‖momCoordPairTotPowOp d i j m
          ⟨u, mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j hu⟩‖ ^ 2 =
      ‖momCoordTotPowOp d i (m + 1)
        ⟨u, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu⟩‖ ^ 2 := by
  set U := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
  set v := U.symm u
  have hv_coord : v ∈ (mulRealLp volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ (m + 1))).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp
      (mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu)
  have hv_pair : ∀ j : Fin d, v ∈ (mulRealLp volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m)).domain := fun j ↦
    LinearPMap.mem_unitaryConj_domain_iff.mp
      (mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j hu)
  have hnorm_coord : ‖momCoordTotPowOp d i (m + 1)
      ⟨u, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu⟩‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        ((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ (m + 1)) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2 := by
    rw [linearPMap_eq_apply (momCoordTotPowOp_def d i (m + 1)) u _
      (LinearPMap.mem_unitaryConj_domain_iff.mpr hv_coord),
      LinearPMap.unitaryConj_apply, U.norm_map, norm_sq_lp_eq_integral_nd]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealLp_apply volume _ ⟨v, hv_coord⟩] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_pair : ∀ j : Fin d,
      ‖momCoordPairTotPowOp d i j m
          ⟨u, mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j hu⟩‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          ((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m) ^ 2 *
            ‖(v : _ → ℂ) ξ‖ ^ 2 := fun j ↦ by
    rw [linearPMap_eq_apply (momCoordPairTotPowOp_def d i j m) u _
      (LinearPMap.mem_unitaryConj_domain_iff.mpr (hv_pair j)),
      LinearPMap.unitaryConj_apply, U.norm_map, norm_sq_lp_eq_integral_nd]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealLp_apply volume _ ⟨v, hv_pair j⟩] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hint_pair : ∀ j : Fin d, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m) ^ 2 *
        ‖(v : _ → ℂ) ξ‖ ^ 2) volume := fun j ↦ by
    have hsq := (Lp.memLp (mulRealLp volume _ ⟨v, hv_pair j⟩)).norm.integrable_sq
    refine hsq.congr ?_
    filter_upwards [coeFn_mulRealLp_apply volume _ ⟨v, hv_pair j⟩] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hnorm_pair, hnorm_coord]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_pair j]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hsum_sq : ∑ j : Fin d, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq ξ).symm
  calc ∑ j : Fin d,
        ((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m) ^ 2 *
          ‖(v : _ → ℂ) ξ‖ ^ 2
      = ((2 * Real.pi * ξ i) ^ 2 * (2 * Real.pi) ^ 2 * ((2 * Real.pi * ‖ξ‖) ^ m) ^ 2 *
          ‖(v : _ → ℂ) ξ‖ ^ 2) * ∑ j : Fin d, (ξ j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ = ((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ (m + 1)) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2 := by
          rw [hsum_sq, pow_succ']; ring

/-- Classical odd-order velocity operator `v_i` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` for
`α = 2 k + 1`. -/
def schwartzVelOdd (d k : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let Mf := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
  let ftild : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    ∑ j : Fin d, (schwartzMomCoord d j).comp (Mf.comp (schwartzMomCoord d j))
  (((2 * k : ℕ) : ℂ) • (((schwartzMomSq d) ^ (k - 1)).comp
      ((schwartzMomCoord d i).comp (ftild.comp ((schwartzMomSq d) ^ k))))) +
    (((2 * k : ℕ) : ℂ) • (((schwartzMomSq d) ^ k).comp
      (ftild.comp ((schwartzMomCoord d i).comp ((schwartzMomSq d) ^ (k - 1)))))) +
    (((schwartzMomSq d) ^ k).comp
      ((Mf.comp (schwartzMomCoord d i) + (schwartzMomCoord d i).comp Mf).comp
        ((schwartzMomSq d) ^ k)))

/-- Pointwise evaluation of `schwartzVelOdd` on a Schwartz function `φ`. -/
@[simp]
theorem schwartzVelOdd_apply (d k : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let Mf := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
    let ftild := fun ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦
      ∑ j : Fin d, schwartzMomCoord d j (Mf (schwartzMomCoord d j ψ))
    schwartzVelOdd d k i f φ =
      ((2 * k : ℕ) : ℂ) • ((schwartzMomSq d)^[k - 1])
        (schwartzMomCoord d i (ftild (((schwartzMomSq d)^[k]) φ))) +
      ((2 * k : ℕ) : ℂ) • ((schwartzMomSq d)^[k])
        (ftild (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ))) +
      ((schwartzMomSq d)^[k])
        (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k]) φ)) +
          schwartzMomCoord d i (Mf (((schwartzMomSq d)^[k]) φ))) := by
  simp only [schwartzVelOdd, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    clm_pow_apply]

/-- **Odd-`α` velocity commutator identity** for all `k : ℕ` (`α = 2 k + 1`):
`-i [x_i, H] φ = schwartzVelOdd d k i f φ` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem commutator_posOp_schwartzHamOdd (d k : ℕ) (i : Fin d)
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
    (-Complex.I) • (Xi (schwartzHamOdd d k f V φ) - schwartzHamOdd d k f V (Xi φ)) =
      schwartzVelOdd d k i f φ := by
  intro Xi
  have hf_c : (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hf_temp
  have hV_c : (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hV_temp
  have hxi_c : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  have hcomm_fn : ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ) (_ : g.HasTemperateGrowth)
      (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      Xi (smulLeftCLM ℂ g ψ) = smulLeftCLM ℂ g (Xi ψ) := fun g hg ψ ↦ by
    ext x
    rw [smulLeftCLM_apply_apply hxi_c, smulLeftCLM_apply_apply hg,
      smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply hxi_c]
    simp only [smul_eq_mul]; ring
  set Mf := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
  set MV := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ))
  let ftild : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    ∑ j : Fin d, (schwartzMomCoord d j).comp (Mf.comp (schwartzMomCoord d j))
  have hftild_apply : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ftild ψ = ∑ j : Fin d, schwartzMomCoord d j (Mf (schwartzMomCoord d j ψ)) := fun ψ ↦ by
    simp only [ftild, sum_apply, ContinuousLinearMap.comp_apply]
  have hftild_comm : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Xi (ftild ψ) - ftild (Xi ψ) =
        Complex.I • (Mf (schwartzMomCoord d i ψ) + schwartzMomCoord d i (Mf ψ)) := fun ψ ↦ by
    rw [hftild_apply, map_sum Xi, hftild_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin d,
        Xi (schwartzMomCoord d j (Mf (schwartzMomCoord d j ψ))) -
          schwartzMomCoord d j (Mf (schwartzMomCoord d j (Xi ψ))) =
        if i = j then
          Complex.I • (Mf (schwartzMomCoord d i ψ) + schwartzMomCoord d i (Mf ψ))
        else 0 := fun j ↦ by
      have h1 := schwartz_commutator_posOp_momCoord d i j (Mf (schwartzMomCoord d j ψ))
      have h2' : schwartzMomCoord d j (Mf (Xi (schwartzMomCoord d j ψ))) -
          schwartzMomCoord d j (Mf (schwartzMomCoord d j (Xi ψ))) =
          schwartzMomCoord d j (Mf ((if i = j then Complex.I else 0) • ψ)) := by
        have h2m := congrArg (fun χ ↦ schwartzMomCoord d j (Mf χ))
          (schwartz_commutator_posOp_momCoord d i j ψ)
        simp only [map_sub] at h2m
        exact h2m
      have hsum : Xi (schwartzMomCoord d j (Mf (schwartzMomCoord d j ψ))) -
            schwartzMomCoord d j (Mf (schwartzMomCoord d j (Xi ψ))) =
          (if i = j then Complex.I else 0) • Mf (schwartzMomCoord d j ψ) +
            schwartzMomCoord d j (Mf ((if i = j then Complex.I else 0) • ψ)) := by
        calc Xi (schwartzMomCoord d j (Mf (schwartzMomCoord d j ψ))) -
              schwartzMomCoord d j (Mf (schwartzMomCoord d j (Xi ψ)))
            = (Xi (schwartzMomCoord d j (Mf (schwartzMomCoord d j ψ))) -
                schwartzMomCoord d j (Xi (Mf (schwartzMomCoord d j ψ)))) +
              (schwartzMomCoord d j (Mf (Xi (schwartzMomCoord d j ψ))) -
                schwartzMomCoord d j (Mf (schwartzMomCoord d j (Xi ψ)))) := by
                rw [hcomm_fn _ hf_c]; abel
          _ = _ := by rw [h1, h2']
      rw [hsum]
      by_cases hij : i = j
      · subst hij; simp only [ite_true, map_smul, smul_add]
      · simp [hij]
    simp_rw [hterm]
    simp
  have h1 := schwartz_commutator_posOp_iterate_momSq i k (ftild (((schwartzMomSq d)^[k]) φ))
  have hV_cancel : Xi (MV φ) - MV (Xi φ) = 0 := by rw [hcomm_fn _ hV_c φ, sub_self]
  have hH_eq : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      schwartzHamOdd d k f V ψ = ((schwartzMomSq d)^[k]) (ftild (((schwartzMomSq d)^[k]) ψ)) +
        MV ψ := fun ψ ↦ by
    rw [schwartzHamOdd_apply, hftild_apply]
  have h2' : ((schwartzMomSq d)^[k]) (Xi (ftild (((schwartzMomSq d)^[k]) φ))) -
      ((schwartzMomSq d)^[k]) (ftild (Xi (((schwartzMomSq d)^[k]) φ))) =
      Complex.I • ((schwartzMomSq d)^[k])
        (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k]) φ)) +
          schwartzMomCoord d i (Mf (((schwartzMomSq d)^[k]) φ))) := by
    have hm := congrArg (fun ψ ↦ ((schwartzMomSq d) ^ k) ψ)
      (hftild_comm (((schwartzMomSq d)^[k]) φ))
    simp only [map_sub, map_smul, clm_pow_apply] at hm
    exact hm
  have h3' : ((schwartzMomSq d)^[k]) (ftild (Xi (((schwartzMomSq d)^[k]) φ))) -
      ((schwartzMomSq d)^[k]) (ftild (((schwartzMomSq d)^[k]) (Xi φ))) =
      (((2 * k : ℕ) : ℂ) * Complex.I) •
        ((schwartzMomSq d)^[k]) (ftild (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ))) := by
    have hm := congrArg (fun ψ ↦ ((schwartzMomSq d) ^ k) (ftild ψ))
      (schwartz_commutator_posOp_iterate_momSq i k φ)
    simp only [map_sub, map_smul, clm_pow_apply] at hm
    exact hm
  have hX_split : Xi (schwartzHamOdd d k f V φ) - schwartzHamOdd d k f V (Xi φ) =
      (((2 * k : ℕ) : ℂ) * Complex.I) •
        (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) (ftild (((schwartzMomSq d)^[k]) φ))) +
          ((schwartzMomSq d)^[k]) (ftild (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ)))) +
      Complex.I • ((schwartzMomSq d)^[k])
        (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k]) φ)) +
          schwartzMomCoord d i (Mf (((schwartzMomSq d)^[k]) φ))) := by
    rw [hH_eq, hH_eq, Xi.map_add]
    calc Xi (((schwartzMomSq d)^[k]) (ftild (((schwartzMomSq d)^[k]) φ))) + Xi (MV φ) -
          (((schwartzMomSq d)^[k]) (ftild (((schwartzMomSq d)^[k]) (Xi φ))) + MV (Xi φ))
        = (Xi (((schwartzMomSq d)^[k]) (ftild (((schwartzMomSq d)^[k]) φ))) -
            ((schwartzMomSq d)^[k]) (Xi (ftild (((schwartzMomSq d)^[k]) φ)))) +
          (((schwartzMomSq d)^[k]) (Xi (ftild (((schwartzMomSq d)^[k]) φ))) -
            ((schwartzMomSq d)^[k]) (ftild (Xi (((schwartzMomSq d)^[k]) φ)))) +
          (((schwartzMomSq d)^[k]) (ftild (Xi (((schwartzMomSq d)^[k]) φ))) -
            ((schwartzMomSq d)^[k]) (ftild (((schwartzMomSq d)^[k]) (Xi φ)))) +
          (Xi (MV φ) - MV (Xi φ)) := by
            abel
      _ = (((2 * k : ℕ) : ℂ) * Complex.I) •
            schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) (ftild (((schwartzMomSq d)^[k]) φ))) +
          Complex.I • ((schwartzMomSq d)^[k])
            (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k]) φ)) +
              schwartzMomCoord d i (Mf (((schwartzMomSq d)^[k]) φ))) +
          (((2 * k : ℕ) : ℂ) * Complex.I) •
            ((schwartzMomSq d)^[k])
              (ftild (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ))) + 0 := by
            rw [h1, h2', h3', hV_cancel]
      _ = _ := by rw [add_zero, smul_add]; abel
  rw [hX_split, smul_add, smul_smul, smul_smul,
    show (-Complex.I) * (((2 * k : ℕ) : ℂ) * Complex.I) = ((2 * k : ℕ) : ℂ) by
      calc (-Complex.I) * (((2 * k : ℕ) : ℂ) * Complex.I)
          = ((2 * k : ℕ) : ℂ) * (-(Complex.I * Complex.I)) := by ring
        _ = ((2 * k : ℕ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one],
    show (-Complex.I) * Complex.I = (1 : ℂ) by
      rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul, smul_add, schwartzVelOdd_apply]
  dsimp only [Mf] at hftild_apply ⊢
  rw [hftild_apply, hftild_apply, schwartzMomCoord_iterate_schwartzMomSq_comm]

/-- Sesquilinear odd-`α` velocity form on `dom(totMomPowOp d α)` (`1 ≤ α`):
`(α - 1) ∑_j ⟪p_j p_i p^(α - 3) u, f · p_j p^(α - 1) w⟫ +`
`(α - 1) ∑_j ⟪p_j p^(α - 1) u, f · p_j p_i p^(α - 3) w⟫ +`
`(⟪p^(α - 1) u, f · p_i p^(α - 1) w⟫ + ⟪p_i p^(α - 1) u, f · p^(α - 1) w⟫)`.
For `α < 3` (such as `α = 1`), the factor `(α : ℝ) - 1 = 0` eliminates the first two sums. -/
def velocityFormOdd (d α : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x)
    (hfb : ∀ x, f x ≤ b) (hα : 1 ≤ α) (u w : (totMomPowOp d α).domain) : ℂ :=
  let F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  let hα_sub : α - 1 + 1 = α := Nat.sub_add_cancel hα
  let hu_tot1 : (u : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 1 + 1)).domain := hα_sub.symm ▸ u.2
  let hw_tot1 : (w : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 1 + 1)).domain := hα_sub.symm ▸ w.2
  let hu_tot : (u : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 1)).domain :=
    totMomPowOp_domain_antitone d (Nat.sub_le α 1) u.2
  let hw_tot : (w : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 1)).domain :=
    totMomPowOp_domain_antitone d (Nat.sub_le α 1) w.2
  let hu_i : (u : Lp ℂ 2 volume) ∈ (momCoordTotPowOp d i (α - 1)).domain :=
    mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu_tot1
  let hw_i : (w : Lp ℂ 2 volume) ∈ (momCoordTotPowOp d i (α - 1)).domain :=
    mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hw_tot1
  let diag : ℂ :=
    ⟪totMomPowOp d (α - 1) ⟨(u : _), hu_tot⟩,
      F (momCoordTotPowOp d i (α - 1) ⟨(w : _), hw_i⟩)⟫_ℂ +
    ⟪momCoordTotPowOp d i (α - 1) ⟨(u : _), hu_i⟩,
      F (totMomPowOp d (α - 1) ⟨(w : _), hw_tot⟩)⟫_ℂ
  if h3 : 3 ≤ α then
    let hα_sub3 : α - 3 + 2 = α - 1 := by omega
    let hu_tot3 : (u : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 3 + 2)).domain := hα_sub3.symm ▸ hu_tot
    let hw_tot3 : (w : Lp ℂ 2 volume) ∈ (totMomPowOp d (α - 3 + 2)).domain := hα_sub3.symm ▸ hw_tot
    let term1 : ℂ := ∑ j : Fin d,
      ⟪momCoordPairTotPowOp d i j (α - 3)
          ⟨(u : _), mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j hu_tot3⟩,
        F (momCoordTotPowOp d j (α - 1)
          ⟨(w : _), mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j hw_tot1⟩)⟫_ℂ
    let term2 : ℂ := ∑ j : Fin d,
      ⟪momCoordTotPowOp d j (α - 1)
          ⟨(u : _), mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j hu_tot1⟩,
        F (momCoordPairTotPowOp d i j (α - 3)
          ⟨(w : _), mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j hw_tot3⟩)⟫_ℂ
    (((α : ℂ) - 1) * (term1 + term2)) + diag
  else
    diag

private lemma momCoordPairTotPowOp_even_schwartz_apply (d : ℕ) (i j : Fin d) (l : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    momCoordPairTotPowOp d i j (2 * l)
        ⟨φ.toLp 2 volume, schwartz_mem_momCoordPairTotPowOp_domain d i j (2 * l) φ⟩ =
      (schwartzMomCoord d i (schwartzMomCoord d j (((schwartzMomSq d)^[l]) φ))).toLp 2 volume := by
  have hg_i : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ i).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  have hg_j : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ j).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth
  have hg_pow : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * ‖ξ‖) ^ (2 * l)).HasTemperateGrowth := by
    have h : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * l)) =
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ l := by
      ext ξ; simp [pow_mul, mul_pow]
    rw [h]
    exact ((Function.HasTemperateGrowth.const _).mul
      (Function.hasTemperateGrowth_norm_sq _)).pow l
  have hg_all : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
        (2 * Real.pi * ‖ξ‖) ^ (2 * l)).HasTemperateGrowth :=
    (hg_i.mul hg_j).mul hg_pow
  have h𝓕 : 𝓕 (schwartzMomCoord d i (schwartzMomCoord d j (((schwartzMomSq d)^[l]) φ))) =
      smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
          (2 * Real.pi * ‖ξ‖) ^ (2 * l) : ℝ) : ℂ)) (𝓕 φ) := by
    have hic : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((2 * Real.pi * ξ i : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp hg_i
    have hjc : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((2 * Real.pi * ξ j : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp hg_j
    have hlc : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ‖ξ‖) ^ (2 * l) : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp hg_pow
    rw [fourier_schwartzMomCoord, fourier_schwartzMomCoord, fourier_iterate_schwartzMomSq,
      smulLeftCLM_smulLeftCLM_apply hjc hlc, smulLeftCLM_smulLeftCLM_apply hic (hjc.mul hlc)]
    have hmul : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ i : ℝ) : ℂ)) *
        ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ j : ℝ) : ℂ)) *
          fun ξ : EuclideanSpace ℝ (Fin d) ↦
            (((2 * Real.pi * ‖ξ‖) ^ (2 * l) : ℝ) : ℂ))) =
        fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
            (2 * Real.pi * ‖ξ‖) ^ (2 * l) : ℝ) : ℂ) := by
      ext ξ; simp [mul_assoc]
    rw [hmul]
  set U := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
  apply (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective
  have hu_conj : φ.toLp 2 volume ∈ (LinearPMap.unitaryConj U
      (mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
          (2 * Real.pi * ‖ξ‖) ^ (2 * l)))).domain :=
    schwartz_mem_momCoordPairTotPowOp_domain d i j (2 * l) φ
  rw [linearPMap_eq_apply (momCoordPairTotPowOp_def d i j (2 * l)) (φ.toLp 2 volume) _ hu_conj,
    LinearPMap.unitaryConj_apply, LinearIsometryEquiv.apply_symm_apply]
  have hsub : U.symm (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume := SchwartzMap.toLp_fourier_eq φ
  have hgc : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
        (2 * Real.pi * ‖ξ‖) ^ (2 * l) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hg_all
  have hmem_F : (𝓕 φ).toLp 2 volume ∈ (mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ (2 * l))).domain := by
    rw [mem_mulRealLp_domain_iff]
    refine ((smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
        (2 * Real.pi * ‖ξ‖) ^ (2 * l) : ℝ) : ℂ)) (𝓕 φ)).memLp 2 volume).ae_eq ?_
    filter_upwards [(𝓕 φ).coeFn_toLp 2 volume] with ξ hξ
    rw [smulLeftCLM_apply_apply hgc, smul_eq_mul, hξ]
  have hsub' : (⟨U.symm (φ.toLp 2 volume),
      LinearPMap.mem_unitaryConj_domain_iff.mp hu_conj⟩ :
      (mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ (2 * l))).domain) =
      ⟨(𝓕 φ).toLp 2 volume, hmem_F⟩ := Subtype.ext hsub
  have hsub2 : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ)
      ((schwartzMomCoord d i (schwartzMomCoord d j (((schwartzMomSq d)^[l]) φ))).toLp 2 volume) =
      (𝓕 (schwartzMomCoord d i (schwartzMomCoord d j (((schwartzMomSq d)^[l]) φ)))).toLp
        2 volume :=
    SchwartzMap.toLp_fourier_eq _
  change mulRealLp volume _ _ = (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) _
  rw [hsub', hsub2, h𝓕]
  apply Lp.ext
  filter_upwards [coeFn_mulRealLp_apply volume _ ⟨(𝓕 φ).toLp 2 volume, hmem_F⟩,
    (𝓕 φ).coeFn_toLp 2 volume,
    (smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ξ i) * (2 * Real.pi * ξ j) *
        (2 * Real.pi * ‖ξ‖) ^ (2 * l) : ℝ) : ℂ)) (𝓕 φ)).coeFn_toLp 2 volume] with
    ξ h1' h2' h3'
  rw [h1', h2', h3', smulLeftCLM_apply_apply hgc, smul_eq_mul]

/-- Compatibility of `velocityFormOdd` with `schwartzVelOdd` for `α = 2 k + 1`. -/
theorem velocityFormOdd_schwartz_eq (d k : ℕ) (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_temp : f.HasTemperateGrowth)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    velocityFormOdd d (2 * k + 1) i f hf_temp.1.continuous.measurable.aemeasurable ha hfa hfb
        (by omega)
        ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k + 1) φ⟩
        ⟨ψ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k + 1) ψ⟩ =
      ⟪φ.toLp 2 volume, (schwartzVelOdd d k i f ψ).toLp 2 volume⟫_ℂ := by
  have heq_sub : 2 * k + 1 - 1 = 2 * k := by omega
  have hmc_sub : ∀ (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (j : Fin d)
      (hm : χ.toLp 2 volume ∈ (momCoordTotPowOp d j (2 * k + 1 - 1)).domain),
      momCoordTotPowOp d j (2 * k + 1 - 1) ⟨χ.toLp 2 volume, hm⟩ =
        (schwartzMomCoord d j (((schwartzMomSq d)^[k]) χ)).toLp 2 volume := fun χ j hm ↦
    (momCoordTotPowOp_eq_of_eq j heq_sub hm
      (schwartz_mem_momCoordTotPowOp_domain d j (2 * k) χ)).trans
      (momCoordTotPowOp_even_schwartz_apply d j k χ)
  have htot_sub : ∀ (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (hm : χ.toLp 2 volume ∈ (totMomPowOp d (2 * k + 1 - 1)).domain),
      totMomPowOp d (2 * k + 1 - 1) ⟨χ.toLp 2 volume, hm⟩ =
        (((schwartzMomSq d)^[k]) χ).toLp 2 volume := fun χ hm ↦
    (totMomPowOp_eq_of_eq heq_sub hm (schwartz_mem_totMomPowOp_domain d (2 * k) χ)).trans
      (totMomPowOp_even_schwartz_apply d k χ)
  set Mf := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
  have hφ_tot : φ.toLp 2 volume ∈ (totMomPowOp d (2 * k + 1 - 1)).domain :=
    totMomPowOp_domain_antitone d (Nat.sub_le (2 * k + 1) 1)
      (schwartz_mem_totMomPowOp_domain d (2 * k + 1) φ)
  have hψ_tot : ψ.toLp 2 volume ∈ (totMomPowOp d (2 * k + 1 - 1)).domain :=
    totMomPowOp_domain_antitone d (Nat.sub_le (2 * k + 1) 1)
      (schwartz_mem_totMomPowOp_domain d (2 * k + 1) ψ)
  have hφ_i : φ.toLp 2 volume ∈ (momCoordTotPowOp d i (2 * k + 1 - 1)).domain :=
    mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
      (schwartz_mem_totMomPowOp_domain d (2 * k + 1) φ)
  have hψ_i : ψ.toLp 2 volume ∈ (momCoordTotPowOp d i (2 * k + 1 - 1)).domain :=
    mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
      (schwartz_mem_totMomPowOp_domain d (2 * k + 1) ψ)
  have hdiag_eq :
      ⟪totMomPowOp d (2 * k + 1 - 1) ⟨φ.toLp 2 volume, hφ_tot⟩,
        l2BoundedRealMul volume f hf_temp.1.continuous.measurable.aemeasurable ha.le hfa hfb
          (momCoordTotPowOp d i (2 * k + 1 - 1) ⟨ψ.toLp 2 volume, hψ_i⟩)⟫_ℂ +
      ⟪momCoordTotPowOp d i (2 * k + 1 - 1) ⟨φ.toLp 2 volume, hφ_i⟩,
        l2BoundedRealMul volume f hf_temp.1.continuous.measurable.aemeasurable ha.le hfa hfb
          (totMomPowOp d (2 * k + 1 - 1) ⟨ψ.toLp 2 volume, hψ_tot⟩)⟫_ℂ =
      ⟪φ.toLp 2 volume,
        (((schwartzMomSq d)^[k])
          (Mf (schwartzMomCoord d i (((schwartzMomSq d)^[k]) ψ)) +
            schwartzMomCoord d i (Mf (((schwartzMomSq d)^[k]) ψ)))).toLp 2 volume⟫_ℂ := by
    rw [htot_sub φ hφ_tot, hmc_sub ψ i hψ_i, hmc_sub φ i hφ_i, htot_sub ψ hψ_tot,
      l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
      l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
      inner_iterate_schwartzMomSq_toLp k φ,
      inner_schwartzMomCoord_toLp, inner_iterate_schwartzMomSq_toLp k φ,
      ← inner_add_right]
    simp only [← clm_pow_apply (schwartzMomSq d) k, ← toLpCLM_apply (𝕜 := ℂ) (μ := volume),
      ← map_add]
    rfl
  cases k with
  | zero =>
    unfold velocityFormOdd
    dsimp only
    rw [dite_eq_right (by omega : ¬ 3 ≤ 2 * 0 + 1), hdiag_eq, schwartzVelOdd_apply]
    simp [Mf]
  | succ k =>
    have h3 : 3 ≤ 2 * (k + 1) + 1 := by omega
    have hsub3 : 2 * (k + 1) + 1 - 3 = 2 * k := by omega
    have hmc_pair : ∀ (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (j : Fin d)
        (hm : χ.toLp 2 volume ∈ (momCoordPairTotPowOp d i j (2 * (k + 1) + 1 - 3)).domain),
        momCoordPairTotPowOp d i j (2 * (k + 1) + 1 - 3) ⟨χ.toLp 2 volume, hm⟩ =
          (schwartzMomCoord d i (schwartzMomCoord d j (((schwartzMomSq d)^[k]) χ))).toLp
            2 volume := fun χ j hm ↦
      (momCoordPairTotPowOp_eq_of_eq i j hsub3 hm
        (schwartz_mem_momCoordPairTotPowOp_domain d i j (2 * k) χ)).trans
        (momCoordPairTotPowOp_even_schwartz_apply d i j k χ)
    have h_inner_p : ∀ (j : Fin d) (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        ⟪(schwartzMomCoord d i (schwartzMomCoord d j (((schwartzMomSq d)^[k]) φ₁))).toLp 2 volume,
          φ₂.toLp 2 volume⟫_ℂ =
        ⟪φ₁.toLp 2 volume,
          (((schwartzMomSq d)^[k]) (schwartzMomCoord d i (schwartzMomCoord d j φ₂))).toLp
            2 volume⟫_ℂ := fun j φ₁ φ₂ ↦ by
      rw [inner_schwartzMomCoord_toLp, inner_schwartzMomCoord_toLp,
        inner_iterate_schwartzMomSq_toLp, schwartzMomCoord_comm j i]
    have h_inner_q : ∀ (j : Fin d) (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        ⟪(schwartzMomCoord d j (((schwartzMomSq d)^[k + 1]) φ₁)).toLp 2 volume,
          φ₂.toLp 2 volume⟫_ℂ =
        ⟪φ₁.toLp 2 volume,
          (((schwartzMomSq d)^[k + 1]) (schwartzMomCoord d j φ₂)).toLp 2 volume⟫_ℂ :=
      fun j φ₁ φ₂ ↦ by
      rw [inner_schwartzMomCoord_toLp, inner_iterate_schwartzMomSq_toLp]
    unfold velocityFormOdd
    dsimp only
    rw [dite_eq_left h3, hdiag_eq]
    simp_rw [hmc_pair, hmc_sub, l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
      h_inner_p, h_inner_q]
    have hsum1 : ∑ j : Fin d, ⟪φ.toLp 2 volume,
        (((schwartzMomSq d)^[k]) (schwartzMomCoord d i (schwartzMomCoord d j
          (Mf (schwartzMomCoord d j (((schwartzMomSq d)^[k + 1]) ψ)))))).toLp 2 volume⟫_ℂ =
        ⟪φ.toLp 2 volume,
          (((schwartzMomSq d)^[k]) (schwartzMomCoord d i (∑ j : Fin d,
            schwartzMomCoord d j (Mf (schwartzMomCoord d j (((schwartzMomSq d)^[k + 1]) ψ)))))).toLp
            2 volume⟫_ℂ := by
      rw [← inner_sum]
      congr 1
      simp_rw [← clm_pow_apply (schwartzMomSq d) k, ← toLpCLM_apply (𝕜 := ℂ) (μ := volume),
        ← map_sum]
    have hsum2 : ∑ j : Fin d, ⟪φ.toLp 2 volume,
        (((schwartzMomSq d)^[k + 1]) (schwartzMomCoord d j (Mf (schwartzMomCoord d i
          (schwartzMomCoord d j (((schwartzMomSq d)^[k]) ψ)))))).toLp 2 volume⟫_ℂ =
        ⟪φ.toLp 2 volume,
          (((schwartzMomSq d)^[k + 1]) (∑ j : Fin d,
            schwartzMomCoord d j (Mf (schwartzMomCoord d j (schwartzMomCoord d i
              (((schwartzMomSq d)^[k]) ψ)))))).toLp 2 volume⟫_ℂ := by
      rw [← inner_sum]
      congr 1
      simp_rw [schwartzMomCoord_comm i, ← clm_pow_apply (schwartzMomSq d) (k + 1),
        ← toLpCLM_apply (𝕜 := ℂ) (μ := volume), ← map_sum]
    rw [hsum1, hsum2, ← inner_add_right, ← inner_smul_right, ← inner_add_right,
      schwartzVelOdd_apply]
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    simp only [← toLpCLM_apply (𝕜 := ℂ) (μ := volume), ← map_add, ← map_smul]
    congr 2
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-- **Odd-`α` Ehrenfest identity** on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem ehrenfest_posOp_schwartzHamOdd (d k : ℕ) (i : Fin d)
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let hf_meas := hf_temp.1.continuous.measurable.aemeasurable
    let hV_loc := hV_temp.1.continuous.locallyIntegrable
    let H := continuumHamiltonianOdd d (2 * k + 1) (by omega) f V hf_meas hV_loc hV_nn ha hfa hfb
    let hx_dom := schwartz_mem_posOp_domain d i φ
    let hH_dom :=
      schwartz_mem_continuumHamiltonianOdd_domain (k := k) hf_temp hV_temp hV_nn ha hfa hfb φ
    (-Complex.I) * (⟪posOp d i ⟨φ.toLp 2 volume, hx_dom⟩, H ⟨φ.toLp 2 volume, hH_dom⟩⟫_ℂ -
        ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, posOp d i ⟨φ.toLp 2 volume, hx_dom⟩⟫_ℂ) =
      velocityFormOdd d (2 * k + 1) i f hf_meas ha hfa hfb (by omega)
        ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k + 1) φ⟩
        ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k + 1) φ⟩ := by
  intro hf_meas hV_loc H hx_dom hH_dom
  have hSA := isSelfAdjoint_continuumHamiltonianOdd d (2 * k + 1) (by omega) f V hf_meas hV_loc
    hV_nn ha hfa hfb
  have hX_sa := isSelfAdjoint_posOp d i
  let Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
  have hx_eq : posOp d i ⟨φ.toLp 2 volume, hx_dom⟩ = (Xi φ).toLp 2 volume :=
    posOp_schwartz_apply d i φ
  have hH_eq : H ⟨φ.toLp 2 volume, hH_dom⟩ = (schwartzHamOdd d k f V φ).toLp 2 volume :=
    continuumHamiltonianOdd_schwartz_apply (k := k) hf_temp hV_temp hV_nn ha hfa hfb φ
  have hH_Xφ : H ⟨(Xi φ).toLp 2 volume,
      schwartz_mem_continuumHamiltonianOdd_domain (k := k) hf_temp hV_temp hV_nn ha hfa hfb
        (Xi φ)⟩ =
      (schwartzHamOdd d k f V (Xi φ)).toLp 2 volume :=
    continuumHamiltonianOdd_schwartz_apply (k := k) hf_temp hV_temp hV_nn ha hfa hfb (Xi φ)
  have hx_Hφ : posOp d i ⟨(schwartzHamOdd d k f V φ).toLp 2 volume,
      schwartz_mem_posOp_domain d i (schwartzHamOdd d k f V φ)⟩ =
      (Xi (schwartzHamOdd d k f V φ)).toLp 2 volume :=
    posOp_schwartz_apply d i (schwartzHamOdd d k f V φ)
  have h1 : ⟪posOp d i ⟨φ.toLp 2 volume, hx_dom⟩, H ⟨φ.toLp 2 volume, hH_dom⟩⟫_ℂ =
      ⟪φ.toLp 2 volume, (Xi (schwartzHamOdd d k f V φ)).toLp 2 volume⟫_ℂ := by
    rw [hH_eq]
    calc ⟪posOp d i ⟨φ.toLp 2 volume, hx_dom⟩, (schwartzHamOdd d k f V φ).toLp 2 volume⟫_ℂ
        = ⟪φ.toLp 2 volume, posOp d i ⟨(schwartzHamOdd d k f V φ).toLp 2 volume,
            schwartz_mem_posOp_domain d i (schwartzHamOdd d k f V φ)⟩⟫_ℂ :=
          hX_sa.isFormalAdjoint ⟨φ.toLp 2 volume, hx_dom⟩
            ⟨(schwartzHamOdd d k f V φ).toLp 2 volume, schwartz_mem_posOp_domain d i _⟩
      _ = ⟪φ.toLp 2 volume, (Xi (schwartzHamOdd d k f V φ)).toLp 2 volume⟫_ℂ := by rw [hx_Hφ]
  have h2 : ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, posOp d i ⟨φ.toLp 2 volume, hx_dom⟩⟫_ℂ =
      ⟪φ.toLp 2 volume, (schwartzHamOdd d k f V (Xi φ)).toLp 2 volume⟫_ℂ := by
    rw [hx_eq]
    calc ⟪H ⟨φ.toLp 2 volume, hH_dom⟩, (Xi φ).toLp 2 volume⟫_ℂ
        = ⟪φ.toLp 2 volume, H ⟨(Xi φ).toLp 2 volume,
            schwartz_mem_continuumHamiltonianOdd_domain (k := k) hf_temp hV_temp hV_nn ha hfa hfb
              (Xi φ)⟩⟫_ℂ :=
          hSA.isFormalAdjoint ⟨φ.toLp 2 volume, hH_dom⟩
            ⟨(Xi φ).toLp 2 volume,
              schwartz_mem_continuumHamiltonianOdd_domain (k := k) hf_temp hV_temp hV_nn ha hfa
                hfb (Xi φ)⟩
      _ = ⟪φ.toLp 2 volume, (schwartzHamOdd d k f V (Xi φ)).toLp 2 volume⟫_ℂ := by rw [hH_Xφ]
  rw [h1, h2, velocityFormOdd_schwartz_eq d k i hf_temp ha hfa hfb φ φ,
    ← inner_sub_right, ← inner_smul_right,
    ← commutator_posOp_schwartzHamOdd d k i hf_temp hV_temp φ]
  simp only [← toLpCLM_apply (𝕜 := ℂ) (μ := volume), map_smul, map_sub]; rfl

/-- Low-energy time-evolved odd-`α` coordinate velocity expectation value
`velocityFormOdd d α i f (e^{-i H t} ℙ_ε φ, e^{-i H t} ℙ_ε φ)`. -/
def lowEnergyVelExpOdd (d α : ℕ) (i : Fin d) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (hα : 1 ≤ α) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℂ :=
  let H := continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH := isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
  let hH0 := isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
  let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
  have hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
    domain_continuumHamiltonianOdd_le_totMomPowOp hα
      (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
  velocityFormOdd d α i f hf_meas ha hfa hfb hα ⟨ψ_t, hψ_dom⟩ ⟨ψ_t, hψ_dom⟩

private lemma timeEvolution_lowEnergyProj_odd_totMom_dom_bound {d α : ℕ} (hα : 1 ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let H := continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH0 := isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
    let hψ_H : ψ_t ∈ H.domain := timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t
    let hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianOdd_le_totMomPowOp hα hψ_H
    (∑ j : Fin d, (⟪momCoordTotPowOp d j (α - 1)
        ⟨ψ_t, domain_continuumHamiltonianOdd_le_momCoordTotPowOp j hψ_H⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momCoordTotPowOp d j (α - 1)
        ⟨ψ_t, domain_continuumHamiltonianOdd_le_momCoordTotPowOp j hψ_H⟩)⟫_ℂ).re) ≤
      ε * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re ∧
      a * ‖totMomPowOp d α ⟨ψ_t, hψ_dom⟩‖ ^ 2 ≤ ε * ‖ψ_t‖ ^ 2 := by
  intro H hH hH0 ψ_t hψ_H hψ_dom
  have hcomm := congrArg (fun T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦ T (lowEnergyProj H hH ε φ))
    (commute_timeEvolution_lowEnergyProj H hH t ε).eq
  change (timeEvolution H hH t) ((lowEnergyProj H hH ε) ((lowEnergyProj H hH ε) φ)) =
    (lowEnergyProj H hH ε) ((timeEvolution H hH t) ((lowEnergyProj H hH ε) φ)) at hcomm
  rw [lowEnergyProj_apply_self] at hcomm
  have hproj_eq : lowEnergyProj H hH ε ψ_t = ψ_t := hcomm.symm
  have hHdom : lowEnergyProj H hH ε ψ_t ∈ H.domain := lowEnergyProj_mem_domain hH hH0 hε ψ_t
  have hinner := inner_continuumHamiltonianOdd ⟨ψ_t, hψ_H⟩ ⟨ψ_t, hψ_H⟩
  have hVnn : 0 ≤ (⟪MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
      ⟨ψ_t, domain_continuumHamiltonianOdd_le_sqrt_V hψ_H⟩,
      MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
        ⟨ψ_t, domain_continuumHamiltonianOdd_le_sqrt_V hψ_H⟩⟫_ℂ).re := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]; exact sq_nonneg _
  have hle_H := re_inner_apply_lowEnergyProj_le hH hH0 hε ψ_t
  have hH_eq : H ⟨lowEnergyProj H hH ε ψ_t, hHdom⟩ = H ⟨ψ_t, hψ_H⟩ := by
    congr 1; exact Subtype.ext hproj_eq
  have hle_H' : (⟪ψ_t, H ⟨ψ_t, hψ_H⟩⟫_ℂ).re ≤ ε * ‖ψ_t‖ ^ 2 := by
    calc (⟪ψ_t, H ⟨ψ_t, hψ_H⟩⟫_ℂ).re
        = (⟪lowEnergyProj H hH ε ψ_t, H ⟨lowEnergyProj H hH ε ψ_t, hHdom⟩⟫_ℂ).re := by
          rw [hH_eq, hproj_eq]
      _ ≤ ε * ‖lowEnergyProj H hH ε ψ_t‖ ^ 2 := hle_H
      _ = ε * ‖ψ_t‖ ^ 2 := by rw [hproj_eq]
  have hkin_le : (∑ j : Fin d, (⟪momCoordTotPowOp d j (α - 1)
      ⟨ψ_t, domain_continuumHamiltonianOdd_le_momCoordTotPowOp j hψ_H⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb (momCoordTotPowOp d j (α - 1)
        ⟨ψ_t, domain_continuumHamiltonianOdd_le_momCoordTotPowOp j hψ_H⟩)⟫_ℂ).re) ≤
      ε * ‖ψ_t‖ ^ 2 := by
    have hre := congrArg Complex.re hinner
    rw [Complex.add_re, Complex.re_sum] at hre
    linarith
  have hnorm_eq : ‖ψ_t‖ ^ 2 = (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
    rw [norm_timeEvolution_apply H hH t (lowEnergyProj H hH ε φ),
      re_inner_lowEnergyProj_self H hH ε φ]
  refine ⟨hnorm_eq ▸ hkin_le, ?_⟩
  exact (kinetic_le_continuumHamiltonianOdd hα ⟨ψ_t, hψ_H⟩).trans hle_H'

/-- First/second odd-`α` cross-term bound: for `3 ≤ α`,
`‖∑_j ⟪p_i p_j p^(α - 3) ψ_t, f · p_j p^(α - 1) ψ_t⟫‖ ≤`
`√b * a^((1 - α)/(2 α)) * ε^(1 - 1/(2 α)) * Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_oddCrossTerm_lowEnergy_le {d α : ℕ} (hα : 3 ≤ α) (i : Fin d)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let H := continuumHamiltonianOdd d α (by omega) f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH :=
      isSelfAdjoint_continuumHamiltonianOdd d α (by omega) f V hf_meas hV_loc hV_nn ha hfa hfb
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
    let hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianOdd_le_totMomPowOp (by omega)
        (timeEvolution_lowEnergyProj_mem_domain hH
          (isNonnegative_continuumHamiltonianOdd d α (by omega)
            f V hf_meas hV_loc hV_nn ha hfa hfb) hε φ t)
    let hψ_tot1 : ψ_t ∈ (totMomPowOp d (α - 1 + 1)).domain :=
      (Nat.sub_add_cancel (by omega : 1 ≤ α)).symm ▸ hψ_dom
    let hψ_tot3 : ψ_t ∈ (totMomPowOp d (α - 3 + 2)).domain :=
      (show α - 3 + 2 = α - 1 by omega).symm ▸
        totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom
    ‖∑ j : Fin d, ⟪momCoordPairTotPowOp d i j (α - 3)
        ⟨ψ_t, mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j hψ_tot3⟩,
      l2BoundedRealMul volume f hf_meas ha.le hfa hfb
        (momCoordTotPowOp d j (α - 1)
          ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j hψ_tot1⟩)⟫_ℂ‖ ≤
      Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro H hH ψ_t hψ_dom hψ_tot1 hψ_tot3
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set C := (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
  have hC_nn : 0 ≤ C := by
    change 0 ≤ (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
    rw [re_inner_lowEnergyProj_self]; exact sq_nonneg _
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  let u : Fin d → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun j ↦
    momCoordPairTotPowOp d i j (α - 3)
      ⟨ψ_t, mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j hψ_tot3⟩
  let w : Fin d → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun j ↦
    momCoordTotPowOp d j (α - 1)
      ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j hψ_tot1⟩
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      ‖⟪u j, F (w j)⟫_ℂ‖ ^ 2 ≤ (⟪u j, F (u j)⟫_ℂ).re * (⟪w j, F (w j)⟫_ℂ).re := fun j _ ↦ by
    have hcs := norm_inner_l2BoundedRealMul_le_sqrt volume f hf_meas ha.le hfa hfb (u j) (w j)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hnn1 : 0 ≤ (⟪u j, F (u j)⟫_ℂ).re :=
      (mul_nonneg ha.le (sq_nonneg _)).trans
        (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb (u j)).1
    have hnn2 : 0 ≤ (⟪w j, F (w j)⟫_ℂ).re :=
      (mul_nonneg ha.le (sq_nonneg _)).trans
        (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb (w j)).1
    rwa [Real.sq_sqrt (mul_nonneg hnn1 hnn2)] at h1
  have hsum_cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin d))
    (r := fun j ↦ ‖⟪u j, F (w j)⟫_ℂ‖)
    (f := fun j ↦ (⟪u j, F (u j)⟫_ℂ).re)
    (g := fun j ↦ (⟪w j, F (w j)⟫_ℂ).re)
    (fun j _ ↦ (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb (u j)).1)
    (fun j _ ↦ (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb (w j)).1)
    hterm
  have htri : ‖∑ j : Fin d, ⟪u j, F (w j)⟫_ℂ‖ ≤
      Real.sqrt ((∑ j : Fin d, (⟪u j, F (u j)⟫_ℂ).re) *
        (∑ j : Fin d, (⟪w j, F (w j)⟫_ℂ).re)) :=
    (norm_sum_le (Finset.univ : Finset (Fin d)) (fun j ↦ ⟪u j, F (w j)⟫_ℂ)).trans
      (Real.le_sqrt_of_sq_le hsum_cs)
  have heq31 : α - 3 + 1 = α - 2 := by omega
  have hψ_coord2 : ψ_t ∈ (momCoordTotPowOp d i (α - 2)).domain :=
    heq31 ▸ mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hψ_tot3
  have hu_sum : ∑ j : Fin d, (⟪u j, F (u j)⟫_ℂ).re ≤
      b * ‖momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord2⟩‖ ^ 2 := by
    calc ∑ j : Fin d, (⟪u j, F (u j)⟫_ℂ).re
        ≤ ∑ j : Fin d, b * ‖u j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb (u j)).2
      _ = b * ∑ j : Fin d, ‖u j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = b * ‖momCoordTotPowOp d i (α - 3 + 1)
          ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hψ_tot3⟩‖ ^ 2 := by
          rw [sum_norm_sq_momCoordPairTotPowOp_eq i hψ_tot3]
      _ = b * ‖momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord2⟩‖ ^ 2 := by
          rw [momCoordTotPowOp_eq_of_eq i heq31 _ hψ_coord2]
  have hbounds := timeEvolution_lowEnergyProj_odd_totMom_dom_bound (by omega : 1 ≤ α) f V
    hf_meas hV_loc hV_nn ha hfa hfb hε t φ
  have hw_sum : ∑ j : Fin d, (⟪w j, F (w j)⟫_ℂ).re ≤ ε * C := hbounds.1
  have hnorm_ψ : ‖ψ_t‖ ^ 2 = C := by
    rw [norm_timeEvolution_apply H hH t (lowEnergyProj H hH ε φ),
      ← re_inner_lowEnergyProj_self H hH ε φ]
  have hdom_bd : a * ‖totMomPowOp d α ⟨ψ_t, hψ_dom⟩‖ ^ 2 ≤ ε * C := by
    rw [← hnorm_ψ]; exact hbounds.2
  have hcoord_bd : ‖momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord2⟩‖ ^ 2 ≤
      (ε / a) ^ (1 - 1 / (α : ℝ)) * C := by
    have hmom := norm_sq_momCoordTotPowOp_sub_le_of_mul_le (n := 1) (by omega : 1 ≤ α)
      (by omega : 1 < α) i ha hε hψ_dom (by rw [hnorm_ψ]; exact hdom_bd)
    have heq2 : α - 2 = α - 1 - 1 := by omega
    calc ‖momCoordTotPowOp d i (α - 2) ⟨ψ_t, hψ_coord2⟩‖ ^ 2
        = ‖momCoordTotPowOp d i (α - 1 - 1) ⟨ψ_t, by
            have heq' : α - 1 - 1 + 1 = α - 1 := Nat.sub_add_cancel (by omega)
            exact mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
              (heq'.symm ▸ totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom)⟩‖ ^ 2 := by
          rw [momCoordTotPowOp_eq_of_eq i heq2 hψ_coord2 _]
      _ ≤ (ε / a) ^ (1 - (1 : ℕ) / (α : ℝ)) * ‖ψ_t‖ ^ 2 := hmom
      _ = (ε / a) ^ (1 - 1 / (α : ℝ)) * C := by rw [Nat.cast_one, hnorm_ψ]
  have hu_bd : ∑ j : Fin d, (⟪u j, F (u j)⟫_ℂ).re ≤
      b * ((ε / a) ^ (1 - 1 / (α : ℝ)) * C) :=
    hu_sum.trans (mul_le_mul_of_nonneg_left hcoord_bd hb_nn)
  have hw_nn : 0 ≤ ∑ j : Fin d, (⟪w j, F (w j)⟫_ℂ).re :=
    Finset.sum_nonneg fun j _ ↦ (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb (w j)).1
  have hprod : (∑ j : Fin d, (⟪u j, F (u j)⟫_ℂ).re) *
      (∑ j : Fin d, (⟪w j, F (w j)⟫_ℂ).re) ≤
      b * (ε * (ε / a) ^ (1 - 1 / (α : ℝ))) * C ^ 2 := by
    calc (∑ j : Fin d, (⟪u j, F (u j)⟫_ℂ).re) * (∑ j : Fin d, (⟪w j, F (w j)⟫_ℂ).re)
        ≤ (b * ((ε / a) ^ (1 - 1 / (α : ℝ)) * C)) * (ε * C) :=
          mul_le_mul hu_bd hw_sum hw_nn (by positivity)
      _ = b * (ε * (ε / a) ^ (1 - 1 / (α : ℝ))) * C ^ 2 := by ring
  have hfin := htri.trans (Real.sqrt_le_sqrt hprod)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hC_nn] at hfin
  refine hfin.trans_eq ?_
  rw [sqrt_mul_rpow_div_one_sub_eq ha (by omega : 1 ≤ α) hε]
  ring

/-- Last odd-`α` term bound: for `1 ≤ α`,
`‖⟪p^(α - 1) ψ_t, f · p_i p^(α - 1) ψ_t⟫‖ ≤`
`b * a^((1 - 2 α)/(2 α)) * ε^(1 - 1/(2 α)) * Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_oddDiagTerm_lowEnergy_le {d α : ℕ} (hα : 1 ≤ α) (i : Fin d)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let H := continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
    let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
    let hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
      domain_continuumHamiltonianOdd_le_totMomPowOp hα (timeEvolution_lowEnergyProj_mem_domain
        hH (isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb)
        hε φ t)
    let hψ_tot : ψ_t ∈ (totMomPowOp d (α - 1)).domain :=
      totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom
    let hψ_i : ψ_t ∈ (momCoordTotPowOp d i (α - 1)).domain :=
      mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
        ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)
    ‖⟪totMomPowOp d (α - 1) ⟨ψ_t, hψ_tot⟩,
        l2BoundedRealMul volume f hf_meas ha.le hfa hfb
          (momCoordTotPowOp d i (α - 1) ⟨ψ_t, hψ_i⟩)⟫_ℂ‖ ≤
      b * a ^ ((1 - 2 * (α : ℝ)) / (2 * (α : ℝ))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro H hH ψ_t hψ_dom hψ_tot hψ_i
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set u := totMomPowOp d (α - 1) ⟨ψ_t, hψ_tot⟩
  set w := momCoordTotPowOp d i (α - 1) ⟨ψ_t, hψ_i⟩
  set C := (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
  have hC_nn : 0 ≤ C := by
    change 0 ≤ (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
    rw [re_inner_lowEnergyProj_self]; exact sq_nonneg _
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  have hcs := norm_inner_l2BoundedRealMul_le_sqrt volume f hf_meas ha.le hfa hfb u w
  have hbounds := timeEvolution_lowEnergyProj_odd_totMom_dom_bound hα f V hf_meas hV_loc hV_nn
    ha hfa hfb hε t φ
  have hnorm_ψ : ‖ψ_t‖ ^ 2 = C := by
    rw [norm_timeEvolution_apply H hH t (lowEnergyProj H hH ε φ),
      ← re_inner_lowEnergyProj_self H hH ε φ]
  have hdom_bd : a * ‖totMomPowOp d α ⟨ψ_t, hψ_dom⟩‖ ^ 2 ≤ ε * C := by
    rw [← hnorm_ψ]; exact hbounds.2
  have hu_norm : ‖u‖ ^ 2 ≤ (ε / a) ^ (1 - 1 / (α : ℝ)) * C := by
    have hmom := norm_sq_totMomPowOp_sub_le_of_mul_le (n := 1) hα hα ha hε hψ_dom
      (by rw [hnorm_ψ]; exact hdom_bd)
    simpa only [Nat.cast_one, hnorm_ψ] using hmom
  have hw_norm : ‖w‖ ^ 2 ≤ (ε / a) * C := by
    have hcoord := norm_sq_momCoordTotPowOp_le i ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)
    rw [totMomPowOp_eq_of_eq (Nat.sub_add_cancel hα) _ hψ_dom] at hcoord
    have hdiv : ‖totMomPowOp d α ⟨ψ_t, hψ_dom⟩‖ ^ 2 ≤ (ε / a) * C := by
      rw [div_mul_eq_mul_div, le_div_iff₀' ha]; exact hdom_bd
    exact hcoord.trans hdiv
  have hu_le : (⟪u, F u⟫_ℂ).re ≤ b * ((ε / a) ^ (1 - 1 / (α : ℝ)) * C) :=
    (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb u).2.trans
      (mul_le_mul_of_nonneg_left hu_norm hb_nn)
  have hw_le : (⟪w, F w⟫_ℂ).re ≤ b * ((ε / a) * C) :=
    (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).2.trans
      (mul_le_mul_of_nonneg_left hw_norm hb_nn)
  have hw_nn : 0 ≤ (⟪w, F w⟫_ℂ).re :=
    (mul_nonneg ha.le (sq_nonneg _)).trans
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).1
  have hprod : (⟪u, F u⟫_ℂ).re * (⟪w, F w⟫_ℂ).re ≤
      b ^ 2 * ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a)) * C ^ 2 := by
    calc (⟪u, F u⟫_ℂ).re * (⟪w, F w⟫_ℂ).re
        ≤ (b * ((ε / a) ^ (1 - 1 / (α : ℝ)) * C)) * (b * ((ε / a) * C)) :=
          mul_le_mul hu_le hw_le hw_nn (by positivity)
      _ = b ^ 2 * ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a)) * C ^ 2 := by ring
  have hsqrt := hcs.trans (Real.sqrt_le_sqrt hprod)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hb_nn,
    Real.sqrt_sq hC_nn] at hsqrt
  refine hsqrt.trans_eq ?_
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_ge : (1 : ℝ) ≤ (α : ℝ) := Nat.one_le_cast.mpr hα
  have hexp_ne : 1 - 1 / (2 * (α : ℝ)) ≠ 0 := by
    linarith [one_div_le_one_div_of_le two_pos (by linarith : (2 : ℝ) ≤ 2 * (α : ℝ))]
  have hsq_pow : Real.sqrt ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a)) =
      (ε / a) ^ (1 - 1 / (2 * (α : ℝ))) := by
    by_cases hε0 : ε = 0
    · subst hε0
      have h0 : (0 / a) ^ (1 - 1 / (α : ℝ)) * (0 / a) = 0 := by rw [zero_div, mul_zero]
      rw [h0, Real.sqrt_zero, zero_div, Real.zero_rpow hexp_ne]
    · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
      have hdiv_pos : 0 < ε / a := div_pos hε_pos ha
      rw [Real.sqrt_eq_rpow]
      calc ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a)) ^ (1 / 2 : ℝ)
          = ((ε / a) ^ (1 - 1 / (α : ℝ)) * (ε / a) ^ (1 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one]
        _ = ((ε / a) ^ (1 - 1 / (α : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hdiv_pos]
        _ = (ε / a) ^ ((1 - 1 / (α : ℝ) + 1) * (1 / 2)) := by
            rw [← Real.rpow_mul hdiv_pos.le]
        _ = (ε / a) ^ (1 - 1 / (2 * (α : ℝ))) := by
            congr 1; field_simp [hα_pos.ne']; ring
  rw [hsq_pow, div_rpow_one_sub_two_mul_eq ha hα hε]
  ring

/-- **Headline odd-`α` $d$-dimensional velocity bound** (`main.tex` line 366):
for `Odd α` (so `α = 1 ∨ 3 ≤ α`), `i : Fin d`, `0 ≤ ε`, `t : ℝ`, and `φ`,
`‖lowEnergyVelExpOdd ... i ... t φ‖ ≤`
`(2 (α - 1) √b a^((1 - α)/(2 α)) + 2 b a^((1 - 2 α)/(2 α))) ε^(1 - 1/(2 α)) Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_lowEnergyVelExpOdd_le {d α : ℕ} (hα_odd : Odd α) (i : Fin d)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let hα : 1 ≤ α := hα_odd.pos
    let H := continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
    ‖lowEnergyVelExpOdd d α i f V hf_meas hV_loc hV_nn ha hfa hfb hα hε t φ‖ ≤
      (2 * ((α : ℝ) - 1) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) +
        2 * b * a ^ ((1 - 2 * (α : ℝ)) / (2 * (α : ℝ)))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re := by
  intro hα H hH
  let hH0 := isNonnegative_continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb
  let ψ_t := timeEvolution H hH t (lowEnergyProj H hH ε φ)
  have hψ_dom : ψ_t ∈ (totMomPowOp d α).domain :=
    domain_continuumHamiltonianOdd_le_totMomPowOp hα
      (timeEvolution_lowEnergyProj_mem_domain hH hH0 hε φ t)
  set F := l2BoundedRealMul volume f hf_meas ha.le hfa hfb
  set C := (⟪φ, lowEnergyProj H hH ε φ⟫_ℂ).re
  have hdiag_bd :
      ‖⟪totMomPowOp d (α - 1) ⟨ψ_t, totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom⟩,
          F (momCoordTotPowOp d i (α - 1)
            ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
              ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)⟩)⟫_ℂ +
        ⟪momCoordTotPowOp d i (α - 1)
            ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
              ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)⟩,
          F (totMomPowOp d (α - 1)
            ⟨ψ_t, totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom⟩)⟫_ℂ‖ ≤
      2 * b * a ^ ((1 - 2 * (α : ℝ)) / (2 * (α : ℝ))) * ε ^ (1 - 1 / (2 * (α : ℝ))) * C := by
    have hconj := inner_l2BoundedRealMul_conj volume f hf_meas ha.le hfa hfb
      (totMomPowOp d (α - 1) ⟨ψ_t, totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom⟩)
      (momCoordTotPowOp d i (α - 1)
        ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
          ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)⟩)
    have h1 := norm_oddDiagTerm_lowEnergy_le hα i f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ
    calc ‖_ + _‖
        ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ = 2 * ‖⟪totMomPowOp d (α - 1)
            ⟨ψ_t, totMomPowOp_domain_antitone d (Nat.sub_le α 1) hψ_dom⟩,
            F (momCoordTotPowOp d i (α - 1)
              ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
                ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)⟩)⟫_ℂ‖ := by
          rw [hconj, Complex.norm_conj]; ring
      _ ≤ 2 * (b * a ^ ((1 - 2 * (α : ℝ)) / (2 * (α : ℝ))) *
          ε ^ (1 - 1 / (2 * (α : ℝ))) * C) :=
          mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = 2 * b * a ^ ((1 - 2 * (α : ℝ)) / (2 * (α : ℝ))) * ε ^ (1 - 1 / (2 * (α : ℝ))) * C := by
          ring
  rcases hα_odd with ⟨k, rfl⟩
  cases k with
  | zero =>
    have hneg : ¬ (3 ≤ 2 * 0 + 1) := by omega
    change ‖velocityFormOdd d (2 * 0 + 1) i f hf_meas ha hfa hfb hα
      ⟨ψ_t, hψ_dom⟩ ⟨ψ_t, hψ_dom⟩‖ ≤ _
    unfold velocityFormOdd
    dsimp only
    rw [dite_eq_right hneg]
    refine hdiag_bd.trans_eq ?_
    push_cast
    ring
  | succ k =>
    have h3 : 3 ≤ 2 * (k + 1) + 1 := by omega
    have hcross := norm_oddCrossTerm_lowEnergy_le h3 i f V hf_meas hV_loc hV_nn ha hfa hfb hε t φ
    change ‖velocityFormOdd d (2 * (k + 1) + 1) i f hf_meas ha hfa hfb hα
      ⟨ψ_t, hψ_dom⟩ ⟨ψ_t, hψ_dom⟩‖ ≤ _
    unfold velocityFormOdd
    dsimp only
    rw [dite_eq_left h3]
    have hnorm_c : ‖((2 * (k + 1) + 1 : ℕ) : ℂ) - 1‖ = ((2 * (k + 1) + 1 : ℕ) : ℝ) - 1 := by
      have hcast : ((2 * (k + 1) + 1 : ℕ) : ℂ) - 1 =
          ((((2 * (k + 1) + 1 : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by push_cast; linarith)]
    have hterm2_norm :
        ‖∑ j : Fin d, ⟪momCoordTotPowOp d j (2 * (k + 1) + 1 - 1)
            ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j
              ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)⟩,
          F (momCoordPairTotPowOp d i j (2 * (k + 1) + 1 - 3)
            ⟨ψ_t, mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j
              ((show 2 * (k + 1) + 1 - 3 + 2 = 2 * (k + 1) + 1 - 1 by omega).symm ▸
                totMomPowOp_domain_antitone d (Nat.sub_le (2 * (k + 1) + 1) 1) hψ_dom)⟩)⟫_ℂ‖ =
        ‖∑ j : Fin d, ⟪momCoordPairTotPowOp d i j (2 * (k + 1) + 1 - 3)
            ⟨ψ_t, mem_momCoordPairTotPowOp_domain_of_mem_totMomPowOp i j
              ((show 2 * (k + 1) + 1 - 3 + 2 = 2 * (k + 1) + 1 - 1 by omega).symm ▸
                totMomPowOp_domain_antitone d (Nat.sub_le (2 * (k + 1) + 1) 1) hψ_dom)⟩,
          F (momCoordTotPowOp d j (2 * (k + 1) + 1 - 1)
            ⟨ψ_t, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j
              ((Nat.sub_add_cancel hα).symm ▸ hψ_dom)⟩)⟫_ℂ‖ := by
      nth_rw 2 [← Complex.norm_conj]
      rw [map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦
        inner_l2BoundedRealMul_conj volume f hf_meas ha.le hfa hfb _ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnorm_c]
    have hc_nn : 0 ≤ ((2 * (k + 1) + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    refine (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc_nn) hdiag_bd).trans ?_
    rw [hterm2_norm, ← two_mul]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcross zero_le_two) hc_nn)
      le_rfl).trans_eq ?_
    ring

/-- Concrete intended-domain non-vacuity witness in `d = 2` (`1 < d`), odd `α = 3`,
non-constant `f(x) = 1 + e^{-‖x‖²}`, nonzero `V(x) = e^{-‖x‖²}`. -/
theorem exists_continuumOdd_witness :
    let d : ℕ := 2
    let α : ℕ := 3
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + Real.exp (-‖x‖ ^ 2)
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    let hf_meas : AEMeasurable f volume :=
      ((Function.HasTemperateGrowth.const 1).add
        (hasTemperateGrowth_gaussianEucl d)).1.continuous.measurable.aemeasurable
    let hV_loc : LocallyIntegrable V volume :=
      (hasTemperateGrowth_gaussianEucl d).1.continuous.locallyIntegrable
    have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ Real.exp_nonneg _
    have hfa : ∀ x, (1 : ℝ) ≤ f x := fun x ↦ le_add_of_nonneg_right (Real.exp_nonneg _)
    have hfb : ∀ x, f x ≤ 2 := fun x ↦ by
      have hle : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      linarith
    let H := continuumHamiltonianOdd d α (by omega) f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
    let hH := isSelfAdjoint_continuumHamiltonianOdd d α (by omega)
      f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
    1 < d ∧ ∃ (ε : ℝ) (hε : 0 < ε)
      (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      ψ ≠ 0 ∧ lowEnergyProj H hH ε ψ = ψ ∧
        ∀ (i : Fin d) (t : ℝ),
          ‖lowEnergyVelExpOdd d α i f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
              (by omega) hε.le t ψ‖ ≤
          (2 * ((3 : ℝ) - 1) * Real.sqrt 2 * (1 : ℝ) ^ ((1 - (3 : ℝ)) / (2 * 3)) +
            2 * 2 * (1 : ℝ) ^ ((1 - 2 * (3 : ℝ)) / (2 * 3))) *
            ε ^ (1 - 1 / ((2 : ℝ) * 3)) * (⟪ψ, lowEnergyProj H hH ε ψ⟫_ℂ).re := by
  let d : ℕ := 2
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + Real.exp (-‖x‖ ^ 2)
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hf_temp : f.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).add (hasTemperateGrowth_gaussianEucl d)
  have hV_temp : V.HasTemperateGrowth := hasTemperateGrowth_gaussianEucl d
  have hf_meas : AEMeasurable f volume := hf_temp.1.continuous.measurable.aemeasurable
  have hV_loc : LocallyIntegrable V volume := hV_temp.1.continuous.locallyIntegrable
  have hfa : ∀ x, (1 : ℝ) ≤ f x := fun x ↦ le_add_of_nonneg_right (Real.exp_nonneg _)
  have hfb : ∀ x, f x ≤ 2 := fun x ↦ by
    have hle : Real.exp (-‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
    linarith
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ Real.exp_nonneg _
  let H := continuumHamiltonianOdd d 3 (by omega) f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
  let hH := isSelfAdjoint_continuumHamiltonianOdd d 3 (by omega)
    f V hf_meas hV_loc hV_nn zero_lt_one hfa hfb
  let φ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  let u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := φ₀.toLp 2 volume
  have hu₀_ne : u₀ ≠ 0 := schwartz_gaussian_toLp_ne_zero
  have hu₀_dom : u₀ ∈ H.domain :=
    schwartz_mem_continuumHamiltonianOdd_domain (k := 1) hf_temp hV_temp hV_nn zero_lt_one
      hfa hfb φ₀
  let ε : ℝ := max ((⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re / ‖u₀‖ ^ 2 + 1) 1
  have hε : 0 < ε := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlt : (⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re < ε * ‖u₀‖ ^ 2 := by
    have hn_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀_ne)
    have h1 : (⟪u₀, H ⟨u₀, hu₀_dom⟩⟫_ℂ).re / ‖u₀‖ ^ 2 < ε :=
      lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    exact (div_lt_iff₀ hn_pos).mp h1
  let ψ := lowEnergyProj H hH ε u₀
  have hψ_ne : ψ ≠ 0 := lowEnergyProj_ne_zero_of_re_inner_lt hH ⟨u₀, hu₀_dom⟩ hlt
  refine ⟨by omega, ε, hε, ψ, hψ_ne, lowEnergyProj_apply_self H hH ε u₀, fun i t ↦ ?_⟩
  exact norm_lowEnergyVelExpOdd_le (d := 2) (α := 3) (by decide) i f V hf_meas hV_loc hV_nn
    zero_lt_one hfa hfb hε.le t ψ

end OddAlpha

end Papers.arxiv_2310_02856

end
