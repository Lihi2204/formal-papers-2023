module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.HelmholtzLaplacian

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectrum of $H_0^{-\alpha}$ and Norm-Resolvent Convergence of $(H_0 + \lambda I)^{-\alpha}$

This module builds on `Papers.«arxiv-2311.05095».HelmholtzLaplacian` to formalize the spectra of
$H_0^{-\alpha}$ and $(H_0 + \lambda I)^{-\alpha}$ and Theorem 2.4 (eqs. `(2.40)`–`(2.41)`)
on norm-resolvent convergence of $(H_0 + \lambda I)^{-\alpha}$ to $H_0^{-\alpha}$ as
$\lambda \downarrow 0$ under standard Lean axioms.

## Main declarations

* `rieszSpectrum`, `isClosed_rieszSpectrum`, `neg_one_notMem_rieszSpectrum`,
  `iUnion_Ioc_add_cpow_union_zero_eq_rieszSpectrum`,
  `spectrum_freeLaplacianNegPow`, `mem_resolventSet_freeLaplacianNegPow_of_notMem`,
  `isResolventAt_freeLaplacianNegPow`, `subInv_freeLaplacianNegPow_eq`,
  `spectrum_helmholtzNegPow_neg_ofReal`,
  `iUnion_Ioc_spectrum_helmholtzNegPow_eq_rieszSpectrum`,
  `closure_iUnion_spectrum_helmholtzNegPow_eq_rieszSpectrum`,
  `mem_resolventSet_helmholtzNegPow_of_notMem`,
  `norm_subInv_helmholtzNegPow_sub_freeLaplacianNegPow_lt`,
  `tendsto_norm_subInv_helmholtzNegPow_sub_freeLaplacianNegPow`,
  `tendsto_norm_resolvent_helmholtzNegPow_sub_freeLaplacianNegPow`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 2, Theorem 2.4 (eqs. `(2.40)`–`(2.41)`, lines 748–801): `rieszSpectrum`,
  `spectrum_freeLaplacianNegPow`, `spectrum_helmholtzNegPow_neg_ofReal`,
  `iUnion_Ioc_add_cpow_union_zero_eq_rieszSpectrum`,
  `iUnion_Ioc_spectrum_helmholtzNegPow_eq_rieszSpectrum`,
  `closure_iUnion_spectrum_helmholtzNegPow_eq_rieszSpectrum`,
  `tendsto_norm_subInv_helmholtzNegPow_sub_freeLaplacianNegPow`,
  `tendsto_norm_resolvent_helmholtzNegPow_sub_freeLaplacianNegPow`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal FourierTransform Laplacian LinearPMap Real

namespace Papers.arxiv_2311_05095

/-! ### Spectrum of $H_0^{-\alpha}$ and Norm-Resolvent Convergence -/

section NormResolventLimit

private lemma nontrivial_euclideanSpace_of_neZero {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, Nat.pos_of_neZero n⟩) h⟩⟩

/-- Asymptotic spectral set `S_α = {μ^(-α) | μ > 0} ∪ {0}` of `H₀^(-α)` for `0 < Re(α)`. -/
def rieszSpectrum (α : ℂ) : Set ℂ :=
  {w : ℂ | ∃ μ : ℝ, 0 < μ ∧ w = (μ : ℂ) ^ (-α)} ∪ {0}

/-- Definitional unfolding of `rieszSpectrum`. -/
theorem rieszSpectrum_def (α : ℂ) :
    rieszSpectrum α = {w : ℂ | ∃ μ : ℝ, 0 < μ ∧ w = (μ : ℂ) ^ (-α)} ∪ {0} := rfl

/-- Membership characterization of `rieszSpectrum`. -/
@[simp, grind =]
theorem mem_rieszSpectrum_iff (α w : ℂ) :
    w ∈ rieszSpectrum α ↔ (∃ μ : ℝ, 0 < μ ∧ w = (μ : ℂ) ^ (-α)) ∨ w = 0 := Iff.rfl

private lemma isClosed_cpow_image_union_zero {s : Set ℝ} (hs_pos : ∀ ν ∈ s, 0 < ν)
    (hs_lim : ∀ {u : ℕ → ℝ} {ν : ℝ}, 0 < ν → (∀ k, u k ∈ s) →
      Tendsto u atTop (𝓝 ν) → ν ∈ s) {α : ℂ} (hα : 0 < α.re) :
    IsClosed ({w : ℂ | ∃ ν ∈ s, w = (ν : ℂ) ^ (-α)} ∪ {0}) := by
  refine isSeqClosed_iff_isClosed.mp fun u w hu hlim ↦ ?_
  by_cases hw : w = 0
  · exact Or.inr hw
  let ν₀ : ℝ := ‖w‖ ^ (-(α.re⁻¹))
  have hν₀ : 0 < ν₀ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ne hw)
  have hseq : ∀ k : ℕ, ‖u (k + N)‖ ^ (-(α.re⁻¹)) ∈ s ∧
      ((‖u (k + N)‖ ^ (-(α.re⁻¹)) : ℝ) : ℂ) ^ (-α) = u (k + N) := fun k ↦ by
    rcases hu (k + N) with ⟨t, ht, htk⟩ | h0
    · have ht0 := hs_pos t ht
      have hpow : ‖u (k + N)‖ ^ (-(α.re⁻¹)) = t := by
        rw [htk, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re,
          ← Real.rpow_mul ht0.le, neg_mul_neg, mul_inv_cancel₀ hα.ne', Real.rpow_one]
      exact ⟨hpow ▸ ht, by rw [hpow, ← htk]⟩
    · exact absurd h0 (hN (k + N) (Nat.le_add_left N k))
  have hμ_lim : Tendsto (fun k : ℕ ↦ ‖u (k + N)‖ ^ (-(α.re⁻¹))) atTop (𝓝 ν₀) :=
    ((ContinuousAt.rpow_const continuousAt_id (Or.inl (norm_ne_zero_iff.mpr hw))).tendsto.comp
      hlim.norm).comp (tendsto_add_atTop_nat N)
  refine Or.inl ⟨ν₀, hs_lim hν₀ (fun k ↦ (hseq k).1) hμ_lim, tendsto_nhds_unique
    (hlim.comp (tendsto_add_atTop_nat N)) ?_⟩
  exact (((Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.mpr hν₀)).tendsto).comp hμ_lim).congr fun k ↦ (hseq k).2

/-- Closedness of `rieszSpectrum α` when `0 < Re(α)`. -/
theorem isClosed_rieszSpectrum {α : ℂ} (hα : 0 < α.re) : IsClosed (rieszSpectrum α) := by
  simpa [rieszSpectrum] using isClosed_cpow_image_union_zero
    (s := Set.Ioi (0 : ℝ)) (fun _ h ↦ h) (fun hν _ _ ↦ hν) hα

/-- `-1` never belongs to `rieszSpectrum α` for `0 < Re(α)`. -/
theorem neg_one_notMem_rieszSpectrum {α : ℂ} (hα : 0 < α.re) : (-1 : ℂ) ∉ rieszSpectrum α := by
  rintro (⟨μ, hμ, h⟩ | h0)
  · have hnorm : (1 : ℝ) = μ ^ (-α.re) := by
      simpa [Complex.norm_cpow_eq_rpow_re_of_pos hμ] using congrArg norm h
    have hμ1 : μ = 1 := by
      have hpow := congrArg (fun t : ℝ ↦ t ^ (-(α.re⁻¹))) hnorm
      rwa [Real.one_rpow, ← Real.rpow_mul hμ.le, neg_mul_neg, mul_inv_cancel₀ hα.ne',
        Real.rpow_one, eq_comm] at hpow
    rw [hμ1, Complex.ofReal_one, Complex.one_cpow] at h; norm_num at h
  · norm_num at h0

private lemma exists_dist_pos_notMem_rieszSpectrum {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ rieszSpectrum α) :
    ∃ d > 0, ∀ w ∈ rieszSpectrum α, d ≤ ‖z - w‖ := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp (isClosed_rieszSpectrum hα).isOpen_compl z hz
  exact ⟨d, hd, fun w hw ↦ not_lt.mp fun hlt ↦
    hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm, norm_sub_rev] using hlt)) hw⟩

private lemma mem_rieszSpectrum_laplacianNegPowSymbol {n : ℕ} {α : ℂ} (hα : 0 < α.re)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    laplacianNegPowSymbol n α ξ ∈ rieszSpectrum α := by
  by_cases hξ : ξ = 0
  · have hne : -α ≠ 0 := neg_ne_zero.mpr (fun h ↦ by simp [h] at hα)
    exact Or.inr (by
      rw [hξ, laplacianNegPowSymbol_apply, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero,
        Complex.zero_cpow hne, Set.mem_singleton_iff])
  · exact Or.inl ⟨‖ξ‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr hξ), rfl⟩

private lemma toPMap_top_fourierMultiplierOp {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (hg : MemLp g ∞ volume) :
    ((fourierMultiplierOp n g hg).toLinearMap.toPMap ⊤) =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (MeasureTheory.l2MultOp volume g) := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  have hbd : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ‖g ξ‖ ≤ ‖hg.toLp g‖ := by
    have hae := MeasureTheory.ae_le_eLpNormEssSup
      (f := (hg.toLp g : EuclideanSpace ℝ (Fin n) → ℂ)) (μ := volume)
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at hae
    filter_upwards [hg.coeFn_toLp, hae] with ξ h1 h2
    rw [← h1, Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h2
  have hdom : (⊤ : Submodule ℂ (Lp ℂ 2 volume)) =
      (LinearPMap.unitaryConj F.symm (MeasureTheory.l2MultOp volume g)).domain := by
    ext f; simp only [Submodule.mem_top, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm, MeasureTheory.l2MultOp_domain, true_iff]
    exact MeasureTheory.mem_l2MultOpDomain_of_ae_norm_le hg.aemeasurable hbd (F f)
  refine LinearPMap.ext hdom fun f _ hf' ↦ ?_
  have h1 : ((fourierMultiplierOp n g hg).toLinearMap.toPMap ⊤) ⟨f, Submodule.mem_top⟩ =
      F.symm (boundedMultOpOfMemLp n g hg (F f)) := by simp [fourierMultiplierOp_apply, F]
  rw [h1, LinearPMap.unitaryConj_apply]; congr 1; apply Lp.ext
  have h2 := MeasureTheory.l2MultOp_apply_ae volume g
    ⟨F.symm.symm f, LinearPMap.mem_unitaryConj_domain_iff.mp hf'⟩
  simp only [LinearIsometryEquiv.symm_symm] at h2
  exact (boundedMultOpOfMemLp_apply_ae n g hg (F f)).trans h2.symm

private lemma isResolventAt_l2MultOp_invShift {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hbd : ∀ᵐ ξ ∂volume, c ≤ ‖z - φ ξ‖) (hψ : MemLp (fun ξ ↦ (z - φ ξ)⁻¹) ∞ volume) :
    LinearPMap.IsResolventAt (MeasureTheory.l2MultOp volume φ) z (boundedMultOpOfMemLp n _ hψ) := by
  set R := boundedMultOpOfMemLp n (fun ξ ↦ (z - φ ξ)⁻¹) hψ
  have hne : ∀ᵐ ξ ∂volume, z - φ ξ ≠ 0 := hbd.mono fun _ hξ ↦ norm_pos_iff.mp (hc.trans_le hξ)
  have hmem (g : Lp ℂ 2 volume) : R g ∈ (MeasureTheory.l2MultOp volume φ).domain := by
    rw [MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
    refine (Lp.memLp (z • R g - g)).ae_eq ?_
    filter_upwards [Lp.coeFn_sub (z • R g) g, Lp.coeFn_smul z (R g),
      boundedMultOpOfMemLp_apply_ae n _ hψ g, hne] with ξ hsub hsmul hR hnz
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
    have hmul : (z - φ ξ) * (R g) ξ = g ξ := by
      rw [hR, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
    linear_combination hmul
  refine ⟨hmem, fun g ↦ Lp.ext ?_, fun g ↦ Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_sub (z • R g) (MeasureTheory.l2MultOp volume φ ⟨R g, hmem g⟩),
      Lp.coeFn_smul z (R g), MeasureTheory.l2MultOp_apply_ae volume φ ⟨R g, hmem g⟩,
      boundedMultOpOfMemLp_apply_ae n _ hψ g, hne] with ξ hsub hsmul hM hR hnz
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM, hR]
    calc z * ((z - φ ξ)⁻¹ * g ξ) - φ ξ * ((z - φ ξ)⁻¹ * g ξ)
        = (z - φ ξ) * (z - φ ξ)⁻¹ * g ξ := by ring
      _ = g ξ := by rw [mul_inv_cancel₀ hnz, one_mul]
  · filter_upwards [boundedMultOpOfMemLp_apply_ae n _ hψ
        (z • (g : Lp ℂ 2 volume) - MeasureTheory.l2MultOp volume φ g),
      Lp.coeFn_sub (z • (g : Lp ℂ 2 volume)) (MeasureTheory.l2MultOp volume φ g),
      Lp.coeFn_smul z (g : Lp ℂ 2 volume), MeasureTheory.l2MultOp_apply_ae volume φ g, hne]
      with ξ hR hsub hsmul hM hnz
    rw [hR, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hM]
    calc (z - φ ξ)⁻¹ * (z * (g : _ → ℂ) ξ - φ ξ * (g : _ → ℂ) ξ)
        = (z - φ ξ)⁻¹ * (z - φ ξ) * (g : _ → ℂ) ξ := by ring
      _ = (g : _ → ℂ) ξ := by rw [inv_mul_cancel₀ hnz, one_mul]

private lemma isResolventAt_unitaryConj {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') {T : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (h : LinearPMap.IsResolventAt T z R) :
    LinearPMap.IsResolventAt (LinearPMap.unitaryConj U T) z (U.conjStarAlgEquiv R) :=
  ⟨fun g ↦ by simpa [LinearPMap.mem_unitaryConj_domain_iff] using h.mem_domain (U.symm g),
    fun g ↦ by simpa [LinearPMap.unitaryConj_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
        congrArg U (h.smul_sub_apply (U.symm g)),
    fun g ↦ by
      have hdom : U.symm (g : H') ∈ T.domain := LinearPMap.mem_unitaryConj_domain_iff.mp g.property
      simpa [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
        congrArg U (h.apply_smul_sub ⟨U.symm (g : H'), hdom⟩)⟩

private lemma subInv_unitaryConj_l2MultOp {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) {z : ℂ} {c : ℝ} (hc : 0 < c)
    (hbd : ∀ᵐ ξ ∂volume, c ≤ ‖z - φ ξ‖) (hψ : MemLp (fun ξ ↦ (φ ξ - z)⁻¹) ∞ volume) :
    (LinearPMap.unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (MeasureTheory.l2MultOp volume φ)).subInv z =
      fourierMultiplierOp n (fun ξ ↦ (φ ξ - z)⁻¹) hψ := by
  have hψ' : MemLp (fun ξ ↦ (z - φ ξ)⁻¹) ∞ volume :=
    hψ.neg.ae_eq (.of_forall fun ξ ↦ by dsimp only [Pi.neg_apply]; rw [← inv_neg, neg_sub])
  have hres := isResolventAt_l2MultOp_invShift φ hc hbd hψ'
  rw [LinearPMap.unitaryConj_subInv, LinearPMap.subInv_eq_neg_resolvent hres.mem_resolventSet,
    LinearPMap.resolvent_eq_of_isResolventAt hres]
  have hneg : -boundedMultOpOfMemLp n (fun ξ ↦ (z - φ ξ)⁻¹) hψ' =
      boundedMultOpOfMemLp n (fun ξ ↦ (φ ξ - z)⁻¹) hψ := by
    ext1 f; apply Lp.ext
    filter_upwards [Lp.coeFn_neg (boundedMultOpOfMemLp n _ hψ' f),
      boundedMultOpOfMemLp_apply_ae n _ hψ' f, boundedMultOpOfMemLp_apply_ae n _ hψ f]
      with ξ hn h1 h2
    rw [_root_.neg_apply, hn, Pi.neg_apply, h1, h2, ← neg_mul, ← inv_neg, neg_sub]
  rw [hneg]; ext1 f; simp [fourierMultiplierOp_apply]

private lemma fourierMultiplierOp_sub {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : MemLp g₁ ∞ volume) (hg₂ : MemLp g₂ ∞ volume) :
    fourierMultiplierOp n g₁ hg₁ - fourierMultiplierOp n g₂ hg₂ =
      fourierMultiplierOp n (g₁ - g₂) (hg₁.sub hg₂) := by
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  ext1 f; apply F.injective; apply Lp.ext
  filter_upwards [bochnerPlancherelEquiv_fourierMultiplierOp_apply_ae n (g₁ - g₂) (hg₁.sub hg₂) f,
    Lp.coeFn_sub (F (fourierMultiplierOp n g₁ hg₁ f)) (F (fourierMultiplierOp n g₂ hg₂ f)),
    bochnerPlancherelEquiv_fourierMultiplierOp_apply_ae n g₁ hg₁ f,
    bochnerPlancherelEquiv_fourierMultiplierOp_apply_ae n g₂ hg₂ f] with ξ h12 hsub h1 h2
  rw [_root_.sub_apply, map_sub, hsub, Pi.sub_apply, h1, h2, h12, Pi.sub_apply, sub_mul]

private lemma notMem_resolventSet_l2MultOp_of_exists_ball {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : AEStronglyMeasurable φ volume) (z : ℂ)
    (hball : ∀ c > 0, ∃ (ξ₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
      ∀ ξ ∈ Metric.ball ξ₀ r, ‖z - φ ξ‖ < c) :
    z ∉ (MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin n))) φ).resolventSet := by
  intro hz
  let M : ℝ := ‖(MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin n))) φ).resolvent
    z‖ + 1
  have hM_pos : 0 < M := by positivity
  let c : ℝ := (2 * M)⁻¹
  have hc_pos : 0 < c := by positivity
  obtain ⟨ξ₀, r, hr, hξ₀⟩ := hball c hc_pos
  have hA_fin : volume (Metric.ball ξ₀ r) ≠ ∞ := measure_ball_lt_top.ne
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    indicatorConstLp 2 measurableSet_ball hA_fin (1 : ℂ)
  have hg_pos : 0 < ‖g‖ := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume ξ₀ hr).ne' hA_fin) _
  have hg_mem : g ∈ (MeasureTheory.l2MultOp volume φ).domain := by
    rw [MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
    refine ((Lp.memLp g).norm.const_mul (‖z‖ + c)).mono' (hφ.mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_ball)
      (hμs := hA_fin) (c := (1 : ℂ))] with ξ hgx
    by_cases hξ : ξ ∈ Metric.ball ξ₀ r
    · have hbd : ‖φ ξ‖ ≤ ‖z‖ + c := by
        have := norm_sub_le z (z - φ ξ)
        rw [sub_sub_cancel] at this; linarith [(hξ₀ ξ hξ).le]
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    · rw [hgx, Set.indicator_of_notMem hξ, mul_zero, norm_zero]; positivity
  have hshift_le : ‖z • g - MeasureTheory.l2MultOp volume φ ⟨g, hg_mem⟩‖ ≤ c * ‖g‖ := by
    refine (Lp.norm_le_norm_of_ae_le (f := z • g - MeasureTheory.l2MultOp volume φ ⟨g, hg_mem⟩)
      (g := c • g) ?_).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hc_pos.le])
    filter_upwards [Lp.coeFn_sub (z • g) (MeasureTheory.l2MultOp volume φ ⟨g, hg_mem⟩),
      Lp.coeFn_smul z g, MeasureTheory.l2MultOp_apply_ae volume φ ⟨g, hg_mem⟩,
      Lp.coeFn_smul c g, indicatorConstLp_coeFn (p := 2) (hs := measurableSet_ball)
        (hμs := hA_fin) (c := (1 : ℂ))] with ξ hsub hsmul hmul hcsmul hgx
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmul, ← sub_mul, norm_mul,
      hcsmul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc_pos.le]
    by_cases hξ : ξ ∈ Metric.ball ξ₀ r
    · exact mul_le_mul_of_nonneg_right (hξ₀ ξ hξ).le (norm_nonneg _)
    · rw [hgx, Set.indicator_of_notMem hξ, norm_zero, mul_zero, mul_zero]
  have hlower : ‖g‖ ≤ M * ‖z • g - MeasureTheory.l2MultOp volume φ ⟨g, hg_mem⟩‖ := by
    calc ‖g‖ = ‖(MeasureTheory.l2MultOp volume φ).resolvent z
          (z • g - MeasureTheory.l2MultOp volume φ ⟨g, hg_mem⟩)‖ := by
          rw [LinearPMap.resolvent_smul_sub_apply hz ⟨g, hg_mem⟩]
      _ ≤ ‖(MeasureTheory.l2MultOp volume φ).resolvent z‖ *
            ‖z • g - MeasureTheory.l2MultOp volume φ ⟨g, hg_mem⟩‖ :=
          ((MeasureTheory.l2MultOp volume φ).resolvent z).le_opNorm _
      _ ≤ M * ‖z • g - MeasureTheory.l2MultOp volume φ ⟨g, hg_mem⟩‖ := by gcongr; linarith
  have hMc : M * c = 1 / 2 := by dsimp only [c]; field_simp [hM_pos.ne']
  have hcontra : ‖g‖ ≤ (1 / 2 : ℝ) * ‖g‖ :=
    (hlower.trans (mul_le_mul_of_nonneg_left hshift_le hM_pos.le)).trans_eq
      (by rw [← mul_assoc, hMc])
  linarith

private lemma notMem_resolventSet_l2MultOp_zero_of_inv_rpow {n : ℕ} [NeZero n] {α : ℂ}
    (hα : 0 < α.re) {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : AEStronglyMeasurable φ volume)
    (hbd : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → ‖φ ξ‖ ≤ ‖ξ‖ ^ (-2 * α.re)) :
    (0 : ℂ) ∉
      (MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin n))) φ).resolventSet := by
  refine notMem_resolventSet_l2MultOp_of_exists_ball hφ 0 fun c hc ↦ ?_
  let R : ℝ := max 1 (c ^ (-(2 * α.re)⁻¹)) + 1
  let ξ₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩ (R + 1)
  refine ⟨ξ₀, 1, zero_lt_one, fun ξ hξ ↦ ?_⟩
  have hξ₀_norm : ‖ξ₀‖ = R + 1 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by dsimp only [R]; positivity)]
  have hR_lt : R < ‖ξ‖ := by
    have hdist : ‖ξ₀ - ξ‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hξ
    linarith [hξ₀_norm, norm_le_norm_add_norm_sub' ξ₀ ξ]
  have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (lt_trans (by dsimp only [R]; positivity) hR_lt)
  rw [zero_sub, norm_neg]
  refine (hbd ξ hξ0).trans_lt ?_
  have hpow : c ^ (-(2 * α.re)⁻¹) < ‖ξ‖ := by
    dsimp only [R] at hR_lt; linarith [le_max_right (1 : ℝ) (c ^ (-(2 * α.re)⁻¹))]
  have hr := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hc _) hpow (by linarith : -2 * α.re < 0)
  rwa [← Real.rpow_mul hc.le, show -(2 * α.re)⁻¹ * (-2 * α.re) = 1 by field_simp [hα.ne'],
    Real.rpow_one] at hr

/-- Essential boundedness of `(z - ‖ξ‖^(-2α))⁻¹` for `z ∉ rieszSpectrum α`. -/
theorem memLp_inv_sub_laplacianNegPowSymbol (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ rieszSpectrum α) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (z - laplacianNegPowSymbol n α ξ)⁻¹) ∞ volume := by
  obtain ⟨d, hd, hdist⟩ := exists_dist_pos_notMem_rieszSpectrum hα hz
  exact memLp_top_of_bound (measurable_const.sub
    (measurable_laplacianNegPowSymbol n α)).inv.aestronglyMeasurable d⁻¹ (.of_forall fun ξ ↦ by
      rw [norm_inv]; exact inv_anti₀ hd (hdist _ (mem_rieszSpectrum_laplacianNegPowSymbol hα ξ)))

/-- Explicit Fourier-multiplier resolvent characterization for `freeLaplacianNegPow n α` at any
`z ∉ rieszSpectrum α`. -/
theorem isResolventAt_freeLaplacianNegPow (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ rieszSpectrum α)
    (hψ : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (z - laplacianNegPowSymbol n α ξ)⁻¹) ∞ volume :=
      memLp_inv_sub_laplacianNegPowSymbol n hα hz) :
    LinearPMap.IsResolventAt (freeLaplacianNegPow n α) z
      (fourierMultiplierOp n (fun ξ ↦ (z - laplacianNegPowSymbol n α ξ)⁻¹) hψ) := by
  obtain ⟨d, hd, hdist⟩ := exists_dist_pos_notMem_rieszSpectrum hα hz
  let F := MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
  have hconj : F.symm.conjStarAlgEquiv (boundedMultOpOfMemLp n
      (fun ξ ↦ (z - laplacianNegPowSymbol n α ξ)⁻¹) hψ) =
      fourierMultiplierOp n (fun ξ ↦ (z - laplacianNegPowSymbol n α ξ)⁻¹) hψ := by
    ext1 f; simp [F, fourierMultiplierOp_apply]
  exact hconj ▸ isResolventAt_unitaryConj F.symm (isResolventAt_l2MultOp_invShift
    (laplacianNegPowSymbol n α) hd (.of_forall fun ξ ↦ hdist _
      (mem_rieszSpectrum_laplacianNegPowSymbol hα ξ)) hψ)

/-- Every `z ∉ rieszSpectrum α` lies in the resolvent set of `freeLaplacianNegPow n α`. -/
theorem mem_resolventSet_freeLaplacianNegPow_of_notMem (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ rieszSpectrum α) : z ∈ (freeLaplacianNegPow n α).resolventSet :=
  (isResolventAt_freeLaplacianNegPow n hα hz).mem_resolventSet

/-- Explicit Fourier-multiplier formula for `(freeLaplacianNegPow n α).subInv z` when
`z ∉ rieszSpectrum α`. -/
theorem subInv_freeLaplacianNegPow_eq (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ rieszSpectrum α)
    (hψ : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (laplacianNegPowSymbol n α ξ - z)⁻¹) ∞ volume :=
      (memLp_inv_sub_laplacianNegPowSymbol n hα hz).neg.ae_eq
        (.of_forall fun ξ ↦ by dsimp only [Pi.neg_apply]; rw [← inv_neg, neg_sub])) :
    (freeLaplacianNegPow n α).subInv z =
      fourierMultiplierOp n (fun ξ ↦ (laplacianNegPowSymbol n α ξ - z)⁻¹) hψ := by
  obtain ⟨d, hd, hdist⟩ := exists_dist_pos_notMem_rieszSpectrum hα hz
  exact subInv_unitaryConj_l2MultOp (laplacianNegPowSymbol n α) hd
    (.of_forall fun ξ ↦ hdist _ (mem_rieszSpectrum_laplacianNegPowSymbol hα ξ)) hψ

private lemma norm_sq_single_sqrt (n : ℕ) [NeZero n] {μ : ℝ} (hμ : 0 ≤ μ) :
    ‖(EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩ (Real.sqrt μ) :
      EuclideanSpace ℝ (Fin n))‖ ^ 2 = μ := by
  rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hμ]

/-- **Spectrum of `H₀^(-α)`**: for `n ≥ 1` and `0 < Re(α)`, `(freeLaplacianNegPow n α).spectrum`
equals `rieszSpectrum α = {μ^(-α) | μ > 0} ∪ {0}`. -/
theorem spectrum_freeLaplacianNegPow (n : ℕ) [NeZero n] {α : ℂ} (hα : 0 < α.re) :
    (freeLaplacianNegPow n α).spectrum = rieszSpectrum α := by
  ext z
  refine ⟨fun hz ↦ by_contra fun hnot ↦ ?_, fun hz ↦ ?_⟩
  · rw [LinearPMap.mem_spectrum_iff] at hz
    exact hz (mem_resolventSet_freeLaplacianNegPow_of_notMem n hα hnot)
  rw [freeLaplacianNegPow_def, LinearPMap.mem_spectrum_iff,
    LinearPMap.mem_resolventSet_unitaryConj_iff]
  rcases hz with ⟨μ, hμ, rfl⟩ | rfl
  · refine notMem_resolventSet_l2MultOp_of_exists_ball
      (measurable_laplacianNegPowSymbol n α).aestronglyMeasurable _ fun c hc ↦ ?_
    let ξ₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩
      (Real.sqrt μ)
    have hnorm_sq : ‖ξ₀‖ ^ 2 = μ := norm_sq_single_sqrt n hμ.le
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
      (((Complex.continuous_ofReal.continuousAt.comp
        (continuous_norm.pow 2).continuousAt).cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr (by simpa [hnorm_sq] using hμ))).congr
          (.of_forall fun _ ↦ rfl) : ContinuousAt (laplacianNegPowSymbol n α) ξ₀) c hc
    exact ⟨ξ₀, r, hr, fun ξ hξ ↦ by
      simpa [laplacianNegPowSymbol_apply, hnorm_sq, dist_eq_norm, norm_sub_rev] using hball hξ⟩
  · exact notMem_resolventSet_l2MultOp_zero_of_inv_rpow hα
      (measurable_laplacianNegPowSymbol n α).aestronglyMeasurable
      fun ξ hξ ↦ (norm_laplacianNegPowSymbol n α hξ).le

/-- **Spectrum of `(H₀ + λ I)^(-α)` for `λ > 0`**: for `n ≥ 1`, `0 < Re(α)`, and `0 < λ`,
`σ((H₀ + λ I)^(-α)) = {(μ + λ)^(-α) | μ ≥ 0} ∪ {0}`. -/
theorem spectrum_helmholtzNegPow_neg_ofReal (n : ℕ) [NeZero n] {α : ℂ} {lam : ℝ}
    (hα : 0 < α.re) (hlam : 0 < lam) :
    _root_.spectrum ℂ (helmholtzNegPow n α (-lam) hα (neg_ofReal_notMem_Ici hlam)) =
      {w : ℂ | ∃ μ : ℝ, 0 ≤ μ ∧ w = ((μ + lam : ℝ) : ℂ) ^ (-α)} ∪ {0} := by
  let S : Set ℂ := {w : ℂ | ∃ μ : ℝ, 0 ≤ μ ∧ w = ((μ + lam : ℝ) : ℂ) ^ (-α)} ∪ {0}
  have hS_closed : IsClosed S := by
    have hS_eq : S = {w : ℂ | ∃ ν ∈ Set.Ici lam, w = (ν : ℂ) ^ (-α)} ∪ {0} := by
      ext w; simp only [S, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_singleton_iff]
      exact or_congr_left ⟨fun ⟨μ, hμ, hw⟩ ↦ ⟨μ + lam, by linarith, hw⟩,
        fun ⟨ν, hν, hw⟩ ↦ ⟨ν - lam, sub_nonneg.mpr hν, by simpa using hw⟩⟩
    rw [hS_eq]
    exact isClosed_cpow_image_union_zero (fun _ h ↦ hlam.trans_le h)
      (fun _ hu hlim ↦ ge_of_tendsto hlim (.of_forall hu)) hα
  have hmem_top := memLp_top_helmholtzSymbol n hα (neg_ofReal_notMem_Ici hlam)
  ext z
  rw [helmholtzNegPow_def, ← ContinuousLinearMap.spectrum_toPMap_top,
    toPMap_top_fourierMultiplierOp, LinearPMap.spectrum_unitaryConj, LinearPMap.mem_spectrum_iff]
  constructor
  · intro hz; by_contra hnot
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl z hnot
    have hdist : ∀ ξ : EuclideanSpace ℝ (Fin n), d ≤ ‖z - helmholtzSymbol n α (-lam) ξ‖ :=
      fun ξ ↦ not_lt.mp fun hlt ↦ hball (Metric.mem_ball.mpr (by
        simpa [dist_eq_norm, norm_sub_rev] using hlt))
        (Or.inl ⟨‖ξ‖ ^ 2, sq_nonneg _, by simp [Complex.ofReal_add]⟩)
    have hψ : MemLp (fun ξ ↦ (z - helmholtzSymbol n α (-lam) ξ)⁻¹) ∞ volume :=
      memLp_top_of_bound (aemeasurable_const.sub hmem_top.aemeasurable).inv.aestronglyMeasurable
        d⁻¹ (.of_forall fun ξ ↦ by rw [norm_inv]; exact inv_anti₀ hd (hdist ξ))
    exact hz (isResolventAt_l2MultOp_invShift (helmholtzSymbol n α (-lam)) hd
      (.of_forall hdist) hψ).mem_resolventSet
  · rintro (⟨μ, hμ, rfl⟩ | rfl)
    · refine notMem_resolventSet_l2MultOp_of_exists_ball hmem_top.aestronglyMeasurable _
        fun c hc ↦ ?_
      let ξ₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩
        (Real.sqrt μ)
      have hnorm_sq : ‖ξ₀‖ ^ 2 = μ := norm_sq_single_sqrt n hμ
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
        ((continuous_helmholtzSymbol n α (neg_ofReal_notMem_Ici hlam)).continuousAt (x := ξ₀))
          c hc
      exact ⟨ξ₀, r, hr, fun ξ hξ ↦ by
        simpa [helmholtzSymbol_apply, sub_neg_eq_add, Complex.ofReal_add, hnorm_sq, dist_eq_norm,
          norm_sub_rev] using hball hξ⟩
    · refine notMem_resolventSet_l2MultOp_zero_of_inv_rpow hα hmem_top.aestronglyMeasurable
        fun ξ hξ ↦ ?_
      have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [helmholtzSymbol_apply, sub_neg_eq_add, ← Complex.ofReal_add,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re,
        Real.rpow_neg (by positivity), show (-2 * α.re) = -(2 * α.re) by ring,
        Real.rpow_neg hpos.le, show (2 : ℝ) * α.re = (2 : ℕ) * α.re by norm_num,
        Real.rpow_mul hpos.le, Real.rpow_natCast]
      exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hpos) _)
        (Real.rpow_le_rpow (sq_nonneg ‖ξ‖) (by linarith) hα.le)

/-- Middle spectral set identity from Theorem 2.4 (`(2.40)`–`(2.41)`):
`{(μ + λ)^(-α) | μ ≥ 0, λ ∈ (0, 1]} ∪ {0} = rieszSpectrum α`. -/
theorem iUnion_Ioc_add_cpow_union_zero_eq_rieszSpectrum (α : ℂ) :
    {w : ℂ | ∃ μ : ℝ, 0 ≤ μ ∧ ∃ lam ∈ Set.Ioc (0 : ℝ) 1,
      w = ((μ + lam : ℝ) : ℂ) ^ (-α)} ∪ {0} = rieszSpectrum α := by
  ext w
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_rieszSpectrum_iff]
  refine or_congr_left ⟨fun ⟨μ, hμ, lam, hlam, hw⟩ ↦ ⟨μ + lam, by linarith [hlam.1], hw⟩,
    fun ⟨ν, hν, hw⟩ ↦ ?_⟩
  rcases le_or_gt ν 1 with hle | hgt
  · exact ⟨0, le_rfl, ν, ⟨hν, hle⟩, by simpa using hw⟩
  · exact ⟨ν - 1, by linarith, 1, ⟨zero_lt_one, le_rfl⟩, by simpa using hw⟩

/-- Union over `λ ∈ (0, 1]` of `σ((H₀ + λ I)^(-α))` equals `rieszSpectrum α`. -/
theorem iUnion_Ioc_spectrum_helmholtzNegPow_eq_rieszSpectrum (n : ℕ) [NeZero n]
    {α : ℂ} (hα : 0 < α.re) :
    (⋃ (lam : ℝ) (hlam : lam ∈ Set.Ioc (0 : ℝ) 1),
      _root_.spectrum ℂ (helmholtzNegPow n α (-lam) hα (neg_ofReal_notMem_Ici hlam.1))) =
      rieszSpectrum α := by
  rw [← iUnion_Ioc_add_cpow_union_zero_eq_rieszSpectrum α]
  ext w
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨lam, hlam, hw⟩
    rw [spectrum_helmholtzNegPow_neg_ofReal n hα hlam.1] at hw
    rcases hw with ⟨μ, hμ, rfl⟩ | rfl
    · exact Or.inl ⟨μ, hμ, lam, hlam, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨μ, hμ, lam, hlam, rfl⟩ | rfl)
    · refine ⟨lam, hlam, ?_⟩
      rw [spectrum_helmholtzNegPow_neg_ofReal n hα hlam.1]
      exact Or.inl ⟨μ, hμ, rfl⟩
    · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
      rw [spectrum_helmholtzNegPow_neg_ofReal n hα zero_lt_one]
      exact Or.inr rfl

/-- The union of `σ((H₀ + λ I)^(-α))` over `λ ∈ [0, 1]` has closure equal to `rieszSpectrum α`. -/
theorem closure_iUnion_spectrum_helmholtzNegPow_eq_rieszSpectrum (n : ℕ) [NeZero n]
    {α : ℂ} (hα : 0 < α.re) :
    closure (⋃ (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1),
      if h0 : lam = 0 then (freeLaplacianNegPow n α).spectrum
      else _root_.spectrum ℂ (helmholtzNegPow n α (-lam) hα
        (neg_ofReal_notMem_Ici (lt_of_le_of_ne hlam.1 (Ne.symm h0))))) = rieszSpectrum α := by
  have heq : (⋃ (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1),
      if h0 : lam = 0 then (freeLaplacianNegPow n α).spectrum
      else _root_.spectrum ℂ (helmholtzNegPow n α (-lam) hα
        (neg_ofReal_notMem_Ici (lt_of_le_of_ne hlam.1 (Ne.symm h0))))) = rieszSpectrum α := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun lam hlam ↦ ?_)
      (Set.subset_iUnion₂_of_subset (0 : ℝ) ⟨le_rfl, zero_le_one⟩ (by
        simp [spectrum_freeLaplacianNegPow n hα]))
    by_cases h0 : lam = 0
    · simp only [h0, ↓reduceDIte, spectrum_freeLaplacianNegPow n hα, Set.Subset.rfl]
    · simp only [h0, ↓reduceDIte]
      have hpos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm h0)
      rw [spectrum_helmholtzNegPow_neg_ofReal n hα hpos]
      rintro _ (⟨μ, hμ, rfl⟩ | rfl)
      · exact Or.inl ⟨μ + lam, add_pos_of_nonneg_of_pos hμ hpos, rfl⟩
      · exact Or.inr rfl
  rw [heq, (isClosed_rieszSpectrum hα).closure_eq]

/-- Every `z ∉ rieszSpectrum α` lies in the resolvent set of `(H₀ + λ I)^(-α)` for all `λ > 0`. -/
theorem mem_resolventSet_helmholtzNegPow_of_notMem (n : ℕ) [NeZero n] {α z : ℂ} {lam : ℝ}
    (hα : 0 < α.re) (hlam : 0 < lam) (hz : z ∉ rieszSpectrum α) :
    z ∈ _root_.resolventSet ℂ (helmholtzNegPow n α (-lam) hα (neg_ofReal_notMem_Ici hlam)) := by
  by_contra hnot
  have hmem : z ∈ _root_.spectrum ℂ
      (helmholtzNegPow n α (-lam) hα (neg_ofReal_notMem_Ici hlam)) := hnot
  rw [spectrum_helmholtzNegPow_neg_ofReal n hα hlam] at hmem
  rcases hmem with ⟨μ, hμ, rfl⟩ | rfl
  · exact hz (Or.inl ⟨μ + lam, add_pos_of_nonneg_of_pos hμ hlam, rfl⟩)
  · exact hz (Or.inr rfl)

private def rieszResolventFn (α z : ℂ) (μ : ℝ) : ℂ :=
  if μ = 0 then 0 else ((μ : ℂ) ^ (-α) - z)⁻¹

private lemma uniformContinuousOn_rieszResolventFn {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ rieszSpectrum α) :
    UniformContinuousOn (rieszResolventFn α z) (Set.Ici 0) := by
  have hz0 : z ≠ 0 := fun h ↦ hz (Or.inr h)
  have hcont_on : ContinuousOn (rieszResolventFn α z) (Set.Ici 0) := by
    intro μ₀ hμ₀
    rcases eq_or_lt_of_le hμ₀ with rfl | hpos
    · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      let M : ℝ := ‖z‖ + ε⁻¹ + 1
      have hM_pos : 0 < M := by positivity
      refine ⟨M ^ (-(α.re⁻¹)), Real.rpow_pos_of_pos hM_pos _, fun μ hμ hdist_μ ↦ ?_⟩
      by_cases hμ0 : μ = 0
      · simpa [rieszResolventFn, hμ0] using hε
      · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
        have hpow_lt : μ ^ α.re < (M ^ (-(α.re⁻¹))) ^ α.re := Real.rpow_lt_rpow hμ_pos.le
          (by simpa [Real.dist_eq, abs_of_pos hμ_pos] using hdist_μ) hα
        rw [← Real.rpow_mul hM_pos.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one]
          at hpow_lt
        have hM_lt : M < μ ^ (-α.re) := by
          rw [Real.rpow_neg hμ_pos.le]
          exact (lt_inv_comm₀ hM_pos (Real.rpow_pos_of_pos hμ_pos α.re)).mpr hpow_lt
        have hnorm_ge : ε⁻¹ < ‖(μ : ℂ) ^ (-α) - z‖ := by
          have hrev := norm_sub_norm_le ((μ : ℂ) ^ (-α)) z
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hμ_pos, Complex.neg_re] at hrev
          dsimp only [M] at hM_lt; linarith
        simpa [rieszResolventFn, hμ0, dist_eq_norm, norm_inv] using inv_lt_of_inv_lt₀ hε hnorm_ge
    · have hne : (μ₀ : ℂ) ^ (-α) - z ≠ 0 :=
        fun h0 ↦ hz (Or.inl ⟨μ₀, hpos, (sub_eq_zero.mp h0).symm⟩)
      exact (((Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hpos)).sub continuousAt_const).inv₀
          hne).continuousWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds <| (isOpen_Ioi.eventually_mem hpos).mono
          fun μ (hμ : 0 < μ) ↦ by simp [rieszResolventFn, hμ.ne'])
        (by simp [rieszResolventFn, hpos.ne'])
  have hlim_top : Tendsto (rieszResolventFn α z) atTop (𝓝 (-z⁻¹)) := by
    have hpow_zero : Tendsto (fun μ : ℝ ↦ ((μ : ℂ) ^ (-α))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| (tendsto_rpow_neg_atTop hα).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hμ, Complex.neg_re])
    have hinv_lim : Tendsto (fun μ : ℝ ↦ ((μ : ℂ) ^ (-α) - z)⁻¹) atTop (𝓝 ((0 - z)⁻¹)) :=
      ((continuousAt_id.sub continuousAt_const).inv₀
        (by simpa using neg_ne_zero.mpr hz0)).tendsto.comp hpow_zero
    rw [zero_sub, inv_neg] at hinv_lim
    refine hinv_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ (hμ : 0 < μ)
    simp [rieszResolventFn, hμ.ne']
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim_top (ε / 3) (by positivity)
  let M' : ℝ := max M 1
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := M' + 1)).uniformContinuousOn_of_continuous
      (hcont_on.mono fun _ h ↦ h.1)) ε hε
  have htail {a b : ℝ} (ha : M ≤ a) (hb : M ≤ b) :
      dist (rieszResolventFn α z a) (rieszResolventFn α z b) < ε := by
    calc dist (rieszResolventFn α z a) (rieszResolventFn α z b)
        ≤ dist (rieszResolventFn α z a) (-z⁻¹) + dist (-z⁻¹) (rieszResolventFn α z b) :=
            dist_triangle _ _ _
      _ < ε / 3 + ε / 3 := add_lt_add (hM a ha) (by simpa [dist_comm] using hM b hb)
      _ < ε := by linarith
  have hnear {a b : ℝ} (hb : M' + 1 < b) (hab : dist a b < 1) : M ≤ a :=
    le_trans (le_max_left M 1) (by linarith [abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hab)])
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun μ₁ hμ₁ μ₂ hμ₂ hdist ↦ ?_⟩
  rcases le_or_gt μ₁ (M' + 1) with h1 | h1 <;> rcases le_or_gt μ₂ (M' + 1) with h2 | h2
  · exact hδ₁_uc μ₁ ⟨hμ₁, h1⟩ μ₂ ⟨hμ₂, h2⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
  · exact htail (hnear h2 (lt_of_lt_of_le hdist (min_le_right _ _)))
      (le_trans (le_max_left M 1) (by linarith))
  · exact htail (le_trans (le_max_left M 1) (by linarith))
      (hnear h1 (by rw [dist_comm]; exact lt_of_lt_of_le hdist (min_le_right _ _)))
  · exact htail (le_trans (le_max_left M 1) (by linarith))
      (le_trans (le_max_left M 1) (by linarith))

/-- **Quantitative norm-resolvent convergence of `(H₀ + λ I)^(-α)` to `H₀^(-α)` as `λ ↓ 0`**:
for `n ≥ 1`, `0 < Re(α)`, `z ∉ rieszSpectrum α`, and `ε > 0`, there exists `δ > 0` such that
`‖((H₀ + λ I)^(-α) - zI)⁻¹ - (H₀^(-α) - zI)⁻¹‖ < ε` for all `0 < λ < δ`. -/
theorem norm_subInv_helmholtzNegPow_sub_freeLaplacianNegPow_lt (n : ℕ) [NeZero n]
    {α : ℂ} (hα : 0 < α.re) {z : ℂ} (hz : z ∉ rieszSpectrum α) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {lam : ℝ} (hlam : 0 < lam), lam < δ →
      ‖((helmholtzNegPow n α (-lam) hα
          (neg_ofReal_notMem_Ici hlam)).toLinearMap.toPMap ⊤).subInv z -
        (freeLaplacianNegPow n α).subInv z‖ < ε := by
  obtain ⟨d, hd, hdist⟩ := exists_dist_pos_notMem_rieszSpectrum hα hz
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_rieszResolventFn hα hz) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {lam} hlam hlt ↦ ?_⟩
  let g0 : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (laplacianNegPowSymbol n α ξ - z)⁻¹
  have hg0_mem : MemLp g0 ∞ volume :=
    memLp_top_of_bound ((measurable_laplacianNegPowSymbol n α).sub
      measurable_const).inv.aestronglyMeasurable d⁻¹ (.of_forall fun ξ ↦ by
        dsimp only [g0]; rw [norm_inv, norm_sub_rev]
        exact inv_anti₀ hd (hdist _ (mem_rieszSpectrum_laplacianNegPowSymbol hα ξ)))
  let gL : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (helmholtzSymbol n α (-lam) ξ - z)⁻¹
  have hgL_bd : ∀ ξ : EuclideanSpace ℝ (Fin n),
      d ≤ ‖z - helmholtzSymbol n α (-lam) ξ‖ := fun ξ ↦
    hdist _ (Or.inl ⟨‖ξ‖ ^ 2 + lam, by positivity, by
      simp [helmholtzSymbol_apply, sub_neg_eq_add, Complex.ofReal_add]⟩)
  have hgL_mem : MemLp gL ∞ volume :=
    memLp_top_of_bound (((continuous_helmholtzSymbol n α
      (neg_ofReal_notMem_Ici hlam)).sub continuous_const).aestronglyMeasurable.inv₀) d⁻¹
      (.of_forall fun ξ ↦ by
        dsimp only [gL]; rw [norm_inv, norm_sub_rev]; exact inv_anti₀ hd (hgL_bd ξ))
  have hhelm_eq : ((helmholtzNegPow n α (-lam) hα
      (neg_ofReal_notMem_Ici hlam)).toLinearMap.toPMap ⊤).subInv z =
      fourierMultiplierOp n gL hgL_mem := by
    rw [helmholtzNegPow_def, toPMap_top_fourierMultiplierOp]
    exact subInv_unitaryConj_l2MultOp (helmholtzSymbol n α (-lam)) hd (.of_forall hgL_bd) hgL_mem
  rw [hhelm_eq, subInv_freeLaplacianNegPow_eq n hα hz hg0_mem, fourierMultiplierOp_sub,
    norm_fourierMultiplierOp]
  have hbound_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖(gL - g0) ξ‖ ≤ ε / 2 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero
    have hne0 : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ξ ≠ 0 :=
      ae_iff.mpr (by simp)
    refine hne0.mono fun ξ hξ ↦ ?_
    have hgLξ : gL ξ = rieszResolventFn α z (‖ξ‖ ^ 2 + lam) := by
      have hpos : ‖ξ‖ ^ 2 + lam ≠ 0 := by positivity
      simp [gL, rieszResolventFn, hpos, helmholtzSymbol_apply, sub_neg_eq_add, Complex.ofReal_add]
    have hg0ξ : g0 ξ = rieszResolventFn α z (‖ξ‖ ^ 2) := by
      have hpos : ‖ξ‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hξ)).ne'
      simp [g0, rieszResolventFn, hpos, laplacianNegPowSymbol_apply]
    rw [Pi.sub_apply, hgLξ, hg0ξ, ← dist_eq_norm]
    refine (huc (‖ξ‖ ^ 2 + lam) (by positivity : 0 ≤ ‖ξ‖ ^ 2 + lam) (‖ξ‖ ^ 2) (sq_nonneg _)
      ?_).le
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hlam]; exact hlt
  have heLp_le : eLpNorm (gL - g0) ∞ volume ≤ ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_exponent_top (hgL_mem.sub hg0_mem).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound
      (hbound_ae.mono fun ξ hξ ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hξ)
  have htoReal : (eLpNorm (gL - g0) ∞ volume).toReal ≤ ε / 2 := by
    rw [← ENNReal.toReal_ofReal (half_pos hε).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
  linarith

/-- **Norm-resolvent convergence of `(H₀ + λ I)^(-α)` to `H₀^(-α)` as `λ ↓ 0`**:
for `n ≥ 1`, `0 < Re(α)`, and `z ∉ rieszSpectrum α`,
`‖((H₀ + λ I)^(-α) - zI)⁻¹ - (H₀^(-α) - zI)⁻¹‖ → 0` as `λ → 0⁺`. -/
theorem tendsto_norm_subInv_helmholtzNegPow_sub_freeLaplacianNegPow (n : ℕ) [NeZero n]
    {α : ℂ} (hα : 0 < α.re) {z : ℂ} (hz : z ∉ rieszSpectrum α) :
    Tendsto
      (fun lam : ℝ ↦ by
        classical exact if hlam : 0 < lam then
          ‖((helmholtzNegPow n α (-lam) hα
              (neg_ofReal_notMem_Ici hlam)).toLinearMap.toPMap ⊤).subInv z -
            (freeLaplacianNegPow n α).subInv z‖
        else (0 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := norm_subInv_helmholtzNegPow_sub_freeLaplacianNegPow_lt n hα hz hε
  refine ⟨δ, hδ, fun {lam} (hlam : 0 < lam) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hlam] at hdist
  simpa only [hlam, ↓reduceDIte, Real.dist_eq, sub_zero, abs_norm] using hlt hlam hdist

/-- Equivalent `LinearPMap.resolvent` formulation of norm-resolvent convergence as `λ ↓ 0`. -/
theorem tendsto_norm_resolvent_helmholtzNegPow_sub_freeLaplacianNegPow (n : ℕ) [NeZero n]
    {α : ℂ} (hα : 0 < α.re) {z : ℂ} (hz : z ∉ rieszSpectrum α) :
    Tendsto
      (fun lam : ℝ ↦ by
        classical exact if hlam : 0 < lam then
          ‖((helmholtzNegPow n α (-lam) hα
              (neg_ofReal_notMem_Ici hlam)).toLinearMap.toPMap ⊤).resolvent z -
            (freeLaplacianNegPow n α).resolvent z‖
        else (0 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  refine (tendsto_norm_subInv_helmholtzNegPow_sub_freeLaplacianNegPow n hα hz).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  simp only [hlam, ↓reduceDIte]
  have h1 : z ∈ ((helmholtzNegPow n α (-lam) hα
      (neg_ofReal_notMem_Ici hlam)).toLinearMap.toPMap ⊤).resolventSet := by
    rw [ContinuousLinearMap.mem_resolventSet_toPMap_top_iff]
    exact mem_resolventSet_helmholtzNegPow_of_notMem n hα hlam hz
  have h2 := mem_resolventSet_freeLaplacianNegPow_of_notMem n hα hz
  rw [LinearPMap.subInv_eq_neg_resolvent h1, LinearPMap.subInv_eq_neg_resolvent h2,
    neg_sub_neg, norm_sub_rev]

end NormResolventLimit

end Papers.arxiv_2311_05095

end
