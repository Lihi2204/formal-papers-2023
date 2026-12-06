module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar, Ayyaneh Dallaki, Javad
   Baradaran, "On abstract results of operator representation of frames in Hilbert spaces",
   arXiv:2301.06183 (v1), https://arxiv.org/abs/2301.06183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2301_06183.Defs
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
public import PaperLib.Analysis.InnerProductSpace.FrameSequence
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Operator Representation of Frames in Hilbert Spaces: Spectral Representations

Formalization and proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
of Propositions 2.1 and 2.3 in Section 2 of Cheshmavar, Dallaki, and Baradaran (*On abstract
results of operator representation of frames in Hilbert spaces*, `arXiv:2301.06183v1`).

## Main declarations

- `Papers.arxiv_2301_06183.exists_unitary_multiplicationOperator_of_isSelfAdjoint`:
  Spectral multiplication representation of a self-adjoint operator $T \in E(\mathcal{H})$ with
  cyclic frame generator $\varphi$ (Proposition 2.1, `main.tex:246–254`).
- `Papers.arxiv_2301_06183.exists_unitary_multiplicationOperator_ae_of_isSelfAdjoint`:
  Almost-everywhere pointwise corollary $(V T V^* f)(x) = x f(x)$ in $L^2(\sigma(T), \mu_\varphi)$.
- `Papers.arxiv_2301_06183.synthesisOrthogonal`: the closed invariant subspace
  $N(U)^\perp \subseteq \ell^2(\mathbb{N}, \mathbb{C})$ of the synthesis operator $U$.
- `Papers.arxiv_2301_06183.gramRestrictedCLM`: the restricted positive operator
  $U^* U|_{N(U)^\perp} : N(U)^\perp \toL[\mathbb{C}] N(U)^\perp$.
- `Papers.arxiv_2301_06183.isFrameSequence_iterate_iff_spectrum_subset_Ioc`:
  Spectral characterization of cyclic frame sequences $\{T^k \varphi\}_{k=0}^\infty$ in terms of
  $\sigma(U^* U|_{N(U)^\perp}) \subseteq (0, \|U\|^2]$ and $\sigma(U^* U) \subseteq [0, \|U\|^2]$
  (Proposition 2.3, `main.tex:458–470`).

## Source correspondence

From `main.tex` (`arXiv:2301.06183v1`, Section 2):

- Proposition 2.1 (`main.tex:246–254`):
  `exists_unitary_multiplicationOperator_of_isSelfAdjoint`,
  `exists_unitary_multiplicationOperator_ae_of_isSelfAdjoint`.
- Proposition 2.3 (`main.tex:458–470`):
  `isFrameSequence_iterate_iff_spectrum_subset_Ioc`.

## Formalization notes

- **Proposition 2.3 (`main.tex:458–470`)**: the Lean theorem omits the unused `T ≠ 0` hypothesis
  (holding for `T = 0` as well, where the orbit `{T^k φ}` is finite-support and trivially a frame
  sequence on its span).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate CompactlySupported lp

namespace Papers.arxiv_2301_06183

/-! ### Proposition 2.1: Multiplication operator model for self-adjoint frame generators -/

section Prop21

private def complexOfRealCM : C(ℝ, ℂ) :=
  ⟨Complex.ofReal, Complex.continuous_ofReal⟩

private def realToComplexSpectrumMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (f : C_c(spectrum ℂ T, ℝ)) :
    C(spectrum ℂ T, ℂ) :=
  complexOfRealCM.comp (f : C(spectrum ℂ T, ℝ))

private lemma realToComplexSpectrumMap_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (f : C_c(spectrum ℂ T, ℝ))
    (x : spectrum ℂ T) :
    realToComplexSpectrumMap f x = (f x : ℂ) := rfl

private lemma star_realToComplexSpectrumMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (f : C_c(spectrum ℂ T, ℝ)) :
    star (realToComplexSpectrumMap f) = realToComplexSpectrumMap f := by
  ext x
  simp [realToComplexSpectrumMap_apply]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma spectralInner_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H)
    {f : C_c(spectrum ℂ T, ℝ)} (hf : 0 ≤ f) :
    0 ≤ RCLike.re ⟪φ, cfcHom hT.isStarNormal (realToComplexSpectrumMap f) φ⟫_ℂ := by
  let g : C(spectrum ℂ T, ℝ) := ⟨fun x ↦ Real.sqrt (f x), f.continuous.sqrt⟩
  let gC : C(spectrum ℂ T, ℂ) := complexOfRealCM.comp g
  have hsq : star gC * gC = realToComplexSpectrumMap f := by
    ext x
    have hx : 0 ≤ f x := hf x
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, gC, complexOfRealCM,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, g, realToComplexSpectrumMap_apply,
      RCLike.star_def, Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt hx
  rw [← hsq, map_mul, map_star]
  set A : H →L[ℂ] H := cfcHom hT.isStarNormal gC
  have hadj : ⟪φ, (star A * A) φ⟫_ℂ = ⟪A φ, A φ⟫_ℂ := by
    change ⟪φ, A.adjoint (A φ)⟫_ℂ = ⟪A φ, A φ⟫_ℂ
    exact ContinuousLinearMap.adjoint_inner_right A φ (A φ)
  rw [hadj, inner_self_eq_norm_sq]
  exact sq_nonneg _

private def spectralPositiveLinearMap {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H) :
    C_c(spectrum ℂ T, ℝ) →ₚ[ℝ] ℝ where
  toFun f := RCLike.re ⟪φ, cfcHom hT.isStarNormal (realToComplexSpectrumMap f) φ⟫_ℂ
  map_add' f g := by
    have hfg : realToComplexSpectrumMap (f + g) =
        realToComplexSpectrumMap f + realToComplexSpectrumMap g := by
      ext x; simp [realToComplexSpectrumMap_apply]
    rw [hfg, map_add, add_apply, inner_add_right, map_add]
  map_smul' r f := by
    have hrf : realToComplexSpectrumMap (r • f) =
        (r : ℂ) • realToComplexSpectrumMap f := by
      ext x; simp [realToComplexSpectrumMap_apply]
    rw [hrf, map_smul, smul_apply, inner_smul_right, RingHom.id_apply]
    simp
  monotone' f g hfg := by
    dsimp only
    have hdiff : realToComplexSpectrumMap g =
        realToComplexSpectrumMap f + realToComplexSpectrumMap (g - f) := by
      ext x; simp [realToComplexSpectrumMap_apply]
    have hnonneg : 0 ≤ RCLike.re ⟪φ, cfcHom hT.isStarNormal
        (realToComplexSpectrumMap (g - f)) φ⟫_ℂ :=
      spectralInner_nonneg_of_nonneg hT φ (sub_nonneg.mpr hfg)
    rw [hdiff, map_add, add_apply, inner_add_right, map_add]
    linarith

private lemma spectralPositiveLinearMap_apply {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H)
    (f : C_c(spectrum ℂ T, ℝ)) :
    spectralPositiveLinearMap hT φ f =
      RCLike.re ⟪φ, cfcHom hT.isStarNormal (realToComplexSpectrumMap f) φ⟫_ℂ := rfl

private lemma spectralMeasure_univ {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H) :
    RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ) Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := by
  let Λ := spectralPositiveLinearMap hT φ
  let oneCc : C_c(spectrum ℂ T, ℝ) := ⟨1, HasCompactSupport.of_compactSpace 1⟩
  have h1 : realToComplexSpectrumMap oneCc = 1 := by
    ext x
    rfl
  have hΛ1 : Λ oneCc = ‖φ‖ ^ 2 := by
    rw [spectralPositiveLinearMap_apply, h1, map_one, one_apply_eq_self, inner_self_eq_norm_sq]
  refine le_antisymm ?_ ?_
  · calc RealRMK.rieszMeasure Λ Set.univ
        ≤ ENNReal.ofReal (Λ oneCc) :=
          RealRMK.rieszMeasure_le_of_eq_one Λ (fun _ ↦ zero_le_one) isCompact_univ
            (fun _ _ ↦ rfl)
      _ = ENNReal.ofReal (‖φ‖ ^ 2) := by rw [hΛ1]
  · calc ENNReal.ofReal (‖φ‖ ^ 2)
        = ENNReal.ofReal (Λ oneCc) := by rw [hΛ1]
      _ ≤ RealRMK.rieszMeasure Λ Set.univ :=
          RealRMK.le_rieszMeasure_tsupport_subset Λ (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
            (Set.subset_univ _)

private lemma integral_spectralMeasure_complex {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H)
    (f : C(spectrum ℂ T, ℂ)) :
    ∫ x, f x ∂(RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)) =
      ⟪φ, cfcHom hT.isStarNormal f φ⟫_ℂ := by
  let Λ := spectralPositiveLinearMap hT φ
  let μ := RealRMK.rieszMeasure Λ
  let reCc : C_c(spectrum ℂ T, ℝ) :=
    ⟨⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩,
      HasCompactSupport.of_compactSpace _⟩
  let imCc : C_c(spectrum ℂ T, ℝ) :=
    ⟨⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩,
      HasCompactSupport.of_compactSpace _⟩
  have hf_split :
      f = realToComplexSpectrumMap reCc + Complex.I • realToComplexSpectrumMap imCc := by
    ext x
    simp [reCc, imCc, realToComplexSpectrumMap_apply, Complex.re_add_im, mul_comm Complex.I]
  have h_real_inner : ∀ g : C_c(spectrum ℂ T, ℝ),
      ⟪φ, cfcHom hT.isStarNormal (realToComplexSpectrumMap g) φ⟫_ℂ = (Λ g : ℂ) := by
    intro g
    set A : H →L[ℂ] H := cfcHom hT.isStarNormal (realToComplexSpectrumMap g)
    have hA_sa : IsSelfAdjoint A := by
      change star (cfcHom hT.isStarNormal (realToComplexSpectrumMap g)) =
        cfcHom hT.isStarNormal (realToComplexSpectrumMap g)
      rw [← map_star, star_realToComplexSpectrumMap]
    have hA_symm : A.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa
    have him : (⟪φ, A φ⟫_ℂ).im = 0 := by
      have hconj : star ⟪φ, A φ⟫_ℂ = ⟪φ, A φ⟫_ℂ := by
        rw [RCLike.star_def, inner_conj_symm]
        exact hA_symm φ φ
      have hconj_im : (star ⟪φ, A φ⟫_ℂ).im = -(⟪φ, A φ⟫_ℂ).im := Complex.conj_im _
      rw [hconj] at hconj_im
      linarith
    apply Complex.ext
    · rfl
    · exact him
  have hint_re : Integrable (fun x : spectrum ℂ T ↦ (reCc x : ℂ)) μ :=
    (Complex.continuous_ofReal.comp reCc.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_im : Integrable (fun x : spectrum ℂ T ↦ Complex.I * (imCc x : ℂ)) μ :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp imCc.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun_eq : (fun x : spectrum ℂ T ↦ f x) =
      fun x ↦ (reCc x : ℂ) + Complex.I * (imCc x : ℂ) := by
    ext x
    have hx := congrArg (fun h : C(spectrum ℂ T, ℂ) ↦ h x) hf_split
    simpa [realToComplexSpectrumMap_apply] using hx
  have hint_re_eq : ∫ a : spectrum ℂ T, (reCc a : ℂ) ∂μ = ((∫ a, reCc a ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  have hint_im_eq : ∫ a : spectrum ℂ T, (imCc a : ℂ) ∂μ = ((∫ a, imCc a ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hfun_eq, integral_add hint_re hint_im, integral_const_mul, hint_re_eq, hint_im_eq,
    RealRMK.integral_rieszMeasure Λ reCc, RealRMK.integral_rieszMeasure Λ imCc]
  conv_rhs => rw [hf_split, map_add, map_smul, add_apply, smul_apply, inner_add_right,
    inner_smul_right, h_real_inner reCc, h_real_inner imCc]

private lemma norm_cfcHom_apply_eq_norm_toLp {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H)
    (f : C(spectrum ℂ T, ℂ)) :
    have : IsFiniteMeasure (RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)) :=
      ⟨by rw [spectralMeasure_univ hT φ]; exact ENNReal.ofReal_lt_top⟩
    ‖cfcHom hT.isStarNormal f φ‖ =
      ‖ContinuousMap.toLp 2 (RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)) ℂ f‖ := by
  let μ := RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)
  have : IsFiniteMeasure μ :=
    ⟨by rw [spectralMeasure_univ hT φ]; exact ENNReal.ofReal_lt_top⟩
  have hsq : ‖cfcHom hT.isStarNormal f φ‖ ^ 2 = ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 := by
    set A : H →L[ℂ] H := cfcHom hT.isStarNormal f
    have h1 : ⟪A φ, A φ⟫_ℂ = ⟪φ, cfcHom hT.isStarNormal (star f * f) φ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right A φ (A φ)]
      change ⟪φ, (star A * A) φ⟫_ℂ = _
      rw [← map_star, ← map_mul]
    have h2 : ∫ x, (star f * f) x ∂μ = ∫ x, f x * starRingEnd ℂ (f x) ∂μ := by
      refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      simp [mul_comm, RCLike.star_def]
    have h3 : RCLike.re ⟪cfcHom hT.isStarNormal f φ, cfcHom hT.isStarNormal f φ⟫_ℂ =
        RCLike.re ⟪ContinuousMap.toLp 2 μ ℂ f, ContinuousMap.toLp 2 μ ℂ f⟫_ℂ := by
      rw [h1, ← integral_spectralMeasure_complex hT φ (star f * f), h2,
        ← MeasureTheory.ContinuousMap.inner_toLp (μ := μ) f f]
    simpa only [inner_self_eq_norm_sq] using h3
  have hn1 : 0 ≤ ‖cfcHom hT.isStarNormal f φ‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖ContinuousMap.toLp 2 μ ℂ f‖ := norm_nonneg _
  nlinarith

private lemma exists_spectral_linearIsometry {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (φ : H) :
    have : IsFiniteMeasure (RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)) :=
      ⟨by rw [spectralMeasure_univ hT φ]; exact ENNReal.ofReal_lt_top⟩
    ∃ W : Lp ℂ 2 (RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)) →ₗᵢ[ℂ] H,
      ∀ f : C(spectrum ℂ T, ℂ),
        W (ContinuousMap.toLp 2 (RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)) ℂ f) =
          cfcHom hT.isStarNormal f φ := by
  let μ := RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)
  have : IsFiniteMeasure μ :=
    ⟨by rw [spectralMeasure_univ hT φ]; exact ENNReal.ofReal_lt_top⟩
  let ι₂ : C(spectrum ℂ T, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let W₀ : C(spectrum ℂ T, ℂ) → H := fun f ↦ cfcHom hT.isStarNormal f φ
  have hW₀_norm : ∀ f : C(spectrum ℂ T, ℂ), ‖W₀ f‖ = ‖ι₂ f‖ :=
    norm_cfcHom_apply_eq_norm_toLp hT φ
  have hW₀_dist : ∀ f g : C(spectrum ℂ T, ℂ), dist (W₀ f) (W₀ g) = dist (ι₂ f) (ι₂ g) := by
    intro f g
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hsub : W₀ f - W₀ g = W₀ (f - g) := by
      dsimp [W₀]
      rw [map_sub, sub_apply]
    rw [hsub, hW₀_norm]
  have hdense : DenseRange ι₂ :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) (by norm_num)
  have hex : ∀ u : Lp ℂ 2 μ, ∃ seq : ℕ → C(spectrum ℂ T, ℂ),
      Tendsto (fun n ↦ ι₂ (seq n)) atTop (𝓝 u) := by
    intro u
    choose seq hseq using fun n : ℕ ↦
      Metric.denseRange_iff.mp hdense u (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨seq, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1 : 1 / ((n : ℝ) + 1) < ε := by
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos1]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
      nlinarith
    rw [dist_comm]
    exact (hseq n).trans hn1
  choose seq hseq using hex
  have hW_cauchy : ∀ u : Lp ℂ 2 μ, CauchySeq (fun n ↦ W₀ (seq u n)) := by
    intro u
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hseq u).cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [hW₀_dist]
    exact hN m hm n hn
  let Wfun : Lp ℂ 2 μ → H := fun u ↦ limUnder atTop (fun n ↦ W₀ (seq u n))
  have hW_tendsto : ∀ u : Lp ℂ 2 μ, Tendsto (fun n ↦ W₀ (seq u n)) atTop (𝓝 (Wfun u)) :=
    fun u ↦ (hW_cauchy u).tendsto_limUnder
  have hW_of_seq : ∀ {u : Lp ℂ 2 μ} {g : ℕ → C(spectrum ℂ T, ℂ)},
      Tendsto (fun n ↦ ι₂ (g n)) atTop (𝓝 u) →
      Tendsto (fun n ↦ W₀ (g n)) atTop (𝓝 (Wfun u)) := by
    intro u g hg
    rw [Metric.tendsto_atTop] at hg ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hW_tendsto u) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hseq u) (ε / 4) (by positivity)
    obtain ⟨N₃, hN₃⟩ := hg (ε / 4) (by positivity)
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_of_max_le_left hn
    have hn2 : N₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
    have hn3 : N₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    calc dist (W₀ (g n)) (Wfun u)
        ≤ dist (W₀ (g n)) (W₀ (seq u n)) + dist (W₀ (seq u n)) (Wfun u) := dist_triangle _ _ _
      _ = dist (ι₂ (g n)) (ι₂ (seq u n)) + dist (W₀ (seq u n)) (Wfun u) := by rw [hW₀_dist]
      _ ≤ (dist (ι₂ (g n)) u + dist u (ι₂ (seq u n))) + dist (W₀ (seq u n)) (Wfun u) := by
          gcongr; exact dist_triangle _ _ _
      _ = dist (ι₂ (g n)) u + dist (ι₂ (seq u n)) u + dist (W₀ (seq u n)) (Wfun u) := by
          rw [dist_comm u (ι₂ (seq u n))]
      _ < ε / 4 + ε / 4 + ε / 2 := add_lt_add (add_lt_add (hN₃ n hn3) (hN₂ n hn2)) (hN₁ n hn1)
      _ = ε := by ring
  let W : Lp ℂ 2 μ →ₗᵢ[ℂ] H :=
    { toFun := Wfun
      map_add' := fun u v ↦ by
        have hsum_ι : Tendsto (fun n ↦ ι₂ (seq u n + seq v n)) atTop (𝓝 (u + v)) := by
          simpa only [map_add] using (hseq u).add (hseq v)
        have hsum_W : Tendsto (fun n ↦ W₀ (seq u n + seq v n)) atTop (𝓝 (Wfun u + Wfun v)) := by
          have hadd : ∀ n, W₀ (seq u n + seq v n) = W₀ (seq u n) + W₀ (seq v n) := fun n ↦ by
            dsimp [W₀]
            rw [map_add, add_apply]
          simp_rw [hadd]
          exact (hW_tendsto u).add (hW_tendsto v)
        exact tendsto_nhds_unique (hW_of_seq hsum_ι) hsum_W
      map_smul' := fun c u ↦ by
        have hsmul_ι : Tendsto (fun n ↦ ι₂ (c • seq u n)) atTop (𝓝 (c • u)) := by
          simpa only [map_smul] using (hseq u).const_smul c
        have hsmul_W : Tendsto (fun n ↦ W₀ (c • seq u n)) atTop (𝓝 (c • Wfun u)) := by
          have hsm : ∀ n, W₀ (c • seq u n) = c • W₀ (seq u n) := fun n ↦ by
            dsimp [W₀]
            rw [map_smul, smul_apply]
          simp_rw [hsm]
          exact (hW_tendsto u).const_smul c
        exact tendsto_nhds_unique (hW_of_seq hsmul_ι) hsmul_W
      norm_map' := fun u ↦ by
        have hn1 : Tendsto (fun n ↦ ‖W₀ (seq u n)‖) atTop (𝓝 ‖Wfun u‖) := (hW_tendsto u).norm
        have hn2 : Tendsto (fun n ↦ ‖ι₂ (seq u n)‖) atTop (𝓝 ‖u‖) := (hseq u).norm
        simp_rw [hW₀_norm] at hn1
        exact tendsto_nhds_unique hn1 hn2 }
  refine ⟨W, fun f ↦ ?_⟩
  exact tendsto_nhds_unique (hW_of_seq tendsto_const_nhds) tendsto_const_nhds

/-- **Proposition 2.1 (`main.tex:246–254`, multiplication operator model)**: if `T : H →L[ℂ] H` is
self-adjoint and `{T^k φ}_{k=0}^∞` is a Hilbert frame for `H`, then there exist a finite Borel
measure `μ` on `spectrum ℂ T` characterized by `μ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2)` and the
Riesz spectral measure identity `∫ x, g x ∂μ = ⟪φ, cfcHom hT.isStarNormal g φ⟫_ℂ` for all
`g : C(spectrum ℂ T, ℂ)`, together with a unitary equivalence `V : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ`
intertwining `T` with multiplication by the coordinate function `x ↦ (x : ℂ)` on `Lp ℂ 2 μ`. -/
theorem exists_unitary_multiplicationOperator_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {φ : H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) A B) :
    ∃ (μ : Measure (spectrum ℂ T)) (_ : IsFiniteMeasure μ) (V : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
      μ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) ∧
        (∀ g : C(spectrum ℂ T, ℂ), ∫ x, g x ∂μ = ⟪φ, cfcHom hT.isStarNormal g φ⟫_ℂ) ∧
        ∀ f : Lp ℂ 2 μ,
          V (T (V.symm f)) =
            MeasureTheory.Lp.multiplicationOperator
              (ContinuousMap.toLp ∞ μ ℂ ⟨fun x : spectrum ℂ T ↦ (x : ℂ), continuous_subtype_val⟩)
              f := by
  let μ := RealRMK.rieszMeasure (spectralPositiveLinearMap hT φ)
  have hμ_univ : μ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) := spectralMeasure_univ hT φ
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨W, hW_toLp⟩ := exists_spectral_linearIsometry hT φ
  let ι₂ : C(spectrum ℂ T, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hW_surj : Function.Surjective W := by
    change Function.Surjective (W : Lp ℂ 2 μ →ₗ[ℂ] H)
    rw [← LinearMap.range_eq_top]
    have hclosed_range : IsClosed (LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] H) : Set H) :=
      W.isometry.isClosedEmbedding.isClosed_range
    have horbit_mem : ∀ k : ℕ, (T ^ k) φ ∈ LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] H) := by
      intro k
      let monom : C(spectrum ℂ T, ℂ) := ((ContinuousMap.id ℂ).restrict (spectrum ℂ T)) ^ k
      refine ⟨ι₂ monom, ?_⟩
      change W (ι₂ monom) = (T ^ k) φ
      rw [hW_toLp, map_pow, cfcHom_id]
    have hspan_le : (Submodule.span ℂ (Set.range fun k : ℕ ↦ (T ^ k) φ)).topologicalClosure ≤
        LinearMap.range (W : Lp ℂ 2 μ →ₗ[ℂ] H) :=
      (Submodule.span ℂ (Set.range fun k : ℕ ↦ (T ^ k) φ)).topologicalClosure_minimal
        (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact horbit_mem k)) hclosed_range
    have hspan_top :
        (Submodule.span ℂ (Set.range fun k : ℕ ↦ (T ^ k) φ)).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro y hy
      exact hf.eq_zero_of_forall_inner_eq_zero fun k ↦
        hy ((T ^ k) φ) (Submodule.subset_span ⟨k, rfl⟩)
    rw [hspan_top] at hspan_le
    exact top_unique hspan_le
  let V : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ := (LinearIsometryEquiv.ofSurjective W hW_surj).symm
  have hV_symm : ∀ f : Lp ℂ 2 μ, V.symm f = W f := fun _ ↦ rfl
  let idSpec : C(spectrum ℂ T, ℂ) := ⟨fun x : spectrum ℂ T ↦ (x : ℂ), continuous_subtype_val⟩
  let M_T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    MeasureTheory.Lp.multiplicationOperator (ContinuousMap.toLp ∞ μ ℂ idSpec)
  have h_intertwine_toLp : ∀ g : C(spectrum ℂ T, ℂ), V (T (V.symm (ι₂ g))) = M_T (ι₂ g) := by
    intro g
    have hMT_g : M_T (ι₂ g) = ι₂ (idSpec * g) := by
      apply Lp.ext
      dsimp only [M_T, ι₂]
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (ContinuousMap.toLp ∞ μ ℂ idSpec)
          (ContinuousMap.toLp 2 μ ℂ g),
        ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) idSpec,
        ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) g,
        ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (idSpec * g)] with x hx1 hx2 hx3 hx4
      rw [hx1, smul_eq_mul, hx2, hx3, hx4, ContinuousMap.mul_apply]
    have hTg : T (cfcHom hT.isStarNormal g φ) = cfcHom hT.isStarNormal (idSpec * g) φ := by
      have hid : cfcHom hT.isStarNormal idSpec = T := cfcHom_id hT.isStarNormal
      rw [map_mul, hid, mul_apply_eq_comp]
    have hW_step : T (V.symm (ι₂ g)) = V.symm (M_T (ι₂ g)) := by
      rw [hV_symm, hW_toLp, hTg, hMT_g, hV_symm, hW_toLp]
    simpa only [V.apply_symm_apply] using congrArg V hW_step
  have hdense : DenseRange ι₂ :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := μ) (𝕜 := ℂ) (by norm_num)
  have h_intertwine : ∀ f : Lp ℂ 2 μ, V (T (V.symm f)) = M_T f := by
    intro f
    refine hdense.induction_on f ?_ h_intertwine_toLp
    exact isClosed_eq (V.continuous.comp (T.continuous.comp V.symm.continuous)) M_T.continuous
  exact ⟨μ, hμ_fin, V, hμ_univ, integral_spectralMeasure_complex hT φ, h_intertwine⟩

/-- Almost-everywhere pointwise form of Proposition 2.1 (`main.tex:246–254`): for every
`f : Lp ℂ 2 μ`, `(V (T (V.symm f))) x = (x : ℂ) * f x` for `μ`-almost every `x : spectrum ℂ T`,
where `μ` is uniquely characterized by `∫ x, g x ∂μ = ⟪φ, cfcHom hT.isStarNormal g φ⟫_ℂ`. -/
theorem exists_unitary_multiplicationOperator_ae_of_isSelfAdjoint {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {φ : H} {A B : ℝ}
    (hf : IsHilbertFrame ℂ (fun k : ℕ ↦ (T ^ k) φ) A B) :
    ∃ (μ : Measure (spectrum ℂ T)) (_ : IsFiniteMeasure μ) (V : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ),
      μ Set.univ = ENNReal.ofReal (‖φ‖ ^ 2) ∧
        (∀ g : C(spectrum ℂ T, ℂ), ∫ x, g x ∂μ = ⟪φ, cfcHom hT.isStarNormal g φ⟫_ℂ) ∧
        ∀ f : Lp ℂ 2 μ,
          (V (T (V.symm f)) : spectrum ℂ T → ℂ) =ᵐ[μ] fun x ↦ (x : ℂ) * f x := by
  obtain ⟨μ, hμ_fin, V, hμ_univ, hμ_int, h_intertwine⟩ :=
    exists_unitary_multiplicationOperator_of_isSelfAdjoint hT hf
  refine ⟨μ, hμ_fin, V, hμ_univ, hμ_int, fun f ↦ ?_⟩
  let idSpec : C(spectrum ℂ T, ℂ) := ⟨fun x : spectrum ℂ T ↦ (x : ℂ), continuous_subtype_val⟩
  change (V (T (V.symm f)) : spectrum ℂ T → ℂ) =ᵐ[μ] fun x ↦ idSpec x * f x
  rw [h_intertwine f]
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (ContinuousMap.toLp ∞ μ ℂ idSpec) f,
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) idSpec] with x hx1 hx2
  rw [hx1, smul_eq_mul, hx2]

end Prop21

/-! ### Proposition 2.3: Spectral characterization of cyclic frame sequences -/

section Prop23

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed orthogonal complement `N(U)ᗮ` of the kernel of a bounded linear operator
`U : E →L[ℂ] H` between Hilbert spaces. -/
def synthesisOrthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] H) : Submodule ℂ E :=
  (LinearMap.ker (U : E →ₗ[ℂ] H))ᗮ

omit [CompleteSpace H] in
/-- Definitional equation for `synthesisOrthogonal`. -/
theorem synthesisOrthogonal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E →L[ℂ] H) :
    synthesisOrthogonal U = (LinearMap.ker (U : E →ₗ[ℂ] H))ᗮ := by rfl

omit [CompleteSpace H] in
/-- Membership characterization for `synthesisOrthogonal`: `c ∈ N(U)ᗮ` iff `⟪z, c⟫_ℂ = 0` for
every `z` with `U z = 0`. -/
@[simp, grind =] theorem mem_synthesisOrthogonal_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U : E →L[ℂ] H} {c : E} :
    c ∈ synthesisOrthogonal U ↔ ∀ z : E, U z = 0 → ⟪z, c⟫_ℂ = 0 := by
  simp only [synthesisOrthogonal_def, Submodule.mem_orthogonal, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

private lemma synthesisOrthogonal_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    ∀ c ∈ synthesisOrthogonal U, (U.adjoint.comp U) c ∈ synthesisOrthogonal U := by
  intro c hc z hz
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have huz : U z = 0 := hz
  rw [huz, inner_zero_left]

/-- The restriction of `U^* U` to the closed invariant subspace `N(U)ᗮ`. -/
def gramRestrictedCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : E →L[ℂ] H) :
    synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U :=
  (U.adjoint.comp U).restrict (synthesisOrthogonal_invariant U)

/-- Definitional equation for `gramRestrictedCLM`. -/
theorem gramRestrictedCLM_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : E →L[ℂ] H) :
    gramRestrictedCLM U =
      (U.adjoint.comp U).restrict
        (show ∀ c ∈ synthesisOrthogonal U, (U.adjoint.comp U) c ∈ synthesisOrthogonal U from
          fun _ _ ↦ mem_synthesisOrthogonal_iff.mpr fun z hz ↦ by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hz,
              inner_zero_left]) := by
  rfl

/-- Pointwise evaluation of `gramRestrictedCLM` coerced to `E`. -/
@[simp, grind =] theorem gramRestrictedCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) (x : synthesisOrthogonal U) :
    ((gramRestrictedCLM U x : synthesisOrthogonal U) : E) = U.adjoint (U (x : E)) := by
  rfl

private lemma gramRestrictedCLM_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    (gramRestrictedCLM U).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪((U.adjoint.comp U) (x : E)), (y : E)⟫_ℂ = ⟪(x : E), (U.adjoint.comp U) (y : E)⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · change 0 ≤ RCLike.re ⟪((U.adjoint.comp U) (x : E)), (x : E)⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq]
    exact sq_nonneg _

private lemma norm_gramRestrictedCLM_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    ‖gramRestrictedCLM U‖ ≤ ‖U‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖U‖) fun x ↦ ?_
  calc ‖gramRestrictedCLM U x‖
      = ‖(U.adjoint.comp U) (x : E)‖ := rfl
    _ ≤ ‖U.adjoint.comp U‖ * ‖(x : E)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖U‖ ^ 2 * ‖x‖ := by
        rw [ContinuousLinearMap.norm_adjoint_comp_self, sq]; rfl

private lemma spectrum_subset_ofReal_Icc_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Q : E →L[ℂ] E} (hQ : Q.IsPositive) :
    spectrum ℂ Q ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) ‖Q‖ := by
  intro z hz
  have hre_eq : z = (z.re : ℂ) := hQ.isSelfAdjoint.mem_spectrum_eq_re hz
  have hz_re_nonneg : 0 ≤ z.re := by
    by_contra hlt
    push Not at hlt
    let c : ℝ≥0 := ⟨-z.re, neg_nonneg.mpr hlt.le⟩
    have hc : 0 < c := neg_pos.mpr hlt
    let f : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) z - Q
    have hf_apply : ∀ x : E, f x = z • x - Q x := fun x ↦ by
      simp [f, Algebra.algebraMap_eq_smul_one]
    have hunit : IsUnit f := by
      refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map f hc fun x ↦ ?_
      have hQx_re : (RCLike.re ⟪Q x, x⟫_ℂ : ℂ) = ⟪Q x, x⟫_ℂ ∧ 0 ≤ RCLike.re ⟪Q x, x⟫_ℂ :=
        (ContinuousLinearMap.isPositive_iff_complex Q).mp hQ x
      set r : ℝ := RCLike.re ⟪Q x, x⟫_ℂ
      have hstarz : starRingEnd ℂ z = z := by
        rw [hre_eq, Complex.conj_ofReal]
      have hinner1 : ⟪f x, x⟫_ℂ = z * ((‖x‖ : ℂ) ^ 2) - ⟪Q x, x⟫_ℂ := by
        rw [hf_apply, inner_sub_left, inner_smul_left, hstarz, inner_self_eq_norm_sq_to_K]
        rfl
      have hinner2 : z * ((‖x‖ : ℂ) ^ 2) - ⟪Q x, x⟫_ℂ =
          ((z.re * ‖x‖ ^ 2 - r : ℝ) : ℂ) := by
        rw [hre_eq, ← hQx_re.1, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
          Complex.ofReal_re]
      rw [hinner1, hinner2, Complex.norm_real,
        Real.norm_of_nonpos (by nlinarith [hQx_re.2, sq_nonneg ‖x‖])]
      change ‖x‖ ^ 2 * (-z.re) ≤ -(z.re * ‖x‖ ^ 2 - r)
      linarith [hQx_re.2]
    exact hz hunit
  have hz_re_le : z.re ≤ ‖Q‖ := by
    have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hnorm := (spectrum.norm_le_norm_mul_of_mem hz).trans
      (mul_le_of_le_one_right (norm_nonneg Q) hone)
    rw [hre_eq, Complex.norm_real, Real.norm_of_nonneg hz_re_nonneg] at hnorm
    exact hnorm
  exact ⟨z.re, ⟨hz_re_nonneg, hz_re_le⟩, hre_eq.symm⟩

private lemma spectrum_gramRestrictedCLM_subset_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    spectrum ℂ (gramRestrictedCLM U) ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) (‖U‖ ^ 2) := by
  have : CompleteSpace ↥(synthesisOrthogonal U) :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  intro z hz
  obtain ⟨r, ⟨hr0, hrle⟩, rfl⟩ :=
    spectrum_subset_ofReal_Icc_norm (gramRestrictedCLM_isPositive U) hz
  exact ⟨r, ⟨hr0, hrle.trans (norm_gramRestrictedCLM_le U)⟩, rfl⟩

private lemma spectrum_gramRestrictedCLM_subset_Ioc_iff_bijective {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    spectrum ℂ (gramRestrictedCLM U) ⊆ Complex.ofReal '' Set.Ioc (0 : ℝ) (‖U‖ ^ 2) ↔
      Function.Bijective (gramRestrictedCLM U) := by
  have : CompleteSpace ↥(synthesisOrthogonal U) :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  rw [← ContinuousLinearMap.isUnit_iff_bijective, ← spectrum.zero_notMem_iff ℂ]
  refine ⟨fun hsub h0 ↦ ?_, fun h0 z hz ↦ ?_⟩
  · obtain ⟨r, hr, hr0⟩ := hsub h0
    have hr' : r = 0 := Complex.ofReal_eq_zero.mp hr0
    exact hr.1.ne' hr'
  · obtain ⟨r, ⟨hr0, hrle⟩, rfl⟩ := spectrum_gramRestrictedCLM_subset_Icc U hz
    have hr_ne : r ≠ 0 := fun h ↦ h0 (by simpa [h] using hz)
    exact ⟨r, ⟨lt_of_le_of_ne hr0 (Ne.symm hr_ne), hrle⟩, rfl⟩

private lemma injective_gramRestrictedCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    Function.Injective (gramRestrictedCLM U) := by
  change Function.Injective
    (gramRestrictedCLM U : synthesisOrthogonal U →ₗ[ℂ] synthesisOrthogonal U)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : (U.adjoint.comp U) (x : E) = 0 := congrArg Subtype.val hx
  have hUx : U (x : E) = 0 := by
    have hin : ⟪(x : E), (U.adjoint.comp U) (x : E)⟫_ℂ = 0 := by rw [h0, inner_zero_right]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K] at hin
    have hnorm0 : ‖U (x : E)‖ = 0 := Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hin)
    exact norm_eq_zero.mp hnorm0
  have hxK : (x : E) ∈ LinearMap.ker (U : E →ₗ[ℂ] H) := hUx
  have hxx : ⟪(x : E), (x : E)⟫_ℂ = 0 := x.2 (x : E) hxK
  ext
  exact inner_self_eq_zero.mp hxx

omit [CompleteSpace H] in
private lemma range_domRestrict_synthesisOrthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    Set.range (U.domRestrict (synthesisOrthogonal U)) = Set.range U := by
  let K := LinearMap.ker (U : E →ₗ[ℂ] H)
  have hK_closed : IsClosed (K : Set E) := U.isClosed_ker
  have : CompleteSpace K := hK_closed.completeSpace_coe
  refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨(x : E), rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  have hdecomp : c ∈ K ⊔ Kᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hdecomp
  have hu0 : U u = 0 := hu
  refine ⟨⟨v, hv⟩, ?_⟩
  simp [hu0]

private lemma isClosed_range_iff_bijective_gramRestrictedCLM {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] H) :
    IsClosed (Set.range U) ↔ Function.Bijective (gramRestrictedCLM U) := by
  have : CompleteSpace ↥(synthesisOrthogonal U) :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  let U₀ : synthesisOrthogonal U →L[ℂ] H := U.domRestrict (synthesisOrthogonal U)
  have hU₀_inj : Function.Injective U₀ := by
    change Function.Injective (U₀ : synthesisOrthogonal U →ₗ[ℂ] H)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hUx : U (x : E) = 0 := hx
    have hxx : ⟪(x : E), (x : E)⟫_ℂ = 0 := x.2 (x : E) hUx
    ext
    exact inner_self_eq_zero.mp hxx
  refine ⟨fun hclosed ↦ ⟨injective_gramRestrictedCLM U, fun y ↦ ?_⟩, fun hbij ↦ ?_⟩
  · let M : Submodule ℂ H := LinearMap.range (U : E →ₗ[ℂ] H)
    have hM_closed : IsClosed (M : Set H) := hclosed
    have : CompleteSpace M := hM_closed.completeSpace_coe
    let U₁ : synthesisOrthogonal U →L[ℂ] M :=
      U₀.codRestrict M fun x ↦ ⟨(x : E), rfl⟩
    have hU₁_inj : Function.Injective U₁ := fun x₁ x₂ h ↦
      hU₀_inj (congrArg Subtype.val h)
    have hU₁_surj : Function.Surjective U₁ := by
      rintro ⟨z, c, rfl⟩
      have hz : U c ∈ Set.range U₀ := by
        rw [range_domRestrict_synthesisOrthogonal]
        exact ⟨c, rfl⟩
      obtain ⟨x, hx⟩ := hz
      refine ⟨x, Subtype.ext hx⟩
    let e : synthesisOrthogonal U ≃L[ℂ] M :=
      ContinuousLinearEquiv.ofBijective U₁
        (LinearMap.ker_eq_bot.mpr hU₁_inj) (LinearMap.range_eq_top.mpr hU₁_surj)
    let φ_lin : M →L[ℂ] ℂ := (innerSL ℂ y).comp e.symm.toContinuousLinearMap
    let w : M := (InnerProductSpace.toDual ℂ M).symm φ_lin
    refine ⟨e.symm w, ?_⟩
    apply ext_inner_right ℂ
    intro z
    have h1 : ⟪gramRestrictedCLM U (e.symm w), z⟫_ℂ =
        ⟪U ((e.symm w : synthesisOrthogonal U) : E), U (z : E)⟫_ℂ := by
      simp only [gramRestrictedCLM, ContinuousLinearMap.restrict_apply, Submodule.coe_inner,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    have h2 : (U ((e.symm w : synthesisOrthogonal U) : E) : H) = (w : H) :=
      congrArg Subtype.val (e.apply_symm_apply w)
    have h3 : (U (z : E) : H) = (e z : H) := rfl
    rw [h1, h2, h3, ← Submodule.coe_inner, InnerProductSpace.toDual_symm_apply]
    simp [φ_lin]
  · let eP : synthesisOrthogonal U ≃L[ℂ] synthesisOrthogonal U :=
      ContinuousLinearEquiv.ofBijective (gramRestrictedCLM U)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    let C : ℝ≥0 := ⟨‖(eP.symm : synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U)‖ * ‖U‖ + 1,
      by positivity⟩
    have hanti : AntilipschitzWith C U₀ := by
      refine U₀.antilipschitz_of_bound fun x ↦ ?_
      have hx_eq : x = eP.symm (gramRestrictedCLM U x) := (eP.symm_apply_apply x).symm
      have hstep1 : ‖eP.symm (gramRestrictedCLM U x)‖ ≤
          ‖(eP.symm : synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U)‖ *
            ‖gramRestrictedCLM U x‖ :=
        (eP.symm : synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U).le_opNorm _
      calc ‖x‖ = ‖eP.symm (gramRestrictedCLM U x)‖ := by conv_lhs => rw [hx_eq]
        _ ≤ ‖(eP.symm : synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U)‖ *
              ‖gramRestrictedCLM U x‖ := hstep1
        _ = ‖(eP.symm : synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U)‖ *
              ‖U.adjoint (U (x : E))‖ := rfl
        _ ≤ ‖(eP.symm : synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U)‖ *
              (‖U.adjoint‖ * ‖U (x : E)‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = (‖(eP.symm : synthesisOrthogonal U →L[ℂ] synthesisOrthogonal U)‖ * ‖U‖) * ‖U₀ x‖ := by
            rw [LinearIsometryEquiv.norm_map, ← mul_assoc]; rfl
        _ ≤ (C : ℝ) * ‖U₀ x‖ := by
            dsimp [C]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    rw [← range_domRestrict_synthesisOrthogonal]
    exact hanti.isClosed_range U₀.uniformContinuous

private lemma isFrameSequence_iff_isClosed_range_synthesisCLM {v : ℕ → H} {B : ℝ}
    (hv : IsBesselFamily ℂ v B) :
    InnerProductSpace.IsFrameSequence ℂ v ↔ IsClosed (Set.range hv.synthesisCLM) := by
  let M : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let vM : ℕ → M :=
    fun k ↦ ⟨v k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩
  have hvM : IsBesselFamily ℂ vM B := by
    refine isBesselFamily_iff.mpr ⟨(isBesselFamily_iff.mp hv).1, fun y ↦ ?_⟩
    simpa [vM, Submodule.coe_inner] using (isBesselFamily_iff.mp hv).2 (y : H)
  have hrange_sub : Set.range hv.synthesisCLM ⊆ (M : Set H) := by
    rintro _ ⟨c, rfl⟩
    exact hM_closed.mem_of_tendsto (hv.hasSum_synthesisCLM c).tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Submodule.le_topologicalClosure _
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
  have hsyn_coe : ∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
      ((hvM.synthesisCLM c : M) : H) = hv.synthesisCLM c := by
    intro c
    have hsum1 : HasSum (fun k : ℕ ↦ c k • v k) ((hvM.synthesisCLM c : M) : H) := by
      simpa [vM] using M.subtypeL.hasSum (hvM.hasSum_synthesisCLM c)
    exact hsum1.unique (hv.hasSum_synthesisCLM c)
  have hfs_iff : InnerProductSpace.IsFrameSequence ℂ v ↔ ∃ A B' : ℝ, IsHilbertFrame ℂ vM A B' := by
    rw [InnerProductSpace.isFrameSequence_iff]
    simp_rw [InnerProductSpace.isFrameSequenceWithBounds_iff_isHilbertFrame_subtype]
    rfl
  rw [hfs_iff, hvM.exists_isHilbertFrame_iff_surjective_synthesisCLM]
  refine ⟨fun hsurj ↦ ?_, fun hclosed ↦ ?_⟩
  · have hrange_eq : Set.range hv.synthesisCLM = (M : Set H) := by
      refine Set.Subset.antisymm hrange_sub fun y hy ↦ ?_
      obtain ⟨c, hc⟩ := hsurj ⟨y, hy⟩
      exact ⟨c, by rw [← hsyn_coe, hc]⟩
    rw [hrange_eq]
    exact hM_closed
  · let R : Submodule ℂ H := LinearMap.range (hv.synthesisCLM : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] H)
    have hR_closed : IsClosed (R : Set H) := hclosed
    have hrange_submod : R = M := by
      refine le_antisymm (fun y ⟨c, hc⟩ ↦ hrange_sub ⟨c, hc⟩) ?_
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hR_closed
      rintro _ ⟨k, rfl⟩
      exact ⟨lp.single 2 k 1, by simp⟩
    rintro ⟨y, hy⟩
    have hy' : y ∈ R := by rwa [hrange_submod]
    obtain ⟨c, hc⟩ := hy'
    refine ⟨c, Subtype.ext ?_⟩
    rw [hsyn_coe]
    exact hc

/-- **Proposition 2.3 (`main.tex:458–470`, spectral characterization of cyclic frame sequences)**:
let `T : H →L[ℂ] H` be a bounded operator and `φ : H` be such that `∑_{k=0}^∞ c_k T^k φ`
converges for every `c ∈ ℓ²(ℕ, ℂ)`, so the orbit `{T^k φ}_{k=0}^∞` is a Bessel sequence with
bounded synthesis operator `U : ℓ²(ℕ, ℂ) →L[ℂ] H`. Then `{T^k φ}_{k=0}^∞` is a frame sequence for
`H` if and only if the spectrum of `U^* U|_{N(U)ᗮ}` lies in `(0, ‖U‖^2]`, and in that case the
spectrum of `U^* U` lies in `[0, ‖U‖^2]`. -/
theorem isFrameSequence_iterate_iff_spectrum_subset_Ioc (T : H →L[ℂ] H) (φ : H)
    (hconv : ∀ c : lp (fun _ : ℕ ↦ ℂ) 2,
      ∃ x : H, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • (T ^ k) φ) atTop (𝓝 x)) :
    let hv := (isBesselFamily_nat_iff_tendsto_sum_range.mpr hconv).choose_spec
    let U := hv.synthesisCLM
    (InnerProductSpace.IsFrameSequence ℂ (fun k : ℕ ↦ (T ^ k) φ) ↔
        spectrum ℂ (gramRestrictedCLM U) ⊆ Complex.ofReal '' Set.Ioc (0 : ℝ) (‖U‖ ^ 2)) ∧
      (InnerProductSpace.IsFrameSequence ℂ (fun k : ℕ ↦ (T ^ k) φ) →
        spectrum ℂ (U.adjoint.comp U) ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) (‖U‖ ^ 2)) := by
  intro hv U
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [isFrameSequence_iff_isClosed_range_synthesisCLM hv,
      isClosed_range_iff_bijective_gramRestrictedCLM U,
      spectrum_gramRestrictedCLM_subset_Ioc_iff_bijective U]
  · intro z hz
    obtain ⟨r, ⟨hr0, hrle⟩, rfl⟩ :=
      spectrum_subset_ofReal_Icc_norm (ContinuousLinearMap.isPositive_adjoint_comp_self U) hz
    rw [ContinuousLinearMap.norm_adjoint_comp_self, ← sq] at hrle
    exact ⟨r, ⟨hr0, hrle⟩, rfl⟩

end Prop23

end Papers.arxiv_2301_06183
