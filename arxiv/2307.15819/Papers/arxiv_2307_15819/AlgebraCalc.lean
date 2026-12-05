module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.Defs
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.PowerSeries

/-!
# Banach-Algebra and Exponential Calculus on `H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`)

This module builds the canonical `L^2` embedding, complex conjugation, Banach-algebra product,
polynomial nonlinearity `\kappa |\psi|^{2p}\psi`, and exponential multiplication operators
`\psi \mapsto e^\varphi \psi` on `H^s(\mathbb{R}^N, \mathbb{C})` for `s > N/2`.

## Main declarations

* `Papers.«arxiv-2307.15819».toL2`: contractive `ℂ`-linear map `H^s(\mathbb{R}^N, \mathbb{C}) \to
  L^2(\mathbb{R}^N, \mathbb{C})` for `0 \le s`.
* `Papers.«arxiv-2307.15819».conjState`: isometric complex conjugation on
  `H^s(\mathbb{R}^N, \mathbb{C})`.
* `Papers.«arxiv-2307.15819».mulState`, `Papers.«arxiv-2307.15819».algebraConst`: bounded bilinear
  pointwise multiplication on `H^s(\mathbb{R}^N, \mathbb{C})` for `s > N/2`.
* `Papers.«arxiv-2307.15819».nlsNonlin`: polynomial nonlinearity `\kappa |\psi|^{2p}\psi` with
  norm and local Lipschitz estimates.
* `Papers.«arxiv-2307.15819».expMulCLM`: bounded linear multiplication by `e^\varphi` for
  `\varphi \in H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`), with group law and continuity.

## Source correspondence

* Section 1.2 & Section 2 (`prop:well`): algebra property of `H^s(\mathbb{R}^N)` for `s > N/2`
  and exponential phase multipliers `e^{i\phi}\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal Topology

namespace Papers.arxiv_2307_15819

/-! ### 1. `L^2` Embedding and Complex Conjugation on `H^s(\mathbb{R}^N, \mathbb{C})` -/

/-- Canonical contractive `ℂ`-linear map sending `ψ ∈ H^s(\mathbb{R}^N, \mathbb{C})` (`0 ≤ s`) to
its underlying `L^2(\mathbb{R}^N, \mathbb{C})` representative. -/
def toL2 {N : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    StateSpace N s →L[ℂ] Lp ℂ 2 (volume : Measure (Space N)) :=
  ((BesselPotentialSpace.toLpₗᵢ (Space N) ℂ 0 2).toLinearIsometry.toContinuousLinearMap) ∘L
    BesselPotentialSpace.inclusion hs

theorem toL2_apply {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (ψ : StateSpace N s) :
    toL2 hs ψ = (BesselPotentialSpace.inclusion hs ψ).toLp := by
  rw [toL2, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, BesselPotentialSpace.toLpₗᵢ_apply]

theorem norm_toL2_le {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (ψ : StateSpace N s) :
    ‖toL2 hs ψ‖ ≤ ‖ψ‖ := by
  rw [toL2_apply, BesselPotentialSpace.norm_toLp_eq]
  exact BesselPotentialSpace.norm_inclusion_apply_le hs ψ

theorem toDistr_toL2 {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (ψ : StateSpace N s) :
    ((toL2 hs ψ : Lp ℂ 2 (volume : Measure (Space N))) : 𝓢'(Space N, ℂ)) = ψ.toDistr := by
  rw [toL2_apply]
  exact BesselPotentialSpace.toDistr_toLp_inclusion hs ψ

theorem memSobolev_toL2 {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (ψ : StateSpace N s) :
    TemperedDistribution.MemSobolev s 2
      ((toL2 hs ψ : Lp ℂ 2 (volume : Measure (Space N))) : 𝓢'(Space N, ℂ)) := by
  rw [toDistr_toL2 hs ψ]
  exact ψ.memSobolev_toDistr

theorem toBesselPotentialSpace_memSobolev_toL2 {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (ψ : StateSpace N s) :
    (memSobolev_toL2 hs ψ).toBesselPotentialSpace = ψ :=
  BesselPotentialSpace.ext (by simp [toDistr_toL2 hs ψ])

theorem toL2_injective {N : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (toL2 (N := N) hs) := by
  intro ψ₁ ψ₂ h
  have h1 := congrArg (fun f : Lp ℂ 2 (volume : Measure (Space N)) ↦ (f : 𝓢'(Space N, ℂ))) h
  rw [toDistr_toL2 hs ψ₁, toDistr_toL2 hs ψ₂] at h1
  exact BesselPotentialSpace.ext h1

private def conjSchwartz {N : ℕ} (φ : 𝓢(Space N, ℂ)) : 𝓢(Space N, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap φ

@[simp]
private theorem conjSchwartz_apply {N : ℕ} (φ : 𝓢(Space N, ℂ)) (x : Space N) :
    conjSchwartz φ x = starRingEnd ℂ (φ x) :=
  rfl

private theorem fourier_conjSchwartz_apply {N : ℕ} (φ : 𝓢(Space N, ℂ)) (ξ : Space N) :
    𝓕 (conjSchwartz φ) ξ = starRingEnd ℂ (𝓕 φ (-ξ)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [conjSchwartz_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  congr 2
  push_cast
  ring

private def conjDistr {N : ℕ} (T : 𝓢'(Space N, ℂ)) : 𝓢'(Space N, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(Space N, ℂ) ℂ
    { toFun := fun φ ↦ starRingEnd ℂ (T (conjSchwartz φ))
      map_add' := fun φ₁ φ₂ ↦ by
        have h : conjSchwartz (φ₁ + φ₂) = conjSchwartz φ₁ + conjSchwartz φ₂ :=
          SchwartzMap.ext fun x ↦ map_add (starRingEnd ℂ) (φ₁ x) (φ₂ x)
        rw [h, map_add, map_add]
      map_smul' := fun c φ ↦ by
        have h : conjSchwartz (c • φ) = starRingEnd ℂ c • conjSchwartz φ :=
          SchwartzMap.ext fun x ↦ by
            simp only [conjSchwartz_apply, smul_apply, smul_eq_mul, map_mul]
        rw [h, map_smul, smul_eq_mul, smul_eq_mul, map_mul, RingHom.id_apply,
          starRingEnd_self_apply]
      cont := Complex.conjCLE.continuous.comp
        (T.continuous.comp
          (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap).continuous) }

@[simp]
private theorem conjDistr_apply {N : ℕ} (T : 𝓢'(Space N, ℂ)) (φ : 𝓢(Space N, ℂ)) :
    conjDistr T φ = starRingEnd ℂ (T (conjSchwartz φ)) :=
  rfl

private theorem fourier_conjDistr_apply {N : ℕ} (T : 𝓢'(Space N, ℂ)) (φ : 𝓢(Space N, ℂ)) :
    𝓕 (conjDistr T) φ =
      starRingEnd ℂ (𝓕 T (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (ContinuousLinearEquiv.neg ℝ : Space N ≃L[ℝ] Space N) (conjSchwartz φ))) := by
  rw [TemperedDistribution.fourier_apply, conjDistr_apply, TemperedDistribution.fourier_apply]
  refine congrArg (fun ψ : 𝓢(Space N, ℂ) ↦ starRingEnd ℂ (T ψ)) (SchwartzMap.ext fun ξ ↦ ?_)
  have hneg :
      𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (ContinuousLinearEquiv.neg ℝ : Space N ≃L[ℝ] Space N) (conjSchwartz φ)) ξ =
      𝓕 (conjSchwartz φ) (-ξ) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
      ← integral_neg_eq_self (fun v : Space N ↦
        Real.fourierChar (-inner ℝ v (-ξ)) • (conjSchwartz φ) v)]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.neg_apply, inner_neg_left, inner_neg_right, neg_neg]
  rw [hneg, conjSchwartz_apply, fourier_conjSchwartz_apply, neg_neg]

private def conjLpReflect {N : ℕ} (g : Lp ℂ 2 (volume : Measure (Space N))) :
    Lp ℂ 2 (volume : Measure (Space N)) :=
  ContinuousLinearMap.compLp Complex.conjCLE.toContinuousLinearMap
    (Lp.compMeasurePreserving (fun x : Space N ↦ -x)
      (Measure.measurePreserving_neg (volume : Measure (Space N))) g)

private theorem norm_conjLpReflect {N : ℕ} (g : Lp ℂ 2 (volume : Measure (Space N))) :
    ‖conjLpReflect g‖ = ‖g‖ := by
  rw [conjLpReflect]
  set g' := Lp.compMeasurePreserving (fun x : Space N ↦ -x)
    (Measure.measurePreserving_neg (volume : Measure (Space N))) g
  have h1 : ‖ContinuousLinearMap.compLp Complex.conjCLE.toContinuousLinearMap g'‖ = ‖g'‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable g') ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp
        Complex.conjCLE.toContinuousLinearMap g'] with ξ hξ
    rw [hξ, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj ((g' : Space N → ℂ) ξ)]
  rw [h1, Lp.norm_compMeasurePreserving]

private theorem fourier_bessel_conjDistr_eq {N : ℕ} {s : ℝ} (ψ : StateSpace N s) :
    (TemperedDistribution.smulLeftCLM ℂ
      (fun x : Space N ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))) (𝓕 (conjDistr ψ.toDistr)) =
      Lp.toTemperedDistribution (conjLpReflect (𝓕 ψ.toLp)) := by
  refine DFunLike.ext _ _ fun φ ↦ ?_
  have hwg : (fun x : Space N ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  change (𝓕 (conjDistr ψ.toDistr))
      (SchwartzMap.smulLeftCLM ℂ
        (fun x : Space N ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ) =
    Lp.toTemperedDistribution (conjLpReflect (𝓕 ψ.toLp)) φ
  rw [fourier_conjDistr_apply, Lp.toTemperedDistribution_apply]
  have hψ := ψ.bessel_toDistr_eq_toLp
  have hψf := congrArg (𝓕 ·) hψ
  rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
    Lp.fourier_toTemperedDistribution_eq] at hψf
  let φ' : 𝓢(Space N, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.neg ℝ : Space N ≃L[ℝ] Space N) (conjSchwartz φ)
  have hev := DFunLike.congr_fun hψf φ'
  change (𝓕 ψ.toDistr)
      (SchwartzMap.smulLeftCLM ℂ
        (fun x : Space N ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ') =
    Lp.toTemperedDistribution (𝓕 ψ.toLp) φ' at hev
  have harg : SchwartzMap.smulLeftCLM ℂ
      (fun x : Space N ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ' =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (ContinuousLinearEquiv.neg ℝ : Space N ≃L[ℝ] Space N)
        (conjSchwartz (SchwartzMap.smulLeftCLM ℂ
          (fun x : Space N ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ)) := by
    refine SchwartzMap.ext fun ξ ↦ ?_
    simp only [φ', SchwartzMap.smulLeftCLM_apply_apply hwg,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.neg_apply, conjSchwartz_apply, smul_eq_mul, map_mul,
      Complex.conj_ofReal, norm_neg]
  rw [harg] at hev
  rw [Lp.toTemperedDistribution_apply] at hev
  let fLp : Lp ℂ 2 (volume : Measure (Space N)) := 𝓕 ψ.toLp
  have hev' :
      (𝓕 ψ.toDistr)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
          (ContinuousLinearEquiv.neg ℝ : Space N ≃L[ℝ] Space N)
          (conjSchwartz (SchwartzMap.smulLeftCLM ℂ
            (fun x : Space N ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) φ))) =
      ∫ x : Space N, φ' x • (fLp : Space N → ℂ) x := hev
  rw [hev', ← integral_conj,
    ← integral_neg_eq_self (fun ξ : Space N ↦ starRingEnd ℂ (φ' ξ • (fLp : Space N → ℂ) ξ))]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap
      (Lp.compMeasurePreserving (fun x : Space N ↦ -x)
        (Measure.measurePreserving_neg (volume : Measure (Space N))) fLp),
    Lp.coeFn_compMeasurePreserving fLp
      (Measure.measurePreserving_neg (volume : Measure (Space N)))] with ξ h1 h2
  dsimp only [conjLpReflect, fLp, φ']
  rw [h1, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, h2, Function.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.neg_apply, conjSchwartz_apply, neg_neg, smul_eq_mul, smul_eq_mul,
    map_mul, starRingEnd_self_apply, mul_comm]

private theorem memSobolev_conjDistr {N : ℕ} {s : ℝ} (ψ : StateSpace N s) :
    TemperedDistribution.MemSobolev s 2 (conjDistr ψ.toDistr) :=
  TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mpr
    ⟨conjLpReflect (𝓕 ψ.toLp), fourier_bessel_conjDistr_eq ψ⟩

/-- Complex conjugation `\psi \mapsto \overline{\psi}` as an isometric real-linear operator on
`H^s(\mathbb{R}^N, \mathbb{C})`. -/
def conjState (N : ℕ) (s : ℝ) : StateSpace N s →L[ℝ] StateSpace N s :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (memSobolev_conjDistr ψ).toBesselPotentialSpace
      map_add' := fun ψ₁ ψ₂ ↦ BesselPotentialSpace.ext (DFunLike.ext _ _ fun φ ↦ by
        conv_rhs => rw [BesselPotentialSpace.toDistr_add]
        rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
          TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
          TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
        simp [conjDistr_apply])
      map_smul' := fun r ψ ↦ BesselPotentialSpace.ext (DFunLike.ext _ _ fun φ ↦ by
        conv_rhs =>
          rw [RingHom.id_apply, ← algebraMap_smul ℂ r, BesselPotentialSpace.toDistr_smul,
            algebraMap_smul ℂ r]
        rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
          TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
          conjDistr_apply, ← algebraMap_smul ℂ r, BesselPotentialSpace.toDistr_smul]
        simp [map_mul, Complex.conj_ofReal]) }
    1 fun ψ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq,
        ← Lp.norm_fourier_eq ((memSobolev_conjDistr ψ).toBesselPotentialSpace.toLp)]
      have hLp : 𝓕 ((memSobolev_conjDistr ψ).toBesselPotentialSpace.toLp) =
          conjLpReflect (𝓕 ψ.toLp) := by
        refine LinearMap.ker_eq_bot.mp
          (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
        rw [← Lp.fourier_toTemperedDistribution_eq,
          ← (memSobolev_conjDistr ψ).toBesselPotentialSpace.bessel_toDistr_eq_toLp,
          TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
        have hfb := fourier_bessel_conjDistr_eq ψ
        rw [← TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply] at hfb
        exact hfb
      rw [hLp, norm_conjLpReflect, Lp.norm_fourier_eq]

private theorem toDistr_conjState {N : ℕ} {s : ℝ} (ψ : StateSpace N s) :
    (conjState N s ψ).toDistr = conjDistr ψ.toDistr := by
  rw [conjState, LinearMap.mkContinuous_apply]
  exact (memSobolev_conjDistr ψ).toBesselPotentialSpace_toDistr

@[simp]
theorem norm_conjState (N : ℕ) (s : ℝ) (ψ : StateSpace N s) :
    ‖conjState N s ψ‖ = ‖ψ‖ := by
  have hop : ‖conjState N s‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hinv : conjState N s (conjState N s ψ) = ψ := by
    refine BesselPotentialSpace.ext (DFunLike.ext _ _ fun φ ↦ ?_)
    rw [toDistr_conjState, toDistr_conjState]
    have hφ : conjSchwartz (conjSchwartz φ) = φ :=
      SchwartzMap.ext fun x ↦ starRingEnd_self_apply (φ x)
    simp [conjDistr_apply, hφ]
  refine le_antisymm ?_ ?_
  · calc ‖conjState N s ψ‖ ≤ ‖conjState N s‖ * ‖ψ‖ := (conjState N s).le_opNorm ψ
      _ ≤ 1 * ‖ψ‖ := by gcongr
      _ = ‖ψ‖ := one_mul _
  · calc ‖ψ‖ = ‖conjState N s (conjState N s ψ)‖ := by rw [hinv]
      _ ≤ ‖conjState N s‖ * ‖conjState N s ψ‖ := (conjState N s).le_opNorm _
      _ ≤ 1 * ‖conjState N s ψ‖ := by gcongr
      _ = ‖conjState N s ψ‖ := one_mul _

theorem toL2_conjState_ae_eq {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (ψ : StateSpace N s) :
    (toL2 hs (conjState N s ψ) : Space N → ℂ) =ᵐ[volume]
      fun x ↦ starRingEnd ℂ ((toL2 hs ψ : Space N → ℂ) x) := by
  have hL2 : toL2 hs (conjState N s ψ) =
      ContinuousLinearMap.compLp Complex.conjCLE.toContinuousLinearMap (toL2 hs ψ) := by
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_toL2 hs (conjState N s ψ), toDistr_conjState]
    refine DFunLike.ext _ _ fun φ ↦ ?_
    rw [conjDistr_apply, Lp.toTemperedDistribution_apply, ← toDistr_toL2 hs ψ,
      Lp.toTemperedDistribution_apply, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLp
        Complex.conjCLE.toContinuousLinearMap (toL2 hs ψ)] with x hx
    rw [hx, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, conjSchwartz_apply,
      smul_eq_mul, smul_eq_mul, map_mul, starRingEnd_self_apply]
  rw [hL2]
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      Complex.conjCLE.toContinuousLinearMap (toL2 hs ψ)] with x hx
  simpa using hx

/-! ### 2. Banach-Algebra Product, Nonlinearity, and Exponential Multipliers (`s > N/2`) -/

theorem two_mul_gt_finrank {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    Module.finrank ℝ (Space N) < 2 * s := by
  rw [finrank_euclideanSpace_fin]
  linarith

theorem nonneg_of_half_dim_lt {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) : 0 ≤ s := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-- Algebra constant `C_{N,s} ≥ 1` for pointwise multiplication in `H^s(\mathbb{R}^N, \mathbb{C})`
when `s > N/2`. -/
def algebraConst (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) : ℝ :=
  max 1 (TemperedDistribution.exists_norm_toBesselPotentialSpace_mul_le
    (E := Space N) (two_mul_gt_finrank hs)).choose

theorem one_le_algebraConst (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    1 ≤ algebraConst N hs :=
  le_max_left 1 _

theorem pos_algebraConst (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    0 < algebraConst N hs :=
  zero_lt_one.trans_le (one_le_algebraConst N hs)

private def mulLp {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : StateSpace N s) :
    Lp ℂ 2 (volume : Measure (Space N)) :=
  ((memSobolev_toL2 (nonneg_of_half_dim_lt hs) u).memLp_mul
    (two_mul_gt_finrank hs) (toL2 (nonneg_of_half_dim_lt hs) v)).toLp _

private theorem coeFn_mulLp {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : StateSpace N s) :
    (mulLp hs u v : Space N → ℂ) =ᵐ[volume]
      fun x ↦ (toL2 (nonneg_of_half_dim_lt hs) u : Space N → ℂ) x *
        (toL2 (nonneg_of_half_dim_lt hs) v : Space N → ℂ) x :=
  ((memSobolev_toL2 (nonneg_of_half_dim_lt hs) u).memLp_mul
    (two_mul_gt_finrank hs) (toL2 (nonneg_of_half_dim_lt hs) v)).coeFn_toLp

private theorem mulLp_add_right {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u v₁ v₂ : StateSpace N s) :
    mulLp hs u (v₁ + v₂) = mulLp hs u v₁ + mulLp hs u v₂ := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine Lp.ext ?_
  filter_upwards [coeFn_mulLp hs u (v₁ + v₂), coeFn_mulLp hs u v₁, coeFn_mulLp hs u v₂,
    Lp.coeFn_add (mulLp hs u v₁) (mulLp hs u v₂),
    Lp.coeFn_add (toL2 hs0 v₁) (toL2 hs0 v₂)] with x h12 h1 h2 hadd hv
  have hmap : toL2 hs0 (v₁ + v₂) = toL2 hs0 v₁ + toL2 hs0 v₂ := map_add _ _ _
  rw [h12, hadd, Pi.add_apply, h1, h2, hmap, hv, Pi.add_apply]
  ring

private theorem mulLp_smul_right {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (c : ℂ) (u v : StateSpace N s) :
    mulLp hs u (c • v) = c • mulLp hs u v := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine Lp.ext ?_
  filter_upwards [coeFn_mulLp hs u (c • v), coeFn_mulLp hs u v,
    Lp.coeFn_smul c (mulLp hs u v), Lp.coeFn_smul c (toL2 hs0 v)] with x hcv hv hsm1 hsm2
  have hmap : toL2 hs0 (c • v) = c • toL2 hs0 v := map_smul _ _ _
  rw [hcv, hsm1, Pi.smul_apply, hv, hmap, hsm2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem mulLp_add_left {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u₁ u₂ v : StateSpace N s) :
    mulLp hs (u₁ + u₂) v = mulLp hs u₁ v + mulLp hs u₂ v := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine Lp.ext ?_
  filter_upwards [coeFn_mulLp hs (u₁ + u₂) v, coeFn_mulLp hs u₁ v, coeFn_mulLp hs u₂ v,
    Lp.coeFn_add (mulLp hs u₁ v) (mulLp hs u₂ v),
    Lp.coeFn_add (toL2 hs0 u₁) (toL2 hs0 u₂)] with x h12 h1 h2 hadd hu
  have hmap : toL2 hs0 (u₁ + u₂) = toL2 hs0 u₁ + toL2 hs0 u₂ := map_add _ _ _
  rw [h12, hadd, Pi.add_apply, h1, h2, hmap, hu, Pi.add_apply]
  ring

private theorem mulLp_smul_left {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (c : ℂ) (u v : StateSpace N s) :
    mulLp hs (c • u) v = c • mulLp hs u v := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine Lp.ext ?_
  filter_upwards [coeFn_mulLp hs (c • u) v, coeFn_mulLp hs u v,
    Lp.coeFn_smul c (mulLp hs u v), Lp.coeFn_smul c (toL2 hs0 u)] with x hcu hv hsm1 hsm2
  have hmap : toL2 hs0 (c • u) = c • toL2 hs0 u := map_smul _ _ _
  rw [hcu, hsm1, Pi.smul_apply, hv, hmap, hsm2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private def mulStateLeftAux (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (u : StateSpace N s) :
    StateSpace N s →ₗ[ℂ] StateSpace N s :=
  let hs0 := nonneg_of_half_dim_lt hs
  let hdim := two_mul_gt_finrank hs
  { toFun := fun v ↦
      ((memSobolev_toL2 hs0 u).mul hdim (memSobolev_toL2 hs0 v)).toBesselPotentialSpace
    map_add' := fun v₁ v₂ ↦ BesselPotentialSpace.ext (by
      rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
        BesselPotentialSpace.toDistr_add,
        TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
        TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
      change (mulLp hs u (v₁ + v₂) : 𝓢'(Space N, ℂ)) =
        (mulLp hs u v₁ : 𝓢'(Space N, ℂ)) + (mulLp hs u v₂ : 𝓢'(Space N, ℂ))
      rw [mulLp_add_right, Lp.toTemperedDistribution_add])
    map_smul' := fun c v ↦ BesselPotentialSpace.ext (by
      rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr,
        BesselPotentialSpace.toDistr_smul,
        TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
      change (mulLp hs u (c • v) : 𝓢'(Space N, ℂ)) = c • (mulLp hs u v : 𝓢'(Space N, ℂ))
      rw [mulLp_smul_right, Lp.toTemperedDistribution_smul]) }

private theorem toDistr_mulStateLeftAux (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u v : StateSpace N s) :
    (mulStateLeftAux N hs u v).toDistr = (mulLp hs u v : 𝓢'(Space N, ℂ)) :=
  ((memSobolev_toL2 (nonneg_of_half_dim_lt hs) u).mul (two_mul_gt_finrank hs)
    (memSobolev_toL2 (nonneg_of_half_dim_lt hs) v)).toBesselPotentialSpace_toDistr

private def mulStateAux (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    StateSpace N s →ₗ[ℂ] StateSpace N s →ₗ[ℂ] StateSpace N s where
  toFun := mulStateLeftAux N hs
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ BesselPotentialSpace.ext (by
    rw [LinearMap.add_apply, BesselPotentialSpace.toDistr_add,
      toDistr_mulStateLeftAux, toDistr_mulStateLeftAux, toDistr_mulStateLeftAux,
      mulLp_add_left, Lp.toTemperedDistribution_add])
  map_smul' c u := LinearMap.ext fun v ↦ BesselPotentialSpace.ext (by
    rw [RingHom.id_apply, LinearMap.smul_apply, BesselPotentialSpace.toDistr_smul,
      toDistr_mulStateLeftAux, toDistr_mulStateLeftAux,
      mulLp_smul_left, Lp.toTemperedDistribution_smul])

private theorem norm_mulStateAux_le (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (u v : StateSpace N s) :
    ‖mulStateAux N hs u v‖ ≤ algebraConst N hs * ‖u‖ * ‖v‖ := by
  have hs0 := nonneg_of_half_dim_lt hs
  have hdim := two_mul_gt_finrank hs
  have hspec := (TemperedDistribution.exists_norm_toBesselPotentialSpace_mul_le
    (E := Space N) hdim).choose_spec.2 (memSobolev_toL2 hs0 u) (memSobolev_toL2 hs0 v)
  rw [toBesselPotentialSpace_memSobolev_toL2, toBesselPotentialSpace_memSobolev_toL2] at hspec
  calc ‖mulStateAux N hs u v‖
      ≤ _ * ‖u‖ * ‖v‖ := hspec
    _ ≤ algebraConst N hs * ‖u‖ * ‖v‖ := by gcongr; exact le_max_right 1 _

/-- Bounded `ℂ`-bilinear pointwise multiplication on `H^s(\mathbb{R}^N, \mathbb{C})`
for `s > N/2`. -/
def mulState (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    StateSpace N s →L[ℂ] StateSpace N s →L[ℂ] StateSpace N s :=
  LinearMap.mkContinuous₂ (mulStateAux N hs) (algebraConst N hs) (norm_mulStateAux_le N hs)

theorem norm_mulState_apply_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : StateSpace N s) :
    ‖mulState N hs u v‖ ≤ algebraConst N hs * ‖u‖ * ‖v‖ := by
  have h1 : ‖mulState N hs u v‖ ≤ ‖mulState N hs u‖ * ‖v‖ := (mulState N hs u).le_opNorm v
  have h2 : ‖mulState N hs u‖ ≤ ‖mulState N hs‖ * ‖u‖ := (mulState N hs).le_opNorm u
  have h3 : ‖mulState N hs‖ ≤ algebraConst N hs :=
    LinearMap.mkContinuous₂_norm_le (mulStateAux N hs) (pos_algebraConst N hs).le
      (norm_mulStateAux_le N hs)
  have h4 : ‖mulState N hs u‖ ≤ algebraConst N hs * ‖u‖ :=
    h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg u))
  exact h1.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg v))

theorem toL2_mulState_ae_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : StateSpace N s) :
    (toL2 (nonneg_of_half_dim_lt hs) (mulState N hs u v) : Space N → ℂ) =ᵐ[volume]
      fun x ↦ (toL2 (nonneg_of_half_dim_lt hs) u : Space N → ℂ) x *
        (toL2 (nonneg_of_half_dim_lt hs) v : Space N → ℂ) x := by
  have hs0 := nonneg_of_half_dim_lt hs
  have hdim := two_mul_gt_finrank hs
  have hL2 : toL2 hs0 (mulState N hs u v) = mulLp hs u v := by
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_toL2 hs0 (mulState N hs u v)]
    exact ((memSobolev_toL2 hs0 u).mul hdim (memSobolev_toL2 hs0 v)).toBesselPotentialSpace_toDistr
  rw [hL2]
  exact coeFn_mulLp hs u v

theorem mulState_comm {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : StateSpace N s) :
    mulState N hs u v = mulState N hs v u := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine toL2_injective hs0 (Lp.ext ?_)
  filter_upwards [toL2_mulState_ae_eq hs u v, toL2_mulState_ae_eq hs v u] with x h1 h2
  rw [h1, h2, mul_comm]

theorem mulState_assoc {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v w : StateSpace N s) :
    mulState N hs (mulState N hs u v) w = mulState N hs u (mulState N hs v w) := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine toL2_injective hs0 (Lp.ext ?_)
  filter_upwards [toL2_mulState_ae_eq hs (mulState N hs u v) w, toL2_mulState_ae_eq hs u v,
    toL2_mulState_ae_eq hs u (mulState N hs v w), toL2_mulState_ae_eq hs v w] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_assoc]

/-- The polynomial nonlinearity `\kappa |\psi|^{2p}\psi` on `H^s(\mathbb{R}^N, \mathbb{C})`
(`s > N/2`), constructed iteratively as `\kappa (\psi \overline{\psi})^p \psi`. -/
def nlsNonlin (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ) (ψ : StateSpace N s) :
    StateSpace N s :=
  (κ : ℂ) • Nat.iterate (fun w ↦ mulState N hs (mulState N hs ψ (conjState N s ψ)) w) p ψ

theorem toL2_nlsNonlin_ae_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ψ : StateSpace N s) :
    (toL2 (nonneg_of_half_dim_lt hs) (nlsNonlin N hs κ p ψ) : Space N → ℂ) =ᵐ[volume]
      fun x ↦ (κ : ℂ) *
        (((‖(toL2 (nonneg_of_half_dim_lt hs) ψ : Space N → ℂ) x‖ ^ 2) ^ p : ℝ) : ℂ) *
        (toL2 (nonneg_of_half_dim_lt hs) ψ : Space N → ℂ) x := by
  have hs0 := nonneg_of_half_dim_lt hs
  have hiter : ∀ k : ℕ,
      (toL2 hs0 (Nat.iterate (fun w ↦ mulState N hs (mulState N hs ψ (conjState N s ψ)) w) k ψ) :
        Space N → ℂ) =ᵐ[volume]
        fun x ↦ (((‖(toL2 hs0 ψ : Space N → ℂ) x‖ ^ 2) ^ k : ℝ) : ℂ) *
          (toL2 hs0 ψ : Space N → ℂ) x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        filter_upwards [toL2_mulState_ae_eq hs (mulState N hs ψ (conjState N s ψ)) _,
          toL2_mulState_ae_eq hs ψ (conjState N s ψ), toL2_conjState_ae_eq hs0 ψ, ih]
          with x h1 h2 hconj hk
        rw [h1, h2, hconj, hk, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_succ',
          Complex.ofReal_mul]
        push_cast
        ring
  rw [nlsNonlin, map_smul]
  filter_upwards [Lp.coeFn_smul (κ : ℂ)
      (toL2 hs0 (Nat.iterate (fun w ↦ mulState N hs (mulState N hs ψ (conjState N s ψ)) w) p ψ)),
    hiter p] with x hsm hp
  rw [hsm, Pi.smul_apply, hp, smul_eq_mul]
  ring

theorem norm_nlsNonlin_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ψ : StateSpace N s) :
    ‖nlsNonlin N hs κ p ψ‖ ≤ |κ| * algebraConst N hs ^ (2 * p) * ‖ψ‖ ^ (2 * p + 1) := by
  have hc0 : 0 ≤ algebraConst N hs := (pos_algebraConst N hs).le
  have hiter : ∀ k : ℕ,
      ‖Nat.iterate (fun w ↦ mulState N hs (mulState N hs ψ (conjState N s ψ)) w) k ψ‖ ≤
        algebraConst N hs ^ (2 * k) * ‖ψ‖ ^ (2 * k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hsq : ‖mulState N hs ψ (conjState N s ψ)‖ ≤ algebraConst N hs * ‖ψ‖ ^ 2 := by
          calc ‖mulState N hs ψ (conjState N s ψ)‖
              ≤ algebraConst N hs * ‖ψ‖ * ‖conjState N s ψ‖ := norm_mulState_apply_le hs _ _
            _ = algebraConst N hs * ‖ψ‖ ^ 2 := by rw [norm_conjState]; ring
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        have h3 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        calc ‖mulState N hs (mulState N hs ψ (conjState N s ψ)) _‖
            ≤ algebraConst N hs * ‖mulState N hs ψ (conjState N s ψ)‖ * _ :=
              norm_mulState_apply_le hs _ _
          _ ≤ algebraConst N hs * (algebraConst N hs * ‖ψ‖ ^ 2) *
                (algebraConst N hs ^ (2 * k) * ‖ψ‖ ^ (2 * k + 1)) := by
              gcongr
          _ = algebraConst N hs ^ (2 * (k + 1)) * ‖ψ‖ ^ (2 * (k + 1) + 1) := by
              rw [h3, h2, pow_add, pow_add]
              ring
  rw [nlsNonlin, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |κ| * ‖Nat.iterate _ p ψ‖
      ≤ |κ| * (algebraConst N hs ^ (2 * p) * ‖ψ‖ ^ (2 * p + 1)) := by gcongr; exact hiter p
    _ = |κ| * algebraConst N hs ^ (2 * p) * ‖ψ‖ ^ (2 * p + 1) := by ring

theorem norm_nlsNonlin_sub_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ψ φ : StateSpace N s) :
    ‖nlsNonlin N hs κ p ψ - nlsNonlin N hs κ p φ‖ ≤
      |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) *
        (max ‖ψ‖ ‖φ‖) ^ (2 * p) * ‖ψ - φ‖ := by
  have hc0 : 0 ≤ algebraConst N hs := (pos_algebraConst N hs).le
  let M := max ‖ψ‖ ‖φ‖
  have hMψ : ‖ψ‖ ≤ M := le_max_left _ _
  have hMφ : ‖φ‖ ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (norm_nonneg ψ).trans hMψ
  let A := mulState N hs ψ (conjState N s ψ)
  let B := mulState N hs φ (conjState N s φ)
  have hA : ‖A‖ ≤ algebraConst N hs * M ^ 2 := by
    calc ‖A‖ ≤ algebraConst N hs * ‖ψ‖ * ‖conjState N s ψ‖ := norm_mulState_apply_le hs _ _
      _ = algebraConst N hs * ‖ψ‖ ^ 2 := by rw [norm_conjState]; ring
      _ ≤ algebraConst N hs * M ^ 2 := by gcongr
  have hB : ‖B‖ ≤ algebraConst N hs * M ^ 2 := by
    calc ‖B‖ ≤ algebraConst N hs * ‖φ‖ * ‖conjState N s φ‖ := norm_mulState_apply_le hs _ _
      _ = algebraConst N hs * ‖φ‖ ^ 2 := by rw [norm_conjState]; ring
      _ ≤ algebraConst N hs * M ^ 2 := by gcongr
  have hAB : ‖A - B‖ ≤ 2 * algebraConst N hs * M * ‖ψ - φ‖ := by
    have hdecomp : A - B =
        mulState N hs (ψ - φ) (conjState N s ψ) + mulState N hs φ (conjState N s (ψ - φ)) := by
      simp only [A, B, map_sub, sub_apply]
      abel
    rw [hdecomp]
    calc ‖mulState N hs (ψ - φ) (conjState N s ψ) + mulState N hs φ (conjState N s (ψ - φ))‖
        ≤ ‖mulState N hs (ψ - φ) (conjState N s ψ)‖ +
            ‖mulState N hs φ (conjState N s (ψ - φ))‖ := norm_add_le _ _
      _ ≤ algebraConst N hs * ‖ψ - φ‖ * ‖conjState N s ψ‖ +
            algebraConst N hs * ‖φ‖ * ‖conjState N s (ψ - φ)‖ := by
          gcongr
          · exact norm_mulState_apply_le hs _ _
          · exact norm_mulState_apply_le hs _ _
      _ ≤ algebraConst N hs * ‖ψ - φ‖ * M + algebraConst N hs * M * ‖ψ - φ‖ := by
          rw [norm_conjState, norm_conjState]
          gcongr
      _ = 2 * algebraConst N hs * M * ‖ψ - φ‖ := by ring
  let iterA : ℕ → StateSpace N s := fun k ↦ Nat.iterate (fun w ↦ mulState N hs A w) k ψ
  let iterB : ℕ → StateSpace N s := fun k ↦ Nat.iterate (fun w ↦ mulState N hs B w) k φ
  have hiterB : ∀ k : ℕ, ‖iterB k‖ ≤ algebraConst N hs ^ (2 * k) * M ^ (2 * k + 1) := by
    intro k
    induction k with
    | zero => simpa [iterB] using hMφ
    | succ k ih =>
        have hstep : iterB (k + 1) = mulState N hs B (iterB k) := Function.iterate_succ_apply' _ k φ
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        have h3 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [hstep]
        calc ‖mulState N hs B (iterB k)‖
            ≤ algebraConst N hs * ‖B‖ * ‖iterB k‖ := norm_mulState_apply_le hs _ _
          _ ≤ algebraConst N hs * (algebraConst N hs * M ^ 2) *
                (algebraConst N hs ^ (2 * k) * M ^ (2 * k + 1)) := by gcongr
          _ = algebraConst N hs ^ (2 * (k + 1)) * M ^ (2 * (k + 1) + 1) := by
              rw [h3, h2, pow_add, pow_add]
              ring
  have hdiff : ∀ k : ℕ,
      ‖iterA k - iterB k‖ ≤
        (2 * k + 1 : ℝ) * algebraConst N hs ^ (2 * k) * M ^ (2 * k) * ‖ψ - φ‖ := by
    intro k
    induction k with
    | zero => simp [iterA, iterB]
    | succ k ih =>
        have hstepA : iterA (k + 1) = mulState N hs A (iterA k) :=
          Function.iterate_succ_apply' _ k ψ
        have hstepB : iterB (k + 1) = mulState N hs B (iterB k) :=
          Function.iterate_succ_apply' _ k φ
        have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstepA, hstepB]
        have hsplit : mulState N hs A (iterA k) - mulState N hs B (iterB k) =
            mulState N hs (A - B) (iterB k) + mulState N hs A (iterA k - iterB k) := by
          simp only [map_sub, sub_apply]
          abel
        rw [hsplit]
        calc ‖mulState N hs (A - B) (iterB k) + mulState N hs A (iterA k - iterB k)‖
            ≤ ‖mulState N hs (A - B) (iterB k)‖ + ‖mulState N hs A (iterA k - iterB k)‖ :=
              norm_add_le _ _
          _ ≤ algebraConst N hs * ‖A - B‖ * ‖iterB k‖ +
                algebraConst N hs * ‖A‖ * ‖iterA k - iterB k‖ := by
              gcongr
              · exact norm_mulState_apply_le hs _ _
              · exact norm_mulState_apply_le hs _ _
          _ ≤ algebraConst N hs * (2 * algebraConst N hs * M * ‖ψ - φ‖) *
                (algebraConst N hs ^ (2 * k) * M ^ (2 * k + 1)) +
              algebraConst N hs * (algebraConst N hs * M ^ 2) *
                ((2 * k + 1 : ℝ) * algebraConst N hs ^ (2 * k) * M ^ (2 * k) * ‖ψ - φ‖) := by
              gcongr
              exact hiterB k
          _ = (2 * (k + 1 : ℕ) + 1 : ℝ) * algebraConst N hs ^ (2 * (k + 1)) *
                M ^ (2 * (k + 1)) * ‖ψ - φ‖ := by
              push_cast
              rw [h2, pow_add, pow_add]
              ring
  rw [nlsNonlin, nlsNonlin, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |κ| * ‖iterA p - iterB p‖
      ≤ |κ| * ((2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * M ^ (2 * p) * ‖ψ - φ‖) := by
        gcongr
        exact hdiff p
    _ = |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * M ^ (2 * p) * ‖ψ - φ‖ := by
        ring

/-- Exponential power-series constant on `H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`),
chosen `≥ 1` from `TemperedDistribution.exists_hasSum_mul_pow`. -/
def expSeriesConst (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) : ℝ :=
  max 1 (TemperedDistribution.exists_hasSum_mul_pow
    (E := Space N) (two_mul_gt_finrank hs)).choose

private def expSubOneState {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (φ : StateSpace N s) : StateSpace N s :=
  let hs0 := nonneg_of_half_dim_lt hs
  let hdim := two_mul_gt_finrank hs
  let hex := TemperedDistribution.exists_memSobolev_ae_eq_exp_sub_one hdim (memSobolev_toL2 hs0 φ)
  hex.choose_spec.2.toBesselPotentialSpace

private theorem toL2_expSubOneState_ae_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (φ : StateSpace N s) :
    (toL2 (nonneg_of_half_dim_lt hs) (expSubOneState hs φ) : Space N → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp ((toL2 (nonneg_of_half_dim_lt hs) φ : Space N → ℂ) x) - 1 := by
  have hs0 := nonneg_of_half_dim_lt hs
  have hdim := two_mul_gt_finrank hs
  let hex := TemperedDistribution.exists_memSobolev_ae_eq_exp_sub_one hdim (memSobolev_toL2 hs0 φ)
  have hL2 : toL2 hs0 (expSubOneState hs φ) = hex.choose := by
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_toL2 hs0 (expSubOneState hs φ)]
    exact hex.choose_spec.2.toBesselPotentialSpace_toDistr
  rw [hL2]
  exact hex.choose_spec.1

private theorem norm_expSubOneState_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (φ : StateSpace N s) :
    ‖expSubOneState hs φ‖ ≤ ‖φ‖ * Real.exp (expSeriesConst N hs * ‖φ‖) := by
  have hs0 := nonneg_of_half_dim_lt hs
  have hdim := two_mul_gt_finrank hs
  let hex := TemperedDistribution.exists_hasSum_mul_pow (E := Space N) hdim
  have hC0 : 0 ≤ hex.choose := hex.choose_spec.1
  let R := hex.choose * ‖(memSobolev_toL2 hs0 φ).toBesselPotentialSpace‖
  have hsum : Summable fun n : ℕ ↦ ‖((Nat.factorial (n + 1) : ℂ))⁻¹‖ * R ^ n := by
    refine (Real.summable_pow_div_factorial R).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    gcongr
    exact Nat.le_succ n
  obtain ⟨v, hv, hvs, hnorm⟩ := hex.choose_spec.2 (memSobolev_toL2 hs0 φ) hsum
  have hv_eq : v = toL2 hs0 (expSubOneState hs φ) := by
    refine Lp.ext ?_
    filter_upwards [hv, toL2_expSubOneState_ae_eq hs φ] with x hx1 hx2
    rw [hx2]
    refine hx1.unique ?_
    have h := (hasSum_nat_add_iff' 1).2
      (NormedSpace.expSeries_div_hasSum_exp ((toL2 hs0 φ : Space N → ℂ) x))
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, ← Complex.exp_eq_exp_ℂ] at h
    simpa only [div_eq_inv_mul] using h
  have hbsp : hvs.toBesselPotentialSpace = expSubOneState hs φ := by
    refine toL2_injective hs0 ?_
    rw [← hv_eq]
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_toL2 hs0 hvs.toBesselPotentialSpace,
      TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr]
  rw [hbsp] at hnorm
  simp only [toBesselPotentialSpace_memSobolev_toL2] at hnorm
  have hR_eq : R = hex.choose * ‖φ‖ := by
    dsimp only [R]
    rw [toBesselPotentialSpace_memSobolev_toL2]
  rw [← hR_eq] at hnorm
  refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ))
  have hR : R ≤ expSeriesConst N hs * ‖φ‖ := by
    rw [hR_eq]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg φ)
  have hR0 : 0 ≤ R := mul_nonneg hC0 (norm_nonneg _)
  have hser :
      (∑' n : ℕ, ‖((Nat.factorial (n + 1) : ℂ))⁻¹‖ * R ^ n) ≤
        ∑' n : ℕ, (expSeriesConst N hs * ‖φ‖) ^ n / (Nat.factorial n : ℝ) := by
    refine hsum.tsum_le_tsum (fun n ↦ ?_)
      (Real.summable_pow_div_factorial (expSeriesConst N hs * ‖φ‖))
    rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    calc ((Nat.factorial (n + 1) : ℝ))⁻¹ * R ^ n
        ≤ (Nat.factorial n : ℝ)⁻¹ * R ^ n := by
          gcongr
          exact Nat.le_succ n
      _ ≤ (Nat.factorial n : ℝ)⁻¹ * (expSeriesConst N hs * ‖φ‖) ^ n := by gcongr
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  exact hser

/-- Pointwise multiplication operator `\psi \mapsto e^\varphi \psi = (e^\varphi - 1)\psi + \psi`
on `H^s(\mathbb{R}^N, \mathbb{C})` for `\varphi \in H^s(\mathbb{R}^N, \mathbb{C})` (`s > N/2`). -/
def expMulCLM (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (φ : StateSpace N s) :
    StateSpace N s →L[ℂ] StateSpace N s :=
  mulState N hs (expSubOneState hs φ) + ContinuousLinearMap.id ℂ (StateSpace N s)

theorem toL2_expMulCLM_ae_eq {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (φ ψ : StateSpace N s) :
    (toL2 (nonneg_of_half_dim_lt hs) (expMulCLM N hs φ ψ) : Space N → ℂ) =ᵐ[volume]
      fun x ↦ Complex.exp ((toL2 (nonneg_of_half_dim_lt hs) φ : Space N → ℂ) x) *
        (toL2 (nonneg_of_half_dim_lt hs) ψ : Space N → ℂ) x := by
  have hs0 := nonneg_of_half_dim_lt hs
  rw [expMulCLM, add_apply, ContinuousLinearMap.id_apply, map_add]
  filter_upwards [Lp.coeFn_add (toL2 hs0 (mulState N hs (expSubOneState hs φ) ψ)) (toL2 hs0 ψ),
    toL2_mulState_ae_eq hs (expSubOneState hs φ) ψ, toL2_expSubOneState_ae_eq hs φ]
    with x hadd hmul hexp
  rw [hadd, Pi.add_apply, hmul, hexp]
  ring

@[simp]
theorem expMulCLM_zero {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) :
    expMulCLM N hs 0 = ContinuousLinearMap.id ℂ (StateSpace N s) := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine ContinuousLinearMap.ext fun ψ ↦ toL2_injective hs0 (Lp.ext ?_)
  filter_upwards [toL2_expMulCLM_ae_eq hs 0 ψ,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Space N))] with x hx h0
  rw [ContinuousLinearMap.id_apply, hx, map_zero, h0, Pi.zero_apply, Complex.exp_zero, one_mul]

theorem expMulCLM_add {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (φ₁ φ₂ : StateSpace N s) :
    expMulCLM N hs (φ₁ + φ₂) = expMulCLM N hs φ₁ ∘L expMulCLM N hs φ₂ := by
  have hs0 := nonneg_of_half_dim_lt hs
  refine ContinuousLinearMap.ext fun ψ ↦ toL2_injective hs0 (Lp.ext ?_)
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [toL2_expMulCLM_ae_eq hs (φ₁ + φ₂) ψ,
    toL2_expMulCLM_ae_eq hs φ₁ (expMulCLM N hs φ₂ ψ), toL2_expMulCLM_ae_eq hs φ₂ ψ,
    Lp.coeFn_add (toL2 hs0 φ₁) (toL2 hs0 φ₂)] with x h12 h1 h2 hadd
  rw [h12, h1, h2, map_add, hadd, Pi.add_apply, Complex.exp_add, mul_assoc]

@[simp]
theorem expMulCLM_neg_comp {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (φ : StateSpace N s) :
    expMulCLM N hs (-φ) ∘L expMulCLM N hs φ = ContinuousLinearMap.id ℂ (StateSpace N s) := by
  rw [← expMulCLM_add hs (-φ) φ, neg_add_cancel, expMulCLM_zero]

@[simp]
theorem expMulCLM_comp_neg {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (φ : StateSpace N s) :
    expMulCLM N hs φ ∘L expMulCLM N hs (-φ) = ContinuousLinearMap.id ℂ (StateSpace N s) := by
  rw [← expMulCLM_add hs φ (-φ), add_neg_cancel, expMulCLM_zero]

theorem norm_expMulCLM_sub_id_apply_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (φ ψ : StateSpace N s) :
    ‖expMulCLM N hs φ ψ - ψ‖ ≤
      algebraConst N hs * ‖φ‖ * Real.exp (expSeriesConst N hs * ‖φ‖) * ‖ψ‖ := by
  have hc0 : 0 ≤ algebraConst N hs := (pos_algebraConst N hs).le
  have hsub : expMulCLM N hs φ ψ - ψ = mulState N hs (expSubOneState hs φ) ψ := by
    rw [expMulCLM, add_apply, ContinuousLinearMap.id_apply, add_sub_cancel_right]
  rw [hsub]
  calc ‖mulState N hs (expSubOneState hs φ) ψ‖
      ≤ algebraConst N hs * ‖expSubOneState hs φ‖ * ‖ψ‖ := norm_mulState_apply_le hs _ _
    _ ≤ algebraConst N hs * (‖φ‖ * Real.exp (expSeriesConst N hs * ‖φ‖)) * ‖ψ‖ := by
        gcongr
        exact norm_expSubOneState_le hs φ
    _ = algebraConst N hs * ‖φ‖ * Real.exp (expSeriesConst N hs * ‖φ‖) * ‖ψ‖ := by ring

theorem norm_expMulCLM_apply_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (φ ψ : StateSpace N s) :
    ‖expMulCLM N hs φ ψ‖ ≤
      (1 + algebraConst N hs * ‖φ‖ * Real.exp (expSeriesConst N hs * ‖φ‖)) * ‖ψ‖ := by
  calc ‖expMulCLM N hs φ ψ‖
      = ‖(expMulCLM N hs φ ψ - ψ) + ψ‖ := by rw [sub_add_cancel]
    _ ≤ ‖expMulCLM N hs φ ψ - ψ‖ + ‖ψ‖ := norm_add_le _ _
    _ ≤ algebraConst N hs * ‖φ‖ * Real.exp (expSeriesConst N hs * ‖φ‖) * ‖ψ‖ + ‖ψ‖ := by
        gcongr
        exact norm_expMulCLM_sub_id_apply_le hs φ ψ
    _ = (1 + algebraConst N hs * ‖φ‖ * Real.exp (expSeriesConst N hs * ‖φ‖)) * ‖ψ‖ := by ring

theorem norm_expMulCLM_sub_apply_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (φ₁ φ₂ ψ : StateSpace N s) :
    ‖expMulCLM N hs φ₁ ψ - expMulCLM N hs φ₂ ψ‖ ≤
      (1 + algebraConst N hs * ‖φ₂‖ * Real.exp (expSeriesConst N hs * ‖φ₂‖)) *
        (algebraConst N hs * ‖φ₁ - φ₂‖ * Real.exp (expSeriesConst N hs * ‖φ₁ - φ₂‖)) * ‖ψ‖ := by
  have hc0 : 0 ≤ algebraConst N hs := (pos_algebraConst N hs).le
  have h1pos : 0 ≤ 1 + algebraConst N hs * ‖φ₂‖ * Real.exp (expSeriesConst N hs * ‖φ₂‖) := by
    positivity
  have hsplit : expMulCLM N hs φ₁ ψ - expMulCLM N hs φ₂ ψ =
      expMulCLM N hs φ₂ (expMulCLM N hs (φ₁ - φ₂) ψ - ψ) := by
    have h1 : φ₁ = φ₂ + (φ₁ - φ₂) := (add_sub_cancel φ₂ φ₁).symm
    conv_lhs => rw [h1, expMulCLM_add hs φ₂ (φ₁ - φ₂), ContinuousLinearMap.comp_apply, ← map_sub]
  rw [hsplit]
  calc ‖expMulCLM N hs φ₂ (expMulCLM N hs (φ₁ - φ₂) ψ - ψ)‖
      ≤ (1 + algebraConst N hs * ‖φ₂‖ * Real.exp (expSeriesConst N hs * ‖φ₂‖)) *
          ‖expMulCLM N hs (φ₁ - φ₂) ψ - ψ‖ := norm_expMulCLM_apply_le hs _ _
    _ ≤ (1 + algebraConst N hs * ‖φ₂‖ * Real.exp (expSeriesConst N hs * ‖φ₂‖)) *
          (algebraConst N hs * ‖φ₁ - φ₂‖ * Real.exp (expSeriesConst N hs * ‖φ₁ - φ₂‖) * ‖ψ‖) := by
        gcongr
        exact norm_expMulCLM_sub_id_apply_le hs _ _
    _ = _ := by ring

theorem tendsto_expMulCLM_apply {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    {ι : Type*} {l : Filter ι} {φ : ι → StateSpace N s} {φ₀ : StateSpace N s}
    (hφ : Tendsto φ l (𝓝 φ₀)) (ψ : StateSpace N s) :
    Tendsto (fun i ↦ expMulCLM N hs (φ i) ψ) l (𝓝 (expMulCLM N hs φ₀ ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ i, ‖expMulCLM N hs (φ i) ψ - expMulCLM N hs φ₀ ψ‖ ≤
      (1 + algebraConst N hs * ‖φ₀‖ * Real.exp (expSeriesConst N hs * ‖φ₀‖)) *
        (algebraConst N hs * ‖φ i - φ₀‖ * Real.exp (expSeriesConst N hs * ‖φ i - φ₀‖)) * ‖ψ‖ :=
    fun i ↦ norm_expMulCLM_sub_apply_le hs (φ i) φ₀ ψ
  have hlim : Tendsto (fun i ↦
      (1 + algebraConst N hs * ‖φ₀‖ * Real.exp (expSeriesConst N hs * ‖φ₀‖)) *
        (algebraConst N hs * ‖φ i - φ₀‖ * Real.exp (expSeriesConst N hs * ‖φ i - φ₀‖)) * ‖ψ‖)
      l (𝓝 0) := by
    have hn : Tendsto (fun i ↦ ‖φ i - φ₀‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hφ
    have hex : Tendsto (fun i ↦ Real.exp (expSeriesConst N hs * ‖φ i - φ₀‖)) l (𝓝 1) := by
      have hc : Continuous (fun r : ℝ ↦ Real.exp (expSeriesConst N hs * r)) := by fun_prop
      have hcomp :
          Tendsto (fun i ↦ Real.exp (expSeriesConst N hs * ‖φ i - φ₀‖)) l
            (𝓝 (Real.exp (expSeriesConst N hs * 0))) := (hc.tendsto 0).comp hn
      simpa using hcomp
    simpa using (((tendsto_const_nhds.mul hn).mul hex).const_mul _).mul tendsto_const_nhds
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

end Papers.arxiv_2307_15819
