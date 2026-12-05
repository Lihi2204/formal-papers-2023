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

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Continuum Position, Momentum, Canonical Commutation Relations, and Bounded Multipliers

This module formalizes the continuum single-particle kinematic operators on genuine `L²` Hilbert
spaces and Schwartz cores from Section 2 of Andrew Osborne, Chao Yin, and Andrew Lucas,
*Locality bounds for quantum dynamics at low energy* (`arXiv:2310.02856`), in Lean with standard
axioms:

1. **One-dimensional continuum position and momentum operators**: maximal position multiplication
   `posOp1D`, Fourier-conjugated momentum `momOp1D` and powers `momPow1D`, self-adjointness,
   partial-composition power recursion `momPow1D (m + 1) = momOp1D.pcomp (momPow1D m)`, classical
   Schwartz action, iterated commutator identities on `𝓢(ℝ, ℂ)`, and the canonical commutation
   relation `[x, p] φ = i φ` (`commutator_posOp1D_momOp1D_schwartz`).
2. **$d$-dimensional continuum position, coordinate momentum, and total momentum operators**:
   `posOp`, `momCoordOp`, `totMomPowOp`, and mixed momentum operators `momCoordTotPowOp` on
   `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`, exact Plancherel decomposition
   `∑ i, ‖p_i p^m u‖² = ‖p^(m+1) u‖²`, Laplacian decomposition `p² = ∑ i, p_i²` on Schwartz space,
   iterated Schwartz commutators, and canonical commutation relations `[x_i, p_j] φ = i δ_{ij} φ`
   (`commutator_posOp_momCoordOp_schwartz`).
3. **Bounded spatial multipliers**: bounded positive multiplication operator `l2BoundedRealMul` for
   `0 ≤ a ≤ f(x) ≤ b`, self-adjointness, reality, integral representation, two-sided quadratic
   form sandwich `a ‖u‖² ≤ Re ⟪u, f u⟫ ≤ b ‖u‖²`, and Schwartz-space action.

## Main declarations

* `Papers.arxiv_2310_02856.posOp1D`, `Papers.arxiv_2310_02856.momOp1D`,
  `Papers.arxiv_2310_02856.momPow1D`, `Papers.arxiv_2310_02856.momPow1D_succ_eq_pcomp`,
  `Papers.arxiv_2310_02856.schwartzMom1D`, `Papers.arxiv_2310_02856.inner_schwartz_toLp`,
  `Papers.arxiv_2310_02856.commutator_posOp1D_momOp1D_schwartz`
* `Papers.arxiv_2310_02856.posOp`, `Papers.arxiv_2310_02856.momCoordOp`,
  `Papers.arxiv_2310_02856.totMomPowOp`, `Papers.arxiv_2310_02856.momCoordTotPowOp`,
  `Papers.arxiv_2310_02856.sum_norm_sq_momCoordTotPowOp_eq`,
  `Papers.arxiv_2310_02856.totMomPowOp_two_eq_sum_momCoordOp_sq`,
  `Papers.arxiv_2310_02856.schwartzMomCoord`, `Papers.arxiv_2310_02856.schwartzMomSq`,
  `Papers.arxiv_2310_02856.commutator_posOp_momCoordOp_schwartz`
* `Papers.arxiv_2310_02856.l2BoundedRealMul`,
  `Papers.arxiv_2310_02856.isSelfAdjoint_l2BoundedRealMul`,
  `Papers.arxiv_2310_02856.re_inner_l2BoundedRealMul_bounds`

## Source correspondence

* `main.tex`, Section 2, lines 146–305:
  - Subsection 2.1: 1D canonical conjugates and band bound `\label{eqn:fband}`.
  - Subsection 2.2: $d$D canonical conjugates and coordinate momentum dominance
    `\label{eqn:inhom}`.

## Formalization Notes

None in this module (the even-$\alpha$ velocity commutator erratum is formalized in
`ContinuumBoundsEven.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv
  LinearPMap NNReal

namespace LinearPMap
export PaperLib.LinearPMap (id pcomp)
end LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 0. Fourier Multiplier and Schwartz-Core Helpers -/

section MultiplierHelpers

private lemma abs_pow_le_one_add_pow_succ (x : ℝ) (m : ℕ) :
    |x| ^ m ≤ 1 + |x| ^ (m + 1) := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
  · have hpow : |x| ^ m ≤ |x| ^ (m + 1) :=
      pow_le_pow_right₀ hx.le (Nat.le_succ m)
    linarith

private lemma memLp_pow_of_memLp_pow_succ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : AEMeasurable g μ) {m : ℕ} {u : Lp ℂ 2 μ}
    (hu : MemLp (fun x ↦ ((g x ^ (m + 1) : ℝ) : ℂ) * u x) 2 μ) :
    MemLp (fun x ↦ ((g x ^ m : ℝ) : ℂ) * u x) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ((g x ^ m : ℝ) : ℂ) * u x) μ :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable (hg.pow_const m)).aestronglyMeasurable
      |>.mul (Lp.aestronglyMeasurable u)
  refine ((Lp.memLp u).norm.add hu.norm).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  change ‖((g x ^ m : ℝ) : ℂ) * u x‖ ≤ ‖(u : X → ℂ) x‖ + ‖((g x ^ (m + 1) : ℝ) : ℂ) * u x‖
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow, abs_pow]
  calc |g x| ^ m * ‖(u : X → ℂ) x‖
      ≤ (1 + |g x| ^ (m + 1)) * ‖(u : X → ℂ) x‖ :=
        mul_le_mul_of_nonneg_right (abs_pow_le_one_add_pow_succ (g x) m) (norm_nonneg _)
    _ = ‖(u : X → ℂ) x‖ + |g x| ^ (m + 1) * ‖(u : X → ℂ) x‖ := by ring

private lemma unitaryConj_pcomp {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (B A : H →ₗ.[ℂ] H) :
    LinearPMap.unitaryConj U (B.pcomp A) =
      (LinearPMap.unitaryConj U B).pcomp (LinearPMap.unitaryConj U A) := by
  have hdom : (LinearPMap.unitaryConj U (B.pcomp A)).domain =
      ((LinearPMap.unitaryConj U B).pcomp (LinearPMap.unitaryConj U A)).domain := by
    ext x
    simp only [LinearPMap.mem_unitaryConj_domain_iff, PaperLib.LinearPMap.mem_pcomp_domain]
    exact ⟨fun ⟨hx, hAx⟩ ↦ ⟨hx, by
        rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply]; exact hAx⟩,
      fun ⟨hx, hUAx⟩ ↦ ⟨hx, by
        rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply] at hUAx; exact hUAx⟩⟩
  refine LinearPMap.ext hdom fun x _ hx₂ ↦ ?_
  rcases PaperLib.LinearPMap.mem_pcomp_domain.mp hx₂ with ⟨hxA, hUAx⟩
  have hxA' : U.symm x ∈ A.domain := LinearPMap.mem_unitaryConj_domain_iff.mp hxA
  have hAxB : A ⟨U.symm x, hxA'⟩ ∈ B.domain := by
    have h1 := LinearPMap.mem_unitaryConj_domain_iff.mp hUAx
    rwa [LinearPMap.unitaryConj_apply, U.symm_apply_apply] at h1
  rw [LinearPMap.unitaryConj_apply, PaperLib.LinearPMap.pcomp_apply_mk hxA' hAxB,
    PaperLib.LinearPMap.pcomp_apply_mk hxA hUAx, LinearPMap.unitaryConj_apply]
  congr 1; apply congrArg B; apply Subtype.ext
  change A ⟨U.symm x, hxA'⟩ = U.symm (LinearPMap.unitaryConj U A ⟨x, hxA⟩)
  rw [LinearPMap.unitaryConj_apply, U.symm_apply_apply]

private lemma mulRealLp_pow_succ_eq_pcomp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : AEMeasurable g μ) (m : ℕ) :
    mulRealLp μ (fun x ↦ g x ^ (m + 1)) =
      (mulRealLp μ g).pcomp (mulRealLp μ (fun x ↦ g x ^ m)) := by
  have hdom : (mulRealLp μ (fun x ↦ g x ^ (m + 1))).domain =
      ((mulRealLp μ g).pcomp (mulRealLp μ (fun x ↦ g x ^ m))).domain := by
    ext u
    rw [mem_mulRealLp_domain_iff, PaperLib.LinearPMap.mem_pcomp_domain]
    constructor
    · intro hu
      have hum : u ∈ (mulRealLp μ (fun x ↦ g x ^ m)).domain :=
        (mem_mulRealLp_domain_iff _ _ _).mpr (memLp_pow_of_memLp_pow_succ hg hu)
      refine ⟨hum, (mem_mulRealLp_domain_iff _ _ _).mpr (hu.ae_eq ?_)⟩
      filter_upwards [coeFn_mulRealLp_apply μ (fun x ↦ g x ^ m) ⟨u, hum⟩] with x hx
      rw [hx, pow_succ', Complex.ofReal_mul, mul_assoc]
    · rintro ⟨hum, hgu⟩
      refine ((mem_mulRealLp_domain_iff _ _ _).mp hgu).ae_eq ?_
      filter_upwards [coeFn_mulRealLp_apply μ (fun x ↦ g x ^ m) ⟨u, hum⟩] with x hx
      rw [hx, pow_succ', Complex.ofReal_mul, mul_assoc]
  refine LinearPMap.ext hdom fun u hu₁ hu₂ ↦ ?_
  rcases PaperLib.LinearPMap.mem_pcomp_domain.mp hu₂ with ⟨hum, hgu⟩
  rw [PaperLib.LinearPMap.pcomp_apply_mk hum hgu]
  apply Lp.ext
  filter_upwards [coeFn_mulRealLp_apply μ (fun x ↦ g x ^ (m + 1)) ⟨u, hu₁⟩,
    coeFn_mulRealLp_apply μ g ⟨_, hgu⟩,
    coeFn_mulRealLp_apply μ (fun x ↦ g x ^ m) ⟨u, hum⟩] with x h1 h2 h3
  rw [h1, h2, h3, pow_succ', Complex.ofReal_mul, mul_assoc]

private lemma mulRealLp_zero_eq_id {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    mulRealLp μ (fun _ : X ↦ (1 : ℝ)) = LinearPMap.id ℂ (Lp ℂ 2 μ) := by
  have hdom : (mulRealLp μ (fun _ : X ↦ (1 : ℝ))).domain =
      (LinearPMap.id ℂ (Lp ℂ 2 μ)).domain := by
    ext u; simp [mem_mulRealLp_domain_iff, Lp.memLp u]
  refine LinearPMap.ext hdom fun u hu _ ↦ ?_
  rw [PaperLib.LinearPMap.id_apply]; apply Lp.ext
  filter_upwards [coeFn_mulRealLp_apply μ (fun _ : X ↦ (1 : ℝ)) ⟨u, hu⟩] with x hx
  rw [hx, Complex.ofReal_one, one_mul]

private lemma schwartz_toLp_mem_mulRealLp_of_temperate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : g.HasTemperateGrowth) (φ : 𝓢(E, ℂ)) :
    φ.toLp 2 (volume : Measure E) ∈ (mulRealLp (volume : Measure E) g).domain := by
  rw [mem_mulRealLp_domain_iff]
  have hgc : (fun x : E ↦ (g x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hg
  refine ((smulLeftCLM ℂ (fun x : E ↦ (g x : ℂ)) φ).memLp 2 volume).ae_eq ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [smulLeftCLM_apply_apply hgc, smul_eq_mul, hx]

private lemma mulRealLp_schwartz_toLp_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : g.HasTemperateGrowth) (φ : 𝓢(E, ℂ))
    (hmem : φ.toLp 2 (volume : Measure E) ∈ (mulRealLp (volume : Measure E) g).domain :=
      schwartz_toLp_mem_mulRealLp_of_temperate hg φ) :
    mulRealLp (volume : Measure E) g ⟨φ.toLp 2 volume, hmem⟩ =
      (smulLeftCLM ℂ (fun x : E ↦ (g x : ℂ)) φ).toLp 2 volume := by
  have hgc : (fun x : E ↦ (g x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hg
  apply Lp.ext
  filter_upwards [coeFn_mulRealLp_apply volume g ⟨φ.toLp 2 volume, hmem⟩,
    φ.coeFn_toLp 2 volume,
    (smulLeftCLM ℂ (fun x : E ↦ (g x : ℂ)) φ).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply hgc, smul_eq_mul]

private lemma fourierConj_schwartz_toLp_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : g.HasTemperateGrowth) (φ : 𝓢(E, ℂ)) :
    φ.toLp 2 (volume : Measure E) ∈
      (LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm
        (mulRealLp (volume : Measure E) g)).domain := by
  rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm]
  change 𝓕 (φ.toLp 2 volume) ∈ (mulRealLp (volume : Measure E) g).domain
  rw [SchwartzMap.toLp_fourier_eq]
  exact schwartz_toLp_mem_mulRealLp_of_temperate hg (𝓕 φ)

private lemma fourierConj_schwartz_toLp_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : g.HasTemperateGrowth) (φ ψ : 𝓢(E, ℂ))
    (h𝓕 : 𝓕 ψ = smulLeftCLM ℂ (fun ξ : E ↦ (g ξ : ℂ)) (𝓕 φ))
    (hmem : φ.toLp 2 (volume : Measure E) ∈
      (LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm
        (mulRealLp (volume : Measure E) g)).domain :=
      fourierConj_schwartz_toLp_mem hg φ) :
    LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm
      (mulRealLp (volume : Measure E) g) ⟨φ.toLp 2 volume, hmem⟩ = ψ.toLp 2 volume := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  rw [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.apply_symm_apply]
  have h1 : (Lp.fourierTransformₗᵢ E ℂ).symm.symm (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq φ
  have hmem' := schwartz_toLp_mem_mulRealLp_of_temperate hg (𝓕 φ)
  have hsub : (⟨(Lp.fourierTransformₗᵢ E ℂ).symm.symm (φ.toLp 2 volume),
      LinearPMap.mem_unitaryConj_domain_iff.mp hmem⟩ :
        (mulRealLp (volume : Measure E) g).domain) = ⟨(𝓕 φ).toLp 2 volume, hmem'⟩ :=
    Subtype.ext h1
  change mulRealLp (volume : Measure E) g _ = 𝓕 (ψ.toLp 2 volume)
  rw [hsub, mulRealLp_schwartz_toLp_eq hg (𝓕 φ) hmem', SchwartzMap.toLp_fourier_eq, h𝓕]

private lemma fourier_neg_I_lineDerivOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : 𝓢(E, ℂ)) (v : E) :
    𝓕 ((-Complex.I) • ∂_{v} φ) =
      smulLeftCLM ℂ (fun ξ : E ↦ ((2 * Real.pi * inner ℝ ξ v : ℝ) : ℂ)) (𝓕 φ) := by
  have hlin : (fun ξ : E ↦ inner ℝ ξ v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have hlinC : (fun ξ : E ↦ ((2 * Real.pi * inner ℝ ξ v : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul hlin)
  rw [FourierTransform.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq]
  ext ξ
  rw [smul_apply, smul_apply, smulLeftCLM_apply_apply hlin, smulLeftCLM_apply_apply hlinC]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hI : (-Complex.I) * (2 * ↑Real.pi * Complex.I) = 2 * (Real.pi : ℂ) := by
    calc (-Complex.I) * (2 * ↑Real.pi * Complex.I)
        = -(2 * (Real.pi : ℂ) * (Complex.I * Complex.I)) := by ring
      _ = 2 * (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
  calc -Complex.I * (2 * ↑Real.pi * Complex.I * (↑(inner ℝ ξ v) * 𝓕 φ ξ))
      = ((-Complex.I) * (2 * ↑Real.pi * Complex.I)) * ↑(inner ℝ ξ v) * 𝓕 φ ξ := by ring
    _ = 2 * ↑Real.pi * ↑(inner ℝ ξ v) * 𝓕 φ ξ := by rw [hI]

private lemma norm_sq_lp_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ x, ⟪(u : X → ℂ) x, (u : X → ℂ) x⟫_ℂ ∂μ := L2.inner_def u u
    _ = ∫ x, ((‖(u : X → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]

lemma inner_schwartz_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (φ ψ : 𝓢(E, ℂ)) :
    ⟪φ.toLp 2 volume, ψ.toLp 2 volume⟫_ℂ = ∫ x : E, ⟪φ x, ψ x⟫_ℂ :=
  SchwartzMap.inner_toL2_toL2_eq φ ψ volume

private lemma integral_inner_lineDerivOp_neg_I {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ ψ : 𝓢(E, ℂ)) (v : E) :
    ∫ x : E, ⟪(-Complex.I • ∂_{v} φ) x, ψ x⟫_ℂ =
      ∫ x : E, ⟪φ x, (-Complex.I • ∂_{v} ψ) x⟫_ℂ := by
  have heq1 : (fun x : E ↦ ⟪(-Complex.I • ∂_{v} φ) x, ψ x⟫_ℂ) =
      fun x : E ↦ Complex.I * (star (∂_{v} φ x) * ψ x) := by
    ext x
    simp only [smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, map_neg,
      starRingEnd_apply]
    have hconjI : star Complex.I = -Complex.I := by simp
    rw [hconjI]
    ring
  have heq2 : (fun x : E ↦ ⟪φ x, (-Complex.I • ∂_{v} ψ) x⟫_ℂ) =
      fun x : E ↦ (-Complex.I) * (star (φ x) * ∂_{v} ψ x) := by
    ext x
    simp only [smul_apply, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply]
    ring
  let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hpost : ∂_{v} (φ.postcompCLM conjCLM) = (∂_{v} φ).postcompCLM conjCLM :=
    TauCeti.lineDerivOp_postcompCLM v conjCLM φ
  have hibp := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure E)) (φ.postcompCLM conjCLM) ψ v
  have h1 : (∫ x : E, star (φ x) * ∂_{v} ψ x) = -(∫ x : E, star (∂_{v} φ x) * ψ x) := by
    calc (∫ x : E, star (φ x) * ∂_{v} ψ x)
        = ∫ x : E, (φ.postcompCLM conjCLM x) * ∂_{v} ψ x := rfl
      _ = -(∫ x : E, ∂_{v} (φ.postcompCLM conjCLM) x * ψ x) := hibp
      _ = -(∫ x : E, star (∂_{v} φ x) * ψ x) := by
          congr 2; ext x; rw [hpost]; rfl
  simp_rw [heq1, heq2, integral_const_mul, h1, mul_neg, neg_mul, neg_neg]

end MultiplierHelpers

/-! ### 1. One-Dimensional Continuum Position, Momentum, and Canonical Commutation Relation -/

section OneDimOperators

/-- One-dimensional continuum position operator `x` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def posOp1D : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.mulRealLp volume id

/-- Definitional unfolding of `posOp1D`. -/
theorem posOp1D_def : posOp1D = MeasureTheory.mulRealLp (volume : Measure ℝ) id := rfl

/-- The 1D position operator `posOp1D` is self-adjoint on `L²(ℝ)`. -/
theorem isSelfAdjoint_posOp1D : IsSelfAdjoint posOp1D :=
  MeasureTheory.isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable

/-- One-dimensional continuum momentum operator `p = -i ∂_x` on `Lp ℂ 2 (volume : Measure ℝ)`,
defined via unitary Fourier conjugation of multiplication by `2π ξ`. -/
def momOp1D : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (MeasureTheory.mulRealLp volume (fun ξ : ℝ ↦ 2 * Real.pi * ξ))

/-- Definitional unfolding of `momOp1D`. -/
theorem momOp1D_def :
    momOp1D = LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
      (MeasureTheory.mulRealLp volume (fun ξ : ℝ ↦ 2 * Real.pi * ξ)) := rfl

/-- The 1D momentum operator `momOp1D` is self-adjoint on `L²(ℝ)`. -/
theorem isSelfAdjoint_momOp1D : IsSelfAdjoint momOp1D :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _ (by fun_prop))

/-- The `m`-th power `p^m` of the 1D momentum operator on `Lp ℂ 2 (volume : Measure ℝ)`, defined
via unitary Fourier conjugation of multiplication by `(2π ξ)^m`. -/
def momPow1D (m : ℕ) : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (MeasureTheory.mulRealLp volume (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ m))

/-- Definitional unfolding of `momPow1D`. -/
theorem momPow1D_def (m : ℕ) :
    momPow1D m = LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm
      (MeasureTheory.mulRealLp volume (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ m)) := rfl

/-- Every momentum power `momPow1D m` is self-adjoint on `L²(ℝ)`. -/
theorem isSelfAdjoint_momPow1D (m : ℕ) : IsSelfAdjoint (momPow1D m) :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _ (by fun_prop))

/-- Every momentum power `momPow1D m` is closed on `L²(ℝ)`. -/
theorem isClosed_momPow1D (m : ℕ) : (momPow1D m).IsClosed :=
  (isSelfAdjoint_momPow1D m).isClosed

/-- At `m = 0`, `momPow1D 0` is the identity partial operator `LinearPMap.id`. -/
@[simp]
theorem momPow1D_zero : momPow1D 0 = LinearPMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  have h1 : (fun ξ : ℝ ↦ (2 * Real.pi * ξ) ^ 0) = fun _ : ℝ ↦ (1 : ℝ) := by ext; simp
  rw [momPow1D_def, h1, mulRealLp_zero_eq_id]
  ext u hu _ <;> simp [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.unitaryConj_apply]

/-- At `m = 1`, `momPow1D 1` coincides with `momOp1D`. -/
@[simp]
theorem momPow1D_one : momPow1D 1 = momOp1D := by
  simp only [momPow1D_def, momOp1D_def, pow_one]

/-- Maximal partial-composition recursion `p^(m+1) = p ∘ p^m` on `L²(ℝ)`. -/
theorem momPow1D_succ_eq_pcomp (m : ℕ) :
    momPow1D (m + 1) = momOp1D.pcomp (momPow1D m) := by
  rw [momPow1D_def, momOp1D_def, momPow1D_def,
    mulRealLp_pow_succ_eq_pcomp
      (by fun_prop : AEMeasurable (fun ξ : ℝ ↦ 2 * Real.pi * ξ) volume) m,
    unitaryConj_pcomp]

/-- Domain inclusion `dom(p^(m+1)) ≤ dom(p^m)` on `L²(ℝ)`. -/
theorem momPow1D_domain_succ_le (m : ℕ) :
    (momPow1D (m + 1)).domain ≤ (momPow1D m).domain := by
  rw [momPow1D_succ_eq_pcomp]; exact PaperLib.LinearPMap.pcomp_domain_le _ _

/-- Antotonicity `dom(p^m) ≤ dom(p^k)` for `k ≤ m` on `L²(ℝ)`. -/
theorem momPow1D_domain_antitone : Antitone (fun m : ℕ ↦ (momPow1D m).domain) :=
  antitone_nat_of_succ_le momPow1D_domain_succ_le

/-- Classical 1D momentum operator `-i ∂_x` as a continuous linear map on `𝓢(ℝ, ℂ)`. -/
def schwartzMom1D : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)

@[simp, grind =]
theorem schwartzMom1D_apply (φ : 𝓢(ℝ, ℂ)) :
    schwartzMom1D φ = (-Complex.I) • ∂_{(1 : ℝ)} φ := rfl

lemma inner_schwartzMom1D_toLp (φ ψ : 𝓢(ℝ, ℂ)) :
    ⟪(schwartzMom1D φ).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, (schwartzMom1D ψ).toLp 2 volume⟫_ℂ := by
  rw [inner_schwartz_toLp, inner_schwartz_toLp, schwartzMom1D_apply, schwartzMom1D_apply]
  exact integral_inner_lineDerivOp_neg_I φ ψ (1 : ℝ)

lemma inner_iterate_schwartzMom1D_toLp (m : ℕ) (φ ψ : 𝓢(ℝ, ℂ)) :
    ⟪((schwartzMom1D^[m]) φ).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, ((schwartzMom1D^[m]) ψ).toLp 2 volume⟫_ℂ := by
  induction m generalizing φ ψ with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (schwartzMom1D φ) ψ, inner_schwartzMom1D_toLp,
      Function.iterate_succ_apply']

private lemma fourier_iterate_schwartzMom1D (m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    𝓕 ((schwartzMom1D^[m]) φ) =
      smulLeftCLM ℂ (fun ξ : ℝ ↦ (((2 * Real.pi * ξ) ^ m : ℝ) : ℂ)) (𝓕 φ) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Complex.ofReal_one, smulLeftCLM_const,
      ContinuousLinearMap.id_apply, one_smul]
  | succ m ih =>
    have h1 : (fun ξ : ℝ ↦ ((2 * Real.pi * ξ : ℝ) : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp
        ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
          (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)
    have hm : (fun ξ : ℝ ↦ (((2 * Real.pi * ξ) ^ m : ℝ) : ℂ)).HasTemperateGrowth := by
      have hpow : (fun ξ : ℝ ↦ (((2 * Real.pi * ξ) ^ m : ℝ) : ℂ)) =
          (fun ξ : ℝ ↦ ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ m := by ext; simp
      rw [hpow]; exact h1.pow m
    rw [Function.iterate_succ_apply', schwartzMom1D_apply, fourier_neg_I_lineDerivOp]
    have hinner : (fun ξ : ℝ ↦ ((2 * Real.pi * inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) =
        fun ξ : ℝ ↦ ((2 * Real.pi * ξ : ℝ) : ℂ) := by ext ξ; simp
    rw [hinner, ih, smulLeftCLM_smulLeftCLM_apply h1 hm]
    have hmul : ((fun ξ : ℝ ↦ ((2 * Real.pi * ξ : ℝ) : ℂ)) *
        fun ξ : ℝ ↦ (((2 * Real.pi * ξ) ^ m : ℝ) : ℂ)) =
        fun ξ : ℝ ↦ (((2 * Real.pi * ξ) ^ (m + 1) : ℝ) : ℂ) := by ext ξ; simp [pow_succ']
    rw [hmul]

/-- Every Schwartz function `φ : 𝓢(ℝ, ℂ)` belongs to the domain of `posOp1D`. -/
theorem schwartz_mem_posOp1D_domain (φ : 𝓢(ℝ, ℂ)) :
    φ.toLp 2 volume ∈ posOp1D.domain :=
  schwartz_toLp_mem_mulRealLp_of_temperate (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth φ

/-- Action of `posOp1D` on a Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
theorem posOp1D_schwartz_apply (φ : 𝓢(ℝ, ℂ)) :
    posOp1D ⟨φ.toLp 2 volume, schwartz_mem_posOp1D_domain φ⟩ =
      (smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) φ).toLp 2 volume :=
  mulRealLp_schwartz_toLp_eq (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth φ

/-- Every Schwartz function `φ : 𝓢(ℝ, ℂ)` belongs to the domain of `momPow1D m`. -/
theorem schwartz_mem_momPow1D_domain (m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    φ.toLp 2 volume ∈ (momPow1D m).domain :=
  fourierConj_schwartz_toLp_mem
    (((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth).pow m) φ

/-- Action of `momPow1D m` on a Schwartz function `φ : 𝓢(ℝ, ℂ)` as `(schwartzMom1D^[m] φ).toLp`. -/
theorem momPow1D_schwartz_apply (m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    momPow1D m ⟨φ.toLp 2 volume, schwartz_mem_momPow1D_domain m φ⟩ =
      ((schwartzMom1D^[m]) φ).toLp 2 volume :=
  fourierConj_schwartz_toLp_eq
    (((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth).pow m)
    φ ((schwartzMom1D^[m]) φ) (fourier_iterate_schwartzMom1D m φ)

/-- Every Schwartz function `φ : 𝓢(ℝ, ℂ)` belongs to the domain of `momOp1D`. -/
theorem schwartz_mem_momOp1D_domain (φ : 𝓢(ℝ, ℂ)) :
    φ.toLp 2 volume ∈ momOp1D.domain := by
  rw [← momPow1D_one]; exact schwartz_mem_momPow1D_domain 1 φ

/-- Classical differential action `momOp1D φ.toLp = (-i ∂_x φ).toLp` on `𝓢(ℝ, ℂ)`. -/
theorem momOp1D_schwartz_apply (φ : 𝓢(ℝ, ℂ)) :
    momOp1D ⟨φ.toLp 2 volume, schwartz_mem_momOp1D_domain φ⟩ =
      ((-Complex.I) • ∂_{(1 : ℝ)} φ).toLp 2 volume := by
  have h := momPow1D_schwartz_apply 1 φ
  simp only [Function.iterate_one, schwartzMom1D_apply] at h
  exact (momPow1D_one.symm.le.2 rfl).trans h

private lemma schwartz_commutator_x_mom1D (φ : 𝓢(ℝ, ℂ)) :
    smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) (schwartzMom1D φ) -
      schwartzMom1D (smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) φ) = Complex.I • φ := by
  have hid : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
  rw [schwartzMom1D_apply, schwartzMom1D_apply,
    ContinuousLinearMap.map_smul (smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))),
    SchwartzMap.lineDerivOp_smulLeftCLM hid φ (1 : ℝ)]
  have hfderiv : (fun x : ℝ ↦ fderiv ℝ (fun y : ℝ ↦ (y : ℂ)) x (1 : ℝ)) = fun _ : ℝ ↦ (1 : ℂ) := by
    ext x; change fderiv ℝ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) x 1 = 1; simp
  rw [hfderiv, smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply, smul_add,
    sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, neg_smul, neg_neg]

lemma schwartz_commutator_x_iterate_mom1D (m : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) ((schwartzMom1D^[m]) φ) -
      (schwartzMom1D^[m]) (smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) φ) =
      ((m : ℂ) * Complex.I) • (schwartzMom1D^[m - 1]) φ := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simpa using schwartz_commutator_x_mom1D φ
    | succ m =>
      set X := smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
      have hstep1 := schwartz_commutator_x_mom1D ((schwartzMom1D^[m + 1]) φ)
      have hstep2 := congrArg schwartzMom1D ih
      rw [map_sub, map_smul, ← Function.iterate_succ_apply' schwartzMom1D] at hstep2
      simp only [Nat.add_sub_cancel] at hstep2 ⊢
      calc X ((schwartzMom1D^[m + 1 + 1]) φ) - (schwartzMom1D^[m + 1 + 1]) (X φ)
          = X (schwartzMom1D ((schwartzMom1D^[m + 1]) φ)) -
              schwartzMom1D ((schwartzMom1D^[m + 1]) (X φ)) := by
              rw [Function.iterate_succ_apply' schwartzMom1D (m + 1) φ,
                Function.iterate_succ_apply' schwartzMom1D (m + 1) (X φ)]
        _ = (X (schwartzMom1D ((schwartzMom1D^[m + 1]) φ)) -
              schwartzMom1D (X ((schwartzMom1D^[m + 1]) φ))) +
            (schwartzMom1D (X ((schwartzMom1D^[m + 1]) φ)) -
              (schwartzMom1D^[(m + 1).succ]) (X φ)) := by
              rw [Function.iterate_succ_apply' schwartzMom1D (m + 1) (X φ)]; abel
        _ = Complex.I • (schwartzMom1D^[m + 1]) φ +
              (((m + 1 : ℕ) : ℂ) * Complex.I) • (schwartzMom1D^[m + 1]) φ := by
            rw [hstep1, hstep2, ← Function.iterate_succ_apply' schwartzMom1D m φ]
        _ = (((m + 1 + 1 : ℕ) : ℂ) * Complex.I) • (schwartzMom1D^[m + 1]) φ := by
            rw [← add_smul]; congr 1; push_cast; ring

/-- **Canonical commutation relation `[x, p] = i` on `𝓢(ℝ, ℂ)`**:
for every Schwartz function `φ : 𝓢(ℝ, ℂ)`, applying `posOp1D ∘ momOp1D - momOp1D ∘ posOp1D`
to `φ.toLp` yields `i • φ.toLp`. -/
theorem commutator_posOp1D_momOp1D_schwartz (φ : 𝓢(ℝ, ℂ)) :
    let pφ := momOp1D ⟨φ.toLp 2 volume, schwartz_mem_momOp1D_domain φ⟩
    let xφ := posOp1D ⟨φ.toLp 2 volume, schwartz_mem_posOp1D_domain φ⟩
    have hpφ : pφ ∈ posOp1D.domain := by
      dsimp only [pφ]; rw [momOp1D_schwartz_apply]; exact schwartz_mem_posOp1D_domain _
    have hxφ : xφ ∈ momOp1D.domain := by
      dsimp only [xφ]; rw [posOp1D_schwartz_apply]; exact schwartz_mem_momOp1D_domain _
    posOp1D ⟨pφ, hpφ⟩ - momOp1D ⟨xφ, hxφ⟩ = Complex.I • φ.toLp 2 volume := by
  intro pφ xφ hpφ hxφ
  have h1 : posOp1D ⟨pφ, hpφ⟩ =
      (smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) (schwartzMom1D φ)).toLp 2 volume := by
    have hsub : (⟨pφ, hpφ⟩ : posOp1D.domain) =
        ⟨(schwartzMom1D φ).toLp 2 volume, schwartz_mem_posOp1D_domain _⟩ :=
      Subtype.ext (momOp1D_schwartz_apply φ)
    rw [hsub, posOp1D_schwartz_apply]
  have h2 : momOp1D ⟨xφ, hxφ⟩ =
      (schwartzMom1D (smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) φ)).toLp 2 volume := by
    have hsub : (⟨xφ, hxφ⟩ : momOp1D.domain) =
        ⟨(smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) φ).toLp 2 volume,
          schwartz_mem_momOp1D_domain _⟩ :=
      Subtype.ext (posOp1D_schwartz_apply φ)
    rw [hsub, momOp1D_schwartz_apply, schwartzMom1D_apply]
  rw [h1, h2, ← toLpCLM_apply (𝕜 := ℂ), ← toLpCLM_apply (𝕜 := ℂ), ← map_sub,
    schwartz_commutator_x_mom1D φ, map_smul, toLpCLM_apply]

end OneDimOperators

/-! ### 2. $d$-Dimensional Position, Coordinate Momentum, and Total Momentum Operators -/

section MultiDimOperators

/-- $d$-dimensional continuum position coordinate operator `x_i` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`. -/
def posOp (d : ℕ) (i : Fin d) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  MeasureTheory.mulRealLp volume (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)

/-- Definitional unfolding of `posOp`. -/
theorem posOp_def (d : ℕ) (i : Fin d) :
    posOp d i = MeasureTheory.mulRealLp volume (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := rfl

/-- Each coordinate position operator `posOp d i` is self-adjoint on `L²(ℝ^d)`. -/
theorem isSelfAdjoint_posOp (d : ℕ) (i : Fin d) : IsSelfAdjoint (posOp d i) :=
  MeasureTheory.isSelfAdjoint_mulRealLp volume _
    ((EuclideanSpace.proj i).continuous.measurable.aemeasurable)

/-- $d$-dimensional coordinate momentum operator `p_i = -i ∂_{x_i}` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`. -/
def momCoordOp (d : ℕ) (i : Fin d) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
    (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ i))

/-- Definitional unfolding of `momCoordOp`. -/
theorem momCoordOp_def (d : ℕ) (i : Fin d) :
    momCoordOp d i =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ i)) :=
  rfl

/-- Each coordinate momentum operator `momCoordOp d i` is self-adjoint on `L²(ℝ^d)`. -/
theorem isSelfAdjoint_momCoordOp (d : ℕ) (i : Fin d) : IsSelfAdjoint (momCoordOp d i) :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _
      ((continuous_const.mul (EuclideanSpace.proj i).continuous).measurable.aemeasurable))

/-- $d$-dimensional total-momentum power operator `p^m = (-Δ)^{m/2}` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`, defined via unitary Fourier conjugation of
multiplication by `(2π ‖ξ‖)^m`. -/
def totMomPowOp (d m : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
    (MeasureTheory.mulRealLp volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ m))

/-- Definitional unfolding of `totMomPowOp`. -/
theorem totMomPowOp_def (d m : ℕ) :
    totMomPowOp d m =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (MeasureTheory.mulRealLp volume
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ m)) := rfl

/-- Every total-momentum power `totMomPowOp d m` is self-adjoint on `L²(ℝ^d)`. -/
theorem isSelfAdjoint_totMomPowOp (d m : ℕ) : IsSelfAdjoint (totMomPowOp d m) :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _ (by fun_prop))

/-- Every total-momentum power `totMomPowOp d m` is closed on `L²(ℝ^d)`. -/
theorem isClosed_totMomPowOp (d m : ℕ) : (totMomPowOp d m).IsClosed :=
  (isSelfAdjoint_totMomPowOp d m).isClosed

/-- At `m = 0`, `totMomPowOp d 0` is the identity partial operator `LinearPMap.id`. -/
@[simp]
theorem totMomPowOp_zero (d : ℕ) :
    totMomPowOp d 0 = LinearPMap.id ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have h1 : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ 0) = fun _ ↦ (1 : ℝ) := by
    ext; simp
  rw [totMomPowOp_def, h1, mulRealLp_zero_eq_id]
  ext u hu _ <;> simp [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.unitaryConj_apply]

/-- Partial-composition recursion
`totMomPowOp d (m + 1) = (totMomPowOp d 1).pcomp (totMomPowOp d m)`. -/
theorem totMomPowOp_succ_eq_pcomp (d m : ℕ) :
    totMomPowOp d (m + 1) = (totMomPowOp d 1).pcomp (totMomPowOp d m) := by
  rw [totMomPowOp_def, totMomPowOp_def, totMomPowOp_def]
  simp only [pow_one]
  rw [mulRealLp_pow_succ_eq_pcomp
      (by fun_prop : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ‖ξ‖) volume) m,
    unitaryConj_pcomp]

/-- Domain inclusion `dom(totMomPowOp d (m + 1)) ≤ dom(totMomPowOp d m)`. -/
theorem totMomPowOp_domain_succ_le (d m : ℕ) :
    (totMomPowOp d (m + 1)).domain ≤ (totMomPowOp d m).domain := by
  rw [totMomPowOp_succ_eq_pcomp]; exact PaperLib.LinearPMap.pcomp_domain_le _ _

/-- Antotonicity of `m ↦ (totMomPowOp d m).domain`. -/
theorem totMomPowOp_domain_antitone (d : ℕ) : Antitone (fun m : ℕ ↦ (totMomPowOp d m).domain) :=
  antitone_nat_of_succ_le (totMomPowOp_domain_succ_le d)

/-- Mixed coordinate-and-total momentum operator `p_i p^m = p^m p_i` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`, defined via unitary Fourier conjugation of
multiplication by `(2π ξ_i) (2π ‖ξ‖)^m`. -/
def momCoordTotPowOp (d : ℕ) (i : Fin d) (m : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearPMap.unitaryConj (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
    (MeasureTheory.mulRealLp volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m))

/-- Definitional unfolding of `momCoordTotPowOp`. -/
theorem momCoordTotPowOp_def (d : ℕ) (i : Fin d) (m : ℕ) :
    momCoordTotPowOp d i m =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m)) := rfl

/-- Every `momCoordTotPowOp d i m` is self-adjoint on `L²(ℝ^d)`. -/
theorem isSelfAdjoint_momCoordTotPowOp (d : ℕ) (i : Fin d) (m : ℕ) :
    IsSelfAdjoint (momCoordTotPowOp d i m) :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _
      (((continuous_const.mul (EuclideanSpace.proj i).continuous).mul
        (by fun_prop)).measurable.aemeasurable))

/-- Every `momCoordTotPowOp d i m` is closed on `L²(ℝ^d)`. -/
theorem isClosed_momCoordTotPowOp (d : ℕ) (i : Fin d) (m : ℕ) :
    (momCoordTotPowOp d i m).IsClosed :=
  (isSelfAdjoint_momCoordTotPowOp d i m).isClosed

/-- At `m = 0`, `momCoordTotPowOp d i 0` coincides with `momCoordOp d i`. -/
@[simp]
theorem momCoordTotPowOp_zero (d : ℕ) (i : Fin d) :
    momCoordTotPowOp d i 0 = momCoordOp d i := by
  simp only [momCoordTotPowOp_def, momCoordOp_def, pow_zero, mul_one]

private lemma abs_coord_le_norm_eucl {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |ξ i| ≤ ‖ξ‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i

/-- Every vector in `dom(totMomPowOp d (m + 1))` belongs to `dom(momCoordTotPowOp d i m)` for
every coordinate `i : Fin d`. -/
theorem mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ {d m : ℕ} (i : Fin d)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (totMomPowOp d (m + 1)).domain) :
    u ∈ (momCoordTotPowOp d i m).domain := by
  rw [totMomPowOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    mem_mulRealLp_domain_iff] at hu
  rw [momCoordTotPowOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    mem_mulRealLp_domain_iff]
  set v := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) u
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) * v ξ) volume :=
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (EuclideanSpace.proj i).continuous).mul
        (by fun_prop))).aestronglyMeasurable).mul (Lp.aestronglyMeasurable v)
  refine hu.norm.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  change ‖(((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) * v ξ‖ ≤
    ‖(((2 * Real.pi * ‖ξ‖) ^ (m + 1) : ℝ) : ℂ) * v ξ‖
  have hpos_pow : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ m := pow_nonneg (by positivity) m
  have hpos_succ : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (m + 1) := pow_nonneg (by positivity) (m + 1)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos,
    abs_of_nonneg hpos_pow, abs_of_nonneg hpos_succ, pow_succ']
  gcongr; exact abs_coord_le_norm_eucl ξ i

/-- Conversely, if `u` lies in `dom(momCoordTotPowOp d j m)` for every `j : Fin d`, then `u` lies
in `dom(totMomPowOp d (m + 1))`. -/
theorem mem_totMomPowOp_succ_of_forall_mem_momCoordTotPowOp {d m : ℕ}
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : ∀ j : Fin d, u ∈ (momCoordTotPowOp d j m).domain) :
    u ∈ (totMomPowOp d (m + 1)).domain := by
  rw [totMomPowOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    mem_mulRealLp_domain_iff]
  set v := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) u
  have hj : ∀ j : Fin d, MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) * v ξ) 2 volume := fun j ↦ by
    have h := hu j
    rwa [momCoordTotPowOp_def, LinearPMap.mem_unitaryConj_domain_iff,
      LinearIsometryEquiv.symm_symm, mem_mulRealLp_domain_iff] at h
  have hsum : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, ‖(((2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) * v ξ‖) 2 volume :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hj j).norm
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ‖ξ‖) ^ (m + 1) : ℝ) : ℂ) * v ξ) volume :=
    ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable v)
  refine hsum.mono' hmeas (Eventually.of_forall fun ξ ↦ ?_)
  have hnorm_le : ‖ξ‖ ≤ ∑ j : Fin d, |ξ j| := by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ j : Fin d, ‖ξ j‖ ^ 2)
        ≤ √((∑ j : Fin d, |ξ j|) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hsq_le : ∀ s : Finset (Fin d), ∑ j ∈ s, |ξ j| ^ 2 ≤ (∑ j ∈ s, |ξ j|) ^ 2 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s has ih =>
              rw [Finset.sum_insert has, Finset.sum_insert has]
              nlinarith [abs_nonneg (ξ a),
                Finset.sum_nonneg (s := s) (fun j _ ↦ abs_nonneg (ξ j)), ih]
          calc ∑ j : Fin d, ‖ξ j‖ ^ 2
              = ∑ j : Fin d, |ξ j| ^ 2 := by simp [Real.norm_eq_abs]
            _ ≤ (∑ j : Fin d, |ξ j|) ^ 2 := hsq_le Finset.univ
      _ = ∑ j : Fin d, |ξ j| := Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  have hpos_pow : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ m := pow_nonneg (by positivity) m
  have hpos_succ : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (m + 1) := pow_nonneg (by positivity) (m + 1)
  calc ‖(((2 * Real.pi * ‖ξ‖) ^ (m + 1) : ℝ) : ℂ) * v ξ‖
      = 2 * Real.pi * ‖ξ‖ * (2 * Real.pi * ‖ξ‖) ^ m * ‖v ξ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos_succ, pow_succ']
    _ ≤ 2 * Real.pi * (∑ j : Fin d, |ξ j|) * (2 * Real.pi * ‖ξ‖) ^ m * ‖v ξ‖ := by gcongr
    _ = ∑ j : Fin d, 2 * Real.pi * |ξ j| * (2 * Real.pi * ‖ξ‖) ^ m * ‖v ξ‖ := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    _ = ∑ j : Fin d, ‖(((2 * Real.pi * ξ j) * (2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) * v ξ‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos Real.two_pi_pos, abs_of_nonneg hpos_pow]

/-- **Exact Plancherel decomposition of momentum powers**: on `dom(totMomPowOp d (m + 1))`,
`∑ i, ‖p_i p^m u‖² = ‖p^(m+1) u‖²`. -/
theorem sum_norm_sq_momCoordTotPowOp_eq {d m : ℕ}
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (totMomPowOp d (m + 1)).domain) :
    ∑ i : Fin d,
        ‖momCoordTotPowOp d i m ⟨u, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu⟩‖ ^ 2 =
      ‖totMomPowOp d (m + 1) ⟨u, hu⟩‖ ^ 2 := by
  set U := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
  set v := U.symm u
  have hv_tot : v ∈ (mulRealLp volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ (m + 1))).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp hu
  have hv_coord : ∀ i : Fin d, v ∈ (mulRealLp volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m)).domain := fun i ↦
    LinearPMap.mem_unitaryConj_domain_iff.mp
      (mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu)
  have hnorm_tot : ‖totMomPowOp d (m + 1) ⟨u, hu⟩‖ ^ 2 =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        ((2 * Real.pi * ‖ξ‖) ^ (m + 1)) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2 := by
    change ‖LinearPMap.unitaryConj U _ ⟨u, hu⟩‖ ^ 2 = _
    rw [LinearPMap.unitaryConj_apply, U.norm_map, norm_sq_lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealLp_apply volume _ ⟨v, hv_tot⟩] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_coord : ∀ i : Fin d,
      ‖momCoordTotPowOp d i m
          ⟨u, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu⟩‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          ((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2 := fun i ↦ by
    change ‖LinearPMap.unitaryConj U _ ⟨u, _⟩‖ ^ 2 = _
    rw [LinearPMap.unitaryConj_apply, U.norm_map, norm_sq_lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulRealLp_apply volume _ ⟨v, hv_coord i⟩] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hint_coord : ∀ i : Fin d, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2) volume :=
    fun i ↦ by
      have hsq := (Lp.memLp (mulRealLp volume _ ⟨v, hv_coord i⟩)).norm.integrable_sq
      refine hsq.congr ?_
      filter_upwards [coeFn_mulRealLp_apply volume _ ⟨v, hv_coord i⟩] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hnorm_coord, hnorm_tot]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hsum_sq : ∑ i : Fin d, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq ξ).symm
  calc ∑ i : Fin d, ((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ m) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2
      = (2 * Real.pi) ^ 2 * (∑ i : Fin d, (ξ i) ^ 2) *
          ((2 * Real.pi * ‖ξ‖) ^ m) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = ((2 * Real.pi * ‖ξ‖) ^ (m + 1)) ^ 2 * ‖(v : _ → ℂ) ξ‖ ^ 2 := by
          rw [hsum_sq, pow_succ']; ring

/-- **Coordinate momentum power dominance**:
for every `u ∈ dom(totMomPowOp d (m + 1))` and `i : Fin d`,
`‖momCoordTotPowOp d i m u‖² ≤ ‖totMomPowOp d (m + 1) u‖²`. -/
theorem norm_sq_momCoordTotPowOp_le {d m : ℕ} (i : Fin d)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hu : u ∈ (totMomPowOp d (m + 1)).domain) :
    ‖momCoordTotPowOp d i m ⟨u, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i hu⟩‖ ^ 2 ≤
      ‖totMomPowOp d (m + 1) ⟨u, hu⟩‖ ^ 2 := by
  rw [← sum_norm_sq_momCoordTotPowOp_eq hu]
  exact Finset.single_le_sum (f := fun j : Fin d ↦
    ‖momCoordTotPowOp d j m ⟨u, mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j hu⟩‖ ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Standard basis vector `e_i` of `EuclideanSpace ℝ (Fin d)`. -/
def euclBasisVec (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

@[simp]
theorem norm_euclBasisVec (d : ℕ) (i : Fin d) : ‖euclBasisVec d i‖ = 1 := by
  simp [euclBasisVec, PiLp.norm_single]

@[simp]
theorem euclBasisVec_apply_self (d : ℕ) (i : Fin d) : euclBasisVec d i i = 1 := by
  simp [euclBasisVec]

/-- Classical coordinate momentum `-i ∂_{e_i}` as a continuous linear map on
`𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
def schwartzMomCoord (d : ℕ) (i : Fin d) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (-Complex.I) • LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) (euclBasisVec d i)

@[simp, grind =]
theorem schwartzMomCoord_apply (d : ℕ) (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzMomCoord d i φ = (-Complex.I) • ∂_{euclBasisVec d i} φ := rfl

/-- Classical negative Laplacian `p² = ∑ i, p_i²` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
def schwartzMomSq (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ∑ i : Fin d, (schwartzMomCoord d i).comp (schwartzMomCoord d i)

@[simp, grind =]
theorem schwartzMomSq_apply (d : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzMomSq d φ = ∑ i : Fin d, schwartzMomCoord d i (schwartzMomCoord d i φ) := by
  simp [schwartzMomSq]

lemma schwartzMomCoord_comm {d : ℕ} (i j : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzMomCoord d i (schwartzMomCoord d j φ) =
      schwartzMomCoord d j (schwartzMomCoord d i φ) := by
  simp only [schwartzMomCoord_apply, LineDeriv.lineDerivOp_smul, smul_smul,
    SchwartzMap.lineDerivOp_comm]

lemma schwartzMomCoord_schwartzMomSq_comm {d : ℕ} (i : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzMomCoord d i (schwartzMomSq d φ) = schwartzMomSq d (schwartzMomCoord d i φ) := by
  rw [schwartzMomSq_apply, map_sum, schwartzMomSq_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [schwartzMomCoord_comm i j, schwartzMomCoord_comm i j]

lemma schwartzMomCoord_iterate_schwartzMomSq_comm {d : ℕ} (i : Fin d) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzMomCoord d i (((schwartzMomSq d)^[k]) φ) =
      ((schwartzMomSq d)^[k]) (schwartzMomCoord d i φ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', schwartzMomCoord_schwartzMomSq_comm, ih,
      Function.iterate_succ_apply']

lemma inner_schwartzMomCoord_toLp {d : ℕ} (i : Fin d)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⟪(schwartzMomCoord d i φ).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, (schwartzMomCoord d i ψ).toLp 2 volume⟫_ℂ := by
  rw [inner_schwartz_toLp, inner_schwartz_toLp, schwartzMomCoord_apply, schwartzMomCoord_apply]
  exact integral_inner_lineDerivOp_neg_I φ ψ (euclBasisVec d i)

lemma inner_schwartzMomSq_toLp {d : ℕ} (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⟪(schwartzMomSq d φ).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, (schwartzMomSq d ψ).toLp 2 volume⟫_ℂ := by
  rw [schwartzMomSq_apply, schwartzMomSq_apply, ← toLpCLM_apply (𝕜 := ℂ),
    ← toLpCLM_apply (𝕜 := ℂ) (f := ∑ _, _), map_sum, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [toLpCLM_apply, inner_schwartzMomCoord_toLp]

lemma inner_iterate_schwartzMomSq_toLp {d : ℕ} (k : ℕ)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⟪(((schwartzMomSq d)^[k]) φ).toLp 2 volume, ψ.toLp 2 volume⟫_ℂ =
      ⟪φ.toLp 2 volume, (((schwartzMomSq d)^[k]) ψ).toLp 2 volume⟫_ℂ := by
  induction k generalizing φ ψ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (schwartzMomSq d φ) ψ, inner_schwartzMomSq_toLp,
      Function.iterate_succ_apply']

private lemma inner_euclBasisVec {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    inner ℝ ξ (euclBasisVec d i) = ξ i := by
  simp [euclBasisVec, EuclideanSpace.inner_single_right]

lemma fourier_schwartzMomCoord {d : ℕ} (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓕 (schwartzMomCoord d i φ) =
      smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ i : ℝ) : ℂ)) (𝓕 φ) := by
  rw [schwartzMomCoord_apply, fourier_neg_I_lineDerivOp]
  congr 2; ext ξ; rw [inner_euclBasisVec]

lemma fourier_schwartzMomSq {d : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓕 (schwartzMomSq d φ) =
      smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) (𝓕 φ) := by
  have hi : ∀ i : Fin d,
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ i : ℝ) : ℂ)).HasTemperateGrowth :=
    fun i ↦ Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth)
  have hsq : ∀ i : Fin d,
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ξ i) ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := fun i ↦ by
    have : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ξ i) ^ 2 : ℝ) : ℂ)) =
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ i : ℝ) : ℂ)) ^ 2 := by ext; simp
    rw [this]; exact (hi i).pow 2
  rw [schwartzMomSq_apply, ← fourierTransformCLM_apply ℂ, map_sum]
  simp only [fourierTransformCLM_apply]
  have hterm : ∀ i : Fin d, 𝓕 (schwartzMomCoord d i (schwartzMomCoord d i φ)) =
      smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ξ i) ^ 2 : ℝ) : ℂ)) (𝓕 φ) := fun i ↦ by
    rw [fourier_schwartzMomCoord, fourier_schwartzMomCoord,
      smulLeftCLM_smulLeftCLM_apply (hi i) (hi i)]
    have hmul : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ i : ℝ) : ℂ)) *
        fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ i : ℝ) : ℂ)) =
        fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ξ i) ^ 2 : ℝ) : ℂ) := by
      ext ξ; simp [sq]
    rw [hmul]
  simp_rw [hterm]
  rw [← sum_apply, ← smulLeftCLM_sum (fun i _ ↦ hsq i)]
  have hsum_fn : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (((2 * Real.pi * ξ i) ^ 2 : ℝ) : ℂ)) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) := by
    ext ξ; rw [← Complex.ofReal_sum]; congr 1
    have hnorm : ∑ i : Fin d, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq ξ).symm
    have hpow : ∀ i : Fin d, (2 * Real.pi * ξ i) ^ 2 = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hpow, ← Finset.mul_sum, hnorm]; ring
  rw [hsum_fn]

lemma fourier_iterate_schwartzMomSq {d : ℕ} (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓕 (((schwartzMomSq d)^[k]) φ) =
      smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ)) (𝓕 φ) := by
  have h2 : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    have : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ 2) =
        fun ξ ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by ext ξ; ring
    rw [show (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) =
        Complex.ofReal ∘ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ 2) from rfl,
      this]
    exact Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq _))
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mul_zero, pow_zero, Complex.ofReal_one,
      smulLeftCLM_const, ContinuousLinearMap.id_apply, one_smul]
  | succ k ih =>
    have hk : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ)).HasTemperateGrowth := by
      have : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ)) =
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) ^ k := by
        ext ξ; simp [pow_mul]
      rw [this]; exact h2.pow k
    rw [Function.iterate_succ_apply', fourier_schwartzMomSq, ih,
      smulLeftCLM_smulLeftCLM_apply h2 hk]
    have hmul : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)) *
        fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ)) =
        fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (((2 * Real.pi * ‖ξ‖) ^ (2 * (k + 1)) : ℝ) : ℂ) := by
      ext ξ
      change (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) *
          (((2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ) =
        (((2 * Real.pi * ‖ξ‖) ^ (2 * (k + 1)) : ℝ) : ℂ)
      rw [← Complex.ofReal_mul]; congr 1; rw [Nat.mul_succ, pow_add, mul_comm]
    rw [hmul]

/-- Every Schwartz function `φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` belongs to `dom(posOp d i)`. -/
theorem schwartz_mem_posOp_domain (d : ℕ) (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈ (posOp d i).domain :=
  schwartz_toLp_mem_mulRealLp_of_temperate (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth φ

/-- Action of `posOp d i` on a Schwartz function `φ`. -/
theorem posOp_schwartz_apply (d : ℕ) (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    posOp d i ⟨φ.toLp 2 volume, schwartz_mem_posOp_domain d i φ⟩ =
      (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) φ).toLp 2 volume :=
  mulRealLp_schwartz_toLp_eq (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth φ

/-- Every Schwartz function `φ` belongs to `dom(momCoordOp d i)`. -/
theorem schwartz_mem_momCoordOp_domain (d : ℕ) (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈ (momCoordOp d i).domain :=
  fourierConj_schwartz_toLp_mem
    ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth) φ

/-- Action of `momCoordOp d i` on a Schwartz function `φ`. -/
theorem momCoordOp_schwartz_apply (d : ℕ) (i : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    momCoordOp d i ⟨φ.toLp 2 volume, schwartz_mem_momCoordOp_domain d i φ⟩ =
      (schwartzMomCoord d i φ).toLp 2 volume :=
  fourierConj_schwartz_toLp_eq
    ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth)
    φ (schwartzMomCoord d i φ) (fourier_schwartzMomCoord i φ)

/-- Every Schwartz function `φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` belongs to
`dom(totMomPowOp d m)` for every `m : ℕ` (including odd `m`, via `(1 + ‖ξ‖²)^{m/2}`). -/
theorem schwartz_mem_totMomPowOp_domain (d m : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈ (totMomPowOp d m).domain := by
  rw [totMomPowOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    mem_mulRealLp_domain_iff]
  have heq : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) (φ.toLp 2 volume) =
      (𝓕 φ).toLp 2 volume := SchwartzMap.toLp_fourier_eq φ
  rw [heq]
  set ψ := 𝓕 φ
  have htemp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ ((m : ℝ) / 2))
  have hdom : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ψ ξ) 2 volume := by
    refine ((smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ)) ψ).memLp 2 volume).congr_norm
      ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
        ψ.continuous.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
    rw [smulLeftCLM_apply_apply htemp, smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ‖ξ‖) ^ m : ℝ) : ℂ) * (ψ.toLp 2 volume : _ → ℂ) ξ) volume :=
    ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable _)
  refine (hdom.norm.const_mul ((2 * Real.pi) ^ m)).mono' hmeas ?_
  filter_upwards [ψ.coeFn_toLp 2 volume] with ξ hξ
  have hpos_pow : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ m := pow_nonneg (by positivity) m
  have hpos_bessel : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) := by positivity
  rw [hξ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hpos_pow, abs_of_nonneg hpos_bessel, mul_pow]
  have hpow : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) := by
    have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    calc ‖ξ‖ ^ m = ‖ξ‖ ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ (m : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (Nat.cast_nonneg _)
      _ = (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; ring
  calc (2 * Real.pi) ^ m * ‖ξ‖ ^ m * ‖ψ ξ‖
      ≤ (2 * Real.pi) ^ m * ((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2)) * ‖ψ ξ‖ := by gcongr
    _ = (2 * Real.pi) ^ m * (((1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2)) * ‖ψ ξ‖) := by ring

/-- Every Schwartz function `φ` belongs to `dom(momCoordTotPowOp d i m)`. -/
theorem schwartz_mem_momCoordTotPowOp_domain (d : ℕ) (i : Fin d) (m : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈ (momCoordTotPowOp d i m).domain :=
  mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ i
    (schwartz_mem_totMomPowOp_domain d (m + 1) φ)

/-- Classical differential action of `totMomPowOp d (2 * k)` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` as
`((schwartzMomSq d)^[k] φ).toLp`. -/
theorem totMomPowOp_even_schwartz_apply (d k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    totMomPowOp d (2 * k) ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k) φ⟩ =
      (((schwartzMomSq d)^[k]) φ).toLp 2 volume := by
  have hg :
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * k)).HasTemperateGrowth := by
    have h : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * k)) =
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ k := by
      ext ξ; simp [pow_mul, mul_pow]
    rw [h]
    exact ((Function.HasTemperateGrowth.const _).mul
      (Function.hasTemperateGrowth_norm_sq _)).pow k
  exact fourierConj_schwartz_toLp_eq hg φ (((schwartzMomSq d)^[k]) φ)
    (fourier_iterate_schwartzMomSq k φ) (schwartz_mem_totMomPowOp_domain d (2 * k) φ)

/-- Classical differential action of `momCoordTotPowOp d i (2 * k)` on
`𝓢(EuclideanSpace ℝ (Fin d), ℂ)` as `(schwartzMomCoord d i ((schwartzMomSq d)^[k] φ)).toLp`. -/
theorem momCoordTotPowOp_even_schwartz_apply (d : ℕ) (i : Fin d) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    momCoordTotPowOp d i (2 * k)
        ⟨φ.toLp 2 volume, schwartz_mem_momCoordTotPowOp_domain d i (2 * k) φ⟩ =
      (schwartzMomCoord d i (((schwartzMomSq d)^[k]) φ)).toLp 2 volume := by
  have hg_pow : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * ‖ξ‖) ^ (2 * k)).HasTemperateGrowth := by
    have h : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * k)) =
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) ^ k := by
      ext ξ; simp [pow_mul, mul_pow]
    rw [h]
    exact ((Function.HasTemperateGrowth.const _).mul
      (Function.hasTemperateGrowth_norm_sq _)).pow k
  have hg_i : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ i).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  have h1c : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((2 * Real.pi * ξ i : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hg_i
  have hkc : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (((2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hg_pow
  refine fourierConj_schwartz_toLp_eq
    (show (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ (2 * k)).HasTemperateGrowth from
      hg_i.mul hg_pow)
    φ (schwartzMomCoord d i (((schwartzMomSq d)^[k]) φ)) ?_
    (schwartz_mem_momCoordTotPowOp_domain d i (2 * k) φ)
  rw [fourier_schwartzMomCoord, fourier_iterate_schwartzMomSq,
    smulLeftCLM_smulLeftCLM_apply h1c hkc]
  have hmul : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((2 * Real.pi * ξ i : ℝ) : ℂ)) *
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ)) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi * ξ i) * (2 * Real.pi * ‖ξ‖) ^ (2 * k) : ℝ) : ℂ) := by ext ξ; simp
  rw [hmul]

/-- **Total-momentum square decomposition `p² = ∑_{i=1}^d p_i²` on Schwartz space**. -/
theorem totMomPowOp_two_eq_sum_momCoordOp_sq (d : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    totMomPowOp d 2 ⟨φ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d 2 φ⟩ =
      ∑ i : Fin d,
        momCoordOp d i
          ⟨momCoordOp d i ⟨φ.toLp 2 volume, schwartz_mem_momCoordOp_domain d i φ⟩, by
            rw [momCoordOp_schwartz_apply]; exact schwartz_mem_momCoordOp_domain d i _⟩ := by
  have htot := totMomPowOp_even_schwartz_apply d 1 φ
  simp only [Function.iterate_one, schwartzMomSq_apply] at htot
  rw [htot, ← toLpCLM_apply (𝕜 := ℂ), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (⟨momCoordOp d i ⟨φ.toLp 2 volume, schwartz_mem_momCoordOp_domain d i φ⟩,
      by rw [momCoordOp_schwartz_apply]; exact schwartz_mem_momCoordOp_domain d i _⟩ :
      (momCoordOp d i).domain) =
      ⟨(schwartzMomCoord d i φ).toLp 2 volume, schwartz_mem_momCoordOp_domain d i _⟩ :=
    Subtype.ext (momCoordOp_schwartz_apply d i φ)
  rw [hsub, momCoordOp_schwartz_apply, toLpCLM_apply]

lemma schwartz_commutator_posOp_momCoord (d : ℕ) (i j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) (schwartzMomCoord d j φ) -
      schwartzMomCoord d j (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) φ) =
      (if i = j then Complex.I else 0) • φ := by
  have hproj : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  rw [schwartzMomCoord_apply, schwartzMomCoord_apply,
    ContinuousLinearMap.map_smul (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))),
    SchwartzMap.lineDerivOp_smulLeftCLM hproj φ (euclBasisVec d j)]
  have hfderiv : (fun x : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i : ℂ)) x (euclBasisVec d j)) =
      fun _ : EuclideanSpace ℝ (Fin d) ↦ ((if i = j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    ext x
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    change fderiv ℝ L x (euclBasisVec d j) = _
    rw [L.fderiv]
    change Complex.ofReal ((euclBasisVec d j) i) = _
    congr 1
    rw [← inner_euclBasisVec (euclBasisVec d j) i, real_inner_comm]
    unfold euclBasisVec
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hfderiv, smulLeftCLM_const, smul_apply, ContinuousLinearMap.id_apply,
    smul_add, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub]
  by_cases hij : i = j <;> simp [hij]

lemma schwartz_commutator_posOp_momSq {d : ℕ} (i : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) (schwartzMomSq d φ) -
      schwartzMomSq d (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) φ) =
      (2 * Complex.I) • schwartzMomCoord d i φ := by
  set Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
  rw [schwartzMomSq_apply, map_sum, schwartzMomSq_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin d,
      Xi (schwartzMomCoord d j (schwartzMomCoord d j φ)) -
        schwartzMomCoord d j (schwartzMomCoord d j (Xi φ)) =
      (if i = j then (2 * Complex.I) • schwartzMomCoord d i φ else 0) := fun j ↦ by
    have h1 := schwartz_commutator_posOp_momCoord d i j (schwartzMomCoord d j φ)
    have h2 := congrArg (schwartzMomCoord d j) (schwartz_commutator_posOp_momCoord d i j φ)
    rw [map_sub, map_smul] at h2
    have hsum : Xi (schwartzMomCoord d j (schwartzMomCoord d j φ)) -
        schwartzMomCoord d j (schwartzMomCoord d j (Xi φ)) =
        (if i = j then Complex.I else 0) • schwartzMomCoord d j φ +
          (if i = j then Complex.I else 0) • schwartzMomCoord d j φ := by
      calc Xi (schwartzMomCoord d j (schwartzMomCoord d j φ)) -
              schwartzMomCoord d j (schwartzMomCoord d j (Xi φ))
          = (Xi (schwartzMomCoord d j (schwartzMomCoord d j φ)) -
              schwartzMomCoord d j (Xi (schwartzMomCoord d j φ))) +
            (schwartzMomCoord d j (Xi (schwartzMomCoord d j φ)) -
              schwartzMomCoord d j (schwartzMomCoord d j (Xi φ))) := by abel
        _ = _ := by rw [h1, h2]
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [← add_smul, two_mul]
    · simp [hij]
  simp_rw [hterm]
  simp

lemma schwartz_commutator_posOp_iterate_momSq {d : ℕ} (i : Fin d) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) (((schwartzMomSq d)^[k]) φ) -
      ((schwartzMomSq d)^[k]) (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) φ) =
      (((2 * k : ℕ) : ℂ) * Complex.I) •
        schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ) := by
  set Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using schwartz_commutator_posOp_momSq i φ
    | succ k =>
      have h1 := schwartz_commutator_posOp_momSq i (((schwartzMomSq d)^[k + 1]) φ)
      have h2 := congrArg (schwartzMomSq d) ih
      rw [map_sub, map_smul, ← schwartzMomCoord_schwartzMomSq_comm,
        ← Function.iterate_succ_apply' (schwartzMomSq d)] at h2
      simp only [Nat.add_sub_cancel] at h2 ⊢
      calc Xi (((schwartzMomSq d)^[k + 1 + 1]) φ) - ((schwartzMomSq d)^[k + 1 + 1]) (Xi φ)
          = Xi (schwartzMomSq d (((schwartzMomSq d)^[k + 1]) φ)) -
              schwartzMomSq d (((schwartzMomSq d)^[k + 1]) (Xi φ)) := by
              rw [Function.iterate_succ_apply' (schwartzMomSq d) (k + 1) φ,
                Function.iterate_succ_apply' (schwartzMomSq d) (k + 1) (Xi φ)]
        _ = (Xi (schwartzMomSq d (((schwartzMomSq d)^[k + 1]) φ)) -
              schwartzMomSq d (Xi (((schwartzMomSq d)^[k + 1]) φ))) +
            (schwartzMomSq d (Xi (((schwartzMomSq d)^[k + 1]) φ)) -
              ((schwartzMomSq d)^[(k + 1).succ]) (Xi φ)) := by
              rw [Function.iterate_succ_apply' (schwartzMomSq d) (k + 1) (Xi φ)]; abel
        _ = (2 * Complex.I) • schwartzMomCoord d i (((schwartzMomSq d)^[k + 1]) φ) +
              (((2 * (k + 1) : ℕ) : ℂ) * Complex.I) •
                schwartzMomCoord d i (((schwartzMomSq d)^[k + 1]) φ) := by
            rw [h1, h2, ← Function.iterate_succ_apply' (schwartzMomSq d) k φ]
        _ = (((2 * (k + 1 + 1) : ℕ) : ℂ) * Complex.I) •
              schwartzMomCoord d i (((schwartzMomSq d)^[k + 1]) φ) := by
            rw [← add_smul]; congr 1; push_cast; ring

lemma schwartz_commutator_posOp_momCoord_iterate_momSq {d : ℕ} (i j : Fin d) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let Xi := smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
    Xi (schwartzMomCoord d j (((schwartzMomSq d)^[k]) φ)) -
      schwartzMomCoord d j (((schwartzMomSq d)^[k]) (Xi φ)) =
      (if i = j then Complex.I • ((schwartzMomSq d)^[k]) φ else 0) +
        (((2 * k : ℕ) : ℂ) * Complex.I) •
          schwartzMomCoord d j (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ)) := by
  intro Xi
  have h1 := schwartz_commutator_posOp_momCoord d i j (((schwartzMomSq d)^[k]) φ)
  have h2 := congrArg (schwartzMomCoord d j) (schwartz_commutator_posOp_iterate_momSq i k φ)
  rw [map_sub, map_smul] at h2
  calc Xi (schwartzMomCoord d j (((schwartzMomSq d)^[k]) φ)) -
          schwartzMomCoord d j (((schwartzMomSq d)^[k]) (Xi φ))
      = (Xi (schwartzMomCoord d j (((schwartzMomSq d)^[k]) φ)) -
          schwartzMomCoord d j (Xi (((schwartzMomSq d)^[k]) φ))) +
        (schwartzMomCoord d j (Xi (((schwartzMomSq d)^[k]) φ)) -
          schwartzMomCoord d j (((schwartzMomSq d)^[k]) (Xi φ))) := by abel
    _ = (if i = j then Complex.I else 0) • ((schwartzMomSq d)^[k]) φ +
          (((2 * k : ℕ) : ℂ) * Complex.I) •
            schwartzMomCoord d j (schwartzMomCoord d i (((schwartzMomSq d)^[k - 1]) φ)) := by
        rw [h1, h2]
    _ = _ := by
        congr 1; by_cases hij : i = j <;> simp [hij]

/-- **Multi-dimensional canonical commutation relation `[x_i, p_j] = i δ_{ij}` on Schwartz
space**. -/
theorem commutator_posOp_momCoordOp_schwartz (d : ℕ) (i j : Fin d)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let pjφ := momCoordOp d j ⟨φ.toLp 2 volume, schwartz_mem_momCoordOp_domain d j φ⟩
    let xiφ := posOp d i ⟨φ.toLp 2 volume, schwartz_mem_posOp_domain d i φ⟩
    have hpjφ : pjφ ∈ (posOp d i).domain := by
      dsimp only [pjφ]; rw [momCoordOp_schwartz_apply]; exact schwartz_mem_posOp_domain d i _
    have hxiφ : xiφ ∈ (momCoordOp d j).domain := by
      dsimp only [xiφ]; rw [posOp_schwartz_apply]; exact schwartz_mem_momCoordOp_domain d j _
    posOp d i ⟨pjφ, hpjφ⟩ - momCoordOp d j ⟨xiφ, hxiφ⟩ =
      (if i = j then Complex.I else 0) • φ.toLp 2 volume := by
  intro pjφ xiφ hpjφ hxiφ
  have h1 : posOp d i ⟨pjφ, hpjφ⟩ =
      (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ))
        (schwartzMomCoord d j φ)).toLp 2 volume := by
    have hsub : (⟨pjφ, hpjφ⟩ : (posOp d i).domain) =
        ⟨(schwartzMomCoord d j φ).toLp 2 volume, schwartz_mem_posOp_domain d i _⟩ :=
      Subtype.ext (momCoordOp_schwartz_apply d j φ)
    rw [hsub, posOp_schwartz_apply]
  have h2 : momCoordOp d j ⟨xiφ, hxiφ⟩ =
      (schwartzMomCoord d j
        (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) φ)).toLp 2 volume := by
    have hsub : (⟨xiφ, hxiφ⟩ : (momCoordOp d j).domain) =
        ⟨(smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i : ℂ)) φ).toLp 2 volume,
          schwartz_mem_momCoordOp_domain d j _⟩ :=
      Subtype.ext (posOp_schwartz_apply d i φ)
    rw [hsub, momCoordOp_schwartz_apply]
  rw [h1, h2, ← toLpCLM_apply (𝕜 := ℂ), ← toLpCLM_apply (𝕜 := ℂ), ← map_sub,
    schwartz_commutator_posOp_momCoord d i j φ, map_smul, toLpCLM_apply]

end MultiDimOperators

/-! ### 3. Bounded Spatial Multipliers -/

section BoundedMultiplier

lemma memLp_l2BoundedRealMul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (u : Lp ℂ 2 μ) :
    MemLp (fun x ↦ (f x : ℂ) * u x) 2 μ := by
  let B : ℝ := max b 0
  have hbd : ∀ x : X, |f x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (ha.trans (hfa x))]; exact (hfb x).trans (le_max_left b 0)
  refine ((Lp.memLp u).norm.const_mul B).mono'
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable hf_meas).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

/-- Bounded multiplication operator `u ↦ f · u` on `Lp ℂ 2 μ` associated with a measurable real
spatial profile satisfying `0 ≤ a ≤ f(x) ≤ b` everywhere. -/
def l2BoundedRealMul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let B : ℝ := max b 0
  have hB : 0 ≤ B := le_max_right b 0
  have hbd : ∀ x : X, |f x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (ha.trans (hfa x))]; exact (hfb x).trans (le_max_left b 0)
  let hmem := memLp_l2BoundedRealMul μ f hf_meas ha hfa hfb
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp (fun x ↦ (f x : ℂ) * u x)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(hmem (u + v)).coeFn_toLp, (hmem u).coeFn_toLp, (hmem v).coeFn_toLp,
          Lp.coeFn_add (hmem u |>.toLp _) (hmem v |>.toLp _), Lp.coeFn_add u v] with
          x h0 h1 h2 h3 h4
        rw [h0, h3, Pi.add_apply, h1, h2, h4, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • u)).coeFn_toLp, (hmem u).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp _), Lp.coeFn_smul c u] with x h0 h1 h2 h3
        rw [RingHom.id_apply, h0, h2, Pi.smul_apply, smul_eq_mul, h1, h3, Pi.smul_apply,
          smul_eq_mul]
        ring }
    B fun u ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      have hle_ae : ∀ᵐ x ∂μ, ‖(f x : ℂ) * u x‖ ≤ ‖(B : ℂ) * u x‖ := Eventually.of_forall fun x ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
      have hel : eLpNorm (((hmem u).toLp (fun x ↦ (f x : ℂ) * u x) : X → ℂ)) 2 μ ≤
          ENNReal.ofReal B * eLpNorm (u : X → ℂ) 2 μ := by
        calc eLpNorm (((hmem u).toLp (fun x ↦ (f x : ℂ) * u x) : X → ℂ)) 2 μ
            = eLpNorm (fun x ↦ (f x : ℂ) * u x) 2 μ := eLpNorm_congr_ae (hmem u).coeFn_toLp
          _ ≤ eLpNorm (fun x ↦ (B : ℂ) * u x) 2 μ := eLpNorm_mono_ae
              ((Complex.continuous_ofReal.measurable.comp_aemeasurable
                hf_meas).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) hle_ae
          _ = ENNReal.ofReal B * eLpNorm (u : X → ℂ) 2 μ := by
              rw [show (fun x ↦ (B : ℂ) * u x) = (B : ℂ) • (u : X → ℂ) from rfl,
                eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hB]
      calc (eLpNorm (((hmem u).toLp (fun x ↦ (f x : ℂ) * u x) : X → ℂ)) 2 μ).toReal
          ≤ (ENNReal.ofReal B * eLpNorm (u : X → ℂ) 2 μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hel
        _ = B * (eLpNorm (u : X → ℂ) 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

/-- Almost-everywhere evaluation of `l2BoundedRealMul`. -/
theorem coeFn_l2BoundedRealMul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (u : Lp ℂ 2 μ) :
    (l2BoundedRealMul μ f hf_meas ha hfa hfb u : X → ℂ) =ᵐ[μ]
      fun x ↦ (f x : ℂ) * (u : X → ℂ) x :=
  (memLp_l2BoundedRealMul μ f hf_meas ha hfa hfb u).coeFn_toLp

/-- `l2BoundedRealMul` is a bounded self-adjoint operator on `Lp ℂ 2 μ`. -/
theorem isSelfAdjoint_l2BoundedRealMul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    IsSelfAdjoint (l2BoundedRealMul μ f hf_meas ha hfa hfb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_l2BoundedRealMul μ f hf_meas ha hfa hfb u,
    coeFn_l2BoundedRealMul μ f hf_meas ha hfa hfb v] with x hfu hfv
  change ⟪(l2BoundedRealMul μ f hf_meas ha hfa hfb u : X → ℂ) x, (v : X → ℂ) x⟫_ℂ =
    ⟪(u : X → ℂ) x, (l2BoundedRealMul μ f hf_meas ha hfa hfb v : X → ℂ) x⟫_ℂ
  rw [hfu, hfv, RCLike.inner_apply, RCLike.inner_apply]
  simp [Complex.conj_ofReal, mul_assoc, mul_left_comm]

/-- Inner product `<u, f u>` is real (has zero imaginary part). -/
theorem im_inner_l2BoundedRealMul_self {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (u : Lp ℂ 2 μ) :
    (⟪u, l2BoundedRealMul μ f hf_meas ha hfa hfb u⟫_ℂ).im = 0 := by
  have hsa := isSelfAdjoint_l2BoundedRealMul μ f hf_meas ha hfa hfb
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsa
  exact Complex.conj_eq_iff_im.mp (inner_conj_symm _ _ |>.trans (hsa u u))

/-- Real part of `<u, f u>` as a Lebesgue integral `∫ x, f(x) ‖u(x)‖² dμ`. -/
theorem re_inner_l2BoundedRealMul_self {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (u : Lp ℂ 2 μ) :
    (⟪u, l2BoundedRealMul μ f hf_meas ha hfa hfb u⟫_ℂ).re =
      ∫ x, f x * ‖(u : X → ℂ) x‖ ^ 2 ∂μ := by
  set F := l2BoundedRealMul μ f hf_meas ha hfa hfb
  have hint_c : Integrable (fun x ↦ ⟪(u : X → ℂ) x, (F u : X → ℂ) x⟫_ℂ) μ :=
    L2.integrable_inner u (F u)
  rw [L2.inner_def]
  have hre : (∫ x, ⟪(u : X → ℂ) x, (F u : X → ℂ) x⟫_ℂ ∂μ).re =
      ∫ x, (⟪(u : X → ℂ) x, (F u : X → ℂ) x⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint_c).symm
  rw [hre]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_l2BoundedRealMul μ f hf_meas ha hfa hfb u] with x hfu
  rw [hfu, show (f x : ℂ) * (u : X → ℂ) x = (f x : ℂ) • (u : X → ℂ) x from rfl,
    inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change f x * ((‖(u : X → ℂ) x‖ : ℂ) ^ 2).re = f x * ‖(u : X → ℂ) x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Two-sided quadratic form sandwich** `a ‖u‖² ≤ Re ⟪u, f u⟫ ≤ b ‖u‖²` for
`l2BoundedRealMul`. -/
theorem re_inner_l2BoundedRealMul_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf_meas : AEMeasurable f μ)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (u : Lp ℂ 2 μ) :
    a * ‖u‖ ^ 2 ≤ (⟪u, l2BoundedRealMul μ f hf_meas ha hfa hfb u⟫_ℂ).re ∧
      (⟪u, l2BoundedRealMul μ f hf_meas ha hfa hfb u⟫_ℂ).re ≤ b * ‖u‖ ^ 2 := by
  set F := l2BoundedRealMul μ f hf_meas ha hfa hfb
  have hsq : Integrable (fun x ↦ ‖(u : X → ℂ) x‖ ^ 2) μ := (Lp.memLp u).norm.integrable_sq
  have hf_int : Integrable (fun x ↦ f x * ‖(u : X → ℂ) x‖ ^ 2) μ := by
    have hre_int : Integrable (fun x ↦ (⟪(u : X → ℂ) x, (F u : X → ℂ) x⟫_ℂ).re) μ :=
      Complex.reCLM.integrable_comp (L2.integrable_inner u (F u))
    refine hre_int.congr ?_
    filter_upwards [coeFn_l2BoundedRealMul μ f hf_meas ha hfa hfb u] with x hfu
    rw [hfu, show (f x : ℂ) * (u : X → ℂ) x = (f x : ℂ) • (u : X → ℂ) x from rfl,
      inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change f x * ((‖(u : X → ℂ) x‖ : ℂ) ^ 2).re = f x * ‖(u : X → ℂ) x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [re_inner_l2BoundedRealMul_self, norm_sq_lp_eq_integral, ← integral_const_mul,
    ← integral_const_mul]
  exact ⟨integral_mono (hsq.const_mul a) hf_int fun x ↦
      mul_le_mul_of_nonneg_right (hfa x) (sq_nonneg _),
    integral_mono hf_int (hsq.const_mul b) fun x ↦
      mul_le_mul_of_nonneg_right (hfb x) (sq_nonneg _)⟩

/-- Action of `l2BoundedRealMul` on a Schwartz function when `f` has temperate growth. -/
theorem l2BoundedRealMul_schwartz_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf_temp : f.HasTemperateGrowth)
    {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (φ : 𝓢(E, ℂ)) :
    l2BoundedRealMul volume f hf_temp.1.continuous.measurable.aemeasurable ha hfa hfb
        (φ.toLp 2 volume) =
      (smulLeftCLM ℂ (fun x : E ↦ (f x : ℂ)) φ).toLp 2 volume := by
  have hfc : (fun x : E ↦ (f x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hf_temp
  apply Lp.ext
  filter_upwards [coeFn_l2BoundedRealMul volume f
      hf_temp.1.continuous.measurable.aemeasurable ha hfa hfb (φ.toLp 2 volume),
    φ.coeFn_toLp 2 volume,
    (smulLeftCLM ℂ (fun x : E ↦ (f x : ℂ)) φ).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply hfc, smul_eq_mul]

end BoundedMultiplier

end Papers.arxiv_2310_02856

end
