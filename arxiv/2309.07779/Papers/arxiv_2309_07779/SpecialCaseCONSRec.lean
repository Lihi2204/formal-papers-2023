module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07779.StochasticStep
public import PaperLib.Analysis.Spectral.CompactPositiveScale
public import PaperLib.Analysis.Spectral.HilbertScale

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import all Papers.arxiv_2309_07779.Defs

/-!
# Special Case of CONS Measurements: Operator Identification and Coordinatewise Recursions

This module develops the complete orthonormal system (CONS) specialization in Section 4.4 of
`arXiv:2309.07779v5` (*Convergence analysis of online algorithms for
vector-valued kernel regression*, Michael Griebel & Peter Oswald), providing:

1. **CONS feature map and spectral scale equivalence**: `consFeatureMap b` on `Ω = ℕ`, `Y = ℝ`,
   boundedness (`Λ = 1`), weak measurability, adjoint `b.repr · i`, injectivity of `evalFeature`,
   diagonal action and compactness of `covOp`, strict-positivity injectivity criterion, and
   equivalence with `HilbertBasis.MemHilbertScale` and `hilbertScaleNorm`.
2. **Joint `(i_k, ε_k)` sampling process**: `consSamples`, measurability, `iIndepFun`, constant
   joint law `μ`, `hy2`, covariance identification, `P_ρ u = E(R_ω y)`, and noise variance `σ^2`.
3. **Coordinatewise recursions and Tonelli identity**: `prodPi` (line 1171), `sumProdPi`,
   exact coordinatewise first-moment formula `integral_coord_onlineErr_eq`, upper bound
   `integral_coord_onlineErr_sq_le`, uniform variance-splitting lower bound
   `integral_coord_onlineErr_sq_ge`, and `integral_spectralScaleNorm_sq_eq_tsum`.

Analytic upper and lower bounds on `prodPi` and `sumProdPi` are in `SpecialCaseCONSBounds.lean`.

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 1084–1180 (`\label{sec43}`,
and lines 1089, 1171).

## Formalization notes

None for the CONS operator identification and coordinatewise recursions in this module.
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace lp

private lemma measureReal_singleton_le_one (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (i : ℕ) :
    ρ.real {i} ≤ 1 := by
  calc ρ.real {i} ≤ ρ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [measureReal_def]

section CONSFeatureMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Feature map `R_i y := y • b i` on `Ω = ℕ` and `Y = ℝ` associated with a Hilbert basis `b`. -/
noncomputable def consFeatureMap (b : HilbertBasis ℕ ℝ V) (i : ℕ) : ℝ →L[ℝ] V :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (b i)

@[simp]
theorem consFeatureMap_apply (b : HilbertBasis ℕ ℝ V) (i : ℕ) (y : ℝ) :
    consFeatureMap b i y = y • b i := by
  rw [consFeatureMap, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]

/-- Uniform feature boundedness `IsBoundedFeature (consFeatureMap b) 1`. -/
theorem isBoundedFeature_consFeatureMap (b : HilbertBasis ℕ ℝ V) :
    IsBoundedFeature (consFeatureMap b) 1 := fun i ↦ by
  have hnorm : ‖consFeatureMap b i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [consFeatureMap_apply, norm_smul, b.orthonormal.1 i, mul_one, one_mul]
  simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Weak Borel measurability of `consFeatureMap b` on the discrete measurable space `ℕ`. -/
theorem isWeaklyMeasurableFeature_consFeatureMap (b : HilbertBasis ℕ ℝ V) :
    IsWeaklyMeasurableFeature (consFeatureMap b) :=
  fun y v ↦ measurable_of_countable fun i ↦ ⟪consFeatureMap b i y, v⟫

section Complete

variable [CompleteSpace V]

@[simp]
theorem consFeatureMap_adjoint (b : HilbertBasis ℕ ℝ V) (i : ℕ) (v : V) :
    (consFeatureMap b i).adjoint v = b.repr v i := by
  have h1 : (consFeatureMap b i).adjoint v = ⟪(1 : ℝ), (consFeatureMap b i).adjoint v⟫ := by
    simp [RCLike.inner_apply]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, consFeatureMap_apply, one_smul,
    ← b.repr_apply_apply]

/-- Feature evaluation `v ↦ (i ↦ R_i^* v)` is injective for any Hilbert basis `b`. -/
theorem evalFeature_consFeatureMap_injective (b : HilbertBasis ℕ ℝ V) :
    Function.Injective (evalFeature (consFeatureMap b)) := by
  intro u v huv; apply b.repr.injective; ext i
  simpa only [evalFeature_apply, consFeatureMap_adjoint] using congrFun huv i

variable [SeparableSpace V]

private lemma isSymmetric_covOp_consFeatureMap (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) :
    ((covOp (consFeatureMap b) ρ hmeas hbdd : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (isPositive_covOp (consFeatureMap b) ρ hmeas hbdd)).isSelfAdjoint

/-- Covariance operator action on basis vectors: `P_ρ (b i) = ρ.real {i} • b i`. -/
theorem covOp_consFeatureMap_basis (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) (i : ℕ) :
    covOp (consFeatureMap b) ρ hmeas hbdd (b i) = ρ.real {i} • b i := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_covOp]
  have hpt : (fun j : ℕ ↦ ⟪(consFeatureMap b j).adjoint (b i),
      (consFeatureMap b j).adjoint w⟫) = Set.indicator {i} (fun _ ↦ b.repr w i) := by
    funext j
    simp only [consFeatureMap_adjoint, RCLike.inner_apply, conj_trivial, Set.indicator_apply,
      Set.mem_singleton_iff]
    by_cases hij : j = i
    · subst hij; simp [b.repr_self, lp.single_apply]
    · simp [b.repr_self, lp.single_apply, hij]
  rw [hpt, integral_indicator_const (b.repr w i) (measurableSet_singleton i), smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real, ← b.repr_apply_apply]

/-- Coordinatewise action of `covOp (consFeatureMap b) ρ`:
`(b.repr (P_ρ v)) i = ρ.real {i} * b.repr v i`. -/
theorem repr_covOp_consFeatureMap (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) (v : V) (i : ℕ) :
    b.repr (covOp (consFeatureMap b) ρ hmeas hbdd v) i = ρ.real {i} * b.repr v i := by
  have hinner : ⟪b i, covOp (consFeatureMap b) ρ hmeas hbdd v⟫ =
      ⟪covOp (consFeatureMap b) ρ hmeas hbdd (b i), v⟫ :=
    (isSymmetric_covOp_consFeatureMap b ρ hmeas hbdd (b i) v).symm
  rw [b.repr_apply_apply, hinner, covOp_consFeatureMap_basis b ρ hmeas hbdd i, inner_smul_left,
    RCLike.conj_to_real, ← b.repr_apply_apply]

/-- Compactness of `covOp (consFeatureMap b) ρ` for any finite measure `ρ` on `ℕ`. -/
theorem isCompactOperator_covOp_consFeatureMap (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) :
    IsCompactOperator (covOp (consFeatureMap b) ρ hmeas hbdd) := by
  have hd_bdd : ∀ i : ℕ, ‖ρ.real {i}‖ ≤ ρ.real Set.univ := fun i ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)
  let d : ℓ^∞(ℕ, ℝ) :=
    ⟨fun i ↦ ρ.real {i}, memℓp_infty ⟨ρ.real Set.univ, by rintro _ ⟨i, rfl⟩; exact hd_bdd i⟩⟩
  have hsum : Summable (fun i : ℕ ↦ ρ.real {i}) :=
    summable_of_sum_range_le (c := ρ.real Set.univ) (fun _ ↦ measureReal_nonneg) fun n ↦
      calc ∑ i ∈ Finset.range n, ρ.real {i} = ρ.real (Finset.range n : Set ℕ) := by simp
        _ ≤ ρ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have hd : Tendsto (fun i : ℕ ↦ ‖d i‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa [d, Real.norm_of_nonneg measureReal_nonneg] using hsum.tendsto_atTop_zero
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) d) :=
    lp.isCompactOperator_diagonalCLM (p := 2) d hd
  have hcomp_eq : covOp (consFeatureMap b) ρ hmeas hbdd =
      b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
        lp.diagonalCLM (p := 2) d ∘L b.repr.toLinearIsometry.toContinuousLinearMap := by
    ext v; apply b.repr.injective; ext i
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
      lp.diagonalCLM_apply]
    exact repr_covOp_consFeatureMap b ρ hmeas hbdd v i
  rw [hcomp_eq]
  change IsCompactOperator
    ((b.repr.symm.toLinearIsometry.toContinuousLinearMap : lp (fun _ ↦ ℝ) 2 →L[ℝ] V) ∘
      ((lp.diagonalCLM (p := 2) d : lp (fun _ ↦ ℝ) 2 →L[ℝ] lp (fun _ ↦ ℝ) 2) ∘
        (b.repr.toLinearIsometry.toContinuousLinearMap : V →L[ℝ] lp (fun _ ↦ ℝ) 2)))
  exact (hdiag.comp_clm _).clm_comp _

/-- Injectivity of `covOp (consFeatureMap b) ρ` is equivalent to `∀ i, 0 < ρ.real {i}`. -/
theorem injective_covOp_consFeatureMap_iff (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) :
    Function.Injective (covOp (consFeatureMap b) ρ hmeas hbdd) ↔ ∀ i : ℕ, 0 < ρ.real {i} := by
  constructor
  · intro hinj i
    have hne0 : covOp (consFeatureMap b) ρ hmeas hbdd (b i) ≠ 0 := fun hz ↦ by
      have hbi : b i = 0 := hinj (hz.trans (map_zero _).symm)
      have hn : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [hbi, norm_zero] at hn; norm_num at hn
    rw [covOp_consFeatureMap_basis] at hne0
    exact lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hne0 (by simp [← h0])
  · intro hpos u v huv; apply b.repr.injective; ext i
    have h1 := repr_covOp_consFeatureMap b ρ hmeas hbdd u i
    have h2 := repr_covOp_consFeatureMap b ρ hmeas hbdd v i
    rw [huv] at h1; exact mul_left_cancel₀ (hpos i).ne' (h1.symm.trans h2)

/-- Membership in `V_{P_ρ}^s` coincides with `b.MemHilbertScale (ρ.real {i})⁻¹ (s / 2)`. -/
theorem memSpectralScale_consFeatureMap_iff (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    (s : ℝ) (u : V) :
    (covOp (consFeatureMap b) ρ hmeas hbdd).MemSpectralScale s u ↔
      b.MemHilbertScale (fun i ↦ (ρ.real {i})⁻¹) (s / 2) u :=
  ContinuousLinearMap.memSpectralScale_iff_memHilbertScale
    (isSymmetric_covOp_consFeatureMap b ρ hmeas hbdd) b hρ
    (covOp_consFeatureMap_basis b ρ hmeas hbdd) s u

/-- Equality of the spectral scale norm `‖u‖_{V_{P_ρ}^s}` and `b.hilbertScaleNorm`. -/
theorem spectralScaleNorm_consFeatureMap_eq (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    (s : ℝ) (u : V) :
    (covOp (consFeatureMap b) ρ hmeas hbdd).spectralScaleNorm s u =
      b.hilbertScaleNorm (fun i ↦ (ρ.real {i})⁻¹) (s / 2) u :=
  ContinuousLinearMap.spectralScaleNorm_eq_hilbertScaleNorm
    (isSymmetric_covOp_consFeatureMap b ρ hmeas hbdd) b hρ
    (covOp_consFeatureMap_basis b ρ hmeas hbdd) s u

/-- Coordinate series formula for `‖u‖_{V_{P_ρ}^s}^2`. -/
theorem spectralScaleNorm_consFeatureMap_sq_eq_tsum (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    (s : ℝ) (u : V) :
    ((covOp (consFeatureMap b) ρ hmeas hbdd).spectralScaleNorm s u) ^ 2 =
      ∑' i : ℕ, (ρ.real {i}) ^ (-s) * (b.repr u i) ^ 2 :=
  ContinuousLinearMap.spectralScaleNorm_sq_eq_tsum_rpow
    (isSymmetric_covOp_consFeatureMap b ρ hmeas hbdd) b hρ
    (covOp_consFeatureMap_basis b ρ hmeas hbdd) s u

/-- For `sBar ≤ 0` and probability measure `ρ`, `‖v‖_{V_{P_ρ}^{sBar}}^2 ≤ ‖v‖^2`. -/
theorem spectralScaleNorm_consFeatureMap_sq_le_norm_sq (b : HilbertBasis ℕ ℝ V) (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    {sBar : ℝ} (hsBar : sBar ≤ 0) (v : V) :
    ((covOp (consFeatureMap b) ρ hmeas hbdd).spectralScaleNorm sBar v) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [spectralScaleNorm_consFeatureMap_sq_eq_tsum b ρ hmeas hbdd hρ sBar v]
  have hsum_v : Summable fun i : ℕ ↦ (b.repr v i) ^ 2 := by
    simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.summable_norm_sq_inner v
  have htsum_v : ∑' i : ℕ, (b.repr v i) ^ 2 = ‖v‖ ^ 2 := by
    simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using b.tsum_norm_sq_inner v
  have hterm : ∀ i : ℕ, (ρ.real {i}) ^ (-sBar) * (b.repr v i) ^ 2 ≤ (b.repr v i) ^ 2 := fun i ↦ by
    have hpow := Real.rpow_le_one (measureReal_nonneg (μ := ρ) (s := {i}))
      (measureReal_singleton_le_one ρ i) (neg_nonneg.mpr hsBar)
    simpa using mul_le_mul_of_nonneg_right hpow (sq_nonneg (b.repr v i))
  have hsum_s : Summable fun i : ℕ ↦ (ρ.real {i}) ^ (-sBar) * (b.repr v i) ^ 2 :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (sq_nonneg _)) hterm hsum_v
  exact (hsum_s.tsum_le_tsum hterm hsum_v).trans_eq htsum_v

end Complete

end CONSFeatureMap

section CONSProcessModel

variable {V Ω₀ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Sample pair `(i_k, y_k)` with `y_k = (u, b_{i_k}) + ε_k` (line 1089). -/
noncomputable def consSamples (b : HilbertBasis ℕ ℝ V) (u : V)
    (samplesIdx : ℕ → Ω₀ → ℕ) (samplesNoise : ℕ → Ω₀ → ℝ) (k : ℕ) (ω₀ : Ω₀) : ℕ × ℝ :=
  (samplesIdx k ω₀, b.repr u (samplesIdx k ω₀) + samplesNoise k ω₀)

omit [CompleteSpace V] in
@[simp]
theorem consSamples_apply (b : HilbertBasis ℕ ℝ V) (u : V)
    (samplesIdx : ℕ → Ω₀ → ℕ) (samplesNoise : ℕ → Ω₀ → ℝ) (k : ℕ) (ω₀ : Ω₀) :
    consSamples b u samplesIdx samplesNoise k ω₀ =
      (samplesIdx k ω₀, b.repr u (samplesIdx k ω₀) + samplesNoise k ω₀) := by
  rw [consSamples]

variable [MeasurableSpace Ω₀]

omit [CompleteSpace V] in
/-- Measurability of the joint CONS sample pair `consSamples b u samplesIdx samplesNoise k`. -/
theorem measurable_consSamples (b : HilbertBasis ℕ ℝ V) (u : V)
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k)) (k : ℕ) :
    Measurable (consSamples b u samplesIdx samplesNoise k) := by
  change Measurable (fun ω₀ ↦ (samplesIdx k ω₀, b.repr u (samplesIdx k ω₀) + samplesNoise k ω₀))
  exact (hidx_meas k).prodMk (((measurable_of_countable _).comp (hidx_meas k)).add (hnoise_meas k))

omit [CompleteSpace V] in
/-- Mutual independence of the sample pairs `consSamples b u samplesIdx samplesNoise`. -/
theorem iIndepFun_consSamples (b : HilbertBasis ℕ ℝ V) (u : V) {P : Measure Ω₀}
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P) :
    iIndepFun (consSamples b u samplesIdx samplesNoise) P := by
  let g : ℕ × ℝ → ℕ × ℝ := fun p ↦ (p.1, b.repr u p.1 + p.2)
  have hg : Measurable g :=
    measurable_fst.prodMk (((measurable_of_countable _).comp measurable_fst).add measurable_snd)
  exact iIndepFun.comp hpair_indep (fun _ ↦ g) (fun _ ↦ hg)

omit [CompleteSpace V] in
/-- Every step `k` of `consSamples` has the same joint law `P.map (consSamples ... 0)`. -/
theorem hasLaw_consSamples (b : HilbertBasis ℕ ℝ V) (u : V) {P : Measure Ω₀}
    [IsFiniteMeasure P] {ρ : Measure ℕ}
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_map : ∀ k, P.map (samplesNoise k) = P.map (samplesNoise 0))
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (k : ℕ) :
    HasLaw (consSamples b u samplesIdx samplesNoise k)
      (P.map (consSamples b u samplesIdx samplesNoise 0)) P := by
  let g : ℕ × ℝ → ℕ × ℝ := fun p ↦ (p.1, b.repr u p.1 + p.2)
  have hg : Measurable g :=
    measurable_fst.prodMk (((measurable_of_countable _).comp measurable_fst).add measurable_snd)
  have hlaw_pair : ∀ m, HasLaw (fun ω₀ ↦ (samplesIdx m ω₀, samplesNoise m ω₀))
      (ρ.prod (P.map (samplesNoise 0))) P := fun m ↦
    (indepFun_iff_hasLaw_prodMk_prod (hidx_law m)
      ⟨(hnoise_meas m).aemeasurable, hnoise_map m⟩).mp (hidx_noise_indep m)
  refine ⟨(measurable_consSamples b u hidx_meas hnoise_meas k).aemeasurable, ?_⟩
  change P.map (g ∘ fun ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) =
    P.map (g ∘ fun ω₀ ↦ (samplesIdx 0 ω₀, samplesNoise 0 ω₀))
  rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      ((hidx_meas k).prodMk (hnoise_meas k)).aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
      ((hidx_meas 0).prodMk (hnoise_meas 0)).aemeasurable,
    (hlaw_pair k).map_eq, (hlaw_pair 0).map_eq]

omit [CompleteSpace V] in
/-- First marginal of the induced joint law `P.map (consSamples ... 0)` equals `ρ`. -/
theorem fst_map_consSamples (b : HilbertBasis ℕ ℝ V) (u : V) {P : Measure Ω₀}
    {ρ : Measure ℕ} {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : Measurable (samplesIdx 0)) (hidx_law : HasLaw (samplesIdx 0) ρ P)
    (hnoise_meas : Measurable (samplesNoise 0)) :
    (P.map (consSamples b u samplesIdx samplesNoise 0)).fst = ρ := by
  have hmeas0 : Measurable (consSamples b u samplesIdx samplesNoise 0) :=
    measurable_consSamples b u (fun _ ↦ hidx_meas) (fun _ ↦ hnoise_meas) 0
  change (P.map (consSamples b u samplesIdx samplesNoise 0)).map Prod.fst = ρ
  rw [Measure.map_map measurable_fst hmeas0]
  have hcomp : Prod.fst ∘ consSamples b u samplesIdx samplesNoise 0 = samplesIdx 0 := rfl
  rw [hcomp, hidx_law.map_eq]

omit [CompleteSpace V] in
/-- Square integrability (`hy2`) of the noisy response `y_0 = (u, b_{i_0}) + ε_0`. -/
theorem integrable_consSamples_snd_sq (b : HilbertBasis ℕ ℝ V) (u : V) {P : Measure Ω₀}
    [IsFiniteMeasure P] {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : Measurable (samplesIdx 0))
    (hnoise_meas : Measurable (samplesNoise 0))
    (hnoise_mem : MemLp (samplesNoise 0) 2 P) :
    Integrable (fun z : ℕ × ℝ ↦ ‖z.2‖ ^ 2) (P.map (consSamples b u samplesIdx samplesNoise 0)) := by
  have hmeas0 : Measurable (consSamples b u samplesIdx samplesNoise 0) :=
    measurable_consSamples b u (fun _ ↦ hidx_meas) (fun _ ↦ hnoise_meas) 0
  have hsm : StronglyMeasurable (fun z : ℕ × ℝ ↦ ‖z.2‖ ^ 2) :=
    ((continuous_norm.comp continuous_snd).pow 2).stronglyMeasurable
  rw [integrable_map_measure hsm.aestronglyMeasurable hmeas0.aemeasurable]
  refine Integrable.mono'
    ((integrable_const (2 * ‖u‖ ^ 2)).add (hnoise_mem.integrable_sq.const_mul 2))
    (hsm.comp_measurable hmeas0).aestronglyMeasurable (ae_of_all P fun ω₀ ↦ ?_)
  simp only [Function.comp_apply, consSamples_apply, Pi.add_apply, Real.norm_eq_abs, sq_abs]
  rw [abs_of_nonneg (sq_nonneg _)]
  have hrepr : |b.repr u (samplesIdx 0 ω₀)| ≤ ‖u‖ := by
    rw [b.repr_apply_apply]
    simpa only [b.orthonormal.1 _, one_mul] using abs_real_inner_le_norm (b (samplesIdx 0 ω₀)) u
  have hsq_u : (b.repr u (samplesIdx 0 ω₀)) ^ 2 ≤ ‖u‖ ^ 2 := by
    nlinarith [abs_nonneg (b.repr u (samplesIdx 0 ω₀)), sq_abs (b.repr u (samplesIdx 0 ω₀)),
      norm_nonneg u]
  nlinarith [sq_nonneg (b.repr u (samplesIdx 0 ω₀) - samplesNoise 0 ω₀)]

/-- Covariance operator for the first marginal of `P.map (consSamples ... 0)` matches `P_ρ`. -/
theorem covOp_consSamples_fst [SeparableSpace V] (b : HilbertBasis ℕ ℝ V) (u : V)
    {P : Measure Ω₀} [IsFiniteMeasure P] {ρ : Measure ℕ} [IsFiniteMeasure ρ]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : Measurable (samplesIdx 0)) (hidx_law : HasLaw (samplesIdx 0) ρ P)
    (hnoise_meas : Measurable (samplesNoise 0))
    {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) :
    covOp (consFeatureMap b) (P.map (consSamples b u samplesIdx samplesNoise 0)).fst hmeas hbdd =
      covOp (consFeatureMap b) ρ hmeas hbdd := by
  have hfst := fst_map_consSamples b u hidx_meas hidx_law hnoise_meas; congr 1

/-- Normal equation `P_ρ u = E(R_ω y)` for the CONS sampling model. -/
theorem covOp_consSamples_eq_meanFeatureOutput [SeparableSpace V] (b : HilbertBasis ℕ ℝ V)
    (u : V) {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsFiniteMeasure ρ]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : Measurable (samplesIdx 0)) (hidx_law : HasLaw (samplesIdx 0) ρ P)
    (hnoise_meas : Measurable (samplesNoise 0)) (hnoise_mem : MemLp (samplesNoise 0) 2 P)
    (hnoise_mean : ∫ ω₀, samplesNoise 0 ω₀ ∂P = 0)
    (hidx_noise_indep : IndepFun (samplesIdx 0) (samplesNoise 0) P)
    {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) :
    covOp (consFeatureMap b) (P.map (consSamples b u samplesIdx samplesNoise 0)).fst hmeas hbdd u =
      meanFeatureOutput (consFeatureMap b) (P.map (consSamples b u samplesIdx samplesNoise 0)) := by
  have hmeas0 : Measurable (consSamples b u samplesIdx samplesNoise 0) :=
    measurable_consSamples b u (fun _ ↦ hidx_meas) (fun _ ↦ hnoise_meas) 0
  have hlaw_int := (hasLaw_map (P := P) hmeas0.aemeasurable).integral_comp
    (stronglyMeasurable_feature_uncurry hmeas).aestronglyMeasurable
  simp only [Function.comp_def] at hlaw_int
  have hcomp_pt : (fun ω₀ ↦ consFeatureMap b (consSamples b u samplesIdx samplesNoise 0 ω₀).1
      (consSamples b u samplesIdx samplesNoise 0 ω₀).2) =
      fun ω₀ ↦ pointCovOp (consFeatureMap b) (samplesIdx 0 ω₀) u +
        samplesNoise 0 ω₀ • b (samplesIdx 0 ω₀) := by
    funext ω₀; simp only [consSamples_apply, consFeatureMap_apply, add_smul, pointCovOp_apply,
      consFeatureMap_adjoint]
  have hint_pc : Integrable (fun ω₀ ↦ pointCovOp (consFeatureMap b) (samplesIdx 0 ω₀) u) P :=
    hidx_law.integrable_comp (integrable_pointCovOp_apply hmeas hbdd ρ u)
  have hint_noise : Integrable (fun ω₀ ↦ samplesNoise 0 ω₀ • b (samplesIdx 0 ω₀)) P := by
    have hb_sm : StronglyMeasurable (fun ω₀ ↦ b (samplesIdx 0 ω₀)) :=
      continuous_of_discreteTopology.stronglyMeasurable.comp_measurable hidx_meas
    refine Integrable.mono' (hnoise_mem.integrable one_le_two).norm
      (hnoise_meas.stronglyMeasurable.smul hb_sm).aestronglyMeasurable (ae_of_all P fun ω₀ ↦ ?_)
    rw [norm_smul, b.orthonormal.1 _, mul_one]
  have hnoise_zero : ∫ ω₀, samplesNoise 0 ω₀ • b (samplesIdx 0 ω₀) ∂P = 0 := by
    refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hint_noise fun w ↦ ?_
    have heq : (fun ω₀ ↦ ⟪w, samplesNoise 0 ω₀ • b (samplesIdx 0 ω₀)⟫) =
        fun ω₀ ↦ samplesNoise 0 ω₀ * ⟪w, b (samplesIdx 0 ω₀)⟫ :=
      funext fun ω₀ ↦ inner_smul_right _ _ _
    have hm_inn : Measurable (fun i : ℕ ↦ ⟪w, b i⟫) := measurable_of_countable _
    have hind : IndepFun (samplesNoise 0) (fun ω₀ ↦ ⟪w, b (samplesIdx 0 ω₀)⟫) P :=
      hidx_noise_indep.symm.comp measurable_id hm_inn
    have hmul := hind.integral_mul_eq_mul_integral hnoise_meas.aestronglyMeasurable
      (hm_inn.comp hidx_meas).aestronglyMeasurable
    simp only [Pi.mul_apply, hnoise_mean, zero_mul] at hmul
    rw [heq, hmul]
  have hcov_eq : covOp (consFeatureMap b)
      (P.map (consSamples b u samplesIdx samplesNoise 0)).fst hmeas hbdd u =
      ∫ ω₀, pointCovOp (consFeatureMap b) (samplesIdx 0 ω₀) u ∂P := by
    rw [covOp_consSamples_fst b u hidx_meas hidx_law hnoise_meas hmeas hbdd, covOp_apply]
    exact (hidx_law.integral_comp
      (integrable_pointCovOp_apply hmeas hbdd ρ u).aestronglyMeasurable).symm
  rw [meanFeatureOutput_def, ← hlaw_int, hcomp_pt, integral_add hint_pc hint_noise, hnoise_zero,
    add_zero, hcov_eq]

/-- Noise variance identity `noiseVar (consFeatureMap b) μ u = σ ^ 2`. -/
theorem noiseVar_consSamples (b : HilbertBasis ℕ ℝ V) (u : V) {P : Measure Ω₀}
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ} {σ : ℝ}
    (hidx_meas : Measurable (samplesIdx 0)) (hnoise_meas : Measurable (samplesNoise 0))
    (hnoise_var : ∫ ω₀, (samplesNoise 0 ω₀) ^ 2 ∂P = σ ^ 2) :
    noiseVar (consFeatureMap b) (P.map (consSamples b u samplesIdx samplesNoise 0)) u = σ ^ 2 := by
  have hmeas0 : Measurable (consSamples b u samplesIdx samplesNoise 0) :=
    measurable_consSamples b u (fun _ ↦ hidx_meas) (fun _ ↦ hnoise_meas) 0
  have hsm0 : StronglyMeasurable (fun z : ℕ × ℝ ↦ (z.2 - b.repr u z.1) ^ 2) :=
    ((measurable_snd.sub
      ((measurable_of_countable _).comp measurable_fst)).pow_const 2).stronglyMeasurable
  have hlaw_int :=
    (hasLaw_map (P := P) hmeas0.aemeasurable).integral_comp hsm0.aestronglyMeasurable
  simp only [Function.comp_def, consSamples_apply, add_sub_cancel_left] at hlaw_int
  simp only [noiseVar_def, regResidual_apply, consFeatureMap_adjoint, Real.norm_eq_abs, sq_abs]
  rw [← hlaw_int, hnoise_var]

end CONSProcessModel

section CONSRecursions

/-- Product factor `Π_k^{m-1}(A, t, a) := ∏_{l=k}^{m-1} (1 - μ_l a)` (line 1171),
equal to `1` when `m ≤ k`. -/
noncomputable def prodPi (A t a : ℝ) (k m : ℕ) : ℝ :=
  ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * a)

theorem prodPi_def (A t a : ℝ) (k m : ℕ) :
    prodPi A t a k m = ∏ l ∈ Finset.Ico k m, (1 - stepParam A t l * a) := by rw [prodPi]

@[simp]
theorem prodPi_of_le (A t a : ℝ) {k m : ℕ} (hmk : m ≤ k) : prodPi A t a k m = 1 := by
  rw [prodPi_def, Finset.Ico_eq_empty_of_le hmk, Finset.prod_empty]

theorem prodPi_succ_right (A t a : ℝ) {k m : ℕ} (hkm : k ≤ m) :
    prodPi A t a k (m + 1) = prodPi A t a k m * (1 - stepParam A t m * a) := by
  rw [prodPi_def, prodPi_def, Finset.prod_Ico_succ_top hkm]

theorem prodPi_succ_left (A t a : ℝ) {k m : ℕ} (hkm : k < m) :
    prodPi A t a k m = (1 - stepParam A t k * a) * prodPi A t a (k + 1) m := by
  have hIco : Finset.Ico k m = insert k (Finset.Ico (k + 1) m) := by
    ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [prodPi_def, prodPi_def, hIco, Finset.prod_insert (by simp)]

/-- Partial sum `S_m(A, t, a) := ∑_{k=0}^m Π_k^{m-1}(A, t, a)` (`CA_LearningPaper...` line 1168). -/
noncomputable def sumProdPi (A t a : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), prodPi A t a k m

theorem sumProdPi_def (A t a : ℝ) (m : ℕ) :
    sumProdPi A t a m = ∑ k ∈ Finset.range (m + 1), prodPi A t a k m := by rw [sumProdPi]

@[simp]
theorem sumProdPi_zero (A t a : ℝ) : sumProdPi A t a 0 = 1 := by simp [sumProdPi_def]

theorem sumProdPi_succ (A t a : ℝ) (m : ℕ) :
    sumProdPi A t a (m + 1) = (1 - stepParam A t m * a) * sumProdPi A t a m + 1 := by
  rw [sumProdPi_def, Finset.sum_range_succ, prodPi_of_le A t a le_rfl, sumProdPi_def,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [prodPi_succ_right A t a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_comm]

section CoordinateRecursions

variable {V Ω₀ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace Ω₀]

private lemma aeStronglyMeasurable_consOnlineSeq (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    (P : Measure Ω₀) {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k)) (hnoise_meas : ∀ k, Measurable (samplesNoise k)) :
    ∀ m : ℕ, AEStronglyMeasurable (fun ω₀ ↦ onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) P
  | 0 => by simpa only [onlineSeq_zero] using (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : Ω₀ ↦ (0 : V)) P)
  | m + 1 => by
      have hm := aeStronglyMeasurable_consOnlineSeq b A t u P hidx_meas hnoise_meas m
      have hidx_sm : AEStronglyMeasurable (fun ω₀ ↦ b (samplesIdx m ω₀)) P :=
        (continuous_of_discreteTopology.stronglyMeasurable.comp_measurable
          (hidx_meas m)).aestronglyMeasurable
      have hy_sm : AEStronglyMeasurable
          (fun ω₀ ↦ b.repr u (samplesIdx m ω₀) + samplesNoise m ω₀) P :=
        (((measurable_of_countable _).comp (hidx_meas m)).add
          (hnoise_meas m)).stronglyMeasurable.aestronglyMeasurable
      have heq : (fun ω₀ ↦ onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) (m + 1)) =
          fun ω₀ ↦ regParam m • (onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m +
            stepParam A t m • ((b.repr u (samplesIdx m ω₀) + samplesNoise m ω₀ -
              ⟪b (samplesIdx m ω₀), onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
                (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m⟫) •
              b (samplesIdx m ω₀))) := funext fun ω₀ ↦ by
        simp only [onlineSeq_succ, onlineStep_def, consSamples_apply, consFeatureMap_apply,
          consFeatureMap_adjoint, b.repr_apply_apply]
      rw [heq]
      exact (hm.add (((hy_sm.sub (hidx_sm.inner hm)).smul hidx_sm).const_smul _)).const_smul _

private lemma memLp_consOnlineSeq (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsFiniteMeasure P]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P) :
    ∀ m : ℕ, MemLp (fun ω₀ ↦ onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) 2 P
  | 0 => by simpa only [onlineSeq_zero] using (memLp_const (0 : V))
  | m + 1 => by
      have hm := memLp_consOnlineSeq b A t u hidx_meas hnoise_meas hnoise_mem m
      have hsm_next := aeStronglyMeasurable_consOnlineSeq b A t u P hidx_meas hnoise_meas (m + 1)
      let C₁ : ℝ := |regParam m| * (1 + |stepParam A t m|)
      let C₂ : ℝ := |regParam m| * |stepParam A t m|
      let g : Ω₀ → ℝ := fun ω₀ ↦ C₁ • ‖onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m‖ +
        C₂ • (‖u‖ + ‖samplesNoise m ω₀‖)
      have hg : MemLp g 2 P :=
        (hm.norm.const_smul C₁).add (((memLp_const ‖u‖).add (hnoise_mem m).norm).const_smul C₂)
      refine MemLp.mono' hg hsm_next (ae_of_all P fun ω₀ ↦ ?_)
      rw [onlineSeq_succ, onlineStep_def]
      set v := onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m
      set j := samplesIdx m ω₀
      have hcoord : ∀ (w : V), |b.repr w j| ≤ ‖w‖ := fun w ↦ by
        rw [b.repr_apply_apply]
        simpa only [b.orthonormal.1 j, one_mul] using abs_real_inner_le_norm (b j) w
      have hbd : ‖consFeatureMap b j (b.repr u j + samplesNoise m ω₀ -
          (consFeatureMap b j).adjoint v)‖ ≤ ‖u‖ + ‖samplesNoise m ω₀‖ + ‖v‖ := by
        rw [consFeatureMap_apply, norm_smul, b.orthonormal.1 j, mul_one, consFeatureMap_adjoint]
        exact (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (hcoord u) le_rfl)) (hcoord v))
      calc ‖regParam m • (v + stepParam A t m • consFeatureMap b j
              (b.repr u j + samplesNoise m ω₀ - (consFeatureMap b j).adjoint v))‖
          = |regParam m| * ‖v + stepParam A t m • consFeatureMap b j
              (b.repr u j + samplesNoise m ω₀ - (consFeatureMap b j).adjoint v)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |regParam m| * (‖v‖ + |stepParam A t m| * (‖u‖ + ‖samplesNoise m ω₀‖ + ‖v‖)) := by
            gcongr; exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)
        _ = g ω₀ := by simp only [g, C₁, C₂, smul_eq_mul]; ring

/-- `L^2(P)` integrability of the CONS error iterates `e^{(m)} = u - u^{(m)}`. -/
theorem memLp_consOnlineErr (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsFiniteMeasure P]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P) (m : ℕ) :
    MemLp (fun ω₀ ↦ onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) 2 P := by
  have heq : (fun ω₀ ↦ onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) =
      fun ω₀ ↦ u - onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m :=
    funext fun ω₀ ↦ onlineErr_def _ _ _ _ _ _ _
  rw [heq]
  exact (memLp_const u).sub (memLp_consOnlineSeq b A t u hidx_meas hnoise_meas hnoise_mem m)

omit [MeasurableSpace Ω₀] in
private lemma coord_onlineErr_succ (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    (samplesIdx : ℕ → Ω₀ → ℕ) (samplesNoise : ℕ → Ω₀ → ℝ) (i m : ℕ) (ω₀ : Ω₀) :
    b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) (m + 1)) i =
      let δ : ℝ := if samplesIdx m ω₀ = i then 1 else 0
      oneSubRegParam m * b.repr u i +
        regParam m * (1 - δ * stepParam A t m) *
          b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i -
        regParam m * stepParam A t m * δ * samplesNoise m ω₀ := by
  rw [onlineErr_succ_eq, noiselessStepErr_def, map_sub, map_add, map_smul, map_smul, map_sub,
    map_smul, map_smul, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
    lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, consSamples_apply,
    pointCovOp_apply, consFeatureMap_apply, consFeatureMap_adjoint, add_sub_cancel_left,
    map_smul, lp.coeFn_smul, one_sub_regParam]
  by_cases h : samplesIdx m ω₀ = i
  · have hbi : b.repr (b (samplesIdx m ω₀)) i = 1 := by rw [h]; simp [b.repr_self, lp.single_apply]
    rw [ite_eq_left h, hbi, h]; ring
  · have hbi : b.repr (b (samplesIdx m ω₀)) i = 0 := by
      simp [b.repr_self, lp.single_apply, Ne.symm h]
    rw [ite_eq_right h, hbi]; ring

private noncomputable def coordPrefixMap (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V) (i : ℕ) :
    (m : ℕ) → (Fin m → ℕ × ℝ) → ℝ
  | 0, _ => b.repr u i
  | m + 1, z =>
      let δ : ℝ := if (z ⟨m, Nat.lt_succ_self m⟩).1 = i then 1 else 0
      oneSubRegParam m * b.repr u i +
        regParam m * (1 - δ * stepParam A t m) *
          coordPrefixMap b A t u i m (fun j ↦ z ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩) -
        regParam m * stepParam A t m * δ * (z ⟨m, Nat.lt_succ_self m⟩).2

omit [CompleteSpace V] in
private lemma measurable_coordPrefixMap (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V) (i : ℕ) :
    ∀ m : ℕ, Measurable (coordPrefixMap b A t u i m)
  | 0 => measurable_const
  | m + 1 => by
      have hm := measurable_coordPrefixMap b A t u i m
      have hδ : Measurable (fun z : Fin (m + 1) → ℕ × ℝ ↦
          if (z ⟨m, Nat.lt_succ_self m⟩).1 = i then (1 : ℝ) else 0) :=
        (measurable_of_countable (fun n : ℕ ↦ if n = i then (1 : ℝ) else 0)).comp
          (measurable_fst.comp (measurable_pi_apply _))
      have hsub : Measurable (fun z : Fin (m + 1) → ℕ × ℝ ↦
          (fun j : Fin m ↦ z ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩)) :=
        Measurable.of_eval fun j ↦
          measurable_pi_apply (⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩ : Fin (m + 1))
      exact (measurable_const.add (((measurable_const.sub (hδ.mul measurable_const)).const_mul
        (regParam m)).mul (hm.comp hsub))).sub
        ((hδ.const_mul (regParam m * stepParam A t m)).mul
          (measurable_snd.comp (measurable_pi_apply _)))

omit [MeasurableSpace Ω₀] in
private lemma coord_onlineErr_eq_coordPrefixMap (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    (samplesIdx : ℕ → Ω₀ → ℕ) (samplesNoise : ℕ → Ω₀ → ℝ) (i : ℕ) :
    ∀ m : ℕ, ∀ ω₀ : Ω₀,
      b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i =
        coordPrefixMap b A t u i m (fun j : Fin m ↦ (samplesIdx j.1 ω₀, samplesNoise j.1 ω₀))
  | 0, ω₀ => by simp [coordPrefixMap, onlineErr_zero]
  | m + 1, ω₀ => by
      rw [coord_onlineErr_succ, coordPrefixMap,
        coord_onlineErr_eq_coordPrefixMap b A t u samplesIdx samplesNoise i m ω₀]

private lemma measurable_coord_onlineErr (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k)) (i m : ℕ) :
    Measurable (fun ω₀ ↦ (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ)) := by
  have heq : (fun ω₀ ↦ (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ)) =
      fun ω₀ ↦ coordPrefixMap b A t u i m
        (fun j : Fin m ↦ (samplesIdx j.1 ω₀, samplesNoise j.1 ω₀)) :=
    funext fun ω₀ ↦ coord_onlineErr_eq_coordPrefixMap b A t u samplesIdx samplesNoise i m ω₀
  rw [heq]
  exact (measurable_coordPrefixMap b A t u i m).comp
    (Measurable.of_eval fun j ↦ (hidx_meas j.1).prodMk (hnoise_meas j.1))

private lemma coord_onlineErr_memLp (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsFiniteMeasure P]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P) (i m : ℕ) :
    MemLp (fun ω₀ ↦ (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ)) 2 P := by
  refine MemLp.mono' (memLp_consOnlineErr b A t u hidx_meas hnoise_meas hnoise_mem m).norm
    (measurable_coord_onlineErr b A t u hidx_meas hnoise_meas i m).aestronglyMeasurable
    (ae_of_all P fun ω₀ ↦ ?_)
  rw [Real.norm_eq_abs, b.repr_apply_apply]
  simpa only [b.orthonormal.1 i, one_mul] using
    abs_real_inner_le_norm (b i) (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)

private lemma coord_onlineErr_hasLaw_triple (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ}
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (i m : ℕ) :
    HasLaw (fun ω₀ ↦ ((b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ),
        (samplesIdx m ω₀, samplesNoise m ω₀)))
      ((P.map fun ω₀ ↦ (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ)).prod
        (ρ.prod (P.map (samplesNoise m)))) P := by
  let c : Ω₀ → ℝ := fun ω₀ ↦ b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
    (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i
  have hc_eq : c = fun ω₀ ↦ coordPrefixMap b A t u i m
      (fun j : Fin m ↦ (samplesIdx j.1 ω₀, samplesNoise j.1 ω₀)) :=
    funext fun ω₀ ↦ coord_onlineErr_eq_coordPrefixMap b A t u samplesIdx samplesNoise i m ω₀
  have hc_meas := measurable_coord_onlineErr b A t u hidx_meas hnoise_meas i m
  have hind : IndepFun c (fun ω₀ ↦ (samplesIdx m ω₀, samplesNoise m ω₀)) P := by
    rw [hc_eq]
    exact indepFun_prefix_sample (fun k _ ↦ (hidx_meas k).prodMk (hnoise_meas k))
      (iIndepFun_subtype_of_iIndepFun hpair_indep) le_top (measurable_coordPrefixMap b A t u i m)
  have hpair_law : HasLaw (fun ω₀ ↦ (samplesIdx m ω₀, samplesNoise m ω₀))
      (ρ.prod (P.map (samplesNoise m))) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hidx_law m) (hasLaw_map (hnoise_meas m).aemeasurable)).mp
      (hidx_noise_indep m)
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hc_meas.aemeasurable) hpair_law).mp hind

private lemma integral_ite_eq_nat {ρ : Measure ℕ} [IsProbabilityMeasure ρ] (i : ℕ) (a b : ℝ) :
    ∫ j : ℕ, (if j = i then a else b) ∂ρ = ρ.real {i} * a + (1 - ρ.real {i}) * b := by
  have heq : (fun j : ℕ ↦ if j = i then a else b) =
      fun j : ℕ ↦ b + Set.indicator {i} (fun _ ↦ a - b) j := by
    funext j; simp only [Set.indicator_apply, Set.mem_singleton_iff]; split_ifs <;> ring
  rw [heq, integral_add (integrable_const b)
      ((integrable_const (a - b)).indicator (measurableSet_singleton i)),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_indicator_const (a - b) (measurableSet_singleton i), smul_eq_mul]
  ring

private lemma integral_quad_noise {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Ω₀ → ℝ} (hX_meas : Measurable X) (hX_mem : MemLp X 2 P)
    (hX_mean : ∫ ω₀, X ω₀ ∂P = 0) {σ : ℝ} (hX_var : ∫ ω₀, (X ω₀) ^ 2 ∂P = σ ^ 2)
    (a b c : ℝ) :
    Integrable (fun r : ℝ ↦ a + b * r + c * r ^ 2) (P.map X) ∧
      ∫ r : ℝ, (a + b * r + c * r ^ 2) ∂(P.map X) = a + c * σ ^ 2 := by
  have hlaw : HasLaw X (P.map X) P := hasLaw_map hX_meas.aemeasurable
  have h1 : Integrable (fun _ : ℝ ↦ a) (P.map X) := integrable_const _
  have h2 : Integrable (fun r : ℝ ↦ b * r) (P.map X) :=
    ((integrable_map_measure aestronglyMeasurable_id hX_meas.aemeasurable).mpr
      (hX_mem.integrable one_le_two)).const_mul b
  have h3 : Integrable (fun r : ℝ ↦ c * r ^ 2) (P.map X) :=
    ((integrable_map_measure (continuous_pow 2).stronglyMeasurable.aestronglyMeasurable
      hX_meas.aemeasurable).mpr hX_mem.integrable_sq).const_mul c
  have h12 : Integrable (fun r : ℝ ↦ a + b * r) (P.map X) := by
    simpa only [Pi.add_def] using h1.add h2
  refine ⟨by simpa only [Pi.add_def] using h12.add h3, ?_⟩
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_const_mul, integral_const_mul]
  have hr1 : ∫ r : ℝ, r ∂(P.map X) = 0 := by
    simpa [Function.comp_def, hX_mean] using (hlaw.integral_comp aestronglyMeasurable_id).symm
  have hr2 : ∫ r : ℝ, r ^ 2 ∂(P.map X) = σ ^ 2 := by
    simpa [Function.comp_def, hX_var] using
      (hlaw.integral_comp (continuous_pow 2).stronglyMeasurable.aestronglyMeasurable).symm
  rw [hr1, hr2]; ring

private lemma integral_ite_prod_nat {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (i : ℕ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) :
    ∫ z : ℕ × ℝ, (if z.1 = i then g₁ z.2 else g₂ z.2) ∂(ρ.prod ν) =
      ρ.real {i} * (∫ ε : ℝ, g₁ ε ∂ν) + (1 - ρ.real {i}) * (∫ ε : ℝ, g₂ ε ∂ν) := by
  have hsm : AEStronglyMeasurable (fun z : ℕ × ℝ ↦ if z.1 = i then g₁ z.2 else g₂ z.2)
      (ρ.prod ν) := by
    have heq : (fun z : ℕ × ℝ ↦ if z.1 = i then g₁ z.2 else g₂ z.2) =
        fun z : ℕ × ℝ ↦ g₂ z.2 + (if z.1 = i then (1 : ℝ) else 0) * (g₁ z.2 - g₂ z.2) := by
      funext z; split_ifs <;> ring
    rw [heq]
    have hδ : AEStronglyMeasurable (fun z : ℕ × ℝ ↦ if z.1 = i then (1 : ℝ) else 0) (ρ.prod ν) :=
      ((measurable_of_countable (fun j : ℕ ↦ if j = i then (1 : ℝ) else 0)).comp
        measurable_fst).stronglyMeasurable.aestronglyMeasurable
    have hq := Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := ν)
    exact (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving hq).add
      (hδ.mul ((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving hq).sub
        (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving hq)))
  have hint : Integrable (fun z : ℕ × ℝ ↦ if z.1 = i then g₁ z.2 else g₂ z.2) (ρ.prod ν) := by
    refine Integrable.mono' ((hg₁.norm.add hg₂.norm).comp_snd ρ) hsm (ae_of_all _ fun z ↦ ?_)
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  rw [integral_prod _ hint]
  have hrow : (fun j : ℕ ↦ ∫ ε : ℝ, (if j = i then g₁ ε else g₂ ε) ∂ν) =
      fun j : ℕ ↦ if j = i then ∫ ε : ℝ, g₁ ε ∂ν else ∫ ε : ℝ, g₂ ε ∂ν := by
    funext j; split_ifs <;> rfl
  rw [hrow, integral_ite_eq_nat]

private lemma integrable_coord_phi (P : Measure Ω₀) [IsFiniteMeasure P] (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] {c : Ω₀ → ℝ} (hc_meas : Measurable c) (hc_mem : MemLp c 2 P)
    {Y : Ω₀ → ℝ} (hY_meas : Measurable Y) (hY_mem : MemLp Y 2 P) (i : ℕ)
    (a₀ a₁ a₂ : ℝ) :
    let φ : ℝ × (ℕ × ℝ) → ℝ := fun p ↦
      let δ : ℝ := if p.2.1 = i then 1 else 0
      a₀ + a₁ * (1 - δ * a₂) * p.1 - a₁ * a₂ * δ * p.2.2
    StronglyMeasurable φ ∧ Integrable φ ((P.map c).prod (ρ.prod (P.map Y))) ∧
      StronglyMeasurable (fun p ↦ (φ p) ^ 2) ∧
      Integrable (fun p ↦ (φ p) ^ 2) ((P.map c).prod (ρ.prod (P.map Y))) := by
  intro φ
  have hm1 : Measurable (fun p : ℝ × (ℕ × ℝ) ↦ if p.2.1 = i then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun n : ℕ ↦ if n = i then (1 : ℝ) else 0)).comp
      (measurable_fst.comp measurable_snd)
  have hφ_m : Measurable φ :=
    (measurable_const.add (((measurable_const.sub (hm1.mul measurable_const)).const_mul a₁).mul
      measurable_fst)).sub ((hm1.const_mul (a₁ * a₂)).mul (measurable_snd.comp measurable_snd))
  have hnorm1 : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (P.map c) :=
    (integrable_map_measure (continuous_norm.pow 2).stronglyMeasurable.aestronglyMeasurable
      hc_meas.aemeasurable).mpr hc_mem.norm.integrable_sq
  have hnorm2 : Integrable (fun z : ℕ × ℝ ↦ ‖z.2‖ ^ 2) (ρ.prod (P.map Y)) :=
    ((integrable_map_measure (continuous_norm.pow 2).stronglyMeasurable.aestronglyMeasurable
      hY_meas.aemeasurable).mpr hY_mem.norm.integrable_sq).comp_snd ρ
  let K₁ : ℝ := |a₁| * (1 + |a₂|)
  let K₂ : ℝ := |a₁ * a₂|
  let K₀ : ℝ := |a₀|
  have hlin : ∀ x : ℝ, ∀ z : ℕ × ℝ, |φ (x, z)| ≤ K₁ * |x| + K₂ * |z.2| + K₀ := by
    intro x z; dsimp only [φ]
    set δ : ℝ := if z.1 = i then 1 else 0
    have hδ : |δ| ≤ 1 := by dsimp [δ]; split_ifs <;> norm_num
    have h1 : |1 - δ * a₂| ≤ 1 + |a₂| := (abs_sub (1 : ℝ) _).trans (by
      rw [abs_one, abs_mul]; exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hδ))
    have htri : |a₀ + a₁ * (1 - δ * a₂) * x - a₁ * a₂ * δ * z.2| ≤
        K₀ + |a₁| * |1 - δ * a₂| * |x| + K₂ * |δ| * |z.2| :=
      calc |a₀ + a₁ * (1 - δ * a₂) * x - a₁ * a₂ * δ * z.2|
          ≤ |a₀ + a₁ * (1 - δ * a₂) * x| + |a₁ * a₂ * δ * z.2| := abs_sub _ _
        _ ≤ |a₀| + |a₁ * (1 - δ * a₂) * x| + |a₁ * a₂ * δ * z.2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = K₀ + |a₁| * |1 - δ * a₂| * |x| + K₂ * |δ| * |z.2| := by
            simp only [K₀, K₂, abs_mul, mul_assoc]
    have hK1 : |a₁| * |1 - δ * a₂| * |x| ≤ K₁ * |x| := by dsimp only [K₁]; gcongr
    have hK2 : K₂ * |δ| * |z.2| ≤ K₂ * |z.2| := by
      calc K₂ * |δ| * |z.2| ≤ K₂ * 1 * |z.2| := by gcongr
        _ = K₂ * |z.2| := by ring
    linarith
  refine ⟨hφ_m.stronglyMeasurable, ?_, (hφ_m.pow_const 2).stronglyMeasurable, ?_⟩
  · refine integrable_prod_of_bound hnorm1 hnorm2 hφ_m.stronglyMeasurable K₁ K₂ (K₀ + K₁ + K₂)
      fun x z ↦ ?_
    have h0 := hlin x z
    have hx : |x| ≤ |x| ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1)]
    have hz : |z.2| ≤ |z.2| ^ 2 + 1 := by nlinarith [sq_nonneg (|z.2| - 1)]
    have hK1 : 0 ≤ K₁ := by positivity
    have hK2 : 0 ≤ K₂ := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]; nlinarith
  · refine integrable_prod_of_bound hnorm1 hnorm2 (hφ_m.pow_const 2).stronglyMeasurable
      (3 * K₁ ^ 2) (3 * K₂ ^ 2) (3 * K₀ ^ 2) fun x z ↦ ?_
    have h0 := hlin x z
    have hsq : (φ (x, z)) ^ 2 ≤ (K₁ * |x| + K₂ * |z.2| + K₀) ^ 2 := by
      rw [← sq_abs (φ (x, z))]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs x, sq_abs x, Real.norm_eq_abs z.2,
      sq_abs z.2]
    nlinarith [sq_nonneg (K₁ * |x| - K₂ * |z.2|), sq_nonneg (K₂ * |z.2| - K₀),
      sq_nonneg (K₁ * |x| - K₀), sq_abs x, sq_abs z.2]

private lemma integral_coord_onlineErr_succ (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (i m : ℕ) :
    ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) (m + 1)) i : ℝ) ∂P =
      regParam m * (1 - ρ.real {i} * stepParam A t m) *
        (∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ) ∂P) +
        oneSubRegParam m * b.repr u i := by
  let c : Ω₀ → ℝ := fun ω₀ ↦ b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
    (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i
  have hc_mem := coord_onlineErr_memLp b A t u hidx_meas hnoise_meas hnoise_mem i m
  have hc_meas := measurable_coord_onlineErr b A t u hidx_meas hnoise_meas i m
  have hlaw3 := coord_onlineErr_hasLaw_triple b A t u hidx_meas hidx_law hnoise_meas
    hpair_indep hidx_noise_indep i m
  have ⟨hφ_sm, hφ_int, _, _⟩ := integrable_coord_phi P ρ hc_meas hc_mem (hnoise_meas m)
    (hnoise_mem m) i (oneSubRegParam m * b.repr u i) (regParam m) (stepParam A t m)
  let φ : ℝ × (ℕ × ℝ) → ℝ := fun p ↦
    let δ : ℝ := if p.2.1 = i then 1 else 0
    oneSubRegParam m * b.repr u i + regParam m * (1 - δ * stepParam A t m) * p.1 -
      regParam m * stepParam A t m * δ * p.2.2
  have hnext : (fun ω₀ ↦ (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) (m + 1)) i : ℝ)) =
      fun ω₀ ↦ φ (c ω₀, (samplesIdx m ω₀, samplesNoise m ω₀)) :=
    funext fun ω₀ ↦ coord_onlineErr_succ b A t u samplesIdx samplesNoise i m ω₀
  have hlaw_int : ∫ ω₀, φ (c ω₀, (samplesIdx m ω₀, samplesNoise m ω₀)) ∂P =
      ∫ p : ℝ × (ℕ × ℝ), φ p ∂((P.map c).prod (ρ.prod (P.map (samplesNoise m)))) :=
    hlaw3.integral_comp hφ_sm.aestronglyMeasurable
  have hinner : ∀ x : ℝ, ∫ z : ℕ × ℝ, φ (x, z) ∂(ρ.prod (P.map (samplesNoise m))) =
      regParam m * (1 - ρ.real {i} * stepParam A t m) * x + oneSubRegParam m * b.repr u i := by
    intro x; set σm := √(∫ ω₀, (samplesNoise m ω₀) ^ 2 ∂P)
    have hvar_m : ∫ ω₀, (samplesNoise m ω₀) ^ 2 ∂P = σm ^ 2 :=
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
    have hq1 := integral_quad_noise (hnoise_meas m) (hnoise_mem m) (hnoise_mean m) hvar_m
      (oneSubRegParam m * b.repr u i + regParam m * (1 - stepParam A t m) * x)
      (-(regParam m * stepParam A t m)) 0
    have hq2 := integral_quad_noise (hnoise_meas m) (hnoise_mem m) (hnoise_mean m) hvar_m
      (oneSubRegParam m * b.repr u i + regParam m * x) 0 0
    have hφ_ite : (fun z : ℕ × ℝ ↦ φ (x, z)) = fun z : ℕ × ℝ ↦
        if z.1 = i then (oneSubRegParam m * b.repr u i + regParam m * (1 - stepParam A t m) * x) +
          (-(regParam m * stepParam A t m)) * z.2 + 0 * z.2 ^ 2
        else (oneSubRegParam m * b.repr u i + regParam m * x) + 0 * z.2 + 0 * z.2 ^ 2 := by
      funext z; dsimp only [φ]; split_ifs <;> ring
    rw [hφ_ite, integral_ite_prod_nat i hq1.1 hq2.1, hq1.2, hq2.2]; ring
  have hc_int : Integrable (fun x : ℝ ↦ x) (P.map c) :=
    (integrable_map_measure aestronglyMeasurable_id hc_meas.aemeasurable).mpr
      (hc_mem.integrable one_le_two)
  have hcx : ∫ x : ℝ, x ∂(P.map c) = ∫ ω₀, c ω₀ ∂P :=
    ((hasLaw_map hc_meas.aemeasurable).integral_comp aestronglyMeasurable_id).symm
  have hPc_univ : (P.map c).real Set.univ = 1 := by
    rw [measureReal_def, Measure.map_apply hc_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ, ENNReal.toReal_one]
  rw [hnext, hlaw_int, integral_prod _ hφ_int, integral_congr_ae (ae_of_all _ hinner),
    integral_add (hc_int.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    hPc_univ, one_smul, hcx]

/-- Exact coordinatewise expected error formula (`CA_LearningPaper...` lines 1164–1168):
`E[c_i^{(m)}] = (b.repr u i / (m + 1)) * S_m(A, t, ρ_i)`. -/
theorem integral_coord_onlineErr_eq (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (i : ℕ) :
    ∀ m : ℕ,
      ∫ ω₀, b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i ∂P =
        (b.repr u i / ((m : ℝ) + 1)) * sumProdPi A t (ρ.real {i}) m
  | 0 => by simp [onlineErr_zero, sumProdPi_zero]
  | m + 1 => by
      have ih := integral_coord_onlineErr_eq b A t u hidx_meas hidx_law hnoise_meas hnoise_mem
        hnoise_mean hpair_indep hidx_noise_indep i m
      rw [integral_coord_onlineErr_succ b A t u hidx_meas hidx_law hnoise_meas hnoise_mem
        hnoise_mean hpair_indep hidx_noise_indep i m, ih, sumProdPi_succ, regParam_apply,
        oneSubRegParam_apply, show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]

private lemma integral_coord_onlineErr_sq_succ (b : HilbertBasis ℕ ℝ V) (A t σ : ℝ) (u : V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (i m : ℕ) :
    ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) (m + 1)) i : ℝ) ^ 2 ∂P =
      (regParam m) ^ 2 * (1 - ρ.real {i} * stepParam A t m * (2 - stepParam A t m)) *
        (∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ) ^ 2 ∂P) +
        2 * regParam m * oneSubRegParam m * (1 - ρ.real {i} * stepParam A t m) * b.repr u i *
          (∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i : ℝ) ∂P) +
        (oneSubRegParam m) ^ 2 * (b.repr u i) ^ 2 +
        ρ.real {i} * (regParam m) ^ 2 * (stepParam A t m) ^ 2 * σ ^ 2 := by
  let c : Ω₀ → ℝ := fun ω₀ ↦ b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
    (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i
  have hc_mem := coord_onlineErr_memLp b A t u hidx_meas hnoise_meas hnoise_mem i m
  have hc_meas := measurable_coord_onlineErr b A t u hidx_meas hnoise_meas i m
  have hlaw3 := coord_onlineErr_hasLaw_triple b A t u hidx_meas hidx_law hnoise_meas
    hpair_indep hidx_noise_indep i m
  have ⟨_, _, hφ2_sm, hφ2_int⟩ := integrable_coord_phi P ρ hc_meas hc_mem (hnoise_meas m)
    (hnoise_mem m) i (oneSubRegParam m * b.repr u i) (regParam m) (stepParam A t m)
  let φ2 : ℝ × (ℕ × ℝ) → ℝ := fun p ↦
    let δ : ℝ := if p.2.1 = i then 1 else 0
    (oneSubRegParam m * b.repr u i + regParam m * (1 - δ * stepParam A t m) * p.1 -
      regParam m * stepParam A t m * δ * p.2.2) ^ 2
  have hnext : (fun ω₀ ↦ (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) (m + 1)) i : ℝ) ^ 2) =
      fun ω₀ ↦ φ2 (c ω₀, (samplesIdx m ω₀, samplesNoise m ω₀)) :=
    funext fun ω₀ ↦ by dsimp only [φ2]; rw [coord_onlineErr_succ]
  have hlaw_int : ∫ ω₀, φ2 (c ω₀, (samplesIdx m ω₀, samplesNoise m ω₀)) ∂P =
      ∫ p : ℝ × (ℕ × ℝ), φ2 p ∂((P.map c).prod (ρ.prod (P.map (samplesNoise m)))) :=
    hlaw3.integral_comp hφ2_sm.aestronglyMeasurable
  have hinner : ∀ x : ℝ, ∫ z : ℕ × ℝ, φ2 (x, z) ∂(ρ.prod (P.map (samplesNoise m))) =
      (regParam m) ^ 2 * (1 - ρ.real {i} * stepParam A t m * (2 - stepParam A t m)) * x ^ 2 +
        2 * regParam m * oneSubRegParam m * (1 - ρ.real {i} * stepParam A t m) * b.repr u i * x +
        ((oneSubRegParam m) ^ 2 * (b.repr u i) ^ 2 +
          ρ.real {i} * (regParam m) ^ 2 * (stepParam A t m) ^ 2 * σ ^ 2) := by
    intro x
    set b1 := oneSubRegParam m * b.repr u i + regParam m * (1 - stepParam A t m) * x
    set b2 := oneSubRegParam m * b.repr u i + regParam m * x
    have hq1 := integral_quad_noise (hnoise_meas m) (hnoise_mem m) (hnoise_mean m) (hnoise_var m)
      (b1 ^ 2) (-2 * b1 * (regParam m * stepParam A t m)) ((regParam m * stepParam A t m) ^ 2)
    have hq2 := integral_quad_noise (hnoise_meas m) (hnoise_mem m) (hnoise_mean m) (hnoise_var m)
      (b2 ^ 2) 0 0
    have hφ_ite : (fun z : ℕ × ℝ ↦ φ2 (x, z)) = fun z : ℕ × ℝ ↦
        if z.1 = i then b1 ^ 2 + (-2 * b1 * (regParam m * stepParam A t m)) * z.2 +
          (regParam m * stepParam A t m) ^ 2 * z.2 ^ 2
        else b2 ^ 2 + 0 * z.2 + 0 * z.2 ^ 2 := by
      funext z; dsimp only [φ2, b1, b2]; split_ifs <;> ring
    rw [hφ_ite, integral_ite_prod_nat i hq1.1 hq2.1, hq1.2, hq2.2]; dsimp only [b1, b2]; ring
  have hx1 : Integrable (fun x : ℝ ↦ x) (P.map c) :=
    (integrable_map_measure aestronglyMeasurable_id hc_meas.aemeasurable).mpr
      (hc_mem.integrable one_le_two)
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (P.map c) :=
    (integrable_map_measure (continuous_pow 2).stronglyMeasurable.aestronglyMeasurable
      hc_meas.aemeasurable).mpr hc_mem.integrable_sq
  have hcx1 : ∫ x : ℝ, x ∂(P.map c) = ∫ ω₀, c ω₀ ∂P :=
    ((hasLaw_map hc_meas.aemeasurable).integral_comp aestronglyMeasurable_id).symm
  have hcx2 : ∫ x : ℝ, x ^ 2 ∂(P.map c) = ∫ ω₀, (c ω₀) ^ 2 ∂P :=
    ((hasLaw_map hc_meas.aemeasurable).integral_comp
      (continuous_pow 2).stronglyMeasurable.aestronglyMeasurable).symm
  have hPc_univ : (P.map c).real Set.univ = 1 := by
    rw [measureReal_def, Measure.map_apply hc_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ, ENNReal.toReal_one]
  have h12 : Integrable (fun a : ℝ ↦
      regParam m ^ 2 * (1 - ρ.real {i} * stepParam A t m * (2 - stepParam A t m)) * a ^ 2 +
        2 * regParam m * oneSubRegParam m * (1 - ρ.real {i} * stepParam A t m) * b.repr u i * a)
      (P.map c) := (hx2.const_mul _).add (hx1.const_mul _)
  have hφ2_int' : Integrable φ2 ((P.map c).prod (ρ.prod (P.map (samplesNoise m)))) := hφ2_int
  have hlaw_int' : ∫ ω₀, φ2 (c ω₀, samplesIdx m ω₀, samplesNoise m ω₀) ∂P =
      ∫ p, φ2 p ∂((P.map c).prod (ρ.prod (P.map (samplesNoise m)))) := hlaw_int
  rw [hnext, hlaw_int', integral_prod _ hφ2_int', integral_congr_ae (ae_of_all _ hinner),
    integral_add h12 (integrable_const _),
    integral_add (hx2.const_mul _) (hx1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, hPc_univ, one_smul, hcx1, hcx2]
  ring

/-- Second-moment upper bound (`CA_LearningPaper...` line 1176). -/
theorem integral_coord_onlineErr_sq_le (b : HilbertBasis ℕ ℝ V) {A t : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ht : 0 ≤ t) (σ : ℝ) (u : V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (i : ℕ) :
    ∀ m : ℕ,
      ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P ≤
        ((m : ℝ) + 1) ^ (-2 : ℤ) *
          (2 * (b.repr u i) ^ 2 *
              ∑ k ∈ Finset.range (m + 1),
                prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k +
            ρ.real {i} * σ ^ 2 *
              ∑ k ∈ Finset.range m,
                ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t (ρ.real {i}) (k + 1) m) := by
  let E2 : ℕ → ℝ := fun m ↦ ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
    (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P
  have hmain : ∀ m : ℕ, ((m : ℝ) + 1) ^ 2 * E2 m ≤
      2 * (b.repr u i) ^ 2 * ∑ k ∈ Finset.range (m + 1),
        prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k +
      ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range m,
        ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t (ρ.real {i}) (k + 1) m := by
    intro m; induction m with
    | zero =>
        simp only [E2, Nat.cast_zero, zero_add, one_pow, one_mul, onlineErr_zero, sub_zero,
          integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          Finset.range_one, Finset.sum_singleton, le_rfl, prodPi_of_le, sumProdPi_zero, mul_one,
          Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        nlinarith [sq_nonneg (b.repr u i)]
    | succ m ih =>
        have hrec := integral_coord_onlineErr_sq_succ b A t σ u hidx_meas hidx_law hnoise_meas
          hnoise_mem hnoise_mean hnoise_var hpair_indep hidx_noise_indep i m
        have hmean := integral_coord_onlineErr_eq b A t u hidx_meas hidx_law hnoise_meas hnoise_mem
          hnoise_mean hpair_indep hidx_noise_indep i m
        have hρ0 : 0 ≤ ρ.real {i} := measureReal_nonneg
        have hρ1 := measureReal_singleton_le_one ρ i
        have hμ0 : 0 ≤ stepParam A t m := by rw [stepParam_apply]; positivity
        have hμ1 : stepParam A t m ≤ 1 := (stepParam_le hA0 ht m).trans hA1
        have h1m_nn : 0 ≤ 1 - ρ.real {i} * stepParam A t m := by nlinarith
        have h2m_le : 1 - ρ.real {i} * stepParam A t m * (2 - stepParam A t m) ≤
            1 - ρ.real {i} * stepParam A t m := by nlinarith [mul_nonneg hρ0 hμ0]
        have hem_nn : 0 ≤ ((m : ℝ) + 1) ^ 2 * E2 m :=
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hscaled : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * E2 (m + 1) =
            (1 - ρ.real {i} * stepParam A t m * (2 - stepParam A t m)) *
              (((m : ℝ) + 1) ^ 2 * E2 m) +
              (b.repr u i) ^ 2 * (2 * (1 - ρ.real {i} * stepParam A t m) *
                sumProdPi A t (ρ.real {i}) m + 1) +
              ρ.real {i} * ((m : ℝ) + 1) ^ 2 * (stepParam A t m) ^ 2 * σ ^ 2 := by
          have he2 : E2 (m + 1) = _ := hrec
          rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring, he2, hmean,
            regParam_apply, oneSubRegParam_apply]
          field_simp [hm1]; ring
        have hbias_le : (b.repr u i) ^ 2 * (2 * (1 - ρ.real {i} * stepParam A t m) *
            sumProdPi A t (ρ.real {i}) m + 1) ≤
            2 * (b.repr u i) ^ 2 * sumProdPi A t (ρ.real {i}) (m + 1) := by
          rw [sumProdPi_succ]; nlinarith [sq_nonneg (b.repr u i)]
        have hsum_bias : (1 - ρ.real {i} * stepParam A t m) * ∑ k ∈ Finset.range (m + 1),
              prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k +
            sumProdPi A t (ρ.real {i}) (m + 1) = ∑ k ∈ Finset.range (m + 2),
              prodPi A t (ρ.real {i}) k (m + 1) * sumProdPi A t (ρ.real {i}) k := by
          symm; rw [Finset.sum_range_succ, prodPi_of_le A t (ρ.real {i}) le_rfl, one_mul,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [prodPi_succ_right A t (ρ.real {i}) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
          ring
        have hsum_var : (1 - ρ.real {i} * stepParam A t m) * ∑ k ∈ Finset.range m,
              ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * prodPi A t (ρ.real {i}) (k + 1) m +
            ((m : ℝ) + 1) ^ 2 * (stepParam A t m) ^ 2 = ∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
                prodPi A t (ρ.real {i}) (k + 1) (m + 1) := by
          symm; rw [Finset.sum_range_succ, prodPi_of_le A t (ρ.real {i}) le_rfl, mul_one,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [prodPi_succ_right A t (ρ.real {i}) (Finset.mem_range.mp hk)]; ring
        have h1 := mul_le_mul_of_nonneg_right h2m_le hem_nn
        have h2 := mul_le_mul_of_nonneg_left ih h1m_nn
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * E2 (m + 1)
            ≤ (1 - ρ.real {i} * stepParam A t m) *
                (2 * (b.repr u i) ^ 2 * ∑ k ∈ Finset.range (m + 1),
                    prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k +
                  ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range m,
                    ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
                      prodPi A t (ρ.real {i}) (k + 1) m) +
                2 * (b.repr u i) ^ 2 * sumProdPi A t (ρ.real {i}) (m + 1) +
                ρ.real {i} * ((m : ℝ) + 1) ^ 2 * (stepParam A t m) ^ 2 * σ ^ 2 := by linarith
          _ = 2 * (b.repr u i) ^ 2 * ((1 - ρ.real {i} * stepParam A t m) *
                  ∑ k ∈ Finset.range (m + 1),
                    prodPi A t (ρ.real {i}) k m * sumProdPi A t (ρ.real {i}) k +
                  sumProdPi A t (ρ.real {i}) (m + 1)) +
                ρ.real {i} * σ ^ 2 * ((1 - ρ.real {i} * stepParam A t m) *
                  ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
                    prodPi A t (ρ.real {i}) (k + 1) m +
                  ((m : ℝ) + 1) ^ 2 * (stepParam A t m) ^ 2) := by ring
          _ = _ := by rw [hsum_bias, hsum_var]
  intro m
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  change E2 m ≤ _
  rw [show ((m : ℝ) + 1) ^ (-2 : ℤ) = (((m : ℝ) + 1) ^ 2)⁻¹ by norm_num [zpow_neg]]
  have hdiv := mul_le_mul_of_nonneg_left (hmain m) (inv_nonneg.mpr (sq_nonneg ((m : ℝ) + 1)))
  rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne'), one_mul] at hdiv

/-- Uniform bias-plus-variance coordinatewise second-moment lower bound via the identity
`1 - ρ μ (2 - μ) - (1 - ρ μ)^2 = ρ (1 - ρ) μ^2 ≥ 0`. -/
theorem integral_coord_onlineErr_sq_ge (b : HilbertBasis ℕ ℝ V) (A t σ : ℝ) (u : V)
    {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hidx_law : ∀ k, HasLaw (samplesIdx k) ρ P)
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P)
    (hnoise_mean : ∀ k, ∫ ω₀, samplesNoise k ω₀ ∂P = 0)
    (hnoise_var : ∀ k, ∫ ω₀, (samplesNoise k ω₀) ^ 2 ∂P = σ ^ 2)
    (hpair_indep : iIndepFun (fun k ω₀ ↦ (samplesIdx k ω₀, samplesNoise k ω₀)) P)
    (hidx_noise_indep : ∀ k, IndepFun (samplesIdx k) (samplesNoise k) P) (i : ℕ) :
    ∀ m : ℕ,
      (∫ ω₀, b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i ∂P) ^ 2 +
        ((m : ℝ) + 1) ^ (-2 : ℤ) * (ρ.real {i} * σ ^ 2 *
          ∑ k ∈ Finset.range m,
            ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
              (prodPi A t (ρ.real {i}) (k + 1) m) ^ 2) ≤
        ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P := by
  let E2 : ℕ → ℝ := fun m ↦ ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam
    (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P
  let E1 : ℕ → ℝ := fun m ↦ ∫ ω₀, b.repr (onlineErr (consFeatureMap b) regParam
    (stepParam A t) 0 u (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i ∂P
  have hvar : ∀ m : ℕ, ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range m,
      ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t (ρ.real {i}) (k + 1) m) ^ 2 ≤
      ((m : ℝ) + 1) ^ 2 * (E2 m - (E1 m) ^ 2) := by
    intro m; induction m with
    | zero => simp [E1, E2]
    | succ m ih =>
        have hrec2 := integral_coord_onlineErr_sq_succ b A t σ u hidx_meas hidx_law hnoise_meas
          hnoise_mem hnoise_mean hnoise_var hpair_indep hidx_noise_indep i m
        have hrec1 := integral_coord_onlineErr_succ b A t u hidx_meas hidx_law hnoise_meas
          hnoise_mem hnoise_mean hpair_indep hidx_noise_indep i m
        have hρ0 : 0 ≤ ρ.real {i} := measureReal_nonneg
        have hρ1 := measureReal_singleton_le_one ρ i
        have hE2_nn : 0 ≤ E2 m := integral_nonneg fun _ ↦ sq_nonneg _
        have hdiff_id : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (E2 (m + 1) - (E1 (m + 1)) ^ 2) =
            (1 - ρ.real {i} * stepParam A t m) ^ 2 * (((m : ℝ) + 1) ^ 2 * (E2 m - (E1 m) ^ 2)) +
              ((m : ℝ) + 1) ^ 2 * ρ.real {i} * (1 - ρ.real {i}) * (stepParam A t m) ^ 2 * E2 m +
              ρ.real {i} * ((m : ℝ) + 1) ^ 2 * (stepParam A t m) ^ 2 * σ ^ 2 := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have he2 : E2 (m + 1) = _ := hrec2
          have he1 : E1 (m + 1) = _ := hrec1
          rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring, he2, he1,
            regParam_apply, oneSubRegParam_apply]
          field_simp [hm1]; ring
        have hextra_nn : 0 ≤ ((m : ℝ) + 1) ^ 2 * ρ.real {i} * (1 - ρ.real {i}) *
            (stepParam A t m) ^ 2 * E2 m :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hρ0)
            (sub_nonneg.mpr hρ1)) (sq_nonneg _)) hE2_nn
        have hstep := mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - ρ.real {i} * stepParam A t m))
        have hsum_id : (1 - ρ.real {i} * stepParam A t m) ^ 2 * ∑ k ∈ Finset.range m,
              ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 * (prodPi A t (ρ.real {i}) (k + 1) m) ^ 2 +
            ((m : ℝ) + 1) ^ 2 * (stepParam A t m) ^ 2 = ∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
                (prodPi A t (ρ.real {i}) (k + 1) (m + 1)) ^ 2 := by
          symm; rw [Finset.sum_range_succ, prodPi_of_le A t (ρ.real {i}) le_rfl, one_pow, mul_one,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [prodPi_succ_right A t (ρ.real {i}) (Finset.mem_range.mp hk), mul_pow]; ring
        calc ρ.real {i} * σ ^ 2 * ∑ k ∈ Finset.range (m + 1),
              ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
                (prodPi A t (ρ.real {i}) (k + 1) (m + 1)) ^ 2
            = (1 - ρ.real {i} * stepParam A t m) ^ 2 * (ρ.real {i} * σ ^ 2 *
                ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 *
                  (prodPi A t (ρ.real {i}) (k + 1) m) ^ 2) +
                ρ.real {i} * ((m : ℝ) + 1) ^ 2 * (stepParam A t m) ^ 2 * σ ^ 2 := by
              rw [← hsum_id]; ring
          _ ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (E2 (m + 1) - (E1 (m + 1)) ^ 2) := by
              linarith [hdiff_id, hextra_nn, hstep]
  intro m
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hz : ((m : ℝ) + 1) ^ (-2 : ℤ) = (((m : ℝ) + 1) ^ 2)⁻¹ := by norm_num [zpow_neg]
  have hdiv := mul_le_mul_of_nonneg_left (hvar m) (inv_nonneg.mpr (sq_nonneg ((m : ℝ) + 1)))
  have hcancel : (((m : ℝ) + 1) ^ 2)⁻¹ * (((m : ℝ) + 1) ^ 2 * (E2 m - (E1 m) ^ 2)) =
      E2 m - (E1 m) ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne'), one_mul]
  change (E1 m) ^ 2 + _ ≤ E2 m; rw [hz]; linarith

private lemma coord_sq_lintegral_ne_top (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsFiniteMeasure P] (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    {sBar : ℝ} (hsBar : sBar ≤ 0) {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P) (m : ℕ) :
    (∀ i, AEStronglyMeasurable (fun ω₀ ↦ (ρ.real {i}) ^ (-sBar) * (b.repr (onlineErr
      (consFeatureMap b) regParam (stepParam A t) 0 u
      (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2) P) ∧
      (∑' i : ℕ, ∫⁻ ω₀, ‖(ρ.real {i}) ^ (-sBar) * (b.repr (onlineErr
        (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2‖ₑ ∂P ≠ ∞) ∧
      (∑' i : ℕ, ∫⁻ ω₀, ENNReal.ofReal ((ρ.real {i}) ^ (-sBar) * (b.repr (onlineErr
        (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2) ∂P < ∞) := by
  let e : Ω₀ → V := fun ω₀ ↦ onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
    (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m
  let f : ℕ → Ω₀ → ℝ := fun i ω₀ ↦ (ρ.real {i}) ^ (-sBar) * (b.repr (e ω₀) i) ^ 2
  have he_sm : AEStronglyMeasurable e P := by
    have heq : e = fun ω₀ ↦ u - onlineSeq (consFeatureMap b) regParam (stepParam A t) 0
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m :=
      funext fun ω₀ ↦ onlineErr_def _ _ _ _ _ _ _
    rw [heq]; exact aestronglyMeasurable_const.sub
      (aeStronglyMeasurable_consOnlineSeq b A t u P hidx_meas hnoise_meas m)
  have hf_sm : ∀ i : ℕ, AEStronglyMeasurable (f i) P := fun i ↦ by
    have heq : f i = fun ω₀ ↦ (ρ.real {i}) ^ (-sBar) * ⟪b i, e ω₀⟫ ^ 2 :=
      funext fun ω₀ ↦ by dsimp only [f]; rw [b.repr_apply_apply]
    rw [heq]; exact ((aestronglyMeasurable_const.inner he_sm).pow 2).const_mul _
  have he_sq_int : Integrable (fun ω₀ ↦ ‖e ω₀‖ ^ 2) P :=
    (memLp_consOnlineErr b A t u hidx_meas hnoise_meas hnoise_mem m).norm.integrable_sq
  have hpt_le : ∀ ω₀ : Ω₀, ∑' i : ℕ, ENNReal.ofReal (f i ω₀) ≤ ENNReal.ofReal (‖e ω₀‖ ^ 2) := by
    intro ω₀
    have hsum_v : Summable fun i : ℕ ↦ (b.repr (e ω₀) i) ^ 2 := by
      simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        b.summable_norm_sq_inner (e ω₀)
    have htsum_v : ∑' i : ℕ, (b.repr (e ω₀) i) ^ 2 = ‖e ω₀‖ ^ 2 := by
      simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        b.tsum_norm_sq_inner (e ω₀)
    have hterm_le : ∀ i : ℕ, f i ω₀ ≤ (b.repr (e ω₀) i) ^ 2 := fun i ↦ by
      have hpow := Real.rpow_le_one (measureReal_nonneg (μ := ρ) (s := {i}))
        (measureReal_singleton_le_one ρ i) (neg_nonneg.mpr hsBar)
      simpa [f] using mul_le_mul_of_nonneg_right hpow (sq_nonneg (b.repr (e ω₀) i))
    have hsum_f : Summable fun i : ℕ ↦ f i ω₀ := Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (sq_nonneg _)) hterm_le hsum_v
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (sq_nonneg _)) hsum_f]
    exact ENNReal.ofReal_le_ofReal ((hsum_f.tsum_le_tsum hterm_le hsum_v).trans_eq htsum_v)
  have hfin_e : ∫⁻ ω₀, ENNReal.ofReal (‖e ω₀‖ ^ 2) ∂P < ∞ := by
    have heq : (fun ω₀ ↦ ENNReal.ofReal (‖e ω₀‖ ^ 2)) = fun ω₀ ↦ ‖‖e ω₀‖ ^ 2‖ₑ :=
      funext fun ω₀ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]; exact he_sq_int.hasFiniteIntegral
  have hlt : ∑' i : ℕ, ∫⁻ ω₀, ENNReal.ofReal (f i ω₀) ∂P < ∞ := by
    rw [← lintegral_tsum (fun i ↦ (hf_sm i).aemeasurable.ennreal_ofReal)]
    exact lt_of_le_of_lt (lintegral_mono hpt_le) hfin_e
  refine ⟨hf_sm, ?_, hlt⟩
  have hcongr : (∑' i : ℕ, ∫⁻ ω₀, ‖f i ω₀‖ₑ ∂P) =
      ∑' i : ℕ, ∫⁻ ω₀, ENNReal.ofReal (f i ω₀) ∂P :=
    tsum_congr fun i ↦ lintegral_congr fun ω₀ ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (sq_nonneg _))]
  exact hcongr ▸ hlt.ne

/-- Summability of the weighted coordinate second-moment series in `\label{OnlineCONS2}`. -/
theorem summable_integral_coord_onlineErr_sq (b : HilbertBasis ℕ ℝ V) (A t : ℝ) (u : V)
    {P : Measure Ω₀} [IsFiniteMeasure P] {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    {sBar : ℝ} (hsBar : sBar ≤ 0) {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P) (m : ℕ) :
    Summable fun i : ℕ ↦ (ρ.real {i}) ^ (-sBar) *
      ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P := by
  obtain ⟨_, _, hlt⟩ :=
    coord_sq_lintegral_ne_top b A t u ρ hsBar hidx_meas hnoise_meas hnoise_mem m
  have hint : ∀ i : ℕ, Integrable (fun ω₀ ↦ (ρ.real {i}) ^ (-sBar) *
      (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2) P := fun i ↦
    (coord_onlineErr_memLp b A t u hidx_meas hnoise_meas hnoise_mem i m).integrable_sq.const_mul _
  have hofReal : ∀ i : ℕ,
      ENNReal.ofReal ((ρ.real {i}) ^ (-sBar) *
        ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P) =
        ∫⁻ ω₀, ENNReal.ofReal ((ρ.real {i}) ^ (-sBar) *
          (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
            (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2) ∂P := fun i ↦ by
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hint i)
      (ae_of_all P fun _ ↦ mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (sq_nonneg _))
  have hsum_ne : ∑' i : ℕ, ENNReal.ofReal ((ρ.real {i}) ^ (-sBar) *
      ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
        (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P) ≠ ⊤ := by
    rw [tsum_congr hofReal]; exact hlt.ne
  exact (ENNReal.summable_toReal hsum_ne).congr fun i ↦ ENNReal.toReal_ofReal
    (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Tonelli coordinate expansion of `E[‖e^{(m)}‖_{V_{P_ρ}^{sBar}}^2]`. -/
theorem integral_spectralScaleNorm_sq_eq_tsum [SeparableSpace V] (b : HilbertBasis ℕ ℝ V)
    (A t : ℝ) (u : V) {P : Measure Ω₀} [IsProbabilityMeasure P] {ρ : Measure ℕ}
    [IsProbabilityMeasure ρ] {Λ : ℝ} (hmeas : IsWeaklyMeasurableFeature (consFeatureMap b))
    (hbdd : IsBoundedFeature (consFeatureMap b) Λ) (hρ : ∀ i : ℕ, 0 < ρ.real {i})
    {sBar : ℝ} (hsBar : sBar ≤ 0) {samplesIdx : ℕ → Ω₀ → ℕ} {samplesNoise : ℕ → Ω₀ → ℝ}
    (hidx_meas : ∀ k, Measurable (samplesIdx k))
    (hnoise_meas : ∀ k, Measurable (samplesNoise k))
    (hnoise_mem : ∀ k, MemLp (samplesNoise k) 2 P) (m : ℕ) :
    ∫ ω₀, ((covOp (consFeatureMap b) ρ hmeas hbdd).spectralScaleNorm sBar
        (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m)) ^ 2 ∂P =
      ∑' i : ℕ, (ρ.real {i}) ^ (-sBar) *
        ∫ ω₀, (b.repr (onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
          (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m) i) ^ 2 ∂P := by
  let e : Ω₀ → V := fun ω₀ ↦ onlineErr (consFeatureMap b) regParam (stepParam A t) 0 u
    (fun k ↦ consSamples b u samplesIdx samplesNoise k ω₀) m
  obtain ⟨hf_sm, hfin_tsum, _⟩ :=
    coord_sq_lintegral_ne_top b A t u ρ hsBar hidx_meas hnoise_meas hnoise_mem m
  have htsum_eq : (fun ω₀ ↦ ((covOp (consFeatureMap b) ρ hmeas hbdd).spectralScaleNorm sBar
      (e ω₀)) ^ 2) =
      fun ω₀ ↦ ∑' i : ℕ, (ρ.real {i}) ^ (-sBar) * (b.repr (e ω₀) i) ^ 2 :=
    funext fun ω₀ ↦ spectralScaleNorm_consFeatureMap_sq_eq_tsum b ρ hmeas hbdd hρ sBar (e ω₀)
  change ∫ ω₀, ((covOp (consFeatureMap b) ρ hmeas hbdd).spectralScaleNorm sBar (e ω₀)) ^ 2 ∂P = _
  rw [htsum_eq, integral_tsum hf_sm hfin_tsum]
  exact tsum_congr fun i ↦ integral_const_mul _ _

end CoordinateRecursions

end CONSRecursions

end Papers.arxiv_2309_07779
