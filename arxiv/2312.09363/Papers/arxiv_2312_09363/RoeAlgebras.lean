module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Topology.Algebra.NonUnitalStarAlgebra
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2312_09363.CellPartition
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Roe and Špakula Roe $C^*$-Algebras on $L^2(X, \mu)$

Formalization of Section 2 (lines 230–275) of V. Manuilov, *A continuous field of Roe algebras*,
`arXiv:2312.09363` (2025-03-05 revision): the multiplication representation
$\pi : C_0(X, \mathbb{C}) \to \mathcal{B}(L^2(X, \mu))$ (non-degeneracy and ampleness), locally
compact and finite-propagation operators, the Roe $C^*$-algebra $C^*(X, L^2(X, \mu))$, Špakula's
uniformly approximable families and uniformly locally compact subalgebra
$C^*_k(X) \subseteq C^*(X)$, their compact-space specialization to $\mathbb{K}(L^2(X, \mu))$, and
cell-matrix block and coordinate-projection primitives.

## Main declarations

* `mulC0CLM`, `mulC0Hom`, `exists_hasCompactSupport_norm_sub_le`, `dense_span_mulC0Hom_range`,
  `eq_zero_of_isCompactOperator_mulC0Hom`: multiplication representation, compact-support
  approximation, non-degeneracy, and ampleness.
* `IsLocallyCompactL2`, `HasPropagationLEL2`, `HasFinitePropagationL2`, `algebraicRoeL2Subalgebra`,
  `roeL2Subalgebra`, `RoeL2Algebra`, `mem_roeL2Subalgebra_iff_isCompactOperator`: Roe $C^*$-algebra.
* `IsUniformlyApproximable`, `isUniformlyApproximable_iff_singularValue`,
  `IsUniformlyLocallyCompactL2`, `algebraicSpakulaRoeSubalgebra`, `spakulaRoeSubalgebra`,
  `SpakulaRoeAlgebra`, `spakulaRoeSubalgebra_le_roeL2Subalgebra`: Špakula's $C^*_k(X)$.
* `cellMatrixBlock`, `ell2NatProj`, `trivializedCellProj`: cell-matrix blocks and projections.

## Source correspondence

* `\label{S2}` (`\label{0}`, lines 234–244) — `mulC0Hom`,
  `dense_span_mulC0Hom_range`, `eq_zero_of_isCompactOperator_mulC0Hom`, `roeL2Subalgebra`.
* `\label{S2}` (lines 250–255) — `IsUniformlyApproximable`, `IsUniformlyLocallyCompactL2`,
  `spakulaRoeSubalgebra`.
* `\label{S2}` (lines 270–272) — `cellMatrixBlock`, `ell2NatProj`, `trivializedCellProj`.

## Formalization Notes

* None in this module (line 272 cell-matrix characterization is analyzed separately).
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal Topology
open scoped ZeroAtInfty

namespace Papers.arxiv_2312_09363

/-! ### Multiplication Representation `π : C₀(X, ℂ) →⋆ₙₐ[ℂ] B(L²(X, μ))` -/

section MultiplicationRep

private lemma eLpNorm_mul_bounded_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {φ : α → ℂ} {C : ℝ} (hφ : AEStronglyMeasurable φ ν) (hbd : ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    (ξ : Lp ℂ 2 ν) : eLpNorm (fun x ↦ φ x * ξ x) 2 ν ≤ ENNReal.ofReal C * eLpNorm ξ 2 ν :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hφ.mul (Lp.aestronglyMeasurable ξ))
    (hbd.mono fun x hx ↦ by
      rw [Pi.mul_apply, norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)) 2

private lemma memLp_mul_bounded {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {φ : α → ℂ} {C : ℝ} (hφ : AEStronglyMeasurable φ ν) (hbd : ∀ᵐ x ∂ν, ‖φ x‖ ≤ C)
    (ξ : Lp ℂ 2 ν) : MemLp (fun x ↦ φ x * ξ x) 2 ν :=
  (eLpNorm_mul_bounded_le hφ hbd ξ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top ξ))

private noncomputable def mkMulCLM {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {φ : α → ℂ} {C : ℝ} (hC : 0 ≤ C) (hφ : AEStronglyMeasurable φ ν)
    (hbd : ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ (memLp_mul_bounded hφ hbd ξ).toLp (fun x ↦ φ x * ξ x)
      map_add' := fun ξ η ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_bounded hφ hbd (ξ + η)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_bounded hφ hbd ξ).toLp _) ((memLp_mul_bounded hφ hbd η).toLp _),
          (memLp_mul_bounded hφ hbd ξ).coeFn_toLp, (memLp_mul_bounded hφ hbd η).coeFn_toLp,
          Lp.coeFn_add ξ η] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c ξ ↦ Lp.ext <| by
        filter_upwards [(memLp_mul_bounded hφ hbd (c • ξ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_bounded hφ hbd ξ).toLp _),
          (memLp_mul_bounded hφ hbd ξ).coeFn_toLp, Lp.coeFn_smul c ξ] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    C fun ξ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top ξ))
        (eLpNorm_mul_bounded_le hφ hbd ξ)).trans_eq <| by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

private lemma coeFn_mkMulCLM {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {φ : α → ℂ} {C : ℝ} (hC : 0 ≤ C) (hφ : AEStronglyMeasurable φ ν)
    (hbd : ∀ᵐ x ∂ν, ‖φ x‖ ≤ C) (ξ : Lp ℂ 2 ν) :
    (mkMulCLM ν hC hφ hbd ξ : α → ℂ) =ᵐ[ν] fun x ↦ φ x * ξ x :=
  (memLp_mul_bounded hφ hbd ξ).coeFn_toLp

/-- Compact-support approximation in `C₀(X, ℂ)` via radial shrinkage: every `f : C₀(X, ℂ)` is
uniformly approximated within `ε > 0` by a compactly supported `g : C₀(X, ℂ)` with
`tsupport g ⊆ tsupport f` and `‖g‖ ≤ ‖f‖`. -/
theorem exists_hasCompactSupport_norm_sub_le {X : Type*} [TopologicalSpace X]
    (f : C₀(X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C₀(X, ℂ), HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      ‖g‖ ≤ ‖f‖ ∧ ‖f - g‖ ≤ ε := by
  let φ : ℂ → ℂ := fun z ↦ (max (‖z‖ - ε) 0 / ‖z‖ : ℝ) • z
  have hφ0 : ∀ z : ℂ, ‖z‖ ≤ ε → φ z = 0 := fun z hz ↦ by
    simp [φ, max_eq_right (sub_nonpos.mpr hz)]
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hz : ‖z‖ < ε
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      exact (hφ0 w hw.le).symm
    · exact (((continuousAt_id.norm.sub continuousAt_const).max continuousAt_const).div
        continuousAt_id.norm (hε.trans_le (not_lt.mp hz)).ne').smul continuousAt_id
  let S : Set X := {x : X | ε ≤ ‖f x‖}
  have hS_closed : IsClosed S := isClosed_le continuous_const f.continuous.norm
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
    ((zero_at_infty f).eventually (Metric.ball_mem_nhds (0 : ℂ) hε))
  have hS_comp : IsCompact S := hK_comp.of_isClosed_subset hS_closed fun x hx ↦ by
    by_contra hxK
    exact (show ‖f x‖ < ε by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hxK).not_ge hx
  have hg0 : ∀ x ∉ S, φ (f x) = 0 := fun x hx ↦ hφ0 (f x) (le_of_not_ge hx)
  let g : C₀(X, ℂ) :=
    { toFun := fun x ↦ φ (f x)
      continuous_toFun := hφ_cont.comp f.continuous
      zero_at_infty' := tendsto_nhds_of_eventually_eq <|
        Filter.mem_cocompact.mpr ⟨S, hS_comp, hg0⟩ }
  refine ⟨g, hS_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ by by_contra hxS; exact hx (hg0 x hxS)) hS_closed),
    closure_mono (fun x hx hfx ↦ hx <| by
      change φ (f x) = 0; rw [hfx]; exact hφ0 0 (by simpa using hε.le)), ?_, ?_⟩
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (norm_nonneg f)]
    intro x; change ‖φ (f x)‖ ≤ ‖f‖
    by_cases hx : ‖f x‖ ≤ ε
    · rw [hφ0 (f x) hx, norm_zero]; exact norm_nonneg f
    · have hgt : ε < ‖f x‖ := lt_of_not_ge hx
      have hpos : 0 < ‖f x‖ := hε.trans hgt
      have h1 : ‖φ (f x)‖ = ‖f x‖ - ε := by
        simp only [φ, norm_smul, Real.norm_eq_abs, max_eq_left (sub_pos.mpr hgt).le,
          abs_of_nonneg (div_nonneg (sub_pos.mpr hgt).le hpos.le), div_mul_cancel₀ _ hpos.ne']
      have hfx : ‖f x‖ ≤ ‖f‖ := f.toBCF.norm_coe_le_norm x
      linarith
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hε.le]
    intro x; change ‖f x - φ (f x)‖ ≤ ε
    by_cases hx : ‖f x‖ ≤ ε
    · rw [hφ0 (f x) hx, sub_zero]; exact hx
    · have hgt : ε < ‖f x‖ := lt_of_not_ge hx
      have hpos : 0 < ‖f x‖ := hε.trans hgt
      have hdiff : f x - φ (f x) = (ε / ‖f x‖ : ℝ) • f x := by
        have hcoef : (1 : ℝ) - (‖f x‖ - ε) / ‖f x‖ = ε / ‖f x‖ := by field_simp; ring
        rw [← hcoef, sub_smul, one_smul]; simp [φ, max_eq_left (sub_pos.mpr hgt).le]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε.le hpos.le),
        div_mul_cancel₀ _ hpos.ne']

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Pointwise multiplication by `f : C₀(X, ℂ)` as a bounded linear operator on `Lp ℂ 2 μ`. -/
noncomputable def mulC0CLM (μ : Measure X) (f : C₀(X, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  mkMulCLM μ (norm_nonneg f) f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ f.toBCF.norm_coe_le_norm x)

theorem coeFn_mulC0CLM (μ : Measure X) (f : C₀(X, ℂ)) (ξ : Lp ℂ 2 μ) :
    (mulC0CLM μ f ξ : X → ℂ) =ᵐ[μ] fun x ↦ f x * ξ x := by rw [mulC0CLM]; exact coeFn_mkMulCLM ..

theorem norm_mulC0CLM_le (μ : Measure X) (f : C₀(X, ℂ)) : ‖mulC0CLM μ f‖ ≤ ‖f‖ := by
  rw [mulC0CLM, mkMulCLM]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

@[simp]
theorem mulC0CLM_zero (μ : Measure X) : mulC0CLM μ (0 : C₀(X, ℂ)) = 0 :=
  ContinuousLinearMap.ext fun ξ ↦ Lp.ext <| by
    simp only [zero_apply]
    filter_upwards [coeFn_mulC0CLM μ 0 ξ, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
    rw [h1, h2, zero_apply, zero_mul, Pi.zero_apply]

theorem mulC0CLM_add (μ : Measure X) (f g : C₀(X, ℂ)) :
    mulC0CLM μ (f + g) = mulC0CLM μ f + mulC0CLM μ g :=
  ContinuousLinearMap.ext fun ξ ↦ Lp.ext <| by
    simp only [add_apply]
    filter_upwards [coeFn_mulC0CLM μ (f + g) ξ, Lp.coeFn_add (mulC0CLM μ f ξ) (mulC0CLM μ g ξ),
      coeFn_mulC0CLM μ f ξ, coeFn_mulC0CLM μ g ξ] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, add_apply, add_mul]

theorem mulC0CLM_smul (μ : Measure X) (c : ℂ) (f : C₀(X, ℂ)) :
    mulC0CLM μ (c • f) = c • mulC0CLM μ f :=
  ContinuousLinearMap.ext fun ξ ↦ Lp.ext <| by
    simp only [smul_apply]
    filter_upwards [coeFn_mulC0CLM μ (c • f) ξ, Lp.coeFn_smul c (mulC0CLM μ f ξ),
      coeFn_mulC0CLM μ f ξ] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem mulC0CLM_mul (μ : Measure X) (f g : C₀(X, ℂ)) :
    mulC0CLM μ (f * g) = (mulC0CLM μ f).comp (mulC0CLM μ g) :=
  ContinuousLinearMap.ext fun ξ ↦ Lp.ext <| by
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [coeFn_mulC0CLM μ (f * g) ξ, coeFn_mulC0CLM μ f (mulC0CLM μ g ξ),
      coeFn_mulC0CLM μ g ξ] with x h1 h2 h3
    rw [h1, h2, h3, mul_apply, mul_assoc]

theorem mulC0CLM_star (μ : Measure X) (f : C₀(X, ℂ)) :
    star (mulC0CLM μ f) = mulC0CLM μ (star f) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ξ η ↦ ?_
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulC0CLM μ (star f) ξ, coeFn_mulC0CLM μ f η] with x h1 h2
  rw [h1, h2, ZeroAtInftyContinuousMap.star_apply, RCLike.inner_apply, RCLike.inner_apply]
  simp only [starRingEnd_apply, star_mul', star_star]; ring

/-- The multiplication non-unital `*`-representation
`C₀(X, ℂ) →⋆ₙₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)`. -/
noncomputable def mulC0Hom (μ : Measure X) : C₀(X, ℂ) →⋆ₙₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun := mulC0CLM μ; map_smul' := mulC0CLM_smul μ; map_zero' := mulC0CLM_zero μ
  map_add' := mulC0CLM_add μ; map_mul' := mulC0CLM_mul μ; map_star' f := (mulC0CLM_star μ f).symm

@[simp]
theorem mulC0Hom_apply (μ : Measure X) (f : C₀(X, ℂ)) : mulC0Hom μ f = mulC0CLM μ f := by
  rw [mulC0Hom]; rfl

theorem mulC0Hom_comp (μ : Measure X) (f g : C₀(X, ℂ)) :
    (mulC0Hom μ f).comp (mulC0Hom μ g) = mulC0Hom μ (f * g) := by
  simp only [mulC0Hom_apply, mulC0CLM_mul]

theorem norm_mulC0Hom_le (μ : Measure X) (f : C₀(X, ℂ)) : ‖mulC0Hom μ f‖ ≤ ‖f‖ := by
  rw [mulC0Hom_apply]; exact norm_mulC0CLM_le μ f

private lemma tendsto_mulC0Hom_compactSupport_approx (μ : Measure X) (f : C₀(X, ℂ)) :
    ∃ fk : ℕ → C₀(X, ℂ), (∀ k, HasCompactSupport (fk k) ∧ tsupport (fk k) ⊆ tsupport f) ∧
      Tendsto (fun k ↦ mulC0Hom μ (fk k)) atTop (𝓝 (mulC0Hom μ f)) := by
  choose fk hcomp hsub _ hdist using
    fun k : ℕ ↦ exists_hasCompactSupport_norm_sub_le f (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨fk, fun k ↦ ⟨hcomp k, hsub k⟩, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))⟩
  rw [norm_sub_rev, ← map_sub]; exact (norm_mulC0Hom_le μ (f - fk k)).trans (hdist k)

end MultiplicationRep

/-! ### Cutoff Functions, Non-Degeneracy, and Ampleness -/

section NondegeneracyAndAmpleness

private noncomputable def radialCutoffC0 {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (x₀ : X) (n : ℕ) : C₀(X, ℂ) where
  toFun x := ((max 0 (min 1 ((n : ℝ) + 1 - dist x x₀)) : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp <|
    continuous_const.max <| continuous_const.min <|
      continuous_const.sub (continuous_id.dist continuous_const)
  zero_at_infty' := tendsto_nhds_of_eventually_eq <| Filter.mem_cocompact.mpr
    ⟨closedBall x₀ ((n : ℝ) + 1), isCompact_closedBall x₀ _, fun x hx ↦ by
      have hgt : (n : ℝ) + 1 < dist x x₀ := not_le.mp (by simpa [mem_closedBall] using hx)
      change ((max (0 : ℝ) (min 1 ((n : ℝ) + 1 - dist x x₀)) : ℝ) : ℂ) = 0
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), Complex.ofReal_zero]⟩

private lemma norm_radialCutoffC0_le_one {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (x₀ : X) (n : ℕ) : ‖radialCutoffC0 x₀ n‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  change ‖((max (0 : ℝ) (min 1 ((n : ℝ) + 1 - dist x x₀)) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private lemma radialCutoffC0_eq_one_of_dist_le {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (x₀ : X) (n : ℕ) {x : X} (hx : dist x x₀ ≤ n) : radialCutoffC0 x₀ n x = 1 := by
  change ((max (0 : ℝ) (min 1 ((n : ℝ) + 1 - dist x x₀)) : ℝ) : ℂ) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

private lemma radialCutoffC0_eq_zero_of_lt_dist {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (x₀ : X) (n : ℕ) {x : X} (hx : (n : ℝ) + 1 < dist x x₀) : radialCutoffC0 x₀ n x = 0 := by
  change ((max (0 : ℝ) (min 1 ((n : ℝ) + 1 - dist x x₀)) : ℝ) : ℂ) = 0
  rw [max_eq_left ((min_le_right _ _).trans (by linarith)), Complex.ofReal_zero]

private lemma tendsto_mulC0Hom_radialCutoffC0 {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (x₀ : X) (ξ : Lp ℂ 2 μ) :
    Tendsto (fun n ↦ mulC0Hom μ (radialCutoffC0 x₀ n) ξ) atTop (𝓝 ξ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖mulC0Hom μ (radialCutoffC0 x₀ n) ξ - ξ‖ ^ 2) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, ‖mulC0Hom μ (radialCutoffC0 x₀ n) ξ - ξ‖ ^ 2 =
        ∫ x, ‖(radialCutoffC0 x₀ n x - 1) * ξ x‖ ^ 2 ∂μ := fun n ↦ by
      have hre : ‖mulC0Hom μ (radialCutoffC0 x₀ n) ξ - ξ‖ ^ 2 =
          RCLike.re ⟪mulC0Hom μ (radialCutoffC0 x₀ n) ξ - ξ,
            mulC0Hom μ (radialCutoffC0 x₀ n) ξ - ξ⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mulC0Hom μ (radialCutoffC0 x₀ n) ξ) ξ,
        coeFn_mulC0CLM μ (radialCutoffC0 x₀ n) ξ] with x hsub hmul
      rw [hsub, Pi.sub_apply, mulC0Hom_apply, hmul, ← sub_one_mul, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simp_rw [hrew]; rw [← integral_zero X ℝ (μ := μ)]
    exact tendsto_integral_of_dominated_convergence
      (F := fun n x ↦ ‖(radialCutoffC0 x₀ n x - 1) * ξ x‖ ^ 2) (fun x ↦ ‖ξ x‖ ^ 2)
      (fun n ↦ (((radialCutoffC0 x₀ n).continuous.sub continuous_const).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable ξ)).norm.pow 2)
      ((Lp.memLp ξ).integrable_norm_pow (by norm_num))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hsub_le : ‖radialCutoffC0 x₀ n x - 1‖ ≤ 1 := by
          set t : ℝ := max 0 (min 1 ((n : ℝ) + 1 - dist x x₀))
          have ht0 : 0 ≤ t := le_max_left _ _
          have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
          change ‖((t : ℝ) : ℂ) - (1 : ℝ)‖ ≤ 1
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]
          linarith
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by nlinarith [norm_nonneg (radialCutoffC0 x₀ n x - 1)]))
      (Eventually.of_forall fun x ↦ by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (dist x x₀)
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        rw [radialCutoffC0_eq_one_of_dist_le x₀ n (hN.trans (by exact_mod_cast hn)),
          sub_self, zero_mul, norm_zero, sq, mul_zero])
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Non-degeneracy of the multiplication representation on a proper metric space:
`{mulC0Hom μ f ξ | f : C₀(X, ℂ), ξ : Lp ℂ 2 μ}` is dense in `Lp ℂ 2 μ`. -/
theorem dense_mulC0Hom_range {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) :
    Dense {v : Lp ℂ 2 μ | ∃ (f : C₀(X, ℂ)) (ξ : Lp ℂ 2 μ), v = mulC0Hom μ f ξ} := fun ξ ↦ by
  rcases isEmpty_or_nonempty X with hX | hne
  · exact subset_closure ⟨0, ξ, Lp.ext (Eventually.of_forall fun x ↦ hX.elim x)⟩
  · cases hne with | intro x₀ =>
    exact mem_closure_of_tendsto (tendsto_mulC0Hom_radialCutoffC0 μ x₀ ξ)
      (Eventually.of_forall fun n ↦ ⟨radialCutoffC0 x₀ n, ξ, rfl⟩)

/-- Non-degeneracy of the multiplication representation in linear-span form: the complex span of
`{mulC0Hom μ f ξ | f : C₀(X, ℂ), ξ : Lp ℂ 2 μ}` is dense in `Lp ℂ 2 μ`. -/
theorem dense_span_mulC0Hom_range {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) :
    Dense (Submodule.span ℂ
      {v : Lp ℂ 2 μ | ∃ (f : C₀(X, ℂ)) (ξ : Lp ℂ 2 μ), v = mulC0Hom μ f ξ} : Set (Lp ℂ 2 μ)) :=
  (dense_mulC0Hom_range μ).mono Submodule.subset_span

/-- Ampleness of the multiplication representation on a metric space without isolated points
carrying a locally finite open-positive Borel measure: if `mulC0Hom μ f` is compact, then `f = 0`.
-/
theorem eq_zero_of_isCompactOperator_mulC0Hom {X : Type*} [MetricSpace X] [PerfectSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {f : C₀(X, ℂ)} (hf : IsCompactOperator (mulC0Hom μ f)) : f = 0 := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, f x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (DFunLike.ext _ _ hall)
  set c : ℝ := ‖f x₀‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hx₀)
  obtain ⟨W, hx₀W, hW_open, hW_fin⟩ := μ.exists_isOpen_measure_lt_top x₀
  let U : Set X := W ∩ {x : X | c < ‖f x‖}
  have hU_open : IsOpen U := hW_open.inter (isOpen_lt continuous_const f.continuous.norm)
  have hnot_fd : ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict U)) :=
    CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace μ hU_open
      ⟨x₀, hx₀W, by dsimp [c]; linarith [norm_pos_iff.mpr hx₀]⟩
      ((measure_mono inter_subset_left).trans_lt hW_fin).ne
  have hbd : ∀ᵐ x ∂(μ.restrict U), ‖(f x)⁻¹‖ ≤ c⁻¹ :=
    (ae_restrict_mem hU_open.measurableSet).mono fun x hx ↦ by
      rw [norm_inv]; exact inv_anti₀ hc_pos hx.2.le
  let L : Lp ℂ 2 (μ.restrict U) →L[ℂ] Lp ℂ 2 (μ.restrict U) :=
    mkMulCLM (μ.restrict U) (inv_nonneg.mpr hc_pos.le)
      f.continuous.measurable.inv.aestronglyMeasurable hbd
  let S : Lp ℂ 2 (μ.restrict U) →L[ℂ] Lp ℂ 2 (μ.restrict U) :=
    (CellL2.restrictCLM ℂ μ U).comp
      ((mulC0Hom μ f).comp (CellL2.zeroExtendLI ℂ μ hU_open.measurableSet).toContinuousLinearMap)
  have hLS : L.comp S = ContinuousLinearMap.id ℂ (Lp ℂ 2 (μ.restrict U)) :=
    ContinuousLinearMap.ext fun g ↦ Lp.ext <| by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      filter_upwards [coeFn_mkMulCLM (μ.restrict U) (inv_nonneg.mpr hc_pos.le)
          f.continuous.measurable.inv.aestronglyMeasurable hbd (S g),
        CellL2.coeFn_restrictCLM ℂ μ (U := U)
          (mulC0Hom μ f (CellL2.zeroExtendLI ℂ μ hU_open.measurableSet g)),
        ae_restrict_of_ae (coeFn_mulC0CLM μ f (CellL2.zeroExtendLI ℂ μ hU_open.measurableSet g)),
        ae_restrict_of_ae (CellL2.coeFn_zeroExtendLI ℂ μ hU_open.measurableSet g),
        ae_restrict_mem hU_open.measurableSet] with x h1 h2 h3 h4 hxU
      change (mkMulCLM (μ.restrict U) _ _ hbd (S g) : X → ℂ) x = (g : X → ℂ) x
      rw [h1]
      dsimp only [S, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [h2, mulC0Hom_apply, h3, h4, indicator_of_mem hxU]
      exact inv_mul_cancel_left₀ (norm_pos_iff.mp (hc_pos.trans hxU.2)) _
  have hLS_comp : IsCompactOperator (L.comp S) :=
    ((hf.comp_clm (CellL2.zeroExtendLI ℂ μ hU_open.measurableSet).toContinuousLinearMap).clm_comp
      (CellL2.restrictCLM ℂ μ U)).clm_comp L
  rw [hLS] at hLS_comp
  exact hnot_fd (FiniteDimensional.of_isCompactOperator_id hLS_comp)

end NondegeneracyAndAmpleness

/-! ### Locally Compact Operators, Finite Propagation, and the Roe $C^*$-Algebra -/

section LocallyCompactAndPropagation

section LocallyCompactAPI

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma star_comp_mulC0Hom (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : C₀(X, ℂ)) :
    (Star.star T).comp (mulC0Hom μ f) = Star.star ((mulC0Hom μ (Star.star f)).comp T) := by
  change Star.star T * mulC0Hom μ f = Star.star (mulC0Hom μ (Star.star f) * T)
  rw [star_mul, ← map_star, star_star]

private lemma mulC0Hom_comp_star (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : C₀(X, ℂ)) :
    (mulC0Hom μ f).comp (Star.star T) = Star.star (T.comp (mulC0Hom μ (Star.star f))) := by
  change mulC0Hom μ f * Star.star T = Star.star (T * mulC0Hom μ (Star.star f))
  rw [star_mul, ← map_star, star_star]

/-- An operator `T` on `Lp ℂ 2 μ` is **locally compact** if `T ∘ π(f)` and `π(f) ∘ T` are compact
operators for every `f : C₀(X, ℂ)`. -/
def IsLocallyCompactL2 (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ f : C₀(X, ℂ),
    IsCompactOperator (T.comp (mulC0Hom μ f)) ∧ IsCompactOperator ((mulC0Hom μ f).comp T)

lemma isLocallyCompactL2_def (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsLocallyCompactL2 μ T = (∀ f : C₀(X, ℂ), IsCompactOperator (T.comp (mulC0Hom μ f)) ∧
      IsCompactOperator ((mulC0Hom μ f).comp T)) := by rw [IsLocallyCompactL2]

@[simp, grind =]
theorem isLocallyCompactL2_iff (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsLocallyCompactL2 μ T ↔ ∀ f : C₀(X, ℂ), IsCompactOperator (T.comp (mulC0Hom μ f)) ∧
      IsCompactOperator ((mulC0Hom μ f).comp T) := by rw [IsLocallyCompactL2]

variable {μ : Measure X} {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

theorem isLocallyCompactL2_zero : IsLocallyCompactL2 μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun _ ↦ by
  simp [isCompactOperator_zero]

theorem isLocallyCompactL2_of_isCompactOperator (hT : IsCompactOperator T) :
    IsLocallyCompactL2 μ T := fun f ↦ ⟨hT.comp_clm (mulC0Hom μ f), hT.clm_comp (mulC0Hom μ f)⟩

theorem IsLocallyCompactL2.add (hS : IsLocallyCompactL2 μ S) (hT : IsLocallyCompactL2 μ T) :
    IsLocallyCompactL2 μ (S + T) := fun f ↦
  ⟨by rw [ContinuousLinearMap.add_comp]; exact (hS f).1.add (hT f).1,
   by rw [ContinuousLinearMap.comp_add]; exact (hS f).2.add (hT f).2⟩

theorem IsLocallyCompactL2.neg (hT : IsLocallyCompactL2 μ T) : IsLocallyCompactL2 μ (-T) := fun f ↦
  ⟨by rw [ContinuousLinearMap.neg_comp]; exact (hT f).1.neg,
   by rw [ContinuousLinearMap.comp_neg]; exact (hT f).2.neg⟩

theorem IsLocallyCompactL2.sub (hS : IsLocallyCompactL2 μ S) (hT : IsLocallyCompactL2 μ T) :
    IsLocallyCompactL2 μ (S - T) := by rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem IsLocallyCompactL2.smul (hT : IsLocallyCompactL2 μ T) (c : ℂ) :
    IsLocallyCompactL2 μ (c • T) := fun f ↦
  ⟨by rw [ContinuousLinearMap.smul_comp]; exact (hT f).1.smul c,
   by rw [ContinuousLinearMap.comp_smul]; exact (hT f).2.smul c⟩

theorem IsLocallyCompactL2.star (hT : IsLocallyCompactL2 μ T) :
    IsLocallyCompactL2 μ (Star.star T) := fun f ↦
  ⟨star_comp_mulC0Hom μ T f ▸ (hT (Star.star f)).2.star,
   mulC0Hom_comp_star μ T f ▸ (hT (Star.star f)).1.star⟩

theorem IsLocallyCompactL2.comp (hS : IsLocallyCompactL2 μ S) (hT : IsLocallyCompactL2 μ T) :
    IsLocallyCompactL2 μ (S.comp T) := fun f ↦
  ⟨by rw [ContinuousLinearMap.comp_assoc]; exact (hT f).1.clm_comp S,
   by rw [← ContinuousLinearMap.comp_assoc]; exact (hS f).2.comp_clm T⟩

/-- Locally compact operators form a norm-closed subset of `B(Lp ℂ 2 μ)`. -/
theorem isClosed_setOf_isLocallyCompactL2 :
    IsClosed {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | IsLocallyCompactL2 μ T} := by
  have heq : {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | IsLocallyCompactL2 μ T} =
      ⋂ f : C₀(X, ℂ), {T | IsCompactOperator (T.comp (mulC0Hom μ f))} ∩
        {T | IsCompactOperator ((mulC0Hom μ f).comp T)} := by ext T; simp [isLocallyCompactL2_iff]
  rw [heq]
  exact isClosed_iInter fun f ↦
    (isClosed_setOfPred_isCompactOperator.preimage
      ((ContinuousLinearMap.compL ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ) (Lp ℂ 2 μ)).flip
        (mulC0Hom μ f)).continuous).inter
    (isClosed_setOfPred_isCompactOperator.preimage
      (ContinuousLinearMap.compL ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ) (Lp ℂ 2 μ) (mulC0Hom μ f)).continuous)

end LocallyCompactAPI

section PropagationAPI

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Propagation bound `≤ R`: `π(f) ∘ T ∘ π(g) = 0` whenever `dist x y > R` for all
`x ∈ tsupport f` and `y ∈ tsupport g`. -/
def HasPropagationLEL2 (μ : Measure X) (R : ℝ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ f g : C₀(X, ℂ), (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, R < dist x y) →
    (mulC0Hom μ f).comp (T.comp (mulC0Hom μ g)) = 0

lemma hasPropagationLEL2_def (μ : Measure X) (R : ℝ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    HasPropagationLEL2 μ R T = (∀ f g : C₀(X, ℂ),
      (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, R < dist x y) →
      (mulC0Hom μ f).comp (T.comp (mulC0Hom μ g)) = 0) := by rw [HasPropagationLEL2]

@[simp, grind =]
theorem hasPropagationLEL2_iff (μ : Measure X) (R : ℝ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    HasPropagationLEL2 μ R T ↔ ∀ f g : C₀(X, ℂ),
      (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, R < dist x y) →
      (mulC0Hom μ f).comp (T.comp (mulC0Hom μ g)) = 0 := by rw [HasPropagationLEL2]

/-- An operator `T` on `Lp ℂ 2 μ` has **finite propagation** if it has propagation `≤ R` for some
nonnegative `R : ℝ`. -/
def HasFinitePropagationL2 (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∃ R ≥ 0, HasPropagationLEL2 μ R T

lemma hasFinitePropagationL2_def (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    HasFinitePropagationL2 μ T = (∃ R ≥ 0, HasPropagationLEL2 μ R T) := by
  rw [HasFinitePropagationL2]

@[simp, grind =]
theorem hasFinitePropagationL2_iff (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    HasFinitePropagationL2 μ T ↔ ∃ R ≥ 0, HasPropagationLEL2 μ R T := by
  rw [HasFinitePropagationL2]

variable {μ : Measure X} {R R₁ R₂ : ℝ} {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

theorem hasPropagationLEL2_zero (R : ℝ) :
    HasPropagationLEL2 μ R (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun _ _ _ ↦ by simp

theorem HasPropagationLEL2.mono (hT : HasPropagationLEL2 μ R₁ T) (hR : R₁ ≤ R₂) :
    HasPropagationLEL2 μ R₂ T := fun f g hsep ↦ hT f g fun x hx y hy ↦ hR.trans_lt (hsep x hx y hy)

theorem HasPropagationLEL2.add (hS : HasPropagationLEL2 μ R S) (hT : HasPropagationLEL2 μ R T) :
    HasPropagationLEL2 μ R (S + T) := fun f g hsep ↦ by
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hS f g hsep, hT f g hsep,
    add_zero]

theorem HasPropagationLEL2.neg (hT : HasPropagationLEL2 μ R T) : HasPropagationLEL2 μ R (-T) :=
  fun f g hsep ↦ by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, hT f g hsep, neg_zero]

theorem HasPropagationLEL2.sub (hS : HasPropagationLEL2 μ R S) (hT : HasPropagationLEL2 μ R T) :
    HasPropagationLEL2 μ R (S - T) := by rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem HasPropagationLEL2.smul (hT : HasPropagationLEL2 μ R T) (c : ℂ) :
    HasPropagationLEL2 μ R (c • T) := fun f g hsep ↦ by
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hT f g hsep,
    smul_zero (M := ℂ)]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma tsupport_star_C0 (f : C₀(X, ℂ)) : tsupport (Star.star f : C₀(X, ℂ)) = tsupport f := by
  unfold tsupport; congr 1; ext x; simp

theorem HasPropagationLEL2.star (hT : HasPropagationLEL2 μ R T) :
    HasPropagationLEL2 μ R (Star.star T) := fun f g hsep ↦ by
  have hsep' : ∀ x ∈ tsupport (Star.star g : C₀(X, ℂ)), ∀ y ∈ tsupport (Star.star f : C₀(X, ℂ)),
      R < dist x y := fun x hx y hy ↦ by
    rw [tsupport_star_C0] at hx hy; rw [dist_comm]; exact hsep y hy x hx
  have hstar : Star.star ((mulC0Hom μ (Star.star g)).comp (T.comp (mulC0Hom μ (Star.star f)))) =
      (mulC0Hom μ f).comp ((Star.star T).comp (mulC0Hom μ g)) := by
    change Star.star (mulC0Hom μ (Star.star g) * (T * mulC0Hom μ (Star.star f))) =
      mulC0Hom μ f * (Star.star T * mulC0Hom μ g)
    rw [star_mul, star_mul, ← map_star, ← map_star, star_star, star_star, mul_assoc]
  rw [← hstar, hT (Star.star g) (Star.star f) hsep', star_zero]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma exists_cutoffC0_of_isCompact [ProperSpace X] {K : Set X} (hK : IsCompact K)
    {M η : ℝ} (hη : 0 < η) :
    ∃ χ : C₀(X, ℂ), (∀ x ∈ K, ∀ y : X, dist x y ≤ M → χ y = 1) ∧
      (∀ y ∈ tsupport χ, ∃ x ∈ K, dist x y ≤ M + η) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ hx ↦ hx.elim, fun y hy ↦ by simp at hy⟩
  · let ψ : X → ℝ := fun y ↦ max 0 (min 1 (1 - (Metric.infDist y K - M) / η))
    let S : Set X := {y : X | Metric.infDist y K ≤ M + η}
    have hS_closed : IsClosed S := isClosed_le (Metric.continuous_infDist_pt K) continuous_const
    have ⟨x₀, _⟩ := hKne
    obtain ⟨B, hKB⟩ := hK.isBounded.subset_closedBall x₀
    have hS_comp : IsCompact S :=
      (isCompact_closedBall x₀ (M + η + 1 + B)).of_isClosed_subset hS_closed fun y hy ↦ by
        obtain ⟨x, hxK, hxy⟩ := (Metric.infDist_lt_iff hKne).mp (lt_of_le_of_lt hy (lt_add_one _))
        rw [mem_closedBall]; linarith [dist_triangle y x x₀, mem_closedBall.mp (hKB hxK)]
    have hψ0 : ∀ y ∉ S, ψ y = 0 := fun y hy ↦ by
      have hgt : M + η < Metric.infDist y K := lt_of_not_ge hy
      have h1 : 1 - (Metric.infDist y K - M) / η < 0 := by
        rw [sub_lt_zero, one_lt_div hη]; linarith
      exact max_eq_left ((min_le_right _ _).trans h1.le)
    let χ : C₀(X, ℂ) :=
      { toFun := fun y ↦ (ψ y : ℂ)
        continuous_toFun := Complex.continuous_ofReal.comp <| continuous_const.max <|
          continuous_const.min <| continuous_const.sub <|
            ((Metric.continuous_infDist_pt K).sub continuous_const).div_const η
        zero_at_infty' := tendsto_nhds_of_eventually_eq <| Filter.mem_cocompact.mpr
          ⟨S, hS_comp, fun y hy ↦ by simp [hψ0 y hy]⟩ }
    refine ⟨χ, fun x hxK y hxy ↦ ?_, fun y hy ↦ ?_⟩
    · have hle0 : (Metric.infDist y K - M) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith [(Metric.infDist_le_dist_of_mem hxK).trans (by rwa [dist_comm])]) hη.le
      change (ψ y : ℂ) = 1
      simp only [ψ, min_eq_left (by linarith : 1 ≤ 1 - (Metric.infDist y K - M) / η),
        max_eq_right zero_le_one, Complex.ofReal_one]
    · have hsupp_S : tsupport χ ⊆ S := closure_minimal (fun z hz ↦ by
        by_contra hzS; apply hz; change (ψ z : ℂ) = 0; simp [hψ0 z hzS]) hS_closed
      obtain ⟨x, hxK, hx_min⟩ :=
        hK.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn
      have hinf_eq : Metric.infDist y K = dist y x := le_antisymm
        (Metric.infDist_le_dist_of_mem hxK) ((Metric.le_infDist hKne).mpr fun z hz ↦ hx_min hz)
      exact ⟨x, hxK, by rw [dist_comm, ← hinf_eq]; exact hsupp_S hy⟩

private lemma mulC0Hom_comp_eq_mulC0Hom_comp_mulC0Hom [ProperSpace X] {ε : ℝ}
    (hT : HasPropagationLEL2 μ R T) (hε : 0 < ε) {f χ : C₀(X, ℂ)}
    (hχ : ∀ x ∈ tsupport f, ∀ y : X, dist x y ≤ R + ε → χ y = 1) :
    (mulC0Hom μ f).comp T = (mulC0Hom μ f).comp (T.comp (mulC0Hom μ χ)) :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rcases isEmpty_or_nonempty X with hX | hne
    · exact Lp.ext (Eventually.of_forall fun x ↦ hX.elim x)
    · cases hne with | intro x₀ =>
      suffices hzero : mulC0Hom μ f (T (ξ - mulC0Hom μ χ ξ)) = 0 by
        simpa [ContinuousLinearMap.comp_apply, map_sub, sub_eq_zero] using hzero
      have hlim := ((mulC0Hom μ f).comp T).continuous.continuousAt.tendsto.comp
        (tendsto_mulC0Hom_radialCutoffC0 μ x₀ (ξ - mulC0Hom μ χ ξ))
      refine tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr fun n ↦ (?_ : _ = (0 : Lp ℂ 2 μ)).symm)
      let h : C₀(X, ℂ) := radialCutoffC0 x₀ n - radialCutoffC0 x₀ n * χ
      have hh_sep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport h, R < dist x y := fun x hx y hy ↦ by
        by_contra hle; push Not at hle
        obtain ⟨z, hz_supp, hyz⟩ := Metric.mem_closure_iff.mp hy ε hε
        exact hz_supp (by
          change radialCutoffC0 x₀ n z - radialCutoffC0 x₀ n z * χ z = 0
          rw [hχ x hx z (by linarith [dist_triangle x y z]), mul_one, sub_self])
      have hh_eq : mulC0Hom μ (radialCutoffC0 x₀ n) (ξ - mulC0Hom μ χ ξ) = mulC0Hom μ h ξ := by
        simp [h, map_sub, map_mul]
      change mulC0Hom μ f (T (mulC0Hom μ (radialCutoffC0 x₀ n) (ξ - mulC0Hom μ χ ξ))) = 0
      rw [hh_eq]; exact congrArg (fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ A ξ) (hT f h hh_sep)

private lemma eq_zero_of_hasPropagationLEL2_neg [ProperSpace X]
    (hR : R < 0) (hT : HasPropagationLEL2 μ R T) : T = 0 :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rcases isEmpty_or_nonempty X with hX | hne
    · exact Lp.ext (Eventually.of_forall fun x ↦ hX.elim x)
    · cases hne with | intro x₀ =>
      refine tendsto_nhds_unique (tendsto_mulC0Hom_radialCutoffC0 μ x₀ (T ξ))
        (tendsto_const_nhds.congr fun n ↦ (?_ : _ = (0 : Lp ℂ 2 μ)).symm)
      exact tendsto_nhds_unique
        (((mulC0Hom μ (radialCutoffC0 x₀ n)).comp T).continuous.continuousAt.tendsto.comp
          (tendsto_mulC0Hom_radialCutoffC0 μ x₀ ξ))
        (tendsto_const_nhds.congr fun m ↦ (congrArg (fun A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ A ξ)
          (hT _ _ fun _ _ _ _ ↦ hR.trans_le dist_nonneg)).symm)

/-- Composition of finite-propagation operators on a proper metric space adds propagation bounds. -/
theorem HasPropagationLEL2.comp [ProperSpace X]
    (hS : HasPropagationLEL2 μ R₁ S) (hT : HasPropagationLEL2 μ R₂ T) :
    HasPropagationLEL2 μ (R₁ + R₂) (S.comp T) := by
  by_cases hR₁ : R₁ < 0
  · rw [eq_zero_of_hasPropagationLEL2_neg hR₁ hS, ContinuousLinearMap.zero_comp]
    exact hasPropagationLEL2_zero (R₁ + R₂)
  by_cases hR₂ : R₂ < 0
  · rw [eq_zero_of_hasPropagationLEL2_neg hR₂ hT, ContinuousLinearMap.comp_zero]
    exact hasPropagationLEL2_zero (R₁ + R₂)
  push Not at hR₁ hR₂
  have hzero_of_emp : ∀ u : C₀(X, ℂ), tsupport u = ∅ → u = 0 := fun u hu ↦
    DFunLike.ext _ _ fun x ↦ by
      by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hu x (subset_tsupport u hx)
  have hcomp_case : ∀ f g : C₀(X, ℂ), HasCompactSupport f → HasCompactSupport g →
      (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, R₁ + R₂ < dist x y) →
      (mulC0Hom μ f).comp ((S.comp T).comp (mulC0Hom μ g)) = 0 := fun f g hf hg hsep ↦ by
    rcases (tsupport f).eq_empty_or_nonempty with hf_emp | hf_ne
    · simp [hzero_of_emp f hf_emp]
    rcases (tsupport g).eq_empty_or_nonempty with hg_emp | hg_ne
    · simp [hzero_of_emp g hg_emp]
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      (hf.prod hg).exists_isMinOn (hf_ne.prod hg_ne) continuous_dist.continuousOn
    set η : ℝ := (dist x₀ y₀ - (R₁ + R₂)) / 3
    have hη_pos : 0 < η := by dsimp [η]; linarith [hsep x₀ hx₀ y₀ hy₀]
    obtain ⟨χ, hχ_one, hχ_supp⟩ :=
      exists_cutoffC0_of_isCompact hf (M := R₁ + η) (η := η) hη_pos
    have habs := mulC0Hom_comp_eq_mulC0Hom_comp_mulC0Hom hS hη_pos hχ_one
    have hχg : (mulC0Hom μ χ).comp (T.comp (mulC0Hom μ g)) = 0 :=
      hT χ g fun z hz y hy ↦ by
        obtain ⟨x, hx, hxz⟩ := hχ_supp z hz
        have hle : dist x₀ y₀ ≤ dist x y := hmin (Set.mk_mem_prod hx hy)
        dsimp [η] at hxz ⊢; linarith [dist_triangle x z y, hsep x₀ hx₀ y₀ hy₀]
    calc (mulC0Hom μ f).comp ((S.comp T).comp (mulC0Hom μ g))
      _ = ((mulC0Hom μ f).comp (S.comp (mulC0Hom μ χ))).comp (T.comp (mulC0Hom μ g)) := by
          rw [← habs]; simp [ContinuousLinearMap.comp_assoc]
      _ = (mulC0Hom μ f).comp (S.comp ((mulC0Hom μ χ).comp (T.comp (mulC0Hom μ g)))) := by
          simp [ContinuousLinearMap.comp_assoc]
      _ = 0 := by rw [hχg, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
  intro f g hsep
  obtain ⟨fk, hfk, hlim_f⟩ := tendsto_mulC0Hom_compactSupport_approx μ f
  obtain ⟨gk, hgk, hlim_g⟩ := tendsto_mulC0Hom_compactSupport_approx μ g
  exact tendsto_nhds_unique (hlim_f.mul (tendsto_const_nhds.mul hlim_g))
    (tendsto_const_nhds.congr fun k ↦ (hcomp_case (fk k) (gk k) (hfk k).1 (hgk k).1
      fun x hx y hy ↦ hsep x ((hfk k).2 hx) y ((hgk k).2 hy)).symm)

theorem hasFinitePropagationL2_zero : HasFinitePropagationL2 μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  ⟨0, le_rfl, hasPropagationLEL2_zero 0⟩

theorem HasFinitePropagationL2.add (hS : HasFinitePropagationL2 μ S)
    (hT : HasFinitePropagationL2 μ T) : HasFinitePropagationL2 μ (S + T) := by
  obtain ⟨R₁, hR₁, hS⟩ := hS; obtain ⟨R₂, _, hT⟩ := hT
  exact ⟨max R₁ R₂, le_max_of_le_left hR₁,
    (hS.mono (le_max_left _ _)).add (hT.mono (le_max_right _ _))⟩

theorem HasFinitePropagationL2.neg (hT : HasFinitePropagationL2 μ T) :
    HasFinitePropagationL2 μ (-T) := by obtain ⟨R, hR, hT⟩ := hT; exact ⟨R, hR, hT.neg⟩

theorem HasFinitePropagationL2.sub (hS : HasFinitePropagationL2 μ S)
    (hT : HasFinitePropagationL2 μ T) : HasFinitePropagationL2 μ (S - T) := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem HasFinitePropagationL2.smul (hT : HasFinitePropagationL2 μ T) (c : ℂ) :
    HasFinitePropagationL2 μ (c • T) := by obtain ⟨R, hR, hT⟩ := hT; exact ⟨R, hR, hT.smul c⟩

theorem HasFinitePropagationL2.star (hT : HasFinitePropagationL2 μ T) :
    HasFinitePropagationL2 μ (Star.star T) := by obtain ⟨R, hR, hT⟩ := hT; exact ⟨R, hR, hT.star⟩

theorem HasFinitePropagationL2.comp [ProperSpace X] (hS : HasFinitePropagationL2 μ S)
    (hT : HasFinitePropagationL2 μ T) : HasFinitePropagationL2 μ (S.comp T) := by
  obtain ⟨R₁, hR₁, hS⟩ := hS; obtain ⟨R₂, hR₂, hT⟩ := hT
  exact ⟨R₁ + R₂, add_nonneg hR₁ hR₂, hS.comp hT⟩

/-- Left absorption of locally compact operators by finite-propagation operators on a proper space.
-/
theorem IsLocallyCompactL2.comp_left [ProperSpace X]
    (hT : IsLocallyCompactL2 μ T) (hS : HasFinitePropagationL2 μ S) :
    IsLocallyCompactL2 μ (S.comp T) := by
  obtain ⟨R, _, hSR⟩ := hS
  intro f
  refine ⟨by rw [ContinuousLinearMap.comp_assoc]; exact (hT f).1.clm_comp S, ?_⟩
  obtain ⟨fk, hfk, hlim_f⟩ := tendsto_mulC0Hom_compactSupport_approx μ f
  refine isCompactOperator_of_tendsto (hlim_f.mul tendsto_const_nhds)
    (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨χ, hχ_one, -⟩ := exists_cutoffC0_of_isCompact (hfk k).1 (M := R + 1) (η := 1) one_pos
  have habs := mulC0Hom_comp_eq_mulC0Hom_comp_mulC0Hom hSR one_pos hχ_one
  have hrew : (mulC0Hom μ (fk k)).comp (S.comp T) =
      ((mulC0Hom μ (fk k)).comp S).comp ((mulC0Hom μ χ).comp T) := by
    conv_lhs => rw [← ContinuousLinearMap.comp_assoc, habs]
    simp [ContinuousLinearMap.comp_assoc]
  change IsCompactOperator ((mulC0Hom μ (fk k)).comp (S.comp T))
  rw [hrew]; exact (hT χ).2.clm_comp ((mulC0Hom μ (fk k)).comp S)

/-- Right absorption of locally compact operators by finite-propagation operators on a proper space.
-/
theorem IsLocallyCompactL2.comp_right [ProperSpace X]
    (hT : IsLocallyCompactL2 μ T) (hS : HasFinitePropagationL2 μ S) :
    IsLocallyCompactL2 μ (T.comp S) := by
  have heq : Star.star ((Star.star S).comp (Star.star T)) = T.comp S := by
    change Star.star (Star.star S * Star.star T) = T * S; rw [star_mul, star_star, star_star]
  exact heq ▸ (hT.star.comp_left hS.star).star

end PropagationAPI

section RoeAlgebra

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

private lemma starOrderedRingOfClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    [IsClosed (S : Set (H →L[ℂ] H))] : StarOrderedRing S := Subtype.starOrderedRing (𝕜 := ℂ) S

/-- The algebraic Roe `*`-subalgebra of finite-propagation locally compact operators on
`Lp ℂ 2 μ`. -/
noncomputable def algebraicRoeL2Subalgebra (μ : Measure X) :
    NonUnitalStarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  carrier := {T | HasFinitePropagationL2 μ T ∧ IsLocallyCompactL2 μ T}
  zero_mem' := ⟨hasFinitePropagationL2_zero, isLocallyCompactL2_zero⟩
  add_mem' hS hT := ⟨hS.1.add hT.1, hS.2.add hT.2⟩
  mul_mem' hS hT := ⟨hS.1.comp hT.1, hS.2.comp hT.2⟩
  smul_mem' c _ hT := ⟨hT.1.smul c, hT.2.smul c⟩
  star_mem' hT := ⟨hT.1.star, hT.2.star⟩

lemma algebraicRoeL2Subalgebra_def (μ : Measure X) :
    (algebraicRoeL2Subalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) =
      {T | HasFinitePropagationL2 μ T ∧ IsLocallyCompactL2 μ T} := by
  rw [algebraicRoeL2Subalgebra]; rfl

@[simp, grind =]
theorem mem_algebraicRoeL2Subalgebra_iff (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    T ∈ algebraicRoeL2Subalgebra μ ↔ HasFinitePropagationL2 μ T ∧ IsLocallyCompactL2 μ T := by
  rw [algebraicRoeL2Subalgebra]; rfl

/-- The concrete Roe $C^*$-subalgebra $C^*(X, L^2(X, \mu)) \subseteq \mathcal{B}(L^2(X, \mu))$,
defined as the operator-norm closure of `algebraicRoeL2Subalgebra μ`. -/
noncomputable def roeL2Subalgebra (μ : Measure X) :
    NonUnitalStarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (algebraicRoeL2Subalgebra μ).topologicalClosure

lemma roeL2Subalgebra_def (μ : Measure X) :
    roeL2Subalgebra μ = (algebraicRoeL2Subalgebra μ).topologicalClosure := by rw [roeL2Subalgebra]

instance instIsClosedRoeL2Subalgebra (μ : Measure X) :
    IsClosed (roeL2Subalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  rw [roeL2Subalgebra]; exact (algebraicRoeL2Subalgebra μ).isClosed_topologicalClosure

/-- The concrete Roe $C^*$-algebra $C^*(X, L^2(X, \mu))$ as a bundled `NonUnitalCStarAlgebra`. -/
abbrev RoeL2Algebra (μ : Measure X) : Type _ := ↥(roeL2Subalgebra μ)

instance instStarOrderedRingRoeL2Algebra (μ : Measure X) : StarOrderedRing (RoeL2Algebra μ) :=
  starOrderedRingOfClosed (roeL2Subalgebra μ)

/-- Every operator in `roeL2Subalgebra μ` is locally compact. -/
theorem isLocallyCompactL2_of_mem_roeL2Subalgebra {μ : Measure X}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ roeL2Subalgebra μ) : IsLocallyCompactL2 μ T := by
  rw [roeL2Subalgebra_def] at hT
  exact closure_minimal (fun _ hS ↦ ((mem_algebraicRoeL2Subalgebra_iff μ _).mp hS).2)
    isClosed_setOf_isLocallyCompactL2 hT

end RoeAlgebra

end LocallyCompactAndPropagation

/-! ### Špakula's Uniformly Locally Compact Operators and $C^*_k(X)$ -/

section SpakulaRoe

section UniformlyApproximable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A family `𝒯` of bounded operators on a complex inner product space is **uniformly approximable**
if for every `ε > 0` there is a uniform rank bound `N : ℕ` such that every `T ∈ 𝒯` lies within
operator-norm distance `< ε` of an operator of rank at most `N`. -/
def IsUniformlyApproximable (𝒯 : Set (H →L[ℂ] H)) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ T ∈ 𝒯, ∃ K : H →L[ℂ] H, K.rank ≤ N ∧ ‖T - K‖ < ε

lemma isUniformlyApproximable_def (𝒯 : Set (H →L[ℂ] H)) : IsUniformlyApproximable 𝒯 =
    (∀ ε > 0, ∃ N : ℕ, ∀ T ∈ 𝒯, ∃ K : H →L[ℂ] H, K.rank ≤ N ∧ ‖T - K‖ < ε) := by
  rw [IsUniformlyApproximable]

@[simp, grind =]
theorem isUniformlyApproximable_iff (𝒯 : Set (H →L[ℂ] H)) : IsUniformlyApproximable 𝒯 ↔
    ∀ ε > 0, ∃ N : ℕ, ∀ T ∈ 𝒯, ∃ K : H →L[ℂ] H, K.rank ≤ N ∧ ‖T - K‖ < ε := by
  rw [IsUniformlyApproximable]

/-- Characterization of uniform approximability via approximation numbers (`singularValue`):
`𝒯` is uniformly approximable iff `sup_{T ∈ 𝒯} a_N(T) → 0`. -/
theorem isUniformlyApproximable_iff_singularValue (𝒯 : Set (H →L[ℂ] H)) :
    IsUniformlyApproximable 𝒯 ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ T ∈ 𝒯, (T.singularValue N : ℝ) < ε := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun T hT ↦ ?_⟩
    obtain ⟨_, hK_rank, hK_lt⟩ := hN T hT
    exact (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub hK_rank)).trans_lt
      (hK_lt.trans (half_lt_self hε))
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun T hT ↦ ?_⟩
    obtain ⟨K, hK_rank, hK_lt⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt
      (NNReal.coe_lt_coe.mp (hN T hT) : T.singularValue N < ⟨ε, hε.le⟩)
    exact ⟨K, hK_rank, NNReal.coe_lt_coe.mpr hK_lt⟩

end UniformlyApproximable

section UniformlyLocallyCompactAPI

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- An operator `T` on `Lp ℂ 2 μ` is **uniformly locally compact** if for every `R > 0`, the family
`{π(f) ∘ T, T ∘ π(f)}` over all `f : C₀(X, ℂ)` with `‖f‖ ≤ 1` and bounded topological support of
diameter `≤ R` is uniformly approximable. The boundedness clause guards against Mathlib's
totalization `Metric.diam s = 0` on unbounded sets. -/
def IsUniformlyLocallyCompactL2 (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ R > 0, IsUniformlyApproximable
    {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | ∃ f : C₀(X, ℂ),
      Bornology.IsBounded (tsupport f) ∧ Metric.diam (tsupport f) ≤ R ∧ ‖f‖ ≤ 1 ∧
      (A = (mulC0Hom μ f).comp T ∨ A = T.comp (mulC0Hom μ f))}

lemma isUniformlyLocallyCompactL2_def (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsUniformlyLocallyCompactL2 μ T = (∀ R > 0, IsUniformlyApproximable
      {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | ∃ f : C₀(X, ℂ), Bornology.IsBounded (tsupport f) ∧
        Metric.diam (tsupport f) ≤ R ∧ ‖f‖ ≤ 1 ∧
        (A = (mulC0Hom μ f).comp T ∨ A = T.comp (mulC0Hom μ f))}) := by
  rw [IsUniformlyLocallyCompactL2]

@[simp, grind =]
theorem isUniformlyLocallyCompactL2_iff (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsUniformlyLocallyCompactL2 μ T ↔ ∀ R > 0, IsUniformlyApproximable
      {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | ∃ f : C₀(X, ℂ), Bornology.IsBounded (tsupport f) ∧
        Metric.diam (tsupport f) ≤ R ∧ ‖f‖ ≤ 1 ∧
        (A = (mulC0Hom μ f).comp T ∨ A = T.comp (mulC0Hom μ f))} := by
  rw [IsUniformlyLocallyCompactL2]

/-- Equivalent formulation of `IsUniformlyLocallyCompactL2` using the extended diameter
`Metric.ediam (tsupport f) ≤ ENNReal.ofReal R`. -/
theorem isUniformlyLocallyCompactL2_iff_ediam (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsUniformlyLocallyCompactL2 μ T ↔ ∀ R > 0, IsUniformlyApproximable
      {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | ∃ f : C₀(X, ℂ), Metric.ediam (tsupport f) ≤ ENNReal.ofReal R ∧
        ‖f‖ ≤ 1 ∧ (A = (mulC0Hom μ f).comp T ∨ A = T.comp (mulC0Hom μ f))} := by
  rw [isUniformlyLocallyCompactL2_iff]
  refine forall_congr' fun R ↦ imp_congr_right fun hR ↦ ?_
  have hset : ∀ f : C₀(X, ℂ), (Bornology.IsBounded (tsupport f) ∧ Metric.diam (tsupport f) ≤ R) ↔
      Metric.ediam (tsupport f) ≤ ENNReal.ofReal R := fun f ↦ by
    rw [Metric.isBounded_iff_ediam_ne_top, Metric.diam]
    refine ⟨fun ⟨hne, hle⟩ ↦
        (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hle),
      fun hle ↦ ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle,
        ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
          ENNReal.ofReal_ne_top).mpr hle).trans_eq (ENNReal.toReal_ofReal hR.le)⟩⟩
  simp_rw [← and_assoc, hset]

variable {μ : Measure X} {S T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

private lemma ulc_iff_sv (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    IsUniformlyLocallyCompactL2 μ T ↔ ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ f : C₀(X, ℂ),
      Bornology.IsBounded (tsupport f) → Metric.diam (tsupport f) ≤ R → ‖f‖ ≤ 1 →
      (((mulC0Hom μ f).comp T).singularValue N : ℝ) < ε ∧
      ((T.comp (mulC0Hom μ f)).singularValue N : ℝ) < ε := by
  simp only [isUniformlyLocallyCompactL2_iff, isUniformlyApproximable_iff_singularValue]
  refine forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun _ ↦
      ⟨fun h f hb hd hf ↦ ⟨h _ ⟨f, hb, hd, hf, Or.inl rfl⟩, h _ ⟨f, hb, hd, hf, Or.inr rfl⟩⟩,
       fun h _ ⟨f, hb, hd, hf, hA⟩ ↦
        hA.elim (fun e ↦ e ▸ (h f hb hd hf).1) (fun e ↦ e ▸ (h f hb hd hf).2)⟩

theorem isUniformlyLocallyCompactL2_zero :
    IsUniformlyLocallyCompactL2 μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (ulc_iff_sv _).mpr fun _ _ _ hε ↦ ⟨0, fun _ _ _ _ ↦ by simp [hε]⟩

theorem isUniformlyLocallyCompactL2_of_isCompactOperator (hT : IsCompactOperator T) :
    IsUniformlyLocallyCompactL2 μ T := (ulc_iff_sv T).mpr fun _ _ ε hε ↦ by
  obtain ⟨N, hN⟩ := ((NNReal.tendsto_coe.mpr hT.tendsto_singularValue).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨N, fun f _ _ hf ↦ ?_⟩
  have hfn : ‖mulC0Hom μ f‖ ≤ 1 := (norm_mulC0Hom_le μ f).trans hf
  exact ⟨(NNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_left _ T N)).trans_lt
      (by simpa using (mul_le_of_le_one_left (NNReal.coe_nonneg _) hfn).trans_lt hN),
    (NNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_right T _ N)).trans_lt
      (by simpa using (mul_le_of_le_one_right (NNReal.coe_nonneg _) hfn).trans_lt hN)⟩

theorem IsUniformlyLocallyCompactL2.add
    (hS : IsUniformlyLocallyCompactL2 μ S) (hT : IsUniformlyLocallyCompactL2 μ T) :
    IsUniformlyLocallyCompactL2 μ (S + T) := (ulc_iff_sv _).mpr fun R hR ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := (ulc_iff_sv S).mp hS R hR (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (ulc_iff_sv T).mp hT R hR (ε / 2) (half_pos hε)
  refine ⟨N₁ + N₂, fun f hb hd hf ↦ ⟨?_, ?_⟩⟩
  · rw [ContinuousLinearMap.comp_add]
    have hle := NNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_add_index_le
      ((mulC0Hom μ f).comp S) ((mulC0Hom μ f).comp T) N₁ N₂)
    push_cast at hle; linarith [(hN₁ f hb hd hf).1, (hN₂ f hb hd hf).1]
  · rw [ContinuousLinearMap.add_comp]
    have hle := NNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_add_index_le
      (S.comp (mulC0Hom μ f)) (T.comp (mulC0Hom μ f)) N₁ N₂)
    push_cast at hle; linarith [(hN₁ f hb hd hf).2, (hN₂ f hb hd hf).2]

theorem IsUniformlyLocallyCompactL2.smul (hT : IsUniformlyLocallyCompactL2 μ T) (c : ℂ) :
    IsUniformlyLocallyCompactL2 μ (c • T) := (ulc_iff_sv _).mpr fun R hR ε hε ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, fun _ _ _ _ ↦ by simp [hε]⟩
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨N, hN⟩ := (ulc_iff_sv T).mp hT R hR (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨N, fun f hb hd hf ↦ ?_⟩
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.singularValue_smul, ContinuousLinearMap.singularValue_smul]
    simp only [NNReal.coe_mul, coe_nnNorm]
    have hcancel := mul_div_cancel₀ ε hc_pos.ne'
    exact ⟨(mul_lt_mul_of_pos_left (hN f hb hd hf).1 hc_pos).trans_eq hcancel,
      (mul_lt_mul_of_pos_left (hN f hb hd hf).2 hc_pos).trans_eq hcancel⟩

theorem IsUniformlyLocallyCompactL2.neg (hT : IsUniformlyLocallyCompactL2 μ T) :
    IsUniformlyLocallyCompactL2 μ (-T) := by simpa using hT.smul (-1 : ℂ)

theorem IsUniformlyLocallyCompactL2.sub (hS : IsUniformlyLocallyCompactL2 μ S)
    (hT : IsUniformlyLocallyCompactL2 μ T) : IsUniformlyLocallyCompactL2 μ (S - T) := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem IsUniformlyLocallyCompactL2.star (hT : IsUniformlyLocallyCompactL2 μ T) :
    IsUniformlyLocallyCompactL2 μ (Star.star T) := (ulc_iff_sv _).mpr fun R hR ε hε ↦ by
  obtain ⟨N, hN⟩ := (ulc_iff_sv T).mp hT R hR ε hε
  refine ⟨N, fun f hb hd hf ↦ ?_⟩
  rw [mulC0Hom_comp_star, star_comp_mulC0Hom, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.singularValue_adjoint,
    ContinuousLinearMap.singularValue_adjoint]
  have hf' := hN (Star.star f) (by rwa [tsupport_star_C0]) (by rwa [tsupport_star_C0])
    (by rwa [norm_star])
  exact ⟨hf'.2, hf'.1⟩

/-- The composition of two uniformly locally compact operators is uniformly locally compact. -/
theorem IsUniformlyLocallyCompactL2.comp (hS : IsUniformlyLocallyCompactL2 μ S)
    (hT : IsUniformlyLocallyCompactL2 μ T) : IsUniformlyLocallyCompactL2 μ (S.comp T) :=
  (ulc_iff_sv _).mpr fun R hR ε hε ↦ by
    have hT1 : 0 < ‖T‖ + 1 := by linarith [norm_nonneg T]
    have hS1 : 0 < ‖S‖ + 1 := by linarith [norm_nonneg S]
    obtain ⟨N₁, hN₁⟩ := (ulc_iff_sv S).mp hS R hR (ε / (‖T‖ + 1)) (div_pos hε hT1)
    obtain ⟨N₂, hN₂⟩ := (ulc_iff_sv T).mp hT R hR (ε / (‖S‖ + 1)) (div_pos hε hS1)
    refine ⟨max N₁ N₂, fun f hb hd hf ↦ ⟨?_, ?_⟩⟩
    · rw [← ContinuousLinearMap.comp_assoc]
      have h1 := NNReal.coe_le_coe.mpr
        (ContinuousLinearMap.singularValue_comp_le_right ((mulC0Hom μ f).comp S) T (max N₁ N₂))
      have h2 := NNReal.coe_le_coe.mpr
        (ContinuousLinearMap.antitone_singularValue ((mulC0Hom μ f).comp S) (le_max_left N₁ N₂))
      simp only [NNReal.coe_mul, coe_nnNorm] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_right (h2.trans (hN₁ f hb hd hf).1.le)
        (norm_nonneg T))).trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hT1]; nlinarith)
    · rw [ContinuousLinearMap.comp_assoc]
      have h1 := NNReal.coe_le_coe.mpr
        (ContinuousLinearMap.singularValue_comp_le_left S (T.comp (mulC0Hom μ f)) (max N₁ N₂))
      have h2 := NNReal.coe_le_coe.mpr
        (ContinuousLinearMap.antitone_singularValue (T.comp (mulC0Hom μ f)) (le_max_right N₁ N₂))
      simp only [NNReal.coe_mul, coe_nnNorm] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hN₂ f hb hd hf).2.le)
        (norm_nonneg S))).trans_lt (by rw [mul_div_assoc', div_lt_iff₀ hS1]; nlinarith)

/-- Uniformly locally compact operators form an operator-norm closed subset of `B(Lp ℂ 2 μ)`. -/
theorem isClosed_setOf_isUniformlyLocallyCompactL2 :
    IsClosed {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ | IsUniformlyLocallyCompactL2 μ T} := by
  rw [← closure_subset_iff_isClosed]; intro T hT
  rw [Set.mem_ofPred_eq, ulc_iff_sv]; intro R hR ε hε
  obtain ⟨S, hS, hTS⟩ := Metric.mem_closure_iff.mp hT (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hTS
  obtain ⟨N, hN⟩ := (ulc_iff_sv S).mp hS R hR (ε / 2) (half_pos hε)
  refine ⟨N, fun f hb hd hf ↦ ?_⟩
  have hfn : ‖mulC0Hom μ f‖ ≤ 1 := (norm_mulC0Hom_le μ f).trans hf
  refine ⟨?_, ?_⟩
  · have h1 := ContinuousLinearMap.abs_singularValue_sub_singularValue_le
      ((mulC0Hom μ f).comp T) ((mulC0Hom μ f).comp S) N
    rw [← ContinuousLinearMap.comp_sub] at h1
    have h2 : ‖(mulC0Hom μ f).comp (T - S)‖ < ε / 2 := (ContinuousLinearMap.opNorm_comp_le _ _
      ).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hfn).trans_lt hTS)
    linarith [(abs_le.mp h1).2, (hN f hb hd hf).1]
  · have h1 := ContinuousLinearMap.abs_singularValue_sub_singularValue_le
      (T.comp (mulC0Hom μ f)) (S.comp (mulC0Hom μ f)) N
    rw [← ContinuousLinearMap.sub_comp] at h1
    have h2 : ‖(T - S).comp (mulC0Hom μ f)‖ < ε / 2 := (ContinuousLinearMap.opNorm_comp_le _ _
      ).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hfn).trans_lt hTS)
    linarith [(abs_le.mp h1).2, (hN f hb hd hf).2]

/-- Every uniformly locally compact operator is locally compact. -/
theorem IsUniformlyLocallyCompactL2.isLocallyCompactL2 (hT : IsUniformlyLocallyCompactL2 μ T) :
    IsLocallyCompactL2 μ T := by
  have hcompact_of_sv : ∀ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ ε > 0, ∃ N : ℕ, (A.singularValue N : ℝ) < ε) → IsCompactOperator A := fun A hA ↦ by
    rw [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue]
    refine tendsto_order.mpr ⟨fun _ ha ↦ (not_lt_zero ha).elim, fun b hb ↦ ?_⟩
    obtain ⟨N, hN⟩ := hA b (NNReal.coe_pos.mpr hb)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦
      (A.antitone_singularValue hn).trans_lt (NNReal.coe_lt_coe.mp hN)⟩
  have hcomp_case : ∀ g : C₀(X, ℂ), HasCompactSupport g →
      IsCompactOperator (T.comp (mulC0Hom μ g)) ∧
      IsCompactOperator ((mulC0Hom μ g).comp T) := fun g hg ↦ by
    rcases eq_or_ne g 0 with rfl | hg_ne
    · simp [isCompactOperator_zero]
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
      let c : ℂ := ((‖g‖⁻¹ : ℝ) : ℂ); let h : C₀(X, ℂ) := c • g
      have hbdd : Bornology.IsBounded (tsupport h) := hg.isBounded.subset <|
        closure_mono fun x hx hgx ↦ hx (by change c * g x = 0; rw [hgx, mul_zero])
      set R : ℝ := Metric.diam (tsupport h) + 1
      have hR : 0 < R := by dsimp [R]; linarith [Metric.diam_nonneg (s := tsupport h)]
      have hh_norm : ‖h‖ ≤ 1 := by
        rw [show ‖h‖ = ‖c‖ * ‖g‖ from norm_smul c g, show ‖c‖ = ‖g‖⁻¹ by
          dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le)],
          inv_mul_cancel₀ hg_pos.ne']
      have hbd_sv : ∀ ε > 0, ∃ N, (((mulC0Hom μ h).comp T).singularValue N : ℝ) < ε ∧
          ((T.comp (mulC0Hom μ h)).singularValue N : ℝ) < ε := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := (ulc_iff_sv T).mp hT R hR ε hε
        exact ⟨N, hN h hbdd (by dsimp [R]; linarith) hh_norm⟩
      have hg_eq : g = ((‖g‖ : ℝ) : ℂ) • h := by
        ext x; change g x = ((‖g‖ : ℝ) : ℂ) * (c * g x)
        rw [← mul_assoc, show ((‖g‖ : ℝ) : ℂ) * c = 1 by
          dsimp [c]; rw [← Complex.ofReal_mul, mul_inv_cancel₀ hg_pos.ne', Complex.ofReal_one],
          one_mul]
      rw [hg_eq, map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
      exact ⟨(hcompact_of_sv _ fun ε hε ↦ let ⟨N, hN⟩ := hbd_sv ε hε; ⟨N, hN.2⟩).smul
          ((‖g‖ : ℝ) : ℂ),
        (hcompact_of_sv _ fun ε hε ↦ let ⟨N, hN⟩ := hbd_sv ε hε; ⟨N, hN.1⟩).smul
          ((‖g‖ : ℝ) : ℂ)⟩
  intro f
  obtain ⟨fk, hfk, hlim_f⟩ := tendsto_mulC0Hom_compactSupport_approx μ f
  exact ⟨isCompactOperator_of_tendsto (tendsto_const_nhds.mul hlim_f)
      (Eventually.of_forall fun k ↦ (hcomp_case (fk k) (hfk k).1).1),
    isCompactOperator_of_tendsto (hlim_f.mul tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ (hcomp_case (fk k) (hfk k).1).2)⟩

end UniformlyLocallyCompactAPI

section SpakulaSubalgebra

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- The algebraic Špakula Roe `*`-subalgebra of finite-propagation uniformly locally compact
operators on `Lp ℂ 2 μ`. -/
noncomputable def algebraicSpakulaRoeSubalgebra (μ : Measure X) :
    NonUnitalStarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  carrier := {T | HasFinitePropagationL2 μ T ∧ IsUniformlyLocallyCompactL2 μ T}
  zero_mem' := ⟨hasFinitePropagationL2_zero, isUniformlyLocallyCompactL2_zero⟩
  add_mem' hS hT := ⟨hS.1.add hT.1, hS.2.add hT.2⟩
  mul_mem' hS hT := ⟨hS.1.comp hT.1, hS.2.comp hT.2⟩
  smul_mem' c _ hT := ⟨hT.1.smul c, hT.2.smul c⟩
  star_mem' hT := ⟨hT.1.star, hT.2.star⟩

lemma algebraicSpakulaRoeSubalgebra_def (μ : Measure X) :
    (algebraicSpakulaRoeSubalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) =
      {T | HasFinitePropagationL2 μ T ∧ IsUniformlyLocallyCompactL2 μ T} := by
  rw [algebraicSpakulaRoeSubalgebra]; rfl

@[simp, grind =]
theorem mem_algebraicSpakulaRoeSubalgebra_iff (μ : Measure X) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    T ∈ algebraicSpakulaRoeSubalgebra μ ↔
      HasFinitePropagationL2 μ T ∧ IsUniformlyLocallyCompactL2 μ T := by
  rw [algebraicSpakulaRoeSubalgebra]; rfl

/-- Špakula's concrete Roe $C^*$-subalgebra $C^*_k(X) \subseteq \mathcal{B}(L^2(X, \mu))$, defined
as the operator-norm closure of `algebraicSpakulaRoeSubalgebra μ`. -/
noncomputable def spakulaRoeSubalgebra (μ : Measure X) :
    NonUnitalStarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (algebraicSpakulaRoeSubalgebra μ).topologicalClosure

lemma spakulaRoeSubalgebra_def (μ : Measure X) :
    spakulaRoeSubalgebra μ = (algebraicSpakulaRoeSubalgebra μ).topologicalClosure := by
  rw [spakulaRoeSubalgebra]

instance instIsClosedSpakulaRoeSubalgebra (μ : Measure X) :
    IsClosed (spakulaRoeSubalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
  rw [spakulaRoeSubalgebra]; exact (algebraicSpakulaRoeSubalgebra μ).isClosed_topologicalClosure

/-- Špakula's Roe $C^*$-algebra $C^*_k(X)$ as a bundled `NonUnitalCStarAlgebra` subtype. -/
abbrev SpakulaRoeAlgebra (μ : Measure X) : Type _ := ↥(spakulaRoeSubalgebra μ)

instance instStarOrderedRingSpakulaRoeAlgebra (μ : Measure X) :
    StarOrderedRing (SpakulaRoeAlgebra μ) :=
  starOrderedRingOfClosed (spakulaRoeSubalgebra μ)

/-- Inclusion $C^*_k(X) \subseteq C^*(X, L^2(X, \mu))$. -/
theorem spakulaRoeSubalgebra_le_roeL2Subalgebra (μ : Measure X) :
    spakulaRoeSubalgebra μ ≤ roeL2Subalgebra μ := by
  rw [spakulaRoeSubalgebra_def, roeL2Subalgebra_def]
  exact closure_mono fun _ h ↦ (mem_algebraicRoeL2Subalgebra_iff μ _).mpr
    ⟨((mem_algebraicSpakulaRoeSubalgebra_iff μ _).mp h).1,
     ((mem_algebraicSpakulaRoeSubalgebra_iff μ _).mp h).2.isLocallyCompactL2⟩

/-- Every operator in `spakulaRoeSubalgebra μ` is uniformly locally compact. -/
theorem isUniformlyLocallyCompactL2_of_mem_spakulaRoeSubalgebra {μ : Measure X}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ spakulaRoeSubalgebra μ) :
    IsUniformlyLocallyCompactL2 μ T := by
  rw [spakulaRoeSubalgebra_def] at hT
  exact closure_minimal (fun _ hS ↦ ((mem_algebraicSpakulaRoeSubalgebra_iff μ _).mp hS).2)
    isClosed_setOf_isUniformlyLocallyCompactL2 hT

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_norm_sub_radialCutoff_comp_of_finiteRank (μ : Measure X) (x₀ : X)
    {F : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {m : ℕ} (hF : F.rank ≤ m) :
    Tendsto (fun n ↦ ‖(ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) -
      mulC0Hom μ (radialCutoffC0 x₀ n)).comp F‖) atTop (𝓝 0) := by
  let V : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range (F : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.mp (hF.trans_lt Cardinal.natCast_lt_aleph0)
  let b := stdOrthonormalBasis ℂ V
  let A : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    fun n ↦ ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - mulC0Hom μ (radialCutoffC0 x₀ n)
  have hsum : Tendsto (fun n ↦ (∑ i, ‖A n (b i : Lp ℂ 2 μ)‖) * ‖F‖) atTop (𝓝 0) := by
    simpa only [A, sub_apply, ContinuousLinearMap.id_apply, zero_mul] using
      (tendsto_finset_sum_zero Finset.univ fun i _ ↦ (tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_mulC0Hom_radialCutoffC0 μ x₀ (b i : Lp ℂ 2 μ))).congr fun _ ↦
          norm_sub_rev _ _).mul_const ‖F‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)) fun ξ ↦ ?_
  let y : V := ⟨F ξ, LinearMap.mem_range_self _ ξ⟩
  have hy_eq : F ξ = ∑ i, ⟪b i, y⟫_ℂ • (b i : Lp ℂ 2 μ) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (congrArg Subtype.val (b.sum_repr' y)).symm
  change ‖A n (F ξ)‖ ≤ (∑ i, ‖A n (b i : Lp ℂ 2 μ)‖) * ‖F‖ * ‖ξ‖
  rw [hy_eq, map_sum]
  calc ‖∑ i, A n (⟪b i, y⟫_ℂ • (b i : Lp ℂ 2 μ))‖
    _ ≤ ∑ i, ‖⟪b i, y⟫_ℂ‖ * ‖A n (b i : Lp ℂ 2 μ)‖ := (norm_sum_le _ _).trans_eq <|
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, norm_smul]
    _ ≤ ∑ i, (‖F‖ * ‖ξ‖) * ‖A n (b i : Lp ℂ 2 μ)‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((norm_inner_le_norm (b i) y).trans <| by
          rw [b.orthonormal.1 i, one_mul]; exact F.le_opNorm ξ) (norm_nonneg _)
    _ = (∑ i, ‖A n (b i : Lp ℂ 2 μ)‖) * ‖F‖ * ‖ξ‖ := by rw [← Finset.mul_sum]; ring

/-- Every compact operator on `Lp ℂ 2 μ` over a proper metric space belongs to
`spakulaRoeSubalgebra μ`. -/
theorem isCompactOperator_mem_spakulaRoeSubalgebra {μ : Measure X}
    {K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hK : IsCompactOperator K) :
    K ∈ spakulaRoeSubalgebra μ := by
  rcases isEmpty_or_nonempty X with hX | hne
  · rw [show K = 0 from ContinuousLinearMap.ext fun _ ↦
      Lp.ext (Eventually.of_forall fun x ↦ hX.elim x)]; exact zero_mem _
  · cases hne with | intro x₀ =>
    let I := ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)
    let M : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun n ↦ mulC0Hom μ (radialCutoffC0 x₀ n)
    have hM_norm : ∀ n, ‖M n‖ ≤ 1 := fun n ↦
      (norm_mulC0Hom_le μ _).trans (norm_radialCutoffC0_le_one x₀ n)
    have hM_star : ∀ n, star (M n) = M n := fun n ↦ by
      dsimp [M]; rw [← map_star]; congr 1; ext x; exact Complex.conj_ofReal _
    have hmem_alg : ∀ n, (M n).comp (K.comp (M n)) ∈ algebraicSpakulaRoeSubalgebra μ := fun n ↦ by
      refine (mem_algebraicSpakulaRoeSubalgebra_iff μ _).mpr
        ⟨⟨2 * ((n : ℝ) + 1), by positivity, fun f g hsep ↦ ?_⟩,
         isUniformlyLocallyCompactL2_of_isCompactOperator ((hK.comp_clm (M n)).clm_comp (M n))⟩
      rw [show (mulC0Hom μ f).comp (((M n).comp (K.comp (M n))).comp (mulC0Hom μ g)) =
          ((mulC0Hom μ f).comp (M n)).comp (K.comp ((M n).comp (mulC0Hom μ g))) by
        simp [ContinuousLinearMap.comp_assoc]]
      by_cases hfg : f * radialCutoffC0 x₀ n = 0
      · dsimp only [M]; rw [mulC0Hom_comp, hfg, map_zero, ContinuousLinearMap.zero_comp]
      · obtain ⟨x, hx⟩ : ∃ x, (f * radialCutoffC0 x₀ n) x ≠ 0 := by
          by_contra hall; push Not at hall; exact hfg (DFunLike.ext _ _ hall)
        have hfx : x ∈ tsupport f := subset_tsupport f fun h0 ↦ hx (by simp [h0])
        have hcx : dist x x₀ ≤ (n : ℝ) + 1 := by
          by_contra hgt; push Not at hgt
          exact hx (by simp [radialCutoffC0_eq_zero_of_lt_dist x₀ n hgt])
        have hcg0 : radialCutoffC0 x₀ n * g = 0 := by
          ext y; by_cases hgy : g y = 0
          · simp [hgy]
          · have htri : dist x y ≤ dist x x₀ + dist y x₀ := by
              simpa [dist_comm x₀ y] using dist_triangle x x₀ y
            simp [radialCutoffC0_eq_zero_of_lt_dist x₀ n
              (by linarith [hsep x hfx y (subset_tsupport g hgy)])]
        dsimp only [M]
        rw [mulC0Hom_comp μ (radialCutoffC0 x₀ n) g, hcg0, map_zero,
          ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
    rw [spakulaRoeSubalgebra_def]
    change K ∈ closure (algebraicSpakulaRoeSubalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨Rseq, hRseq_rank, hRseq_lim⟩ :=
      ContinuousLinearMap.tendsto_singularValue_nhds_zero_iff.mp hK.tendsto_singularValue
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hRseq_lim (ε / 4) (by positivity)).exists
    let F : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Rseq m
    have hKF : ‖K - F‖ < ε / 4 := by rwa [dist_eq_norm, norm_sub_rev] at hm
    have hF_left := tendsto_norm_sub_radialCutoff_comp_of_finiteRank μ x₀ (hRseq_rank m)
    have hF_right : Tendsto (fun n ↦ ‖F.comp (I - M n)‖) atTop (𝓝 0) := by
      have hrank_star : (star F).rank ≤ m := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        exact (ContinuousLinearMap.rank_adjoint_le_iff F).mpr (hRseq_rank m)
      refine (tendsto_norm_sub_radialCutoff_comp_of_finiteRank μ x₀ hrank_star).congr fun n ↦ ?_
      rw [← norm_star, show star ((I - M n).comp (star F)) = F.comp (I - M n) by
        change star ((1 - M n) * star F) = F * (1 - M n)
        rw [star_mul, star_star, star_sub, star_one, hM_star n]]
    obtain ⟨n, h1, h2⟩ := ((hF_left.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
      (hF_right.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists
    refine ⟨(M n).comp (K.comp (M n)), hmem_alg n, ?_⟩
    rw [dist_eq_norm]
    have hdecomp : K - (M n).comp (K.comp (M n)) =
        (K - F) - (M n).comp ((K - F).comp (M n)) + (I - M n).comp F +
        (M n).comp (F.comp (I - M n)) := ContinuousLinearMap.ext fun ξ ↦ by
      simp only [I, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_sub]; abel
    have hb1 : ‖(M n).comp ((K - F).comp (M n))‖ ≤ ‖K - F‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) (hM_norm n)).trans <|
          (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
            mul_le_of_le_one_right (norm_nonneg _) (hM_norm n)
    have hb2 : ‖(M n).comp (F.comp (I - M n))‖ ≤ ‖F.comp (I - M n)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_of_le_one_left (norm_nonneg _) (hM_norm n)
    calc ‖K - (M n).comp (K.comp (M n))‖
      _ = ‖(K - F) - (M n).comp ((K - F).comp (M n)) + (I - M n).comp F +
            (M n).comp (F.comp (I - M n))‖ := by rw [hdecomp]
      _ ≤ ‖(K - F) - (M n).comp ((K - F).comp (M n))‖ + ‖(I - M n).comp F‖ +
            ‖(M n).comp (F.comp (I - M n))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖K - F‖ + ‖K - F‖) + ‖(I - M n).comp F‖ + ‖F.comp (I - M n)‖ :=
          add_le_add (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hb1)) le_rfl) hb2
      _ < ε := by linarith

/-- Every compact operator on `Lp ℂ 2 μ` over a proper metric space belongs to
`roeL2Subalgebra μ`. -/
theorem isCompactOperator_mem_roeL2Subalgebra {μ : Measure X}
    {K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hK : IsCompactOperator K) : K ∈ roeL2Subalgebra μ :=
  spakulaRoeSubalgebra_le_roeL2Subalgebra μ (isCompactOperator_mem_spakulaRoeSubalgebra hK)

end SpakulaSubalgebra

section CompactSpaceSpecialization

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

private lemma isCompactOperator_of_isLocallyCompactL2 {μ : Measure X}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : IsLocallyCompactL2 μ T) : IsCompactOperator T := by
  let oneC0 : C₀(X, ℂ) :=
    { toFun := fun _ ↦ 1, continuous_toFun := continuous_const
      zero_at_infty' := by simp [Filter.cocompact_eq_bot] }
  have hone : mulC0Hom μ oneC0 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) :=
    ContinuousLinearMap.ext fun ξ ↦ Lp.ext <| by
      simp only [ContinuousLinearMap.id_apply, mulC0Hom_apply]
      filter_upwards [coeFn_mulC0CLM μ oneC0 ξ] with x hx
      rw [hx]; change (1 : ℂ) * ξ x = ξ x; rw [one_mul]
  simpa [hone] using (hT oneC0).1

/-- Over a compact metric space, `roeL2Subalgebra μ` consists precisely of compact operators. -/
theorem mem_roeL2Subalgebra_iff_isCompactOperator {μ : Measure X} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} :
    T ∈ roeL2Subalgebra μ ↔ IsCompactOperator T :=
  ⟨fun hT ↦ isCompactOperator_of_isLocallyCompactL2 (isLocallyCompactL2_of_mem_roeL2Subalgebra hT),
   isCompactOperator_mem_roeL2Subalgebra⟩

/-- Over a compact metric space, `spakulaRoeSubalgebra μ` consists precisely of compact operators.
-/
theorem mem_spakulaRoeSubalgebra_iff_isCompactOperator {μ : Measure X}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} : T ∈ spakulaRoeSubalgebra μ ↔ IsCompactOperator T :=
  ⟨fun hT ↦ isCompactOperator_of_isLocallyCompactL2
      (isUniformlyLocallyCompactL2_of_mem_spakulaRoeSubalgebra hT).isLocallyCompactL2,
   isCompactOperator_mem_spakulaRoeSubalgebra⟩

/-- Over a compact metric space, $C^*_k(X) = C^*(X, L^2(X, \mu))$. -/
theorem spakulaRoeSubalgebra_eq_roeL2Subalgebra (μ : Measure X) :
    spakulaRoeSubalgebra μ = roeL2Subalgebra μ := by
  ext T
  rw [mem_spakulaRoeSubalgebra_iff_isCompactOperator, mem_roeL2Subalgebra_iff_isCompactOperator]

end CompactSpaceSpecialization

end SpakulaRoe

/-! ### Cell-Matrix Block Operators and Trivialized Coordinate Projections -/

section CellMatrixPrimitives

variable {X : Type*} [MeasurableSpace X]

/-- Cell-matrix block operator `T_{uv} : Lp ℂ 2 (μ.restrict (V v)) →L[ℂ] Lp ℂ 2 (μ.restrict (V u))`
associated with `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` and a measurable cell family `V : D → Set X`. -/
noncomputable def cellMatrixBlock (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV : ∀ u, MeasurableSet (V u)) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (u v : D) :
    Lp ℂ 2 (μ.restrict (V v)) →L[ℂ] Lp ℂ 2 (μ.restrict (V u)) :=
  (CellL2.restrictCLM ℂ μ (V u)).comp
    (T.comp (CellL2.zeroExtendLI ℂ μ (hV v)).toContinuousLinearMap)

lemma cellMatrixBlock_def (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV : ∀ u, MeasurableSet (V u)) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (u v : D) :
    cellMatrixBlock μ hV T u v = (CellL2.restrictCLM ℂ μ (V u)).comp
      (T.comp (CellL2.zeroExtendLI ℂ μ (hV v)).toContinuousLinearMap) := by rw [cellMatrixBlock]

@[simp]
theorem cellMatrixBlock_apply (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV : ∀ u, MeasurableSet (V u)) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (u v : D)
    (g : Lp ℂ 2 (μ.restrict (V v))) :
    cellMatrixBlock μ hV T u v g =
      CellL2.restrictCLM ℂ μ (V u) (T (CellL2.zeroExtendLI ℂ μ (hV v) g)) := by
  rw [cellMatrixBlock]; rfl

theorem norm_cellMatrixBlock_le (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV : ∀ u, MeasurableSet (V u)) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (u v : D) :
    ‖cellMatrixBlock μ hV T u v‖ ≤ ‖T‖ := by
  rw [cellMatrixBlock_def]
  have hres : ‖CellL2.restrictCLM ℂ μ (V u)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (CellL2.coeFn_restrictCLM ℂ μ f)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_restrict_le f 2 μ (V u))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) hres).trans <| (ContinuousLinearMap.opNorm_comp_le _ _
      ).trans <| mul_le_of_le_one_right (norm_nonneg T)
        (CellL2.zeroExtendLI ℂ μ (hV v)).norm_toContinuousLinearMap_le

theorem cellMatrixBlock_star (μ : Measure X) {D : Set X} {V : D → Set X}
    (hV : ∀ u, MeasurableSet (V u)) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (u v : D) :
    cellMatrixBlock μ hV (star T) u v = (cellMatrixBlock μ hV T v u)† :=
  (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun g h ↦ by
    have hinner_res : ∀ (w : D) (f : Lp ℂ 2 μ) (k : Lp ℂ 2 (μ.restrict (V w))),
        ⟪CellL2.restrictCLM ℂ μ (V w) f, k⟫_ℂ = ⟪f, CellL2.zeroExtendLI ℂ μ (hV w) k⟫_ℂ :=
      fun w f k ↦ by
        rw [← inner_conj_symm, ← CellL2.inner_zeroExtendLI_eq ℂ μ (hV w) k f, inner_conj_symm]
    rw [cellMatrixBlock_apply, cellMatrixBlock_apply, hinner_res u,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      CellL2.inner_zeroExtendLI_eq ℂ μ (hV v)]

private lemma memℓp_of_support_lt (n : ℕ) {f : ℕ → ℂ} (hf : ∀ k, ¬ k < n → f k = 0) : Memℓp f 2 :=
  memℓp_gen <| summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ by
    simp [hf k (by simpa [Finset.mem_range] using hk)]

/-- Coordinate cutoff projection `p_n` onto the first `n` coordinates of `ℓ²(ℕ, ℂ)`. -/
noncomputable def ell2NatProj (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ if k < n then x k else 0,
        memℓp_of_support_lt n fun _ hk ↦ by simp [hk]⟩
      map_add' := fun x y ↦ lp.ext <| funext fun k ↦ by
        change (if k < n then x k + y k else 0) =
          (if k < n then x k else 0) + (if k < n then y k else 0); split_ifs <;> simp
      map_smul' := fun c x ↦ lp.ext <| funext fun k ↦ by
        change (if k < n then c * x k else 0) = c * (if k < n then x k else 0); split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul]; refine lp.norm_mono (by norm_num) fun k ↦ ?_
      change ‖if k < n then x k else 0‖ ≤ ‖x k‖; by_cases hk : k < n <;> simp [hk]

@[simp]
theorem ell2NatProj_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    ell2NatProj n x k = if k < n then x k else 0 := by rw [ell2NatProj]; rfl

theorem isSelfAdjoint_ell2NatProj (n : ℕ) : IsSelfAdjoint (ell2NatProj n) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    change ⟪ell2NatProj n x k, y k⟫_ℂ = ⟪x k, ell2NatProj n y k⟫_ℂ
    rw [ell2NatProj_apply, ell2NatProj_apply]; split_ifs <;> simp

@[simp]
theorem ell2NatProj_comp_self (n : ℕ) : (ell2NatProj n).comp (ell2NatProj n) = ell2NatProj n :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun k ↦ by
    simp only [ContinuousLinearMap.comp_apply, ell2NatProj_apply]; split_ifs <;> rfl

theorem norm_ell2NatProj_le (n : ℕ) : ‖ell2NatProj n‖ ≤ 1 := by
  rw [ell2NatProj]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem rank_ell2NatProj_le (n : ℕ) : (ell2NatProj n).rank ≤ n := by
  let toFin : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i ↦ x i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ofFin : (Fin n → ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun v ↦ ⟨fun k ↦ if h : k < n then v ⟨k, h⟩ else 0,
        memℓp_of_support_lt n fun _ hk ↦ by simp [hk]⟩
      map_add' := fun v w ↦ lp.ext <| funext fun k ↦ by
        change (if h : k < n then v ⟨k, h⟩ + w ⟨k, h⟩ else 0) =
          (if h : k < n then v ⟨k, h⟩ else 0) + (if h : k < n then w ⟨k, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c v ↦ lp.ext <| funext fun k ↦ by
        change (if h : k < n then c * v ⟨k, h⟩ else 0) = c * (if h : k < n then v ⟨k, h⟩ else 0)
        split_ifs <;> simp }
  have hfac : (ell2NatProj n).toLinearMap = ofFin.comp toFin :=
    LinearMap.ext fun x ↦ lp.ext <| funext fun k ↦ by
      simp only [ContinuousLinearMap.coe_coe, ell2NatProj_apply, LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, ofFin, toFin]; split_ifs <;> rfl
  change Module.rank ℂ (LinearMap.range (ell2NatProj n).toLinearMap) ≤ n
  rw [hfac]
  exact ((Submodule.rank_mono (LinearMap.range_comp_le_range toFin ofFin)).trans
    (rank_range_le ofFin)).trans_eq (by simp)

section TrivializedProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Trivialized finite-rank projection `ζ ∘ p_n ∘ ζ⁻¹` on a Hilbert space `H` along an isometric
trivialization `ζ : ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] H`. -/
noncomputable def trivializedCellProj (ζ : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  ζ.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ell2NatProj n).comp ζ.symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma trivializedCellProj_def (ζ : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) (n : ℕ) :
    trivializedCellProj ζ n = ζ.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ell2NatProj n).comp ζ.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [trivializedCellProj]

@[simp]
theorem trivializedCellProj_apply (ζ : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) (n : ℕ) (x : H) :
    trivializedCellProj ζ n x = ζ (ell2NatProj n (ζ.symm x)) := by rw [trivializedCellProj]; rfl

theorem isSelfAdjoint_trivializedCellProj [CompleteSpace H]
    (ζ : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) (n : ℕ) : IsSelfAdjoint (trivializedCellProj ζ n) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp only [ContinuousLinearMap.coe_coe, trivializedCellProj_apply]
    conv_lhs => rw [← ζ.apply_symm_apply y]
    conv_rhs => rw [← ζ.apply_symm_apply x]
    rw [ζ.inner_map_map, ζ.inner_map_map]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_ell2NatProj n)
      (ζ.symm x) (ζ.symm y)

@[simp]
theorem trivializedCellProj_comp_self (ζ : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) (n : ℕ) :
    (trivializedCellProj ζ n).comp (trivializedCellProj ζ n) = trivializedCellProj ζ n :=
  ContinuousLinearMap.ext fun x ↦ by
    simp only [ContinuousLinearMap.comp_apply, trivializedCellProj_apply,
      LinearIsometryEquiv.symm_apply_apply]
    exact congrArg ζ (congrArg (fun A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
      A (ζ.symm x)) (ell2NatProj_comp_self n))

theorem norm_trivializedCellProj_le (ζ : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) (n : ℕ) :
    ‖trivializedCellProj ζ n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, trivializedCellProj_apply, ζ.norm_map]
    exact ((ell2NatProj n).le_opNorm (ζ.symm x)).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (norm_ell2NatProj_le n)).trans_eq (ζ.symm.norm_map x)

theorem rank_trivializedCellProj_le (ζ : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] H) (n : ℕ) :
    (trivializedCellProj ζ n).rank ≤ n := by
  rw [trivializedCellProj_def]
  have hr : ((ell2NatProj n).comp
      ζ.symm.toContinuousLinearEquiv.toContinuousLinearMap).rank ≤ n :=
    (LinearMap.rank_comp_le_left _ _).trans (rank_ell2NatProj_le n)
  have h := (LinearMap.lift_rank_comp_le_right
    ((ell2NatProj n).comp ζ.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
    ζ.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap).trans (Cardinal.lift_le.mpr hr)
  change (ζ.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap.comp
    ((ell2NatProj n).comp ζ.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap).rank
    ≤ n
  simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using h

end TrivializedProj

end CellMatrixPrimitives

end Papers.arxiv_2312_09363
