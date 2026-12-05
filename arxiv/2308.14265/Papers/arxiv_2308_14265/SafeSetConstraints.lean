module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14265.RiskCBFCore
public import Papers.arxiv_2308_14265.MomentMatrixDuality

import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Worst-Case CVaR Reformulations and Safe Set Constraints

This module formalizes under standard Lean axioms the quadratic semidefinite-programming
reformulation, zero-mean linear sign symmetry, Cantelli closed-form evaluation, componentwise
worst-case $\mathrm{CVaR}$ bound, and tractable risk-aware control barrier constraints for
half-space, polytopic, and ellipsoidal safe sets from Masako Kishida, *"A Risk-Aware Control:
Integrating Worst-Case CVaR with Control Barrier Function"* (`arXiv:2308.14265v1`).

## Main declarations

- **Quadratic worst-case $\mathrm{CVaR}$ SDP reformulation**: `hasQuadGrowth_quadLoss`,
  `wcCVaR_quadLoss_le_of_sdpFeasible`, `nonempty_quadCVaRSDPSet`, `bddBelow_quadCVaRSDPSet`,
  `wcCVaR_quadLoss_eq_sInf_sdp`.
- **Zero-mean sign symmetry, Cantelli closed form, and linear bound**:
  `wcCVaR_quadLoss_neg_eq`, `wcCVaR_quadForm_neg_eq`, `wcCVaR_inner_neg_eq`,
  `wcCVaR_inner_neg_left_eq`, `wcCVaR_inner_zero_eq`, `wcCVaR_inner_zero_nonneg`,
  `wcCVaR_coord_zero_eq`, `wcCVaR_coord_eq_neg_and_nonneg`, `wcCVaR_id_fin1_eq_neg_and_nonneg`,
  `wcCVaR_inner_le_sum_abs_mul`, `wcCVaR_inner_le_inner_vecAbs_vecWcCVaR`.
- **Half-space safe sets**: `halfspaceBarrier`, `halfspaceSafeSet`, `halfspacePhi`,
  `halfspacePhi_eq_cantelli`, `isRiskCBFAdmissible_halfspace_iff`,
  `isRiskCBFAdmissible_halfspace_cantelli_iff`, `tendsto_wcCVaR_inner_nhdsWithin_one`,
  `tendsto_halfspacePhi_nhdsWithin_one`.
- **Polytopic safe sets**: `polytopeBarrier`, `polytopeSafeSet`,
  `polytopeSafeSet_eq_iInter_halfspaceSafeSet`, `polytopePhi`,
  `isPolyRiskCBFAdmissible_polytope_iff`, `tendsto_vecWcCVaR_linear_nhdsWithin_one`,
  `tendsto_polytopePhi_nhdsWithin_one`.
- **Ellipsoidal safe sets**: `ellipsoidBarrier`, `ellipsoidSafeSet`, `mem_ellipsoidSafeSet_iff`,
  `ellipsoidAugControl`, `ellipsoidHBar`, `ellipsoidQBar`, `ellipsoidRBar`, `ellipsoidABar`,
  `inner_ellipsoidAugControl_ellipsoidHBar`, `inner_ellipsoidQBar_ellipsoidAugControl`,
  `ellipsoidQCQPLhs_eq`, `forall_ellipsoidABar_mulVec_nonpos_iff`, `isSymm_ellipsoidHBar`,
  `posSemidef_ellipsoidHBar`, `posSemidef_ellipsoidHBar_of_posDef`, `ellipsoidRBar_eq_sInf_sdp`,
  `isRiskCBFAdmissible_ellipsoid_of_qcqp`, `isRiskCBFAdmissible_ellipsoid_of_qcqp_of_posDef`.

## Source correspondence

Corresponding passages in `2023arxiv.tex`:
- Section II-B, Lemma II.4 (`\label{lem:CVaR_quadratic}`, `\eqref{eq:sdp}`, lines 174–187):
  `hasQuadGrowth_quadLoss`, `nonempty_quadCVaRSDPSet`, `bddBelow_quadCVaRSDPSet`,
  `wcCVaR_quadLoss_eq_sInf_sdp`.
- Section II-B, Lemma II.5 (`\label{lem:CVaR_cross}`, `\eqref{eq:CVaR_cross}`, lines 193–211):
  `wcCVaR_quadLoss_neg_eq`, `wcCVaR_quadForm_neg_eq`, `wcCVaR_inner_neg_eq`,
  `wcCVaR_inner_neg_left_eq`.
- Section II-B, Corollary II.6 (`\label{cor:CVaR_cross2}`, `\eqref{eq:CVaR_cross2}`,
  lines 213–218): `wcCVaR_inner_zero_eq`, `wcCVaR_coord_zero_eq`,
  `wcCVaR_coord_eq_neg_and_nonneg`, `wcCVaR_id_fin1_eq_neg_and_nonneg`.
- Section II-B, Lemma II.7 (`\label{lem:CVaR_bd}`, lines 220–238):
  `wcCVaR_inner_le_sum_abs_mul`, `wcCVaR_inner_le_inner_vecAbs_vecWcCVaR`.
- Section IV-A (`\label{sec:hs}`, Theorem IV.4 `\label{thm:hs}`, Remark IV.5, lines 331–374):
  `halfspaceBarrier`, `halfspaceSafeSet`, `halfspacePhi`, `isRiskCBFAdmissible_halfspace_iff`,
  `tendsto_wcCVaR_inner_nhdsWithin_one`, `tendsto_halfspacePhi_nhdsWithin_one`.
- Section IV-B (`\label{sec:poly}`, Theorem IV.6 `\label{thm:poly}`, Remark IV.7, lines 376–415):
  `polytopeBarrier`, `polytopeSafeSet`, `polytopePhi`, `isPolyRiskCBFAdmissible_polytope_iff`,
  `tendsto_polytopePhi_nhdsWithin_one`.
- Section IV-C (`\label{sec:ell}`, Theorem IV.9 `\label{thm:ell}`, lines 417–484):
  `ellipsoidBarrier`, `ellipsoidSafeSet`, `mem_ellipsoidSafeSet_iff`, `ellipsoidAugControl`,
  `ellipsoidHBar`, `ellipsoidQBar`, `ellipsoidRBar`, `ellipsoidABar`, `posSemidef_ellipsoidHBar`,
  `isRiskCBFAdmissible_ellipsoid_of_qcqp`, `isRiskCBFAdmissible_ellipsoid_of_qcqp_of_posDef`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2308_14265

/-! ### Quadratic worst-case CVaR semidefinite program -/

section QuadSDP

/-- Every inhomogeneous quadratic loss function satisfies the quadratic growth bound. -/
theorem hasQuadGrowth_quadLoss {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) : HasQuadGrowth (quadLoss P q r) :=
  hasQuadGrowth_iff.mpr ⟨measurable_quadLoss P q r, exists_quadLoss_growth_bound P q r⟩

/-- Weak duality for the quadratic worst-case $\mathrm{CVaR}$ semidefinite program: every
feasible pair `(β, N)` yields an upper bound on `wcCVaR μ S ε (quadLoss P q r)`. -/
theorem wcCVaR_quadLoss_le_of_sdpFeasible {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {P : Matrix (Fin n) (Fin n) ℝ} {q : EuclideanSpace ℝ (Fin n)} {r β : ℝ}
    {N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hN : IsQuadCVaRSDPFeasible P q r β N) :
    wcCVaR μ S ε (quadLoss P q r) ≤ β + ε⁻¹ * (secondMomentMatrix μ S * N).trace := by
  rw [wcCVaR_eq_sSup_cvar hS hε (hasQuadGrowth_quadLoss P q r)]
  refine csSup_le ((ChanceConstrained.nonempty_meanCovAmbiguitySet_iff.mpr hS).image _) ?_
  rintro _ ⟨prob, hprob, rfl⟩
  have hprob_inst : IsProbabilityMeasure prob :=
    (ChanceConstrained.mem_meanCovAmbiguitySet_iff.mp hprob).1
  have hInt : Integrable (quadLoss P q r) prob := integrable_quadLoss hprob P q r
  obtain ⟨_, hlb⟩ := isLeast_cvar hε hInt
  have hle_cvar : cvar prob ε (quadLoss P q r) ≤
      β + ε⁻¹ * ∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob := hlb ⟨β, rfl⟩
  have htr : (∫ ξ, max (quadLoss P q r ξ - β) 0 ∂prob) ≤ (secondMomentMatrix μ S * N).trace :=
    integral_max_quadLoss_le_trace_of_sdpFeasible hprob hN
  have hε_inv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.1.le
  nlinarith

/-- For symmetric `P`, the feasible objective set of the quadratic worst-case $\mathrm{CVaR}$
semidefinite program is nonempty. -/
theorem nonempty_quadCVaRSDPSet {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      IsQuadCVaRSDPFeasible P q r β N ∧
        β + ε⁻¹ * (secondMomentMatrix μ S * N).trace = val}.Nonempty := by
  obtain ⟨N, hN⟩ := exists_isQuadCVaRSDPFeasible hP q r 0
  exact ⟨0 + ε⁻¹ * (secondMomentMatrix μ S * N).trace, 0, N, hN, rfl⟩

/-- When `S` is positive semidefinite and `ε ∈ (0, 1)`, the feasible objective set of the
quadratic worst-case $\mathrm{CVaR}$ semidefinite program is bounded below. -/
theorem bddBelow_quadCVaRSDPSet {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (P : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    BddBelow {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      IsQuadCVaRSDPFeasible P q r β N ∧
        β + ε⁻¹ * (secondMomentMatrix μ S * N).trace = val} := by
  refine ⟨wcCVaR μ S ε (quadLoss P q r), ?_⟩
  rintro _ ⟨β, N, hN, rfl⟩
  exact wcCVaR_quadLoss_le_of_sdpFeasible hS hε hN

/-- **Quadratic worst-case $\mathrm{CVaR}$ semidefinite program**: for positive-semidefinite
covariance `S`, risk level `ε ∈ (0, 1)`, symmetric `P`, linear vector `q`, and constant `r`,
`wcCVaR μ S ε (quadLoss P q r)` equals the infimum of `β + ε⁻¹ * Tr(Ω N)` over all feasible
`(β, N)`. -/
theorem wcCVaR_quadLoss_eq_sInf_sdp {n : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    wcCVaR μ S ε (quadLoss P q r) =
      sInf {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
        IsQuadCVaRSDPFeasible P q r β N ∧
          β + ε⁻¹ * (secondMomentMatrix μ S * N).trace = val} := by
  let sdpSet : Set ℝ :=
    {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      IsQuadCVaRSDPFeasible P q r β N ∧
        β + ε⁻¹ * (secondMomentMatrix μ S * N).trace = val}
  have hsdp_ne : sdpSet.Nonempty := nonempty_quadCVaRSDPSet μ S ε hP q r
  have hsdp_bdd : BddBelow sdpSet := bddBelow_quadCVaRSDPSet μ hS hε P q r
  refine le_antisymm (le_csInf hsdp_ne ?_) ?_
  · rintro _ ⟨β, N, hN, rfl⟩
    exact wcCVaR_quadLoss_le_of_sdpFeasible hS hε hN
  · rw [wcCVaR_eq_sInf_sSup hS hε (hasQuadGrowth_quadLoss P q r)]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [sSup_integral_max_quadLoss_eq_sInf_sdp hS hP q r β]
    let innerSet : Set ℝ :=
      {val : ℝ | ∃ N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ,
        IsQuadCVaRSDPFeasible P q r β N ∧ (secondMomentMatrix μ S * N).trace = val}
    have hinner_ne : innerSet.Nonempty :=
      let ⟨N, hN⟩ := exists_isQuadCVaRSDPFeasible hP q r β
      ⟨(secondMomentMatrix μ S * N).trace, N, hN, rfl⟩
    have hmul_le : (sInf sdpSet - β) * ε ≤ sInf innerSet := by
      refine le_csInf hinner_ne ?_
      rintro _ ⟨N, hN, rfl⟩
      have hmem : β + ε⁻¹ * (secondMomentMatrix μ S * N).trace ∈ sdpSet := ⟨β, N, hN, rfl⟩
      have hle := csInf_le hsdp_bdd hmem
      have hmul := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hle) hε.1.le
      rwa [mul_right_comm, inv_mul_cancel₀ hε.1.ne', one_mul] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul_le hε.1.le
    rw [mul_div_cancel_right₀ _ hε.1.ne', div_eq_inv_mul] at hdiv
    change sInf sdpSet ≤ β + ε⁻¹ * sInf innerSet
    linarith

end QuadSDP

/-! ### Zero-mean sign symmetry, Cantelli closed form, and linear bound -/

section LinearAndZeroMean

/-- At zero mean `μ = 0` and symmetric `P`, negating the linear coefficient `q` in `quadLoss P q r`
leaves `wcCVaR 0 S ε` unchanged. -/
theorem wcCVaR_quadLoss_neg_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    wcCVaR 0 S ε (quadLoss P q r) = wcCVaR 0 S ε (quadLoss P (-q) r) := by
  rw [wcCVaR_eq_sInf_sSup hS hε (hasQuadGrowth_quadLoss P q r),
    wcCVaR_eq_sInf_sSup hS hε (hasQuadGrowth_quadLoss P (-q) r)]
  congr 1; ext _
  refine exists_congr fun β ↦ ?_
  dsimp only
  rw [sSup_integral_max_quadLoss_neg_eq hS hP q r β]

/-- Explicit quadratic-form variant of zero-mean linear sign symmetry for `wcCVaR`. -/
theorem wcCVaR_quadForm_neg_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    wcCVaR 0 S ε (fun ξ ↦ ⟪ξ, P.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫ + r) =
      wcCVaR 0 S ε (fun ξ ↦ ⟪ξ, P.toEuclideanLin ξ⟫ - 2 * ⟪q, ξ⟫ + r) := by
  have h1 : (fun ξ ↦ ⟪ξ, P.toEuclideanLin ξ⟫ + 2 * ⟪q, ξ⟫ + r) = quadLoss P q r := by
    ext ξ; rw [quadLoss_apply]
  have h2 : (fun ξ ↦ ⟪ξ, P.toEuclideanLin ξ⟫ - 2 * ⟪q, ξ⟫ + r) = quadLoss P (-q) r := by
    ext ξ; rw [quadLoss_apply, inner_neg_left]; ring
  rw [h1, h2]
  exact wcCVaR_quadLoss_neg_eq hS hε hP q r

/-- At zero mean `μ = 0`, linear worst-case $\mathrm{CVaR}$ is invariant under negation of the
scalar loss `ξ ↦ ⟪q, ξ⟫`. -/
theorem wcCVaR_inner_neg_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (q : EuclideanSpace ℝ (Fin n)) :
    wcCVaR 0 S ε (fun ξ ↦ -⟪q, ξ⟫) = wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) := by
  have h1 : (fun ξ ↦ -⟪q, ξ⟫) = quadLoss 0 (-((2⁻¹ : ℝ) • q)) 0 := by
    ext ξ
    rw [quadLoss_apply, map_zero, LinearMap.zero_apply, inner_zero_right, zero_add, add_zero,
      inner_neg_left, inner_smul_left]
    simp
  have h2 : (fun ξ ↦ ⟪q, ξ⟫) = quadLoss 0 ((2⁻¹ : ℝ) • q) 0 := by
    ext ξ
    rw [quadLoss_apply, map_zero, LinearMap.zero_apply, inner_zero_right, zero_add, add_zero,
      inner_smul_left]
    simp
  rw [h1, h2]
  exact (wcCVaR_quadLoss_neg_eq hS hε Matrix.isSymm_zero ((2⁻¹ : ℝ) • q) 0).symm

/-- At zero mean `μ = 0`, negating the direction vector `q` leaves `wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫)`
unchanged. -/
theorem wcCVaR_inner_neg_left_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (q : EuclideanSpace ℝ (Fin n)) :
    wcCVaR 0 S ε (fun ξ ↦ ⟪-q, ξ⟫) = wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) := by
  simpa only [inner_neg_left] using wcCVaR_inner_neg_eq hS hε q

/-- **Cantelli closed-form linear worst-case $\mathrm{CVaR}$**: at zero mean,
`wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) = cantelliReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin q‖`. -/
theorem wcCVaR_inner_zero_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (q : EuclideanSpace ℝ (Fin n)) :
    wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) =
      ChanceConstrained.cantelliReliabilityIndex ε * ‖(CFC.sqrt S).toEuclideanLin q‖ := by
  let σ : ℝ := ‖(CFC.sqrt S).toEuclideanLin q‖
  let c : ℝ := √(ε * (1 - ε))
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hε.1 h1ε)
  have hc_sq : c ^ 2 = ε * (1 - ε) := Real.sq_sqrt (mul_pos hε.1 h1ε).le
  have hκ : ChanceConstrained.cantelliReliabilityIndex ε = c / ε := by
    rw [ChanceConstrained.cantelliReliabilityIndex_def,
      show (1 - ε) / ε = (c / ε) ^ 2 by rw [div_pow, hc_sq]; field_simp [hε.1.ne'],
      Real.sqrt_sq (div_nonneg hc_pos.le hε.1.le)]
  rw [hκ, wcCVaR_eq_sInf_sSup hS hε (hasQuadGrowth_inner q)]
  let ψ : ℝ → ℝ := fun β ↦ β + ε⁻¹ * (2⁻¹ * (-β + √(σ ^ 2 + β ^ 2)))
  have hrange : (Set.range fun β : ℝ ↦
      β + ε⁻¹ * sSup ((fun prob ↦ ∫ ξ, max (⟪q, ξ⟫ - β) 0 ∂prob) ''
        ChanceConstrained.meanCovAmbiguitySet 0 S)) = Set.range ψ := by
    ext _
    refine exists_congr fun β ↦ ?_
    dsimp only
    rw [sSup_integral_max_inner_sub_eq hS q β]
  rw [hrange]
  have hid : ∀ β : ℝ, σ ^ 2 + β ^ 2 =
      (2 * c * σ - (2 * ε - 1) * β) ^ 2 + ((2 * ε - 1) * σ + 2 * c * β) ^ 2 := fun β ↦ by
    calc σ ^ 2 + β ^ 2
      _ = (4 * (ε * (1 - ε)) + (2 * ε - 1) ^ 2) * (σ ^ 2 + β ^ 2) := by ring
      _ = (4 * c ^ 2 + (2 * ε - 1) ^ 2) * (σ ^ 2 + β ^ 2) := by rw [hc_sq]
      _ = (2 * c * σ - (2 * ε - 1) * β) ^ 2 + ((2 * ε - 1) * σ + 2 * c * β) ^ 2 := by ring
  have hlb : ∀ β : ℝ, c / ε * σ ≤ ψ β := fun β ↦ by
    have hsq_le : (2 * c * σ - (2 * ε - 1) * β) ^ 2 ≤ σ ^ 2 + β ^ 2 := by
      rw [hid β]; linarith [sq_nonneg ((2 * ε - 1) * σ + 2 * c * β)]
    have hsqrt_ge : 2 * c * σ - (2 * ε - 1) * β ≤ √(σ ^ 2 + β ^ 2) :=
      Real.le_sqrt_of_sq_le hsq_le
    have hdiff : 2 * ε * (ψ β - c / ε * σ) =
        √(σ ^ 2 + β ^ 2) - (2 * c * σ - (2 * ε - 1) * β) := by
      dsimp [ψ]
      have hε_ne : ε ≠ 0 := hε.1.ne'
      field_simp [hε_ne]
      ring
    have hmul_nn : 0 ≤ 2 * ε * (ψ β - c / ε * σ) := by linarith
    have h2ε_pos : 0 < 2 * ε := by linarith [hε.1]
    have hsub_nn : 0 ≤ ψ β - c / ε * σ := nonneg_of_mul_nonneg_right hmul_nn h2ε_pos
    linarith
  let βstar : ℝ := -((2 * ε - 1) / (2 * c)) * σ
  have hmem : ψ βstar = c / ε * σ := by
    have hvanish : (2 * ε - 1) * σ + 2 * c * βstar = 0 := by
      dsimp [βstar]; field_simp [hc_pos.ne']; ring
    have hpos_term : 0 ≤ 2 * c * σ - (2 * ε - 1) * βstar := by
      have hrewrite : 2 * c * σ - (2 * ε - 1) * βstar =
          ((4 * c ^ 2 + (2 * ε - 1) ^ 2) / (2 * c)) * σ := by
        dsimp [βstar]; field_simp [hc_pos.ne']; ring
      have h4c : 4 * c ^ 2 + (2 * ε - 1) ^ 2 = 1 := by rw [hc_sq]; ring
      rw [hrewrite, h4c]
      exact mul_nonneg (by positivity) (norm_nonneg _)
    have hsqrt_eq : √(σ ^ 2 + βstar ^ 2) = 2 * c * σ - (2 * ε - 1) * βstar := by
      rw [hid βstar, hvanish]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq hpos_term
    have hdiff : 2 * ε * (ψ βstar - c / ε * σ) = 0 := by
      dsimp [ψ]
      have hε_ne : ε ≠ 0 := hε.1.ne'
      rw [hsqrt_eq]
      field_simp [hε_ne]
      ring
    have h2ε_ne : 2 * ε ≠ 0 := by linarith [hε.1]
    linarith [mul_eq_zero.mp hdiff |>.resolve_left h2ε_ne]
  exact le_antisymm (csInf_le ⟨c / ε * σ, by rintro _ ⟨β, rfl⟩; exact hlb β⟩ ⟨βstar, hmem⟩)
    (le_csInf (Set.range_nonempty ψ) (by rintro _ ⟨β, rfl⟩; exact hlb β))

/-- At zero mean `μ = 0`, `wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫)` is nonnegative. -/
theorem wcCVaR_inner_zero_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (q : EuclideanSpace ℝ (Fin n)) :
    0 ≤ wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) := by
  rw [wcCVaR_inner_zero_eq hS hε q]
  exact mul_nonneg (ChanceConstrained.cantelliReliabilityIndex_nonneg ε) (norm_nonneg _)

/-- Closed-form Cantelli evaluation of a coordinate projection `ξ ↦ ξ.ofLp i` at zero mean. -/
theorem wcCVaR_coord_zero_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (i : Fin n) :
    wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i) =
      ChanceConstrained.cantelliReliabilityIndex ε * √(S i i) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i) = fun ξ ↦ ⟪e, ξ⟫ := by
    ext ξ; simp [e, EuclideanSpace.inner_single_left]
  have hinner : ⟪e, S.toEuclideanLin e⟫ = S i i := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.toLpLin_apply]
    simp [e, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  rw [hfun, wcCVaR_inner_zero_eq hS hε e,
    ChanceConstrained.norm_sqrt_toEuclideanLin_eq_sqrt_inner hS e, hinner]

/-- **Coordinate sign symmetry and nonnegativity**: for every coordinate `i : Fin n` at zero mean,
`wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i) = wcCVaR 0 S ε (fun ξ ↦ -ξ.ofLp i)` and
`0 ≤ wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i)`. -/
theorem wcCVaR_coord_eq_neg_and_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (i : Fin n) :
    wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i) = wcCVaR 0 S ε (fun ξ ↦ -ξ.ofLp i) ∧
      0 ≤ wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i) := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i) = fun ξ ↦ ⟪e, ξ⟫ := by
    ext ξ; simp [e, EuclideanSpace.inner_single_left]
  have hneg : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -ξ.ofLp i) = fun ξ ↦ -⟪e, ξ⟫ := by
    ext ξ; simp [e, EuclideanSpace.inner_single_left]
  refine ⟨?_, ?_⟩
  · rw [hfun, hneg, wcCVaR_inner_neg_eq hS hε e]
  · rw [wcCVaR_coord_zero_eq hS hε i]
    exact mul_nonneg (ChanceConstrained.cantelliReliabilityIndex_nonneg ε) (Real.sqrt_nonneg _)

/-- One-dimensional (`n = 1`) specialization of coordinate sign symmetry and nonnegativity for
zero-mean worst-case $\mathrm{CVaR}$. -/
theorem wcCVaR_id_fin1_eq_neg_and_nonneg {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp 0) = wcCVaR 0 S ε (fun ξ ↦ -ξ.ofLp 0) ∧
      0 ≤ wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp 0) :=
  wcCVaR_coord_eq_neg_and_nonneg hS hε 0

/-- Coordinatewise evaluation of `vecWcCVaR 0 S ε id` in closed form. -/
theorem vecWcCVaR_zero_id_apply {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (i : Fin n) :
    (vecWcCVaR 0 S ε id).ofLp i =
      ChanceConstrained.cantelliReliabilityIndex ε * √(S i i) := by
  rw [vecWcCVaR_apply]
  exact wcCVaR_coord_zero_eq hS hε i

/-- Every coordinate of `vecWcCVaR 0 S ε id` is nonnegative when `S` is positive semidefinite and
`ε ∈ (0, 1)`. -/
theorem vecWcCVaR_zero_id_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : VecLe 0 (vecWcCVaR 0 S ε id) := by
  rw [vecLe_iff]
  intro i
  rw [WithLp.ofLp_zero, Pi.zero_apply, vecWcCVaR_apply]
  exact (wcCVaR_coord_eq_neg_and_nonneg hS hε i).2

private lemma hasQuadGrowth_coord {n : ℕ} (i : Fin n) :
    HasQuadGrowth (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i) := by
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp i) =
      fun ξ ↦ ⟪EuclideanSpace.single i (1 : ℝ), ξ⟫ := by
    ext ξ; simp [EuclideanSpace.inner_single_left]
  rw [hfun]
  exact hasQuadGrowth_inner _

private lemma hasQuadGrowth_finset_sum {n ι : ℕ} (s : Finset (Fin ι))
    (L : Fin ι → EuclideanSpace ℝ (Fin n) → ℝ) (hL : ∀ i ∈ s, HasQuadGrowth (L i)) :
    HasQuadGrowth (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasQuadGrowth_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hL a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

private lemma wcCVaR_finset_sum_le {n ι : ℕ} {μ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (s : Finset (Fin ι)) (L : Fin ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hL : ∀ i ∈ s, HasQuadGrowth (L i)) :
    wcCVaR μ S ε (∑ i ∈ s, L i) ≤ ∑ i ∈ s, wcCVaR μ S ε (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, wcCVaR_zero hS hε]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have haL := hL a (Finset.mem_insert_self a t)
    have htL : ∀ i ∈ t, HasQuadGrowth (L i) := fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)
    exact (wcCVaR_add_le hS hε haL (hasQuadGrowth_finset_sum t L htL)).trans
      (add_le_add le_rfl (ih htL))

/-- **Componentwise upper bound on linear worst-case $\mathrm{CVaR}$**: at zero mean,
`wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) ≤ ∑ i, |q.ofLp i| * wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i)`. -/
theorem wcCVaR_inner_le_sum_abs_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (q : EuclideanSpace ℝ (Fin n)) :
    wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) ≤
      ∑ i : Fin n, |q.ofLp i| * wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i) := by
  let L : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i ξ ↦ q.ofLp i * ξ.ofLp i
  have hsum : (fun ξ ↦ ⟪q, ξ⟫) = ∑ i : Fin n, L i := by
    ext ξ; simp [L, PiLp.inner_apply, mul_comm]
  have hL : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasQuadGrowth (L i) := fun i _ ↦
    (hasQuadGrowth_coord i).const_mul (q.ofLp i)
  rw [hsum]
  refine (wcCVaR_finset_sum_le hS hε Finset.univ L hL).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (q.ofLp i) with hqi | hqi
  · rw [abs_of_nonneg hqi]
    exact wcCVaR_const_mul_of_nonneg hS hε (hasQuadGrowth_coord i) hqi
  · have hneg_nn : 0 ≤ -q.ofLp i := neg_nonneg.mpr hqi
    have hneg_hg : HasQuadGrowth (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -ξ.ofLp i) :=
      (hasQuadGrowth_coord i).neg
    have hL_eq : L i = fun ξ ↦ (-q.ofLp i) * (-ξ.ofLp i) := by ext ξ; dsimp [L]; ring
    rw [abs_of_nonpos hqi, hL_eq,
      wcCVaR_const_mul_of_nonneg hS hε hneg_hg hneg_nn,
      (wcCVaR_coord_eq_neg_and_nonneg hS hε i).1]

/-- Vector inner-product form of the componentwise bound on linear worst-case $\mathrm{CVaR}$:
`wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) ≤ ⟪vecAbs q, vecWcCVaR 0 S ε id⟫`. -/
theorem wcCVaR_inner_le_inner_vecAbs_vecWcCVaR {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (q : EuclideanSpace ℝ (Fin n)) :
    wcCVaR 0 S ε (fun ξ ↦ ⟪q, ξ⟫) ≤ ⟪vecAbs q, vecWcCVaR 0 S ε id⟫ := by
  have hinner : ⟪vecAbs q, vecWcCVaR 0 S ε id⟫ =
      ∑ i : Fin n, |q.ofLp i| * wcCVaR 0 S ε (fun ξ ↦ ξ.ofLp i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vecAbs_apply, vecWcCVaR_apply,
      id_eq]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner]
  exact wcCVaR_inner_le_sum_abs_mul hS hε q

end LinearAndZeroMean

/-! ### Half-space safe set constraints -/

section Halfspace

/-- Affine barrier function `x ↦ ⟪q, x⟫ + r` defining a half-space safe set. -/
noncomputable def halfspaceBarrier {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪q, x⟫ + r

/-- Function-level definitional identity for `halfspaceBarrier`. -/
theorem halfspaceBarrier_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    halfspaceBarrier q r = fun x ↦ ⟪q, x⟫ + r := rfl

/-- Pointwise evaluation of `halfspaceBarrier`. -/
@[simp, grind =]
lemma halfspaceBarrier_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceBarrier q r x = ⟪q, x⟫ + r := rfl

/-- Half-space safe set `{x | 0 ≤ ⟪q, x⟫ + r}`. -/
noncomputable def halfspaceSafeSet {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  safeSet (halfspaceBarrier q r)

/-- Definitional identity for `halfspaceSafeSet`. -/
theorem halfspaceSafeSet_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    halfspaceSafeSet q r = safeSet (halfspaceBarrier q r) := rfl

/-- Membership characterization for `halfspaceSafeSet`. -/
@[simp, grind =]
lemma mem_halfspaceSafeSet_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfspaceSafeSet q r ↔ 0 ≤ ⟪q, x⟫ + r := by
  rw [halfspaceSafeSet_def, mem_safeSet_iff, halfspaceBarrier_apply]

/-- Right-hand-side margin functional for the half-space risk-aware barrier constraint. -/
noncomputable def halfspacePhi {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪q, f x - α • x⟫ + (1 - α) * r - wcCVaR 0 S_w ε (fun w ↦ ⟪q, w⟫)

/-- Function-level definitional identity for `halfspacePhi`. -/
theorem halfspacePhi_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    halfspacePhi f S_w ε α q r = fun x ↦
      ⟪q, f x - α • x⟫ + (1 - α) * r - wcCVaR 0 S_w ε (fun w ↦ ⟪q, w⟫) := rfl

/-- Pointwise evaluation of `halfspacePhi`. -/
@[simp, grind =]
lemma halfspacePhi_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfspacePhi f S_w ε α q r x =
      ⟪q, f x - α • x⟫ + (1 - α) * r - wcCVaR 0 S_w ε (fun w ↦ ⟪q, w⟫) := rfl

/-- Closed-form Cantelli representation of `halfspacePhi`. -/
theorem halfspacePhi_eq_cantelli {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfspacePhi f S_w ε α q r x =
      ⟪q, f x - α • x⟫ + (1 - α) * r -
        ChanceConstrained.cantelliReliabilityIndex ε * ‖(CFC.sqrt S_w).toEuclideanLin q‖ := by
  rw [halfspacePhi_apply, wcCVaR_inner_zero_eq hS hε q]

/-- **Half-space risk-aware barrier equivalence**: for `h(x) = ⟪q, x⟫ + r`, risk-aware CBF
admissibility is equivalent to the linear constraint `-⟪q, g(x) u⟫ ≤ halfspacePhi ... x`. -/
theorem isRiskCBFAdmissible_halfspace_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    IsRiskCBFAdmissible f g S_w ε α (halfspaceBarrier q r) x u ↔
      -⟪q, (g x).toEuclideanLin u⟫ ≤ halfspacePhi f S_w ε α q r x := by
  let c : ℝ := -(⟪q, f x + (g x).toEuclideanLin u⟫ + r)
  have hloss : (fun w ↦ -halfspaceBarrier q r (controlAffineStep f g x u w)) =
      fun w ↦ -⟪q, w⟫ + c := by
    ext w
    rw [controlAffineStep_apply, halfspaceBarrier_apply, inner_add_right]
    dsimp [c]
    ring
  have hneg_hg : HasQuadGrowth (fun w : EuclideanSpace ℝ (Fin n) ↦ -⟪q, w⟫) :=
    (hasQuadGrowth_inner q).neg
  have hL : HasQuadGrowth (fun w ↦ -halfspaceBarrier q r (controlAffineStep f g x u w)) := by
    rw [hloss]
    exact hneg_hg.fun_add (hasQuadGrowth_const c)
  rw [isRiskCBFAdmissible_iff_wcCVaR hS hε α hL, hloss,
    wcCVaR_add_const hS hε hneg_hg c, wcCVaR_inner_neg_eq hS hε q,
    halfspaceBarrier_apply, halfspacePhi_apply, inner_sub_right, inner_smul_right]
  dsimp [c]
  rw [inner_add_right]
  constructor <;> intro h <;> linarith

/-- Closed-form Cantelli half-space admissibility equivalence. -/
theorem isRiskCBFAdmissible_halfspace_cantelli_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    IsRiskCBFAdmissible f g S_w ε α (halfspaceBarrier q r) x u ↔
      -⟪q, (g x).toEuclideanLin u⟫ ≤
        ⟪q, f x - α • x⟫ + (1 - α) * r -
          ChanceConstrained.cantelliReliabilityIndex ε * ‖(CFC.sqrt S_w).toEuclideanLin q‖ := by
  rw [isRiskCBFAdmissible_halfspace_iff hS hε α q r x u, halfspacePhi_eq_cantelli f hS hε α q r x]

/-- As `ε → 1⁻`, the zero-mean linear safety margin `wcCVaR 0 S_w ε (fun w ↦ ⟪q, w⟫)` vanishes. -/
theorem tendsto_wcCVaR_inner_nhdsWithin_one {n : ℕ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) (q : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ wcCVaR 0 S_w ε (fun w ↦ ⟪q, w⟫)) (𝓝[<] 1) (𝓝 0) := by
  have heq : (fun ε ↦ wcCVaR 0 S_w ε (fun w ↦ ⟪q, w⟫)) =ᶠ[𝓝[<] 1]
      fun ε ↦ ChanceConstrained.cantelliReliabilityIndex ε * ‖(CFC.sqrt S_w).toEuclideanLin q‖ := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact wcCVaR_inner_zero_eq hS hε q
  refine Tendsto.congr' heq.symm ?_
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ √((1 - ε) / ε) * ‖(CFC.sqrt S_w).toEuclideanLin q‖) 1 := by
    have hdiv : ContinuousAt (fun ε : ℝ ↦ (1 - ε) / ε) 1 :=
      (continuous_const.sub continuous_id).continuousAt.div continuousAt_id one_ne_zero
    exact ((Continuous.continuousAt (Continuous.sqrt continuous_id)).comp hdiv).mul
      continuousAt_const
  have hval : √((1 - (1 : ℝ)) / 1) * ‖(CFC.sqrt S_w).toEuclideanLin q‖ = 0 := by norm_num
  have htend : Tendsto (fun ε : ℝ ↦ √((1 - ε) / ε) * ‖(CFC.sqrt S_w).toEuclideanLin q‖)
      (𝓝 1) (𝓝 0) := hval ▸ hcont.tendsto
  simpa only [ChanceConstrained.cantelliReliabilityIndex_def] using
    htend.mono_left nhdsWithin_le_nhds

/-- As `ε → 1⁻`, the half-space right-hand-side margin `halfspacePhi` converges to the
deterministic risk-neutral margin `⟪q, f x - α • x⟫ + (1 - α) * r`. -/
theorem tendsto_halfspacePhi_nhdsWithin_one {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) (α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ halfspacePhi f S_w ε α q r x) (𝓝[<] 1)
      (𝓝 (⟪q, f x - α • x⟫ + (1 - α) * r)) := by
  simpa only [halfspacePhi_def, sub_zero] using
    tendsto_const_nhds.sub (tendsto_wcCVaR_inner_nhdsWithin_one hS q)

end Halfspace

/-! ### Polytopic safe set constraints -/

section Polytope

/-- Vector-valued affine barrier function `x ↦ Qᵀ x + r` defining a polytopic safe set with `p`
facets. -/
noncomputable def polytopeBarrier {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  Qᵀ.toEuclideanLin x + r

/-- Function-level definitional identity for `polytopeBarrier`. -/
theorem polytopeBarrier_def {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin p)) :
    polytopeBarrier Q r = fun x ↦ Qᵀ.toEuclideanLin x + r := rfl

/-- Vector-level evaluation formula for `polytopeBarrier`. -/
theorem polytopeBarrier_eq {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    polytopeBarrier Q r x = Qᵀ.toEuclideanLin x + r := rfl

private lemma transpose_toEuclideanLin_apply {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (Qᵀ.toEuclideanLin x).ofLp i = ⟪WithLp.toLp 2 (fun j ↦ Q j i), x⟫ := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Coordinatewise evaluation of `polytopeBarrier` as a half-space barrier. -/
@[simp, grind =]
lemma polytopeBarrier_apply {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (polytopeBarrier Q r x).ofLp i = ⟪WithLp.toLp 2 (fun j ↦ Q j i), x⟫ + r.ofLp i := by
  rw [polytopeBarrier_eq, PiLp.add_apply, transpose_toEuclideanLin_apply]

/-- Polytopic safe set `{x | VecLe 0 (Qᵀ x + r)}`. -/
noncomputable def polytopeSafeSet {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin n)) :=
  polySafeSet (polytopeBarrier Q r)

/-- Definitional identity for `polytopeSafeSet`. -/
theorem polytopeSafeSet_def {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin p)) :
    polytopeSafeSet Q r = polySafeSet (polytopeBarrier Q r) := rfl

/-- Membership characterization for `polytopeSafeSet`. -/
@[simp, grind =]
lemma mem_polytopeSafeSet_iff {n p : ℕ} {Q : Matrix (Fin n) (Fin p) ℝ}
    {r : EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polytopeSafeSet Q r ↔ VecLe 0 (Qᵀ.toEuclideanLin x + r) := by
  rw [polytopeSafeSet_def, mem_polySafeSet_iff, polytopeBarrier_eq]

/-- A polytopic safe set is the finite intersection of its `p` defining half-space safe sets. -/
theorem polytopeSafeSet_eq_iInter_halfspaceSafeSet {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin p)) :
    polytopeSafeSet Q r =
      ⋂ i : Fin p, halfspaceSafeSet (WithLp.toLp 2 fun j ↦ Q j i) (r.ofLp i) := by
  ext x
  simp only [mem_polytopeSafeSet_iff, vecLe_iff, WithLp.ofLp_zero, Pi.zero_apply, PiLp.add_apply,
    transpose_toEuclideanLin_apply, mem_iInter, mem_halfspaceSafeSet_iff]

/-- Vector right-hand-side margin functional for the polytopic risk-aware barrier constraint. -/
noncomputable def polytopePhi {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  Qᵀ.toEuclideanLin (f x - α • x) + (1 - α) • r - vecWcCVaR 0 S_w ε (fun w ↦ Qᵀ.toEuclideanLin w)

/-- Function-level definitional identity for `polytopePhi`. -/
theorem polytopePhi_def {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p)) :
    polytopePhi f S_w ε α Q r = fun x ↦
      Qᵀ.toEuclideanLin (f x - α • x) + (1 - α) • r -
        vecWcCVaR 0 S_w ε (fun w ↦ Qᵀ.toEuclideanLin w) := rfl

/-- Vector-level evaluation formula for `polytopePhi`. -/
theorem polytopePhi_eq {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    polytopePhi f S_w ε α Q r x =
      Qᵀ.toEuclideanLin (f x - α • x) + (1 - α) • r -
        vecWcCVaR 0 S_w ε (fun w ↦ Qᵀ.toEuclideanLin w) := rfl

/-- Coordinatewise evaluation of `polytopePhi`. -/
@[simp, grind =]
lemma polytopePhi_apply {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (polytopePhi f S_w ε α Q r x).ofLp i =
      ⟪WithLp.toLp 2 fun j ↦ Q j i, f x - α • x⟫ + (1 - α) * r.ofLp i -
        wcCVaR 0 S_w ε (fun w ↦ ⟪WithLp.toLp 2 fun j ↦ Q j i, w⟫) := by
  rw [polytopePhi_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    transpose_toEuclideanLin_apply, vecWcCVaR_apply]
  congr 2
  ext w
  exact transpose_toEuclideanLin_apply Q w i

/-- Coordinatewise identification of `polytopePhi` with `halfspacePhi` on each facet. -/
theorem polytopePhi_apply_eq_halfspacePhi {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (polytopePhi f S_w ε α Q r x).ofLp i =
      halfspacePhi f S_w ε α (WithLp.toLp 2 fun j ↦ Q j i) (r.ofLp i) x := by
  rw [polytopePhi_apply, halfspacePhi_apply]

/-- **Polytopic risk-aware barrier equivalence**: for `h(x) = Qᵀ x + r` with `p` facets,
componentwise risk-aware CBF admissibility holds iff `-(Qᵀ (g(x) u)) ≤ polytopePhi ... x`
elementwise. -/
theorem isPolyRiskCBFAdmissible_polytope_iff {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    IsPolyRiskCBFAdmissible f g S_w ε α (polytopeBarrier Q r) x u ↔
      VecLe (-(Qᵀ.toEuclideanLin ((g x).toEuclideanLin u))) (polytopePhi f S_w ε α Q r x) := by
  rw [isPolyRiskCBFAdmissible_iff, vecLe_iff]
  refine forall_congr' fun i ↦ ?_
  let q_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ Q j i
  have hbar : (fun z ↦ (polytopeBarrier Q r z).ofLp i) = halfspaceBarrier q_i (r.ofLp i) := by
    ext z; rw [polytopeBarrier_apply, halfspaceBarrier_apply]
  rw [hbar, isRiskCBFAdmissible_halfspace_iff hS hε α q_i (r.ofLp i) x u, PiLp.neg_apply,
    transpose_toEuclideanLin_apply, polytopePhi_apply_eq_halfspacePhi]

/-- As `ε → 1⁻`, the vector safety margin `vecWcCVaR 0 S_w ε (fun w ↦ Qᵀ w)` vanishes. -/
theorem tendsto_vecWcCVaR_linear_nhdsWithin_one {n p : ℕ} {S_w : Matrix (Fin n) (Fin n) ℝ}
    (hS : S_w.PosSemidef) (Q : Matrix (Fin n) (Fin p) ℝ) :
    Tendsto (fun ε ↦ vecWcCVaR 0 S_w ε (fun w ↦ Qᵀ.toEuclideanLin w)) (𝓝[<] 1) (𝓝 0) := by
  have hcoord : Tendsto
      (fun ε (i : Fin p) ↦ wcCVaR 0 S_w ε (fun w ↦ (Qᵀ.toEuclideanLin w).ofLp i))
      (𝓝[<] 1) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ (Qᵀ.toEuclideanLin w).ofLp i) =
        fun w ↦ ⟪WithLp.toLp 2 fun j ↦ Q j i, w⟫ := by
      ext w; exact transpose_toEuclideanLin_apply Q w i
    simpa only [hfun, Pi.zero_apply] using
      tendsto_wcCVaR_inner_nhdsWithin_one hS (WithLp.toLp 2 fun j ↦ Q j i)
  have htoLp : Continuous (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)
  have htend : Tendsto (WithLp.toLp 2 ∘ fun ε (i : Fin p) ↦
      wcCVaR 0 S_w ε (fun w ↦ (Qᵀ.toEuclideanLin w).ofLp i)) (𝓝[<] 1) (𝓝 0) := by
    simpa only [WithLp.toLp_zero] using (htoLp.tendsto 0).comp hcoord
  simpa only [vecWcCVaR_def, Function.comp_def] using htend

/-- As `ε → 1⁻`, the polytopic right-hand-side margin `polytopePhi` converges to the
deterministic risk-neutral margin `Qᵀ (f x - α • x) + (1 - α) • r`. -/
theorem tendsto_polytopePhi_nhdsWithin_one {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) (α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ polytopePhi f S_w ε α Q r x) (𝓝[<] 1)
      (𝓝 (Qᵀ.toEuclideanLin (f x - α • x) + (1 - α) • r)) := by
  simpa only [polytopePhi_def, sub_zero] using
    tendsto_const_nhds.sub (tendsto_vecWcCVaR_linear_nhdsWithin_one hS Q)

end Polytope

/-! ### Ellipsoidal safe set constraints -/

section Ellipsoid

/-- Quadratic barrier function `x ↦ -⟪x, E x⟫ + r` defining an ellipsoidal safe set. -/
noncomputable def ellipsoidBarrier {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪x, E.toEuclideanLin x⟫ + r

/-- Function-level definitional identity for `ellipsoidBarrier`. -/
theorem ellipsoidBarrier_def {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    ellipsoidBarrier E r = fun x ↦ -⟪x, E.toEuclideanLin x⟫ + r := rfl

/-- Pointwise evaluation of `ellipsoidBarrier`. -/
@[simp, grind =]
lemma ellipsoidBarrier_apply {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidBarrier E r x = -⟪x, E.toEuclideanLin x⟫ + r := rfl

/-- Ellipsoidal safe set `{x | ⟪x, E x⟫ ≤ r}`. -/
noncomputable def ellipsoidSafeSet {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  safeSet (ellipsoidBarrier E r)

/-- Definitional identity for `ellipsoidSafeSet`. -/
theorem ellipsoidSafeSet_def {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    ellipsoidSafeSet E r = safeSet (ellipsoidBarrier E r) := rfl

/-- Membership characterization for `ellipsoidSafeSet`. -/
@[simp, grind =]
lemma mem_ellipsoidSafeSet_iff {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoidSafeSet E r ↔ ⟪x, E.toEuclideanLin x⟫ ≤ r := by
  rw [ellipsoidSafeSet_def, mem_safeSet_iff, ellipsoidBarrier_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Augmented decision vector `[uᵀ, vᵀ]ᵀ` combining control `u` and epigraph slack `v`. -/
def ellipsoidAugControl {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)

/-- Definitional identity for `ellipsoidAugControl`. -/
theorem ellipsoidAugControl_def {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    ellipsoidAugControl u v = WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) := rfl

/-- Left block evaluation of `ellipsoidAugControl`. -/
@[simp, grind =]
lemma ellipsoidAugControl_inl {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (ellipsoidAugControl u v).ofLp (.inl i) = u.ofLp i := rfl

/-- Right block evaluation of `ellipsoidAugControl`. -/
@[simp, grind =]
lemma ellipsoidAugControl_inr {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (ellipsoidAugControl u v).ofLp (.inr j) = v.ofLp j := rfl

/-- Block quadratic-term matrix `diag(g(x)ᵀ E g(x), 0)` for the ellipsoidal QCQP constraint. -/
def ellipsoidHBar {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks ((g x)ᵀ * E * g x) 0 0 0

/-- Definitional identity for `ellipsoidHBar`. -/
theorem ellipsoidHBar_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidHBar g E x = Matrix.fromBlocks ((g x)ᵀ * E * g x) 0 0 0 := rfl

/-- Top-left block entry of `ellipsoidHBar`. -/
@[simp, grind =]
lemma ellipsoidHBar_inl_inl {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    ellipsoidHBar g E x (.inl i) (.inl j) = ((g x)ᵀ * E * g x) i j := rfl

/-- Top-right block entry of `ellipsoidHBar`. -/
@[simp, grind =]
lemma ellipsoidHBar_inl_inr {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    ellipsoidHBar g E x (.inl i) (.inr j) = 0 := rfl

/-- Bottom-left block entry of `ellipsoidHBar`. -/
@[simp, grind =]
lemma ellipsoidHBar_inr_inl {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    ellipsoidHBar g E x (.inr i) (.inl j) = 0 := rfl

/-- Bottom-right block entry of `ellipsoidHBar`. -/
@[simp, grind =]
lemma ellipsoidHBar_inr_inr {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ellipsoidHBar g E x (.inr i) (.inr j) = 0 := rfl

/-- Linear coefficient vector `2 [(g(x)ᵀ E) f(x), wcCVaR(w)]` for the ellipsoidal QCQP
constraint. -/
noncomputable def ellipsoidQBar {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  (2 : ℝ) • WithLp.toLp 2
    (Sum.elim (((g x)ᵀ * E).toEuclideanLin (f x)).ofLp (vecWcCVaR 0 S_w ε id).ofLp)

/-- Definitional identity for `ellipsoidQBar`. -/
theorem ellipsoidQBar_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidQBar f g S_w ε E x = (2 : ℝ) • WithLp.toLp 2
      (Sum.elim (((g x)ᵀ * E).toEuclideanLin (f x)).ofLp (vecWcCVaR 0 S_w ε id).ofLp) := rfl

/-- Left block entry of `ellipsoidQBar`. -/
@[simp, grind =]
lemma ellipsoidQBar_inl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (ellipsoidQBar f g S_w ε E x).ofLp (.inl i) =
      2 * (((g x)ᵀ * E).toEuclideanLin (f x)).ofLp i := rfl

/-- Right block entry of `ellipsoidQBar`. -/
@[simp, grind =]
lemma ellipsoidQBar_inr {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (ellipsoidQBar f g S_w ε E x).ofLp (.inr j) =
      2 * wcCVaR 0 S_w ε (fun w ↦ w.ofLp j) := rfl

/-- Scalar constant term in the ellipsoidal QCQP barrier constraint. -/
noncomputable def ellipsoidRBar {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  wcCVaR 0 S_w ε (fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪E.toEuclideanLin (f x), w⟫) +
    ⟪f x, E.toEuclideanLin (f x)⟫ - r - α * (⟪x, E.toEuclideanLin x⟫ - r)

/-- Function-level definitional identity for `ellipsoidRBar`. -/
theorem ellipsoidRBar_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    ellipsoidRBar f S_w ε α E r = fun x ↦
      wcCVaR 0 S_w ε (fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪E.toEuclideanLin (f x), w⟫) +
        ⟪f x, E.toEuclideanLin (f x)⟫ - r - α * (⟪x, E.toEuclideanLin x⟫ - r) := rfl

/-- Pointwise evaluation of `ellipsoidRBar`. -/
@[simp, grind =]
lemma ellipsoidRBar_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidRBar f S_w ε α E r x =
      wcCVaR 0 S_w ε (fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪E.toEuclideanLin (f x), w⟫) +
        ⟪f x, E.toEuclideanLin (f x)⟫ - r - α * (⟪x, E.toEuclideanLin x⟫ - r) := rfl

/-- Linear epigraph constraint matrix `[[E g(x), -I_n], [-E g(x), -I_n]]` encoding
`-v ≤ E g(x) u ≤ v`. -/
def ellipsoidABar {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (E * g x) (-1) (-(E * g x)) (-1)

/-- Definitional identity for `ellipsoidABar`. -/
theorem ellipsoidABar_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidABar g E x = Matrix.fromBlocks (E * g x) (-1) (-(E * g x)) (-1) := rfl

/-- Top-left block entry of `ellipsoidABar`. -/
@[simp, grind =]
lemma ellipsoidABar_inl_inl {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    ellipsoidABar g E x (.inl i) (.inl j) = (E * g x) i j := rfl

/-- Top-right block entry of `ellipsoidABar`. -/
@[simp, grind =]
lemma ellipsoidABar_inl_inr {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ellipsoidABar g E x (.inl i) (.inr j) = -(1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

/-- Bottom-left block entry of `ellipsoidABar`. -/
@[simp, grind =]
lemma ellipsoidABar_inr_inl {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    ellipsoidABar g E x (.inr i) (.inl j) = -((E * g x) i j) := rfl

/-- Bottom-right block entry of `ellipsoidABar`. -/
@[simp, grind =]
lemma ellipsoidABar_inr_inr {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ellipsoidABar g E x (.inr i) (.inr j) = -(1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

private lemma toEuclideanLin_mul_apply {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (x : EuclideanSpace ℝ (Fin c)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_transpose_toEuclideanLin_left {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (y : EuclideanSpace ℝ (Fin a)) (u : EuclideanSpace ℝ (Fin b)) :
    ⟪Aᵀ.toEuclideanLin y, u⟫ = ⟪y, A.toEuclideanLin u⟫ := by
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma inner_symm_toEuclideanLin {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, E.toEuclideanLin y⟫ = ⟪E.toEuclideanLin x, y⟫ := by
  rw [← inner_transpose_toEuclideanLin_left, hE.eq]

/-- Quadratic-term unpacking identity `ūᵀ H̄(x) ū = ⟪g(x) u, E (g(x) u)⟫`. -/
theorem inner_ellipsoidAugControl_ellipsoidHBar {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪ellipsoidAugControl u v, (ellipsoidHBar g E x).toEuclideanLin (ellipsoidAugControl u v)⟫ =
      ⟪(g x).toEuclideanLin u, E.toEuclideanLin ((g x).toEuclideanLin u)⟫ := by
  have hsum : ⟪ellipsoidAugControl u v,
      (ellipsoidHBar g E x).toEuclideanLin (ellipsoidAugControl u v)⟫ =
      ⟪u, ((g x)ᵀ * E * g x).toEuclideanLin u⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ellipsoidAugControl_inl,
      ellipsoidAugControl_inr, ellipsoidHBar_inl_inl, ellipsoidHBar_inl_inr, ellipsoidHBar_inr_inl,
      ellipsoidHBar_inr_inr, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hsum, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, real_inner_comm,
    inner_transpose_toEuclideanLin_left, real_inner_comm]

/-- Linear-term unpacking identity `q̄(x)ᵀ ū = 2 ⟪E f(x), g(x) u⟫ + 2 ⟪wcCVaR(w), v⟫`. -/
theorem inner_ellipsoidQBar_ellipsoidAugControl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ =
      2 * ⟪E.toEuclideanLin (f x), (g x).toEuclideanLin u⟫ +
        2 * ⟪vecWcCVaR 0 S_w ε id, v⟫ := by
  have hsplit : ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ =
      2 * (⟪((g x)ᵀ * E).toEuclideanLin (f x), u⟫ + ⟪vecWcCVaR 0 S_w ε id, v⟫) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      ellipsoidQBar_inl, ellipsoidQBar_inr, ellipsoidAugControl_inl, ellipsoidAugControl_inr,
      vecWcCVaR_apply, id_eq]
    have hL : (∑ i : Fin m, u.ofLp i * (2 * (((g x)ᵀ * E).toEuclideanLin (f x)).ofLp i)) =
        2 * ∑ i : Fin m, u.ofLp i * (((g x)ᵀ * E).toEuclideanLin (f x)).ofLp i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR : (∑ j : Fin n, v.ofLp j * (2 * wcCVaR 0 S_w ε (fun w ↦ w.ofLp j))) =
        2 * ∑ j : Fin n, v.ofLp j * wcCVaR 0 S_w ε (fun w ↦ w.ofLp j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR]; ring
  rw [hsplit, toEuclideanLin_mul_apply, inner_transpose_toEuclideanLin_left, mul_add]

/-- Complete unpacking identity for the quadratic constraint `ūᵀ H̄(x) ū + q̄(x)ᵀ ū + r̄(x)`. -/
theorem ellipsoidQCQPLhs_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪ellipsoidAugControl u v, (ellipsoidHBar g E x).toEuclideanLin (ellipsoidAugControl u v)⟫ +
        ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ +
        ellipsoidRBar f S_w ε α E r x =
      wcCVaR 0 S_w ε (fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪E.toEuclideanLin (f x), w⟫) +
        2 * ⟪vecWcCVaR 0 S_w ε id, v⟫ +
        ⟪f x + (g x).toEuclideanLin u, E.toEuclideanLin (f x + (g x).toEuclideanLin u)⟫ - r -
        α * (⟪x, E.toEuclideanLin x⟫ - r) := by
  rw [inner_ellipsoidAugControl_ellipsoidHBar, inner_ellipsoidQBar_ellipsoidAugControl,
    ellipsoidRBar_apply]
  have hexp : ⟪f x + (g x).toEuclideanLin u, E.toEuclideanLin (f x + (g x).toEuclideanLin u)⟫ =
      ⟪f x, E.toEuclideanLin (f x)⟫ + 2 * ⟪E.toEuclideanLin (f x), (g x).toEuclideanLin u⟫ +
        ⟪(g x).toEuclideanLin u, E.toEuclideanLin ((g x).toEuclideanLin u)⟫ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_symm_toEuclideanLin hE (f x) ((g x).toEuclideanLin u),
      real_inner_comm ((g x).toEuclideanLin u) (E.toEuclideanLin (f x))]
    ring
  linarith

/-- Equivalence between the block matrix inequality `Ā(x) ū ≤ 0` and `-v ≤ E g(x) u ≤ v`. -/
theorem forall_ellipsoidABar_mulVec_nonpos_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ k : Fin n ⊕ Fin n, (ellipsoidABar g E x *ᵥ (ellipsoidAugControl u v).ofLp) k ≤ 0) ↔
      VecLe (-v) ((E * g x).toEuclideanLin u) ∧ VecLe ((E * g x).toEuclideanLin u) v := by
  have hmul_inl : ∀ i : Fin n,
      (ellipsoidABar g E x *ᵥ (ellipsoidAugControl u v).ofLp) (.inl i) =
        ((E * g x).toEuclideanLin u).ofLp i - v.ofLp i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ellipsoidABar_inl_inl,
      ellipsoidABar_inl_inr, ellipsoidAugControl_inl, ellipsoidAugControl_inr,
      Matrix.one_apply, neg_mul, Finset.sum_neg_distrib, Matrix.toLpLin_apply]
    simp
    ring
  have hmul_inr : ∀ i : Fin n,
      (ellipsoidABar g E x *ᵥ (ellipsoidAugControl u v).ofLp) (.inr i) =
        -((E * g x).toEuclideanLin u).ofLp i - v.ofLp i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ellipsoidABar_inr_inl,
      ellipsoidABar_inr_inr, ellipsoidAugControl_inl, ellipsoidAugControl_inr,
      Matrix.one_apply, neg_mul, Finset.sum_neg_distrib, Matrix.toLpLin_apply]
    simp
    ring
  rw [vecLe_iff, vecLe_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
  · have hi := h (.inr i); rw [hmul_inr] at hi; simp only [PiLp.neg_apply]; linarith
  · have hi := h (.inl i); rw [hmul_inl] at hi; linarith
  · rcases k with i | i
    · rw [hmul_inl]; linarith [h2 i]
    · rw [hmul_inr]; have := h1 i; simp only [PiLp.neg_apply] at this; linarith

/-- When `E` is symmetric, `ellipsoidHBar g E x` is symmetric. -/
theorem isSymm_ellipsoidHBar {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidHBar g E x).IsSymm := by
  have htop : ((g x)ᵀ * E * g x).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hE.eq, Matrix.mul_assoc]
  ext (i | i) (j | j) <;> simp [htop.apply]

/-- When `E` is positive semidefinite, `ellipsoidHBar g E x` is positive semidefinite (ensuring
convexity of the ellipsoidal QCQP). -/
theorem posSemidef_ellipsoidHBar {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidHBar g E x).PosSemidef := by
  have hsymm : (ellipsoidHBar g E x).IsSymm :=
    isSymm_ellipsoidHBar g (Matrix.isHermitian_iff_isSymm.mp hE.isHermitian) x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun z ↦ ?_
  let z₁ : Fin m → ℝ := z ∘ Sum.inl
  have h1 : star z ⬝ᵥ ellipsoidHBar g E x *ᵥ z =
      z₁ ⬝ᵥ ((g x)ᵀ * E * g x) *ᵥ z₁ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      ellipsoidHBar_inl_inl, ellipsoidHBar_inl_inr, ellipsoidHBar_inr_inl, ellipsoidHBar_inr_inr,
      zero_mul, Finset.sum_const_zero, add_zero, mul_zero, z₁, Function.comp_apply]
  rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← star_trivial (g x *ᵥ z₁)]
  exact hE.dotProduct_mulVec_nonneg (g x *ᵥ z₁)

/-- When `E` is positive definite, `ellipsoidHBar g E x` is positive semidefinite. -/
theorem posSemidef_ellipsoidHBar_of_posDef {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidHBar g E x).PosSemidef :=
  posSemidef_ellipsoidHBar g hE.posSemidef x

/-- Semidefinite-programming representation of `ellipsoidRBar` via the quadratic worst-case
$\mathrm{CVaR}$ SDP reformulation. -/
theorem ellipsoidRBar_eq_sInf_sdp {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidRBar f S_w ε α E r x =
      sInf {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
        IsQuadCVaRSDPFeasible E (E.toEuclideanLin (f x)) 0 β N ∧
          β + ε⁻¹ * (secondMomentMatrix 0 S_w * N).trace = val} +
        ⟪f x, E.toEuclideanLin (f x)⟫ - r - α * (⟪x, E.toEuclideanLin x⟫ - r) := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦
      ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪E.toEuclideanLin (f x), w⟫) =
      quadLoss E (E.toEuclideanLin (f x)) 0 := by
    ext w; rw [quadLoss_apply, add_zero]
  rw [ellipsoidRBar_apply, hfun, wcCVaR_quadLoss_eq_sInf_sdp hS hε hE (E.toEuclideanLin (f x)) 0]

/-- **Ellipsoidal risk-aware barrier sufficient condition**: for `h(x) = -⟪x, E x⟫ + r` with
symmetric `E`, satisfying the QCQP inequality and linear epigraph constraint implies
`IsRiskCBFAdmissible f g S_w ε α (ellipsoidBarrier E r) x u`. -/
theorem isRiskCBFAdmissible_ellipsoid_of_qcqp {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n))
    (hqcqp : ⟪ellipsoidAugControl u v, (ellipsoidHBar g E x).toEuclideanLin
        (ellipsoidAugControl u v)⟫ +
      ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ +
      ellipsoidRBar f S_w ε α E r x ≤ 0)
    (hlin : ∀ k : Fin n ⊕ Fin n,
      (ellipsoidABar g E x *ᵥ (ellipsoidAugControl u v).ofLp) k ≤ 0) :
    IsRiskCBFAdmissible f g S_w ε α (ellipsoidBarrier E r) x u := by
  let x₀ : EuclideanSpace ℝ (Fin n) := f x + (g x).toEuclideanLin u
  let q₀ : EuclideanSpace ℝ (Fin n) := E.toEuclideanLin x₀
  let c₀ : ℝ := ⟪x₀, E.toEuclideanLin x₀⟫ - r
  have hloss : (fun w ↦ -ellipsoidBarrier E r (controlAffineStep f g x u w)) =
      fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫ + c₀ := by
    ext w
    rw [controlAffineStep_apply, ellipsoidBarrier_apply]
    have hstep : -(-⟪x₀ + w, E.toEuclideanLin (x₀ + w)⟫ + r) =
        ⟪x₀ + w, E.toEuclideanLin (x₀ + w)⟫ - r := by ring
    change -(-⟪x₀ + w, E.toEuclideanLin (x₀ + w)⟫ + r) = _
    rw [hstep, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_symm_toEuclideanLin hE x₀ w, real_inner_comm w (E.toEuclideanLin x₀)]
    dsimp [q₀, c₀]
    ring
  have hL : HasQuadGrowth (fun w ↦ -ellipsoidBarrier E r (controlAffineStep f g x u w)) := by
    rw [hloss]
    exact hasQuadGrowth_quadForm E q₀ c₀
  have hzero_rhs : (fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫ + c₀) =
      fun w ↦ (⟪w, E.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫ + 0) + c₀ := by
    ext w; ring
  rw [isRiskCBFAdmissible_iff_wcCVaR hS hε α hL, hloss, hzero_rhs, ellipsoidBarrier_apply,
    wcCVaR_add_const hS hε (hasQuadGrowth_quadForm E q₀ 0) c₀]
  let L₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪E.toEuclideanLin (f x), w⟫
  let q₂ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • (E * g x).toEuclideanLin u
  let L₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ⟪q₂, w⟫
  have hsplit : (fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫ + 0) = L₁ + L₂ := by
    ext w
    have hq₀ : q₀ = E.toEuclideanLin (f x) + (E * g x).toEuclideanLin u := by
      dsimp [q₀, x₀]
      rw [map_add, toEuclideanLin_mul_apply]
    simp only [L₁, L₂, q₂, Pi.add_apply, add_zero, hq₀, inner_add_left, inner_smul_left,
      conj_trivial]
    ring
  have hL₁ : HasQuadGrowth L₁ := by
    simpa only [L₁, add_zero] using hasQuadGrowth_quadForm E (E.toEuclideanLin (f x)) 0
  have hL₂ : HasQuadGrowth L₂ := hasQuadGrowth_inner q₂
  have hsub_le : wcCVaR 0 S_w ε (fun w ↦ ⟪w, E.toEuclideanLin w⟫ + 2 * ⟪q₀, w⟫ + 0) ≤
      wcCVaR 0 S_w ε L₁ + wcCVaR 0 S_w ε L₂ := by
    rw [hsplit]
    exact wcCVaR_add_le hS hε hL₁ hL₂
  have hL₂_le : wcCVaR 0 S_w ε L₂ ≤ 2 * ⟪vecWcCVaR 0 S_w ε id, v⟫ := by
    have hconst : L₂ = fun w ↦ 2 * ⟪(E * g x).toEuclideanLin u, w⟫ := by
      ext w; simp [L₂, q₂, inner_smul_left]
    rw [hconst, wcCVaR_const_mul_of_nonneg hS hε (hasQuadGrowth_inner _) (by norm_num)]
    have hbd := wcCVaR_inner_le_inner_vecAbs_vecWcCVaR hS hε ((E * g x).toEuclideanLin u)
    obtain ⟨hv_lo, hv_hi⟩ := (forall_ellipsoidABar_mulVec_nonpos_iff g E x u v).mp hlin
    rw [vecLe_iff] at hv_lo hv_hi
    have habs_le : ∀ i : Fin n, |((E * g x).toEuclideanLin u).ofLp i| ≤ v.ofLp i := fun i ↦ by
      have h1 := hv_lo i
      simp only [PiLp.neg_apply] at h1
      exact abs_le.mpr ⟨by linarith, hv_hi i⟩
    have hnn := (vecLe_iff.mp (vecWcCVaR_zero_id_nonneg hS hε))
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at hnn
    have hinner_le : ⟪vecAbs ((E * g x).toEuclideanLin u), vecWcCVaR 0 S_w ε id⟫ ≤
        ⟪vecWcCVaR 0 S_w ε id, v⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vecAbs_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (v.ofLp i) _]
      exact mul_le_mul_of_nonneg_left (habs_le i) (hnn i)
    linarith
  have hunpack := ellipsoidQCQPLhs_eq f g S_w ε α hE r x u v
  dsimp [c₀, x₀] at *
  linarith

/-- Positive-definite convenience wrapper for `isRiskCBFAdmissible_ellipsoid_of_qcqp`. -/
theorem isRiskCBFAdmissible_ellipsoid_of_qcqp_of_posDef {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosDef) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n))
    (hqcqp : ⟪ellipsoidAugControl u v, (ellipsoidHBar g E x).toEuclideanLin
        (ellipsoidAugControl u v)⟫ +
      ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ +
      ellipsoidRBar f S_w ε α E r x ≤ 0)
    (hlin : ∀ k : Fin n ⊕ Fin n,
      (ellipsoidABar g E x *ᵥ (ellipsoidAugControl u v).ofLp) k ≤ 0) :
    IsRiskCBFAdmissible f g S_w ε α (ellipsoidBarrier E r) x u :=
  isRiskCBFAdmissible_ellipsoid_of_qcqp hS hε α
    (Matrix.isHermitian_iff_isSymm.mp hE.isHermitian) r x u v hqcqp hlin

end Ellipsoid

end Papers.arxiv_2308_14265
