module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Papers.arxiv_2307_15489.DiscreteOperators

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Fenchel–Rockafellar Duality and Generic Nesterov Smoothing

Formalization of the dual feasible set, projections, Fenchel–Rockafellar duality
(`\label{pro:fenchel_dual}`), and generic Nesterov smoothing (`\label{rem:smoothing_parameter}`)
from Section 4.2.1 of Parzer, Kirisits, and Scherzer, *Uncertainty Quantification for Scale-Space
Blob Detection* (`arXiv:2307.15489v1`).

## Main declarations

* `Papers.«arxiv-2307.15489».unitBallFieldSet`,
  `Papers.«arxiv-2307.15489».projUnitBallField`,
  `Papers.«arxiv-2307.15489».isConvexProj_unitBallFieldSet`,
  `Papers.«arxiv-2307.15489».lipschitzWith_one_projUnitBallField`,
  `Papers.«arxiv-2307.15489».tubeProj`,
  `Papers.«arxiv-2307.15489».isConvexProj_discreteTube`.
* `Papers.«arxiv-2307.15489».phiTube`, `Papers.«arxiv-2307.15489».psiNormSum`,
  `Papers.«arxiv-2307.15489».inner_le_sum_norm_of_mem_unitBallFieldSet`,
  `Papers.«arxiv-2307.15489».fenchelConjugate_phiTube_eq_sSup`,
  `Papers.«arxiv-2307.15489».fenchelConjugate_phiTube_eq_sum_max`,
  `Papers.«arxiv-2307.15489».fenchelConjugate_psiNormSum_eq_erealIndicator`,
  `Papers.«arxiv-2307.15489».strong_duality_discreteTube_psiNormSum`,
  `Papers.«arxiv-2307.15489».tvUlogDualObj`,
  `Papers.«arxiv-2307.15489».weak_duality_tvUlog`,
  `Papers.«arxiv-2307.15489».strong_duality_tvUlog`,
  `Papers.«arxiv-2307.15489».sInf_tvUlogObj_eq_sSup_tvUlogDualObj`,
  `Papers.«arxiv-2307.15489».strong_duality_tvUlogOp`.
* `Papers.«arxiv-2307.15489».nesterovMaxObj`,
  `Papers.«arxiv-2307.15489».nesterovSmoothObj`,
  `Papers.«arxiv-2307.15489».nesterovSmoothObj_le_and_le_add`,
  `Papers.«arxiv-2307.15489».nesterovSmoothObj_eq_of_isConvexProj`,
  `Papers.«arxiv-2307.15489».isGreatest_nesterovSmoothObj_of_isConvexProj`,
  `Papers.«arxiv-2307.15489».convexOn_nesterovSmoothObj`,
  `Papers.«arxiv-2307.15489».hasFDerivAt_nesterovSmoothObj`,
  `Papers.«arxiv-2307.15489».hasLipschitzGrad_nesterovSmoothObj`.

## Source correspondence

`ParKirSch23_preprint.tex` (`arXiv:2307.15489v1`):
`\eqref{eq:phi}`–`\eqref{eq:conjugate2}`, `\label{pro:fenchel_dual}` (`\eqref{eq:tv_ulog_dual}`),
`\eqref{eq:generic_problem}`–`\eqref{eq:nesterov_smoothing}`, and
`\label{rem:smoothing_parameter}` (`\eqref{eq:nesterov_bound}`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15489

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Product Unit-Ball Dual Feasible Set `S` & Metric Projections -/

section FeasibleSetAndProjections

/-- Product unit-ball dual feasible set `S = {v | ∀ p, ‖v p‖ ≤ 1}` in
`PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))`. -/
def unitBallFieldSet (κ : Type*) : Set (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :=
  {v | ∀ p, ‖v p‖ ≤ 1}

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».unitBallFieldSet`. -/
theorem unitBallFieldSet_def (κ : Type*) : unitBallFieldSet κ = {v | ∀ p, ‖v p‖ ≤ 1} := rfl

@[simp, grind =]
theorem mem_unitBallFieldSet_iff {κ : Type*} {v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))} :
    v ∈ unitBallFieldSet κ ↔ ∀ p, ‖v p‖ ≤ 1 := Iff.rfl

/-- `0` lies in `unitBallFieldSet κ`. -/
theorem zero_mem_unitBallFieldSet (κ : Type*) :
    (0 : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) ∈ unitBallFieldSet κ := fun _ ↦ by simp

/-- `unitBallFieldSet κ` is nonempty. -/
theorem nonempty_unitBallFieldSet (κ : Type*) : (unitBallFieldSet κ).Nonempty :=
  ⟨0, zero_mem_unitBallFieldSet κ⟩

/-- `unitBallFieldSet κ` is convex. -/
theorem convex_unitBallFieldSet (κ : Type*) : Convex ℝ (unitBallFieldSet κ) := by
  intro u hu v hv a b ha hb hab p; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  calc ‖a • u p + b • v p‖ ≤ ‖a • u p‖ + ‖b • v p‖ := norm_add_le _ _
    _ = a * ‖u p‖ + b * ‖v p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hu p) ha) (mul_le_mul_of_nonneg_left (hv p) hb)
    _ = 1 := by linarith

/-- `unitBallFieldSet κ` is closed. -/
theorem isClosed_unitBallFieldSet (κ : Type*) : IsClosed (unitBallFieldSet κ) := by
  rw [show unitBallFieldSet κ = ⋂ p : κ, (fun v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) ↦
      v p) ⁻¹' Metric.closedBall 0 1 from by
    ext v; simp [mem_unitBallFieldSet_iff, Metric.mem_closedBall, dist_zero_right]]
  exact isClosed_iInter fun p ↦ Metric.isClosed_closedBall.preimage (PiLp.continuous_apply 2 _ p)

/-- `unitBallFieldSet κ` is compact. -/
theorem isCompact_unitBallFieldSet (κ : Type*) : IsCompact (unitBallFieldSet κ) := by
  rw [show unitBallFieldSet κ = (PiLp.homeomorph 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))).symm ''
      (Set.univ.pi fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) from by
    ext v; simp only [mem_unitBallFieldSet_iff, mem_image, Set.mem_pi, mem_univ, forall_const,
      Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hv ↦ ⟨WithLp.ofLp v, hv, rfl⟩, fun ⟨f, hf, h⟩ p ↦ h ▸ hf p⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).image
    (PiLp.homeomorph 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))).symm.continuous

/-- Sitewise Euclidean projection onto `unitBallFieldSet κ` via `TauCeti.projClosedBall 0 1`. -/
noncomputable def projUnitBallField {κ : Type*}
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 fun p ↦ TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (v p)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».projUnitBallField`. -/
theorem projUnitBallField_def {κ : Type*} (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    projUnitBallField v =
      WithLp.toLp 2 fun p ↦ TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (v p) := rfl

@[simp, grind =]
theorem projUnitBallField_apply {κ : Type*} (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (p : κ) :
    projUnitBallField v p = TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 (v p) := rfl

/-- Explicit piecewise formula for `Papers.«arxiv-2307.15489».projUnitBallField`. -/
theorem projUnitBallField_apply_eq_ite {κ : Type*}
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) (p : κ) :
    projUnitBallField v p = if ‖v p‖ ≤ 1 then v p else ‖v p‖⁻¹ • v p := by
  rw [projUnitBallField_apply, TauCeti.projClosedBall_def]; simp only [sub_zero, one_div, zero_add]

/-- `projUnitBallField v` always belongs to `unitBallFieldSet κ`. -/
theorem projUnitBallField_mem {κ : Type*} (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    projUnitBallField v ∈ unitBallFieldSet κ := fun p ↦ by
  have h := TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin 3)))
    zero_le_one (v p); rw [sub_zero] at h; exact h

/-- `projUnitBallField` fixes every point of `unitBallFieldSet κ`. -/
theorem projUnitBallField_eq_self {κ : Type*}
    {v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))} (hv : v ∈ unitBallFieldSet κ) :
    projUnitBallField v = v := by
  ext p : 1; rw [projUnitBallField_apply]
  exact TauCeti.projClosedBall_of_norm_sub_le (c := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)
    (by rw [sub_zero]; exact hv p)

/-- `projUnitBallField` is the convex metric projection onto `unitBallFieldSet κ`. -/
theorem isConvexProj_unitBallFieldSet (κ : Type*) [Fintype κ] :
    TauCeti.IsConvexProj (unitBallFieldSet κ) projUnitBallField := fun v ↦ by
  refine ⟨projUnitBallField_mem v, fun y hy ↦ ?_⟩; rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun p _ ↦ ?_; simp only [PiLp.sub_apply, projUnitBallField_apply]
  exact TauCeti.inner_sub_projClosedBall_nonpos 0 1 (v p)
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy p))

/-- `projUnitBallField` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_projUnitBallField (κ : Type*) [Fintype κ] :
    LipschitzWith 1 (projUnitBallField (κ := κ)) := (isConvexProj_unitBallFieldSet κ).lipschitzWith

/-- Coordinatewise Euclidean metric projection onto `discreteTube uLow uUpp`, constructed via
`BoxProjection.extendedEuclideanBoxProj`. -/
def tubeProj {ι : Type*} (uLow uUpp : ι → ℝ) : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  BoxProjection.extendedEuclideanBoxProj (fun i ↦ (uLow i : EReal)) (fun i ↦ (uUpp i : EReal))

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».tubeProj`. -/
theorem tubeProj_def {ι : Type*} (uLow uUpp : ι → ℝ) :
    tubeProj uLow uUpp = BoxProjection.extendedEuclideanBoxProj
      (fun i ↦ (uLow i : EReal)) (fun i ↦ (uUpp i : EReal)) := rfl

@[simp, grind =]
theorem tubeProj_apply {ι : Type*} (uLow uUpp : ι → ℝ) (u : EuclideanSpace ℝ ι) (i : ι) :
    tubeProj uLow uUpp u i = max (min (u i) (uUpp i)) (uLow i) := by
  rw [tubeProj_def, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_coe_coe]

private lemma discreteTube_eq_extendedBox {ι : Type*} (uLow uUpp : ι → ℝ) :
    discreteTube uLow uUpp =
      BoxProjection.extendedBox (fun i ↦ (uLow i : EReal)) (fun i ↦ (uUpp i : EReal)) := by
  ext u; simp [mem_discreteTube_iff, BoxProjection.mem_extendedBox_iff, mem_Icc]

private lemma isExtendedBox_coe_of_le {ι : Type*} {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) :
    BoxProjection.IsExtendedBox (fun i ↦ (uLow i : EReal)) (fun i ↦ (uUpp i : EReal)) :=
  fun i ↦ ⟨EReal.coe_le_coe_iff.mpr (h i), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Whenever `∀ i, uLow i ≤ uUpp i`, `tubeProj uLow uUpp u` belongs to `discreteTube uLow uUpp`. -/
theorem tubeProj_mem {ι : Type*} {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    (u : EuclideanSpace ℝ ι) : tubeProj uLow uUpp u ∈ discreteTube uLow uUpp := by
  rw [discreteTube_eq_extendedBox, tubeProj_def]
  exact BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_coe_of_le h) u

/-- `tubeProj uLow uUpp` fixes every point of `discreteTube uLow uUpp`. -/
theorem tubeProj_eq_self {ι : Type*} {uLow uUpp : ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hu : u ∈ discreteTube uLow uUpp) : tubeProj uLow uUpp u = u := by
  rw [discreteTube_eq_extendedBox] at hu; rw [tubeProj_def]
  exact BoxProjection.extendedEuclideanBoxProj_eq_self hu

/-- Whenever `∀ i, uLow i ≤ uUpp i`, `tubeProj uLow uUpp` is the convex metric projection onto
`discreteTube uLow uUpp`. -/
theorem isConvexProj_discreteTube {ι : Type*} [Fintype ι] {uLow uUpp : ι → ℝ}
    (h : ∀ i, uLow i ≤ uUpp i) :
    TauCeti.IsConvexProj (discreteTube uLow uUpp) (tubeProj uLow uUpp) := fun u ↦ by
  have hvi := BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj
    (isExtendedBox_coe_of_le h) u
  rw [← discreteTube_eq_extendedBox] at hvi; refine ⟨hvi.1, fun y hy ↦ ?_⟩
  have hge := hvi.2 y hy; dsimp only at hge; rw [← tubeProj_def] at hge
  rwa [show u - tubeProj uLow uUpp u = -(tubeProj uLow uUpp u - u) by abel,
    inner_neg_left, neg_nonpos]

/-- `tubeProj uLow uUpp` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_tubeProj {ι : Type*} [Fintype ι] (uLow uUpp : ι → ℝ) :
    LipschitzWith 1 (tubeProj uLow uUpp) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _

end FeasibleSetAndProjections

/-! ### 2. Extended-Real Fenchel Conjugates & Proposition 1 (`pro:fenchel_dual`) -/

section FenchelDualTVULoG

/-- Extended-real indicator `φ = χ_{[uLow, uUpp]}` of `discreteTube uLow uUpp`. -/
noncomputable def phiTube {ι : Type*} (uLow uUpp : ι → ℝ) : EuclideanSpace ℝ ι → EReal :=
  TauCeti.erealIndicator (discreteTube uLow uUpp)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».phiTube`. -/
theorem phiTube_def {ι : Type*} (uLow uUpp : ι → ℝ) :
    phiTube uLow uUpp = TauCeti.erealIndicator (discreteTube uLow uUpp) := rfl

/-- `phiTube uLow uUpp` is proper whenever `∀ i, uLow i ≤ uUpp i`. -/
theorem isProper_phiTube {ι : Type*} {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) :
    TauCeti.IsProper (phiTube uLow uUpp) :=
  TauCeti.isProper_erealIndicator_iff.mpr (nonempty_discreteTube_iff.mpr h)

/-- `phiTube uLow uUpp` has convex real epigraph. -/
theorem convex_epigraph_phiTube {ι : Type*} (uLow uUpp : ι → ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | phiTube uLow uUpp p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_discreteTube uLow uUpp)

/-- `phiTube uLow uUpp` is lower semicontinuous. -/
theorem lowerSemicontinuous_phiTube {ι : Type*} (uLow uUpp : ι → ℝ) :
    LowerSemicontinuous (phiTube uLow uUpp) :=
  TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr (isClosed_discreteTube uLow uUpp)

/-- Extended-real isotropic gradient norm sum `ψ(v) = ∑ p, ‖v p‖`. -/
noncomputable def psiNormSum {κ : Type*} [Fintype κ]
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) : EReal :=
  ((∑ p : κ, ‖v p‖ : ℝ) : EReal)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».psiNormSum`. -/
theorem psiNormSum_def {κ : Type*} [Fintype κ] (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    psiNormSum v = ((∑ p : κ, ‖v p‖ : ℝ) : EReal) := rfl

/-- Identification `psiNormSum v = (discreteNormTV v : EReal)`. -/
theorem psiNormSum_eq_discreteNormTV {κ : Type*} [Fintype κ]
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    psiNormSum v = ((discreteNormTV v : ℝ) : EReal) := by rw [psiNormSum_def, discreteNormTV_def]

/-- `psiNormSum` is proper on `PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))`. -/
theorem isProper_psiNormSum (κ : Type*) [Fintype κ] : TauCeti.IsProper (psiNormSum (κ := κ)) :=
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma convexOn_sum_norm_comp {κ : Type*} [Fintype κ] {H F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : H →L[ℝ] PiLp 2 (fun _ : κ ↦ F)) :
    ConvexOn ℝ Set.univ (fun u : H ↦ ∑ p : κ, ‖(D u) p‖) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  calc ‖a • (D u) p + b • (D v) p‖ ≤ ‖a • (D u) p‖ + ‖b • (D v) p‖ := norm_add_le _ _
    _ = a * ‖(D u) p‖ + b * ‖(D v) p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- `psiNormSum` has convex real epigraph. -/
theorem convex_epigraph_psiNormSum (κ : Type*) [Fintype κ] :
    Convex ℝ {p : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) × ℝ | psiNormSum p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, psiNormSum_def, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hsum := (convexOn_sum_norm_comp (ContinuousLinearMap.id ℝ
    (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))))).2
    (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [ContinuousLinearMap.id_apply, smul_eq_mul] at hsum
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

private lemma continuous_normSum (κ : Type*) [Fintype κ] :
    Continuous (fun v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) ↦ ∑ p : κ, ‖v p‖) := by
  fun_prop

/-- `psiNormSum` is lower semicontinuous. -/
theorem lowerSemicontinuous_psiNormSum (κ : Type*) [Fintype κ] :
    LowerSemicontinuous (psiNormSum (κ := κ)) :=
  (continuous_coe_real_ereal.comp (continuous_normSum κ)).lowerSemicontinuous

/-- Cauchy–Schwarz pointwise dual-field bound: for `v ∈ unitBallFieldSet κ`,
`⟪v, u⟫ ≤ ∑ p : κ, ‖u p‖`. -/
theorem inner_le_sum_norm_of_mem_unitBallFieldSet {κ : Type*} [Fintype κ]
    {u v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))} (hv : v ∈ unitBallFieldSet κ) :
    ⟪v, u⟫ ≤ ∑ p : κ, ‖u p‖ := by
  rw [PiLp.inner_apply]; refine Finset.sum_le_sum fun p _ ↦ ?_
  calc ⟪v p, u p⟫ ≤ ‖v p‖ * ‖u p‖ := real_inner_le_norm (v p) (u p)
    _ ≤ 1 * ‖u p‖ := mul_le_mul_of_nonneg_right (hv p) (norm_nonneg _)
    _ = ‖u p‖ := one_mul _

private lemma isGreatest_inner_discreteTube {ι : Type*} [Fintype ι] {uLow uUpp : ι → ℝ}
    (h : ∀ i, uLow i ≤ uUpp i) (q : EuclideanSpace ℝ ι) :
    IsGreatest ((fun w ↦ ⟪w, q⟫) '' discreteTube uLow uUpp)
      (∑ i : ι, max (uLow i * q i) (uUpp i * q i)) := by
  let wStar : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if 0 ≤ q i then uUpp i else uLow i
  refine ⟨⟨wStar, fun i ↦ by by_cases hq : 0 ≤ q i <;> simp [wStar, hq, h i], ?_⟩, ?_⟩
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hq : 0 ≤ q i
    · simp [wStar, hq, mul_comm, max_eq_right (mul_le_mul_of_nonneg_right (h i) hq)]
    · simp [wStar, hq, mul_comm, max_eq_left (mul_le_mul_of_nonpos_right (h i) (not_le.mp hq).le)]
  · rintro _ ⟨w, hw, rfl⟩; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_le_sum fun i _ ↦ ?_; by_cases hq : 0 ≤ q i
    · calc q i * w i = w i * q i := mul_comm _ _
        _ ≤ uUpp i * q i := mul_le_mul_of_nonneg_right (hw i).2 hq
        _ ≤ max (uLow i * q i) (uUpp i * q i) := le_max_right _ _
    · calc q i * w i = w i * q i := mul_comm _ _
        _ ≤ uLow i * q i := mul_le_mul_of_nonpos_right (hw i).1 (not_le.mp hq).le
        _ ≤ max (uLow i * q i) (uUpp i * q i) := le_max_left _ _

/-- Explicit coordinate formula for `sSup ((fun w ↦ ⟪w, q⟫) '' discreteTube uLow uUpp)` when
`∀ i, uLow i ≤ uUpp i`. -/
theorem sSup_inner_discreteTube_eq_sum_max {ι : Type*} [Fintype ι] {uLow uUpp : ι → ℝ}
    (h : ∀ i, uLow i ≤ uUpp i) (q : EuclideanSpace ℝ ι) :
    sSup ((fun w ↦ ⟪w, q⟫) '' discreteTube uLow uUpp) =
      ∑ i : ι, max (uLow i * q i) (uUpp i * q i) := (isGreatest_inner_discreteTube h q).csSup_eq

/-- Fenchel conjugate of `phiTube uLow uUpp` expressed as the support function supremum over
`discreteTube uLow uUpp` when `∀ i, uLow i ≤ uUpp i`. -/
theorem fenchelConjugate_phiTube_eq_sSup {ι : Type*} [Fintype ι] {uLow uUpp : ι → ℝ}
    (h : ∀ i, uLow i ≤ uUpp i) (q : EuclideanSpace ℝ ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiTube uLow uUpp) q =
      ((sSup ((fun w ↦ ⟪w, q⟫) '' discreteTube uLow uUpp) : ℝ) : EReal) := by
  obtain ⟨⟨w₀, hw₀, hw₀_eq⟩, hmax⟩ := isGreatest_inner_discreteTube h q
  dsimp only at hw₀_eq; rw [(isGreatest_inner_discreteTube h q).csSup_eq]
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun w ↦ ?_) ?_
  · rw [phiTube_def]; by_cases hw : w ∈ discreteTube uLow uUpp
    · rw [TauCeti.erealIndicator_of_mem hw, sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff]
      exact hmax ⟨w, hw, rfl⟩
    · rw [TauCeti.erealIndicator_of_notMem hw, EReal.sub_top]; exact bot_le
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (phiTube uLow uUpp) w₀ q
    rwa [phiTube_def, TauCeti.erealIndicator_of_mem hw₀, sub_zero, innerₗ_apply_apply,
      hw₀_eq] at hsub

/-- Explicit coordinate formula for the Fenchel conjugate of `phiTube uLow uUpp` when
`∀ i, uLow i ≤ uUpp i`. -/
theorem fenchelConjugate_phiTube_eq_sum_max {ι : Type*} [Fintype ι] {uLow uUpp : ι → ℝ}
    (h : ∀ i, uLow i ≤ uUpp i) (q : EuclideanSpace ℝ ι) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiTube uLow uUpp) q =
      ((∑ i : ι, max (uLow i * q i) (uUpp i * q i) : ℝ) : EReal) := by
  rw [fenchelConjugate_phiTube_eq_sSup h q, sSup_inner_discreteTube_eq_sum_max h q]

/-- Fenchel conjugate of `psiNormSum` is the indicator `erealIndicator (unitBallFieldSet κ)`. -/
theorem fenchelConjugate_psiNormSum_eq_erealIndicator {κ : Type*} [Fintype κ]
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    TauCeti.fenchelConjugate (innerₗ (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))))
        (psiNormSum (κ := κ)) v = TauCeti.erealIndicator (unitBallFieldSet κ) v := by
  classical
  by_cases hv : v ∈ unitBallFieldSet κ
  · rw [TauCeti.erealIndicator_of_mem hv]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun u ↦ ?_) ?_
    · rw [psiNormSum_def, innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero,
        EReal.coe_le_coe_iff, real_inner_comm]
      exact sub_nonpos.mpr (inner_le_sum_norm_of_mem_unitBallFieldSet hv)
    · simpa [psiNormSum_def] using TauCeti.sub_le_fenchelConjugate
        (innerₗ (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))) (psiNormSum (κ := κ)) 0 v
  · rw [TauCeti.erealIndicator_of_notMem hv, mem_unitBallFieldSet_iff] at *
    push Not at hv; obtain ⟨p₀, hp₀⟩ := hv
    have hpos : 0 < ‖v p₀‖ * (‖v p₀‖ - 1) := mul_pos (zero_lt_one.trans hp₀) (sub_pos.mpr hp₀)
    refine eq_top_iff.mpr ?_; by_contra hlt; push Not at hlt
    have hne_bot := TauCeti.fenchelConjugate_ne_bot
      (innerₗ (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))) (f := psiNormSum (κ := κ))
      (x := 0) (EReal.coe_ne_top _) v
    set M : ℝ := (TauCeti.fenchelConjugate
      (innerₗ (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))) (psiNormSum (κ := κ)) v).toReal
    set t : ℝ := (max M 0 + 1) / (‖v p₀‖ * (‖v p₀‖ - 1))
    have ht_pos : 0 < t := div_pos (by positivity) hpos
    let u : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) :=
      WithLp.toLp 2 fun p ↦ if p = p₀ then t • v p₀ else 0
    have hsub := TauCeti.sub_le_fenchelConjugate
      (innerₗ (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))) (psiNormSum (κ := κ)) u v
    rw [← EReal.coe_toReal hlt.ne hne_bot, innerₗ_apply_apply, psiNormSum_def, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hsub
    have hu_inner : ⟪u, v⟫ = t * ‖v p₀‖ ^ 2 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single p₀]
      · simp [u, real_inner_smul_left]
      · exact fun p _ hp ↦ by simp [u, hp]
      · exact fun hp ↦ absurd (Finset.mem_univ p₀) hp
    have hu_norm : ∑ p : κ, ‖u p‖ = t * ‖v p₀‖ := by
      rw [Finset.sum_eq_single p₀]
      · simp [u, norm_smul, Real.norm_of_nonneg ht_pos.le]
      · exact fun p _ hp ↦ by simp [u, hp]
      · exact fun hp ↦ absurd (Finset.mem_univ p₀) hp
    have hval : ⟪u, v⟫ - ∑ p : κ, ‖u p‖ = max M 0 + 1 := by
      rw [hu_inner, hu_norm]
      calc t * ‖v p₀‖ ^ 2 - t * ‖v p₀‖ = t * (‖v p₀‖ * (‖v p₀‖ - 1)) := by ring
        _ = max M 0 + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith [le_max_left M 0]

/-- Generic strong Fenchel–Rockafellar duality for `f + psiNormSum ∘ A` over
`discreteTube uLow uUpp` when `∀ i, uLow i ≤ uUpp i`. -/
theorem strong_duality_discreteTube_psiNormSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    {f : EuclideanSpace ℝ ι → EReal}
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ p.2})
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_top : ∀ u ∈ discreteTube uLow uUpp, f u ≠ ⊤)
    (hf_out : ∀ u ∉ discreteTube uLow uUpp, f u = ⊤) {primalObj : EuclideanSpace ℝ ι → ℝ}
    (hobj_eq : ∀ u ∈ discreteTube uLow uUpp,
      f u + psiNormSum (A u) = ((primalObj u : ℝ) : EReal))
    {uMin : EuclideanSpace ℝ ι} (huMin : uMin ∈ discreteTube uLow uUpp)
    (hmin_u : IsMinOn primalObj (discreteTube uLow uUpp) uMin)
    {dualNeg : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)) → ℝ}
    (hf_conj : ∀ v, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) f
      (-ContinuousLinearMap.adjoint A v) = ((dualNeg v : ℝ) : EReal)) :
    ∃ vBar ∈ unitBallFieldSet κ, -dualNeg vBar = sInf (primalObj '' discreteTube uLow uUpp) ∧
      IsGreatest ((fun v ↦ -dualNeg v) '' unitBallFieldSet κ)
        (sInf (primalObj '' discreteTube uLow uUpp)) := by
  have hleast : IsLeast (primalObj '' discreteTube uLow uUpp) (primalObj uMin) :=
    ⟨⟨uMin, huMin, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hmin_u hu⟩
  have hprimal_iInf : (⨅ u : EuclideanSpace ℝ ι, (f u + psiNormSum (A u))) =
      ((sInf (primalObj '' discreteTube uLow uUpp) : ℝ) : EReal) := by
    rw [hleast.csInf_eq]; refine le_antisymm
      ((iInf_le (fun u ↦ f u + psiNormSum (A u)) uMin).trans_eq (hobj_eq uMin huMin))
      (le_iInf fun u ↦ ?_)
    by_cases hu : u ∈ discreteTube uLow uUpp
    · rw [hobj_eq u hu, EReal.coe_le_coe_iff]; exact hmin_u hu
    · rw [hf_out u hu, EReal.top_add_of_ne_bot ((isProper_psiNormSum κ).ne_bot _)]; exact le_top
  obtain ⟨x₀, hx₀⟩ := nonempty_discreteTube_iff.mpr h
  have hqual : ∃ x₀ : EuclideanSpace ℝ ι, f x₀ ≠ ⊤ ∧ psiNormSum (A x₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (A x₀), psiNormSum w ≤ (M : EReal) := by
    refine ⟨x₀, hf_top x₀ hx₀, EReal.coe_ne_top _, (∑ p : κ, ‖(A x₀) p‖) + 1, ?_⟩
    filter_upwards [((continuous_normSum κ).continuousAt.eventually
      (isOpen_Iio.mem_nhds (lt_add_one (∑ p : κ, ‖(A x₀) p‖))))] with w hw
    rw [psiNormSum_def, EReal.coe_le_coe_iff]; exact hw.le
  obtain ⟨_, ⟨y, -, hy_g, hgap⟩, hgreat⟩ := TauCeti.fenchel_rockafellar_duality_innerₗ A hf_conv
    (convex_epigraph_psiNormSum κ) hf_bot (isProper_psiNormSum κ).ne_bot hqual
    (by rw [hprimal_iInf]; exact EReal.coe_ne_bot _)
  have hy_mem : -y ∈ unitBallFieldSet κ := by
    rw [fenchelConjugate_psiNormSum_eq_erealIndicator] at hy_g
    exact not_not.mp (TauCeti.erealIndicator_eq_top_iff.not.mp hy_g)
  have hdual_coe : ∀ v ∈ unitBallFieldSet κ,
      -TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) f
          (ContinuousLinearMap.adjoint A (-v)) -
        TauCeti.fenchelConjugate (innerₗ (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))))
          (psiNormSum (κ := κ)) (-(-v)) = ((-dualNeg v : ℝ) : EReal) := fun v hv ↦ by
    rw [map_neg, hf_conj v, neg_neg, fenchelConjugate_psiNormSum_eq_erealIndicator,
      TauCeti.erealIndicator_of_mem hv, sub_zero, EReal.coe_neg]
  have hval : -dualNeg (-y) = sInf (primalObj '' discreteTube uLow uUpp) := by
    have hdy := hdual_coe (-y) hy_mem; rw [neg_neg] at hdy
    rw [hprimal_iInf, hdy, EReal.coe_eq_coe_iff] at hgap; exact hgap.symm
  refine ⟨-y, hy_mem, hval, ⟨-y, hy_mem, hval⟩, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  have hle := hgreat.2 ⟨-v, ⟨by rw [map_neg, hf_conj v]; exact EReal.coe_ne_top _, by
    rw [neg_neg, fenchelConjugate_psiNormSum_eq_erealIndicator, TauCeti.erealIndicator_of_mem hv]
    exact EReal.zero_ne_top⟩, rfl⟩
  dsimp only at hle; rw [hprimal_iInf, hdual_coe v hv, EReal.coe_le_coe_iff] at hle; exact hle

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))

/-- Dual objective `v ↦ sInf ((fun w ↦ ⟪A† v, w⟫) '' discreteTube uLow uUpp)` of the TV-ULoG
problem. -/
noncomputable def tvUlogDualObj (uLow uUpp : ι → ℝ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) : ℝ :=
  sInf ((fun w ↦ ⟪ContinuousLinearMap.adjoint A v, w⟫) '' discreteTube uLow uUpp)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».tvUlogDualObj`. -/
theorem tvUlogDualObj_def (uLow uUpp : ι → ℝ)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    tvUlogDualObj A uLow uUpp v =
      sInf ((fun w ↦ ⟪ContinuousLinearMap.adjoint A v, w⟫) '' discreteTube uLow uUpp) := rfl

/-- Connection `tvUlogDualObj A uLow uUpp v = - ((phiTube uLow uUpp)⋆ (-A† v)).toReal` when
`∀ i, uLow i ≤ uUpp i`. -/
theorem tvUlogDualObj_eq_neg_toReal_fenchelConjugate {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    tvUlogDualObj A uLow uUpp v =
      -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiTube uLow uUpp)
        (-ContinuousLinearMap.adjoint A v)).toReal := by
  rw [fenchelConjugate_phiTube_eq_sSup h, EReal.toReal_coe]
  obtain ⟨⟨w₀, hw₀, hw₀_eq⟩, hmax⟩ :=
    isGreatest_inner_discreteTube h (-ContinuousLinearMap.adjoint A v)
  have hgreat : IsGreatest ((fun w ↦ ⟪w, -ContinuousLinearMap.adjoint A v⟫) ''
      discreteTube uLow uUpp) ⟪w₀, -ContinuousLinearMap.adjoint A v⟫ :=
    ⟨⟨w₀, hw₀, rfl⟩, fun y hy ↦ (hmax hy).trans_eq hw₀_eq.symm⟩
  have hleast : IsLeast ((fun w ↦ ⟪ContinuousLinearMap.adjoint A v, w⟫) ''
      discreteTube uLow uUpp) (-⟪w₀, -ContinuousLinearMap.adjoint A v⟫) := by
    refine ⟨⟨w₀, hw₀, by simp only [inner_neg_right, neg_neg, real_inner_comm]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩; have hle := hgreat.2 ⟨w, hw, rfl⟩; dsimp only at hle ⊢
    simp only [inner_neg_right, real_inner_comm] at hle ⊢; linarith
  rw [tvUlogDualObj_def, hleast.csInf_eq, hgreat.csSup_eq]

/-- Explicit coordinate formula `tvUlogDualObj A uLow uUpp v = ∑ i, min (uLow i * (A† v) i)
(uUpp i * (A† v) i)` when `∀ i, uLow i ≤ uUpp i`. -/
theorem tvUlogDualObj_eq_sum_min {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i)
    (v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    tvUlogDualObj A uLow uUpp v =
      ∑ i : ι, min (uLow i * (ContinuousLinearMap.adjoint A v) i)
        (uUpp i * (ContinuousLinearMap.adjoint A v) i) := by
  rw [tvUlogDualObj_eq_neg_toReal_fenchelConjugate A h v,
    fenchelConjugate_phiTube_eq_sum_max h, EReal.toReal_coe, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [PiLp.neg_apply]
  rcases le_total (uLow i * (ContinuousLinearMap.adjoint A v) i)
      (uUpp i * (ContinuousLinearMap.adjoint A v) i) with hle | hle
  · rw [min_eq_left hle, mul_neg, mul_neg, max_eq_left (neg_le_neg hle), neg_neg]
  · rw [min_eq_right hle, mul_neg, mul_neg, max_eq_right (neg_le_neg hle), neg_neg]

/-- Pointwise weak duality: for any `v ∈ unitBallFieldSet κ` and `u ∈ discreteTube uLow uUpp`,
`tvUlogDualObj A uLow uUpp v ≤ tvUlogObj A u`. -/
theorem weak_duality_tvUlog {uLow uUpp : ι → ℝ} {u : EuclideanSpace ℝ ι}
    (hu : u ∈ discreteTube uLow uUpp) {v : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))}
    (hv : v ∈ unitBallFieldSet κ) : tvUlogDualObj A uLow uUpp v ≤ tvUlogObj A u := by
  have hle : tvUlogDualObj A uLow uUpp v ≤ ⟪ContinuousLinearMap.adjoint A v, u⟫ := by
    rw [tvUlogDualObj_def]; exact csInf_le ((isCompact_discreteTube uLow uUpp).image
      (continuous_const.inner continuous_id)).bddBelow ⟨u, hu, rfl⟩
  have hcs : ⟪ContinuousLinearMap.adjoint A v, u⟫ ≤ tvUlogObj A u := by
    rw [ContinuousLinearMap.adjoint_inner_left, tvUlogObj_def]
    exact inner_le_sum_norm_of_mem_unitBallFieldSet hv
  exact hle.trans hcs

/-- Strong Fenchel–Rockafellar duality and dual attainment: whenever `∀ i, uLow i ≤ uUpp i`, the
primal infimum over `discreteTube uLow uUpp` is attained in `unitBallFieldSet κ` by
`tvUlogDualObj A uLow uUpp`. -/
theorem strong_duality_tvUlog {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) :
    ∃ vBar ∈ unitBallFieldSet κ,
      IsGreatest (tvUlogDualObj A uLow uUpp '' unitBallFieldSet κ)
        (sInf (tvUlogObj A '' discreteTube uLow uUpp)) := by
  obtain ⟨uBar, huBar_mem, huBar_min⟩ := exists_isTVULoGMinimizer A h
  have hf_conj : ∀ v, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) (phiTube uLow uUpp)
      (-ContinuousLinearMap.adjoint A v) = ((-tvUlogDualObj A uLow uUpp v : ℝ) : EReal) :=
    fun v ↦ by
      rw [tvUlogDualObj_eq_neg_toReal_fenchelConjugate A h v, neg_neg, EReal.coe_toReal]
      · rw [fenchelConjugate_phiTube_eq_sSup h]; exact EReal.coe_ne_top _
      · exact (isProper_phiTube h).fenchelConjugate_ne_bot _ _
  obtain ⟨vBar, hvBar, -, hgreat⟩ :=
    strong_duality_discreteTube_psiNormSum A h (convex_epigraph_phiTube uLow uUpp)
      (isProper_phiTube h).ne_bot
      (fun u hu ↦ by rw [phiTube_def, TauCeti.erealIndicator_of_mem hu]; exact EReal.zero_ne_top)
      (fun u hu ↦ by rw [phiTube_def, TauCeti.erealIndicator_of_notMem hu])
      (fun u hu ↦ by simp [phiTube_def, hu, psiNormSum_def, tvUlogObj_def])
      huBar_mem (fun u hu ↦ huBar_min u hu) hf_conj
  exact ⟨vBar, hvBar, by simpa only [neg_neg] using hgreat⟩

/-- Primal–dual optimal value equality: when `∀ i, uLow i ≤ uUpp i`,
`sInf (tvUlogObj A '' discreteTube uLow uUpp) = sSup (tvUlogDualObj A uLow uUpp '' S)`. -/
theorem sInf_tvUlogObj_eq_sSup_tvUlogDualObj {uLow uUpp : ι → ℝ} (h : ∀ i, uLow i ≤ uUpp i) :
    sInf (tvUlogObj A '' discreteTube uLow uUpp) =
      sSup (tvUlogDualObj A uLow uUpp '' unitBallFieldSet κ) :=
  (strong_duality_tvUlog A h).choose_spec.2.csSup_eq.symm

end

/-- Strong Fenchel–Rockafellar duality and optimal value equality specialized to the discrete
TV-ULoG operator `tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂` on `ImageSpace N₁ N₂ K`. -/
theorem strong_duality_tvUlogOp (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ b h₁ h₂ : ℝ)
    {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ} (h : ∀ p, uLow p ≤ uUpp p) :
    ∃ vBar ∈ unitBallFieldSet (DiscreteGrid N₁ N₂ K),
      IsGreatest (tvUlogDualObj (tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂) uLow uUpp ''
          unitBallFieldSet (DiscreteGrid N₁ N₂ K))
        (sInf (tvUlogObj (tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂) '' discreteTube uLow uUpp)) ∧
      sInf (tvUlogObj (tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂) '' discreteTube uLow uUpp) =
        sSup (tvUlogDualObj (tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂) uLow uUpp ''
          unitBallFieldSet (DiscreteGrid N₁ N₂ K)) := by
  obtain ⟨vBar, hvBar, hgreat⟩ := strong_duality_tvUlog (tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂) h
  exact ⟨vBar, hvBar, hgreat, hgreat.csSup_eq.symm⟩

end FenchelDualTVULoG

/-! ### 3. Generic Nesterov Smoothing & Remark 4 (`rem:smoothing_parameter`) -/

section GenericNesterovSmoothing

section InnerProduct

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Nonsmooth saddle objective `φ(u) = sup_{w ∈ C₂} ⟪B u, w⟫`. -/
noncomputable def nesterovMaxObj (B : E₁ →L[ℝ] E₂) (C₂ : Set E₂) (u : E₁) : ℝ :=
  sSup ((fun w ↦ ⟪B u, w⟫) '' C₂)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».nesterovMaxObj`. -/
theorem nesterovMaxObj_def (B : E₁ →L[ℝ] E₂) (C₂ : Set E₂) (u : E₁) :
    nesterovMaxObj B C₂ u = sSup ((fun w ↦ ⟪B u, w⟫) '' C₂) := rfl

/-- Nesterov-smoothed objective `φ_μ(u) = sup_{w ∈ C₂} (⟪B u, w⟫ - (μ / 2) * ‖w‖ ^ 2)`. -/
noncomputable def nesterovSmoothObj (B : E₁ →L[ℝ] E₂) (C₂ : Set E₂) (μ : ℝ) (u : E₁) : ℝ :=
  sSup ((fun w ↦ ⟪B u, w⟫ - (μ / 2) * ‖w‖ ^ 2) '' C₂)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».nesterovSmoothObj`. -/
theorem nesterovSmoothObj_def (B : E₁ →L[ℝ] E₂) (C₂ : Set E₂) (μ : ℝ) (u : E₁) :
    nesterovSmoothObj B C₂ μ u = sSup ((fun w ↦ ⟪B u, w⟫ - (μ / 2) * ‖w‖ ^ 2) '' C₂) := rfl

private lemma bddAbove_inner_image {B : E₁ →L[ℝ] E₂} {C₂ : Set E₂}
    (hC₂_bdd : Bornology.IsBounded C₂) (u : E₁) : BddAbove ((fun w ↦ ⟪B u, w⟫) '' C₂) := by
  obtain ⟨R, hR⟩ := hC₂_bdd.exists_norm_le; refine ⟨‖B u‖ * R, ?_⟩; rintro _ ⟨w, hw, rfl⟩
  exact (real_inner_le_norm (B u) w).trans (mul_le_mul_of_nonneg_left (hR w hw) (norm_nonneg _))

private lemma bddAbove_smooth_image (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂}
    (hC₂_bdd : Bornology.IsBounded C₂) {μ : ℝ} (hμ : 0 ≤ μ) (u : E₁) :
    BddAbove ((fun w ↦ ⟪B u, w⟫ - (μ / 2) * ‖w‖ ^ 2) '' C₂) := by
  obtain ⟨M, hM⟩ := bddAbove_inner_image (B := B) hC₂_bdd u; refine ⟨M, ?_⟩; rintro _ ⟨w, hw, rfl⟩
  have hpen : 0 ≤ (μ / 2) * ‖w‖ ^ 2 := by positivity
  linarith [hM ⟨w, hw, rfl⟩]

omit [InnerProductSpace ℝ E₂] in
private lemma bddAbove_half_norm_sq_image {C₂ : Set E₂} (hC₂_bdd : Bornology.IsBounded C₂) :
    BddAbove ((fun w : E₂ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) '' C₂) := by
  obtain ⟨R, hR⟩ := hC₂_bdd.exists_norm_le; refine ⟨(1 / 2 : ℝ) * R ^ 2, ?_⟩
  rintro _ ⟨w, hw, rfl⟩; linarith [pow_le_pow_left₀ (norm_nonneg _) (hR w hw) 2]

/-- Uniform two-sided Nesterov smoothing error bound `φ_μ(u) ≤ φ(u) ≤ φ_μ(u) + μ * D₂` for
nonempty bounded `C₂` and `0 ≤ μ`. -/
theorem nesterovSmoothObj_le_and_le_add (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂}
    (hC₂_ne : C₂.Nonempty) (hC₂_bdd : Bornology.IsBounded C₂) {μ : ℝ} (hμ : 0 ≤ μ) (u : E₁) :
    nesterovSmoothObj B C₂ μ u ≤ nesterovMaxObj B C₂ u ∧
      nesterovMaxObj B C₂ u ≤
        nesterovSmoothObj B C₂ μ u + μ * sSup ((fun w : E₂ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) '' C₂) := by
  set D₂ := sSup ((fun w : E₂ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) '' C₂)
  rw [nesterovSmoothObj_def, nesterovMaxObj_def]
  refine ⟨csSup_le (hC₂_ne.image _) ?_, csSup_le (hC₂_ne.image _) ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; have hpen : 0 ≤ (μ / 2) * ‖w‖ ^ 2 := by positivity
    exact (sub_le_self _ hpen).trans (le_csSup (bddAbove_inner_image hC₂_bdd u) ⟨w, hw, rfl⟩)
  · rintro _ ⟨w, hw, rfl⟩
    have hD₂ := le_csSup (bddAbove_half_norm_sq_image hC₂_bdd) ⟨w, hw, rfl⟩
    have hpen : (μ / 2) * ‖w‖ ^ 2 ≤ μ * D₂ := by
      have hmul := mul_le_mul_of_nonneg_left hD₂ hμ; linarith
    have hsup := le_csSup (bddAbove_smooth_image B hC₂_bdd hμ u) ⟨w, hw, rfl⟩; linarith

/-- Lower bound `nesterovSmoothObj B C₂ μ u ≤ nesterovMaxObj B C₂ u` for nonempty bounded `C₂` and
`0 ≤ μ`. -/
theorem nesterovSmoothObj_le_nesterovMaxObj (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂}
    (hC₂_ne : C₂.Nonempty) (hC₂_bdd : Bornology.IsBounded C₂) {μ : ℝ} (hμ : 0 ≤ μ) (u : E₁) :
    nesterovSmoothObj B C₂ μ u ≤ nesterovMaxObj B C₂ u :=
  (nesterovSmoothObj_le_and_le_add B hC₂_ne hC₂_bdd hμ u).1

/-- Upper bound `nesterovMaxObj B C₂ u ≤ nesterovSmoothObj B C₂ μ u + μ * D₂` for nonempty bounded
`C₂` and `0 ≤ μ`. -/
theorem nesterovMaxObj_le_nesterovSmoothObj_add (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂}
    (hC₂_ne : C₂.Nonempty) (hC₂_bdd : Bornology.IsBounded C₂) {μ : ℝ} (hμ : 0 ≤ μ) (u : E₁) :
    nesterovMaxObj B C₂ u ≤
      nesterovSmoothObj B C₂ μ u + μ * sSup ((fun w : E₂ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) '' C₂) :=
  (nesterovSmoothObj_le_and_le_add B hC₂_ne hC₂_bdd hμ u).2

private lemma norm_sub_proj_sq_le {C : Set E₂} {P : E₂ → E₂} (hP : TauCeti.IsConvexProj C P)
    (q : E₂) {w : E₂} (hw : w ∈ C) : ‖q - P q‖ ^ 2 ≤ ‖q - w‖ ^ 2 := by
  have hexp : ‖q - w‖ ^ 2 = ‖q - P q‖ ^ 2 + 2 * ⟪q - P q, P q - w⟫ + ‖P q - w‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (q - P q) (P q - w)
  have hvi : 0 ≤ ⟪q - P q, P q - w⟫ := by
    have hnp := hP.inner_nonpos q hw
    rwa [show w - P q = -(P q - w) by abel, inner_neg_right, neg_nonpos] at hnp
  linarith [sq_nonneg ‖P q - w‖]

private lemma isGreatest_nesterovSmooth_of_isConvexProj (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂}
    {P₂ : E₂ → E₂} (hP₂ : TauCeti.IsConvexProj C₂ P₂) {μ : ℝ} (hμ : 0 < μ) (u : E₁) :
    IsGreatest ((fun w ↦ ⟪B u, w⟫ - (μ / 2) * ‖w‖ ^ 2) '' C₂)
      ((μ / 2) * (‖μ⁻¹ • B u‖ ^ 2 - ‖μ⁻¹ • B u - P₂ (μ⁻¹ • B u)‖ ^ 2)) := by
  set q := μ⁻¹ • B u
  have hsq_id : ∀ w : E₂, ⟪B u, w⟫ - (μ / 2) * ‖w‖ ^ 2 = (μ / 2) * (‖q‖ ^ 2 - ‖q - w‖ ^ 2) :=
    fun w ↦ by
      rw [norm_sub_sq_real q w, show ⟪q, w⟫ = μ⁻¹ * ⟪B u, w⟫ by simp [q, real_inner_smul_left]]
      field_simp [hμ.ne']; ring
  refine ⟨⟨P₂ q, hP₂.mem q, hsq_id (P₂ q)⟩, ?_⟩; rintro _ ⟨w, hw, rfl⟩; dsimp only; rw [hsq_id w]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_proj_sq_le hP₂ q hw]) (by positivity)

/-- Explicit projection attainment formula for `nesterovSmoothObj B C₂ μ u` whenever
`IsConvexProj C₂ P₂` and `0 < μ`. -/
theorem nesterovSmoothObj_eq_of_isConvexProj (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂} {P₂ : E₂ → E₂}
    (hP₂ : TauCeti.IsConvexProj C₂ P₂) {μ : ℝ} (hμ : 0 < μ) (u : E₁) :
    nesterovSmoothObj B C₂ μ u =
      (μ / 2) * (‖μ⁻¹ • B u‖ ^ 2 - ‖μ⁻¹ • B u - P₂ (μ⁻¹ • B u)‖ ^ 2) :=
  (isGreatest_nesterovSmooth_of_isConvexProj B hP₂ hμ u).csSup_eq

/-- Attainment characterization for `nesterovSmoothObj B C₂ μ u` whenever
`IsConvexProj C₂ P₂` and `0 < μ`. -/
theorem isGreatest_nesterovSmoothObj_of_isConvexProj (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂}
    {P₂ : E₂ → E₂} (hP₂ : TauCeti.IsConvexProj C₂ P₂) {μ : ℝ} (hμ : 0 < μ) (u : E₁) :
    IsGreatest ((fun w ↦ ⟪B u, w⟫ - (μ / 2) * ‖w‖ ^ 2) '' C₂)
      (nesterovSmoothObj B C₂ μ u) := by
  rw [nesterovSmoothObj_eq_of_isConvexProj B hP₂ hμ u]
  exact isGreatest_nesterovSmooth_of_isConvexProj B hP₂ hμ u

/-- Convexity of `nesterovSmoothObj B C₂ μ` on `Set.univ` whenever `IsConvexProj C₂ P₂` and
`0 < μ`. -/
theorem convexOn_nesterovSmoothObj (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂} {P₂ : E₂ → E₂}
    (hP₂ : TauCeti.IsConvexProj C₂ P₂) {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (nesterovSmoothObj B C₂ μ) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have h1 := isGreatest_nesterovSmooth_of_isConvexProj B hP₂ hμ u₁
  have h2 := isGreatest_nesterovSmooth_of_isConvexProj B hP₂ hμ u₂
  have hc := isGreatest_nesterovSmooth_of_isConvexProj B hP₂ hμ (a • u₁ + b • u₂)
  rw [← h1.csSup_eq, ← nesterovSmoothObj_def] at h1
  rw [← h2.csSup_eq, ← nesterovSmoothObj_def] at h2
  rw [← hc.csSup_eq, ← nesterovSmoothObj_def] at hc
  obtain ⟨w, hw, hweq⟩ := hc.1; dsimp only at hweq
  have hlin : ⟪B (a • u₁ + b • u₂), w⟫ - (μ / 2) * ‖w‖ ^ 2 =
      a * (⟪B u₁, w⟫ - (μ / 2) * ‖w‖ ^ 2) + b * (⟪B u₂, w⟫ - (μ / 2) * ‖w‖ ^ 2) := by
    rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hpen : (μ / 2) * ‖w‖ ^ 2 = a * ((μ / 2) * ‖w‖ ^ 2) + b * ((μ / 2) * ‖w‖ ^ 2) := by
      rw [← add_mul, hab, one_mul]
    linarith
  rw [← hweq, hlin]; exact add_le_add (mul_le_mul_of_nonneg_left (h1.2 ⟨w, hw, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (h2.2 ⟨w, hw, rfl⟩) hb)

private lemma hasFDerivAt_projPot {C₂ : Set E₂} {P₂ : E₂ → E₂} (hP₂ : TauCeti.IsConvexProj C₂ P₂)
    (q : E₂) :
    HasFDerivAt (fun z : E₂ ↦ (1 / 2 : ℝ) * (‖z‖ ^ 2 - ‖z - P₂ z‖ ^ 2)) (innerSL ℝ (P₂ q)) q := by
  let ψ : E₂ → ℝ := fun z ↦ (1 / 2 : ℝ) * (‖z‖ ^ 2 - ‖z - P₂ z‖ ^ 2)
  have hval : ∀ z : E₂, ψ z = ⟪z, P₂ z⟫ - (1 / 2 : ℝ) * ‖P₂ z‖ ^ 2 := fun z ↦ by
    dsimp only [ψ]; rw [norm_sub_sq_real z (P₂ z)]; ring
  have hmax : ∀ z w : E₂, w ∈ C₂ → ⟪z, w⟫ - (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ψ z := fun z w hw ↦ by
    dsimp only [ψ]; have hsq : ⟪z, w⟫ - (1 / 2 : ℝ) * ‖w‖ ^ 2 =
        (1 / 2 : ℝ) * (‖z‖ ^ 2 - ‖z - w‖ ^ 2) := by rw [norm_sub_sq_real z w]; ring
    linarith [hsq, norm_sub_proj_sq_le hP₂ z hw]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E₂) hc] with h hh
  have hh_norm : ‖h‖ ≤ c := by simpa [dist_zero_right] using (Metric.mem_ball.1 hh).le
  have hlow : 0 ≤ ψ (q + h) - ψ q - ⟪P₂ q, h⟫ := by
    have hle := hmax (q + h) (P₂ q) (hP₂.mem q); have hcomm0 : ⟪h, P₂ q⟫ = ⟪P₂ q, h⟫ :=
      real_inner_comm _ _; rw [inner_add_left] at hle; rw [hval q]; linarith
  have hupp : ψ (q + h) - ψ q - ⟪P₂ q, h⟫ ≤ ‖h‖ ^ 2 := by
    have hle := hmax q (P₂ (q + h)) (hP₂.mem (q + h))
    have hcomm1 : ⟪h, P₂ (q + h)⟫ = ⟪P₂ (q + h), h⟫ := real_inner_comm _ _
    have hinner : ψ (q + h) - ψ q - ⟪P₂ q, h⟫ ≤ ⟪P₂ (q + h) - P₂ q, h⟫ := by
      rw [hval (q + h), inner_add_left, inner_sub_left]; linarith
    have h1 := real_inner_le_norm (P₂ (q + h) - P₂ q) h
    have h2 : ‖P₂ (q + h) - P₂ q‖ ≤ ‖h‖ := by
      simpa [dist_eq_norm, add_sub_cancel_left] using hP₂.lipschitzWith.dist_le_mul (q + h) q
    nlinarith [norm_nonneg h]
  rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg hlow]
  calc ψ (q + h) - ψ q - ⟪P₂ q, h⟫ ≤ ‖h‖ ^ 2 := hupp
    _ = ‖h‖ * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_norm (norm_nonneg h)

end InnerProduct

section HilbertSmoothness

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Fréchet differentiability of `nesterovSmoothObj B C₂ μ` with Hilbert gradient
`u ↦ ContinuousLinearMap.adjoint B (P₂ (μ⁻¹ • B u))` when `IsConvexProj C₂ P₂` and `0 < μ`. -/
theorem hasFDerivAt_nesterovSmoothObj (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂} {P₂ : E₂ → E₂}
    (hP₂ : TauCeti.IsConvexProj C₂ P₂) {μ : ℝ} (hμ : 0 < μ) (u : E₁) :
    HasFDerivAt (nesterovSmoothObj B C₂ μ)
      (innerSL ℝ (ContinuousLinearMap.adjoint B (P₂ (μ⁻¹ • B u)))) u := by
  rw [show nesterovSmoothObj B C₂ μ = fun z : E₁ ↦
      μ * ((1 / 2 : ℝ) * (‖μ⁻¹ • B z‖ ^ 2 - ‖μ⁻¹ • B z - P₂ (μ⁻¹ • B z)‖ ^ 2)) from by
    ext z; rw [nesterovSmoothObj_eq_of_isConvexProj B hP₂ hμ z]; ring]
  have hcomp := ((hasFDerivAt_projPot hP₂ (μ⁻¹ • B u)).comp u (μ⁻¹ • B).hasFDerivAt).const_mul μ
  refine hcomp.congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left]; field_simp [hμ.ne']

/-- `(‖B‖ ^ 2 / μ)`-Lipschitz gradient regularity (`TauCeti.HasLipschitzGrad`) for
`nesterovSmoothObj B C₂ μ` when `IsConvexProj C₂ P₂` and `0 < μ`. -/
theorem hasLipschitzGrad_nesterovSmoothObj (B : E₁ →L[ℝ] E₂) {C₂ : Set E₂} {P₂ : E₂ → E₂}
    (hP₂ : TauCeti.IsConvexProj C₂ P₂) {μ : ℝ} (hμ : 0 < μ) :
    TauCeti.HasLipschitzGrad (‖B‖ ^ 2 / μ) (nesterovSmoothObj B C₂ μ)
      (fun u ↦ ContinuousLinearMap.adjoint B (P₂ (μ⁻¹ • B u))) := by
  refine ⟨by positivity, hasFDerivAt_nesterovSmoothObj B hP₂ hμ, fun u₁ u₂ ↦ ?_⟩; rw [← map_sub]
  have h1 := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint B)
    (P₂ (μ⁻¹ • B u₁) - P₂ (μ⁻¹ • B u₂))
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint B] at h1
  have h2 : ‖P₂ (μ⁻¹ • B u₁) - P₂ (μ⁻¹ • B u₂)‖ ≤ ‖μ⁻¹ • B u₁ - μ⁻¹ • B u₂‖ := by
    simpa [dist_eq_norm] using hP₂.lipschitzWith.dist_le_mul (μ⁻¹ • B u₁) (μ⁻¹ • B u₂)
  have h3 : ‖μ⁻¹ • B u₁ - μ⁻¹ • B u₂‖ ≤ μ⁻¹ * (‖B‖ * ‖u₁ - u₂‖) := by
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    exact mul_le_mul_of_nonneg_left (B.le_opNorm _) (inv_nonneg.mpr hμ.le)
  calc ‖ContinuousLinearMap.adjoint B (P₂ (μ⁻¹ • B u₁) - P₂ (μ⁻¹ • B u₂))‖
      ≤ ‖B‖ * ‖P₂ (μ⁻¹ • B u₁) - P₂ (μ⁻¹ • B u₂)‖ := h1
    _ ≤ ‖B‖ * ‖μ⁻¹ • B u₁ - μ⁻¹ • B u₂‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖B‖ * (μ⁻¹ * (‖B‖ * ‖u₁ - u₂‖)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = (‖B‖ ^ 2 / μ) * ‖u₁ - u₂‖ := by ring

end HilbertSmoothness

end GenericNesterovSmoothing

end Papers.arxiv_2307_15489
