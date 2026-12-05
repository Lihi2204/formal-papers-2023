module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01034.FlatBerwald

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Dynamics.Flow.Variational

/-!
# Geodesic-Parallel Flows and Flatness Rigidity on Finsler Lie Algebras

Global smooth cutoff flows for the homogeneous spray and parallel transport equations on a
finite-dimensional normed Lie algebra equipped with a flat left-invariant Minkowski norm,
completing Claim I of Theorem 1.3 of Ju Tan and Ming Xu, "Cyclic Finser
metrics on homogeneous spaces" (`arXiv:2304.01034`), verified under standard Lean axioms.

## Main results

* `Papers.arxiv_2304_01034.landsbergLie_eq_zero_of_flat`: vanishing of `landsbergLie` off
  `0` for a flat left-invariant Minkowski norm.
* `Papers.arxiv_2304_01034.covDerivCartanLie_eq_zero_of_flat`: vanishing of the horizontal
  covariant derivative `covDerivCartanLie` of the Cartan tensor off `0`.
* `Papers.arxiv_2304_01034.exists_berwaldConnLie_eq_const_of_flat`: when
  `1 < Module.rank ℝ 𝔤` and `riemannCurvature F y = 0` for all `y ≠ 0`, `berwaldConnLie F` is
  constant on `𝔤 \ {0}`.

## Source correspondence

* Section 3 (`arXiv:2304.01034`, lines 542–551): vanishing of the Landsberg tensor and covariant
  derivative of the Cartan tensor along geodesic-parallel flows, yielding constancy of the Berwald
  connection in flat Finsler Lie algebras (`\label{main-thm-2}`, Claim I).
-/

namespace Papers.arxiv_2304_01034

public section

open PaperLib Filter Set Topology
open scoped ContDiff NNReal

/-! ### 1. Differential Calculus Helpers and Scaling Identities -/

section Helpers

private noncomputable def lieBracketCLM (𝔤 : Type*) [PaperLib.NormedLieRing 𝔤]
    [PaperLib.NormedLieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun _ _ ↦ lie_add _ _ _
          map_smul' := fun _ _ ↦ by simp [lie_smul] }
      map_add' := fun _ _ ↦ by ext y; simp [add_lie]
      map_smul' := fun _ _ ↦ by ext y; simp [smul_lie] }

private lemma lieBracketCLM_apply {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [PaperLib.NormedLieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (x y : 𝔤) :
    lieBracketCLM 𝔤 x y = ⁅x, y⁆ := rfl

private lemma eq_zero_of_affine_bounded {χ : ℝ → ℝ} {b M : ℝ}
    (hlin : ∀ t : ℝ, χ t = χ 0 - t * b) (hbdd : ∀ t : ℝ, |χ t| ≤ M) : b = 0 := by
  by_contra hne
  let T : ℝ := (2 * M + 1) / |b|
  have hM : 0 ≤ M := (abs_nonneg (χ 0)).trans (hbdd 0)
  have hT : 0 ≤ T := by positivity
  have hbd : |T * b| ≤ 2 * M := by
    have hdiff : T * b = χ 0 - χ T := by linarith [hlin T]
    rw [hdiff]
    calc |χ 0 - χ T| ≤ |χ 0| + |χ T| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbdd 0) (hbdd T)
      _ = 2 * M := by ring
  rw [abs_mul, abs_of_nonneg hT] at hbd
  have hmul : T * |b| = 2 * M + 1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hne)
  linarith

private lemma hasDerivAt_comp_clm_apply1 {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F →L[ℝ] G} {y₀ : ℝ → E} {u₀ : ℝ → F} {t : ℝ} {y' : E} {u' : F}
    (hB : DifferentiableAt ℝ B (y₀ t)) (hy : HasDerivAt y₀ y' t) (hu : HasDerivAt u₀ u' t) :
    HasDerivAt (fun s ↦ B (y₀ s) (u₀ s)) (fderiv ℝ B (y₀ t) y' (u₀ t) + B (y₀ t) u') t :=
  (hB.hasFDerivAt.comp_hasDerivAt t hy).clm_apply hu

private lemma hasDerivAt_comp_clm_apply2 {E F₁ F₂ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : E → F₁ →L[ℝ] F₂ →L[ℝ] G} {y₀ : ℝ → E} {u₀ : ℝ → F₁} {v₀ : ℝ → F₂} {t : ℝ}
    {y' : E} {u' : F₁} {v' : F₂} (hB : DifferentiableAt ℝ B (y₀ t)) (hy : HasDerivAt y₀ y' t)
    (hu : HasDerivAt u₀ u' t) (hv : HasDerivAt v₀ v' t) :
    HasDerivAt (fun s ↦ B (y₀ s) (u₀ s) (v₀ s))
      (fderiv ℝ B (y₀ t) y' (u₀ t) (v₀ t) + B (y₀ t) u' (v₀ t) + B (y₀ t) (u₀ t) v') t := by
  simpa only [add_apply, Function.comp_apply] using
    ((hB.hasFDerivAt.comp_hasDerivAt t hy).clm_apply hu).clm_apply hv

private lemma hasDerivAt_comp_clm_apply3 {E F₁ F₂ F₃ G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T : E → F₁ →L[ℝ] F₂ →L[ℝ] F₃ →L[ℝ] G} {y₀ : ℝ → E}
    {u₀ : ℝ → F₁} {v₀ : ℝ → F₂} {l₀ : ℝ → F₃} {t : ℝ} {y' : E} {u' : F₁} {v' : F₂} {l' : F₃}
    (hT : DifferentiableAt ℝ T (y₀ t)) (hy : HasDerivAt y₀ y' t) (hu : HasDerivAt u₀ u' t)
    (hv : HasDerivAt v₀ v' t) (hl : HasDerivAt l₀ l' t) :
    HasDerivAt (fun s ↦ T (y₀ s) (u₀ s) (v₀ s) (l₀ s))
      (fderiv ℝ T (y₀ t) y' (u₀ t) (v₀ t) (l₀ t) + T (y₀ t) u' (v₀ t) (l₀ t) +
        T (y₀ t) (u₀ t) v' (l₀ t) + T (y₀ t) (u₀ t) (v₀ t) l') t := by
  simpa only [add_apply, Function.comp_apply] using
    (((hT.hasFDerivAt.comp_hasDerivAt t hy).clm_apply hu).clm_apply hv).clm_apply hl

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

private noncomputable def sprayVec (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 :=
  (sprayVector (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) F y : 𝔤)

omit [FiniteDimensional ℝ 𝔤] in
private lemma contDiffOn_cartanTensor {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (FinslerGeometry.cartanTensor F) ({(0 : 𝔤)}ᶜ : Set 𝔤) := by
  have heq : FinslerGeometry.cartanTensor F =
      fun y ↦ (1 / 2 : ℝ) • fderiv ℝ (FinslerGeometry.fundamentalTensor F) y :=
    funext (FinslerGeometry.cartanTensor_def F)
  rw [heq]
  exact (hF.contDiffOn_fundamentalTensor.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
    (by simp)).const_smul (1 / 2 : ℝ)

omit [FiniteDimensional ℝ 𝔤] in
private lemma diffAt_compl_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : 𝔤 → G} (hf : ContDiffOn ℝ ∞ f ({(0 : 𝔤)}ᶜ : Set 𝔤)) {y : 𝔤} (hy : y ≠ 0) :
    DifferentiableAt ℝ f y :=
  (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

omit [FiniteDimensional ℝ 𝔤] in
private lemma fderiv_fundamentalTensor_apply {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (w u v : 𝔤) :
    fderiv ℝ (FinslerGeometry.fundamentalTensor F) y w u v =
      2 * FinslerGeometry.cartanTensor F y u v w := by
  have hc := FinslerGeometry.cartanTensor_apply F y w u v
  rw [hF.cartanTensor_symm_12 hy, hF.cartanTensor_symm_23 hy] at hc
  linarith

private lemma fundamentalTensor_berwaldConnLie_self_add {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y : 𝔤} (hy : y ≠ 0) (a b : 𝔤) :
    FinslerGeometry.fundamentalTensor F y (berwaldConnLie F y y a) b +
        FinslerGeometry.fundamentalTensor F y a (berwaldConnLie F y y b) +
        2 * FinslerGeometry.cartanTensor F y a b (sprayVec F y) = 0 := by
  let h := LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)
  have hid (u v : 𝔤) : 2 * FinslerGeometry.fundamentalTensor F y (connectionCLM F y u) v =
      FinslerGeometry.fundamentalTensor F y ⁅v, u⁆ y +
        FinslerGeometry.fundamentalTensor F y ⁅v, y⁆ u +
        FinslerGeometry.fundamentalTensor F y ⁅u, y⁆ v -
        2 * FinslerGeometry.cartanTensor F y v u (sprayVec F y) := by
    have h2 := two_mul_fundamentalTensor_connectionOp h hF hy
      ⟨u, Submodule.mem_top⟩ ⟨v, Submodule.mem_top⟩
    have hp (w : 𝔤) : (h.projRight w : 𝔤) = w :=
      congrArg Subtype.val (h.projRight_coe_right ⟨w, Submodule.mem_top⟩)
    simp only [hp, ← connectionCLM_eq_connectionOp hF hy] at h2
    exact h2
  have h1 := hid a b
  have h2 := hid b a
  rw [hF.cartanTensor_symm_12 hy b a] at h1
  rw [← lie_skew a b, map_neg, neg_apply] at h2
  rw [berwaldConnLie_apply_self_left hF hy a, berwaldConnLie_apply_self_left hF hy b,
    map_add, add_apply, map_add, hF.fundamentalTensor_symm hy a (connectionCLM F y b),
    hF.fundamentalTensor_symm hy a ⁅y, b⁆, ← lie_skew y a, ← lie_skew y b, map_neg, map_neg,
    neg_apply, neg_apply]
  linarith

private lemma landsbergLie_smul_pos {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) (l u v : 𝔤) :
    landsbergLie F (c • y) l u v = landsbergLie F y l u v := by
  have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy
  have hg : FinslerGeometry.fundamentalTensor F (c • y) =
      FinslerGeometry.fundamentalTensor F y := by
    simpa only [Real.rpow_zero, one_smul] using hF.isPosHomogeneousOn_fundamentalTensor hy hc
  have hB : berwaldConnLie F (c • y) = berwaldConnLie F y := by
    simpa only [Real.rpow_zero, one_smul] using isPosHomogeneousOn_berwaldConnLie hF hy hc
  have hC : FinslerGeometry.cartanTensor F (c • y) =
      c ^ (-1 : ℝ) • FinslerGeometry.cartanTensor F y :=
    hF.isPosHomogeneousOn_cartanTensor hy hc
  have hN : connectionCLM F (c • y) = c • connectionCLM F y := by
    simpa only [Real.rpow_one] using isPosHomogeneousOn_connectionCLM hF hy hc
  have h2 : 2 * landsbergLie F (c • y) l u v = 2 * landsbergLie F y l u v := by
    rw [two_mul_landsbergLie_eq hF hcy, two_mul_landsbergLie_eq hF hy, hg, hB, hC, hN]
    simp only [smul_apply, map_smul, smul_eq_mul, Real.rpow_neg hc.le, Real.rpow_one,
      mul_inv_cancel_left₀ hc.ne']
  linarith

private lemma covDerivCartanLie_smul_pos {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {y : 𝔤} (hy : y ≠ 0) {c : ℝ} (hc : 0 < c) (l u v w : 𝔤) :
    covDerivCartanLie F (c • y) l u v w = c⁻¹ * covDerivCartanLie F y l u v w := by
  have hC : FinslerGeometry.cartanTensor F (c • y) =
      c ^ (-1 : ℝ) • FinslerGeometry.cartanTensor F y :=
    hF.isPosHomogeneousOn_cartanTensor hy hc
  have hfC : fderiv ℝ (FinslerGeometry.cartanTensor F) (c • y) =
      c ^ (-2 : ℝ) • fderiv ℝ (FinslerGeometry.cartanTensor F) y := by
    have hf := hF.isPosHomogeneousOn_cartanTensor.fderiv isOpen_compl_singleton
      LorentzFinsler.isPosCone_compl_singleton_zero
      ((contDiffOn_cartanTensor hF).differentiableOn (by simp)) hy hc
    simpa only [show (-1 : ℝ) - 1 = -2 by norm_num] using hf
  have hB : berwaldConnLie F (c • y) = berwaldConnLie F y := by
    simpa only [Real.rpow_zero, one_smul] using isPosHomogeneousOn_berwaldConnLie hF hy hc
  have hN : connectionCLM F (c • y) = c • connectionCLM F y := by
    simpa only [Real.rpow_one] using isPosHomogeneousOn_connectionCLM hF hy hc
  rw [covDerivCartanLie_apply, covDerivCartanLie_apply, hfC, hN, hC, hB]
  simp only [smul_apply, map_smul, smul_eq_mul, Real.rpow_neg hc.le, Real.rpow_one, Real.rpow_two]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

end Helpers

/-! ### 2. Auxiliary Euclidean Norm, Metric Bounds, and Smooth Cutoffs -/

section CutoffsAndBounds

private noncomputable def euclEquiv (𝔤 : Type*) [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] : 𝔤 ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔤)) :=
  ((Module.finBasis ℝ 𝔤).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ 𝔤) → ℝ)).symm).toContinuousLinearEquiv

private lemma contDiff_euclNormSq {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] :
    ContDiff ℝ ∞ (fun u : 𝔤 ↦ ‖euclEquiv 𝔤 u‖ ^ 2) :=
  (euclEquiv 𝔤).contDiff.norm_sq ℝ

private lemma exists_norm_bounds_of_isMinkowskiNorm {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    [NormedSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ y : 𝔤, c₁ * ‖y‖ ≤ F y := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : 𝔤)
  have hSne : (Metric.sphere (0 : 𝔤) 1).Nonempty := by
    refine ⟨‖y₀‖⁻¹ • y₀, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
  obtain ⟨u₀, hu₀S, hu₀min⟩ :=
    (isCompact_sphere (0 : 𝔤) 1).exists_isMinOn hSne (isMinkowskiNorm_continuous hF).continuousOn
  have hu₀0 : u₀ ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hu₀S
    rintro rfl
    simp at hu₀S
  refine ⟨F u₀, hF.pos_of_ne_zero hu₀0, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz
    simp [hF.map_zero]
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hzS : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : 𝔤) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
    have hFz : F z = ‖z‖ * F (‖z‖⁻¹ • z) := by
      conv_lhs => rw [← smul_inv_smul₀ hnz.ne' z]
      exact hF.smul_pos hnz (‖z‖⁻¹ • z)
    rw [hFz, mul_comm]
    exact mul_le_mul_of_nonneg_left (hu₀min hzS) hnz.le

private lemma isCompact_sublevel_sq {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (a : ℝ) :
    IsCompact {y : 𝔤 | F y ^ 2 ≤ a} := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_norm_bounds_of_isMinkowskiNorm hF
  have hclosed : IsClosed {y : 𝔤 | F y ^ 2 ≤ a} :=
    isClosed_le ((isMinkowskiNorm_continuous hF).pow 2) continuous_const
  let R : ℝ := Real.sqrt (max a 0) / c₁
  have hsub : {y : 𝔤 | F y ^ 2 ≤ a} ⊆ Metric.closedBall (0 : 𝔤) R := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hFy : F y ≤ Real.sqrt (max a 0) := by
      rw [← Real.sqrt_sq (hF.nonneg y)]
      exact Real.sqrt_le_sqrt (hy.trans (le_max_left a 0))
    exact (le_div_iff₀' hc₁).mpr ((hlow y).trans hFy)
  exact (isCompact_closedBall (0 : 𝔤) R).of_isClosed_subset hclosed hsub

private lemma isCompact_annulus {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) :
    IsCompact {y : 𝔤 | 1 / 2 ≤ F y ^ 2 ∧ F y ^ 2 ≤ 3} := by
  have hclosed : IsClosed {y : 𝔤 | 1 / 2 ≤ F y ^ 2 ∧ F y ^ 2 ≤ 3} :=
    (isClosed_le continuous_const ((isMinkowskiNorm_continuous hF).pow 2)).inter
      (isClosed_le ((isMinkowskiNorm_continuous hF).pow 2) continuous_const)
  exact (isCompact_sublevel_sq hF 3).of_isClosed_subset hclosed fun _ hy ↦ hy.2

private lemma isCompact_euclSublevel {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (R : ℝ) :
    IsCompact {u : 𝔤 | ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R} := by
  rcases le_or_gt 0 R with hR | hR
  · have heq : {u : 𝔤 | ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R} =
        (euclEquiv 𝔤) ⁻¹' Metric.closedBall 0 (Real.sqrt R) := by
      ext u
      simp only [mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right,
        Real.le_sqrt (norm_nonneg _) hR]
    rw [heq]
    exact (euclEquiv 𝔤).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  · have heq : {u : 𝔤 | ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R} = ∅ :=
      eq_empty_of_forall_notMem fun u (hu : ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R) ↦
        not_le.mpr (hR.trans_le (sq_nonneg _)) hu
    rw [heq]
    exact isCompact_empty

private lemma annulus_nonempty {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [Nontrivial 𝔤] {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    {z : 𝔤 | 1 / 2 ≤ F z ^ 2 ∧ F z ^ 2 ≤ 3}.Nonempty := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : 𝔤)
  have hp := hF.pos_of_ne_zero hy₀
  refine ⟨(F y₀)⁻¹ • y₀, ?_⟩
  have h1 : F ((F y₀)⁻¹ • y₀) = 1 := by
    rw [hF.smul_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  change 1 / 2 ≤ F ((F y₀)⁻¹ • y₀) ^ 2 ∧ F ((F y₀)⁻¹ • y₀) ^ 2 ≤ 3
  rw [h1]; norm_num

private lemma annulus_subset_compl_zero {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    {z : 𝔤 | 1 / 2 ≤ F z ^ 2 ∧ F z ^ 2 ≤ 3} ⊆ ({(0 : 𝔤)}ᶜ : Set 𝔤) := fun z hz h0 ↦ by
  have hsq := hz.1
  rw [mem_singleton_iff.mp h0, hF.map_zero] at hsq
  norm_num at hsq

private lemma exists_bilin_bounds_on_annulus {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ∃ m₁ m₂ : ℝ, 0 < m₁ ∧ m₁ ≤ m₂ ∧ ∀ y : 𝔤, 1 / 2 ≤ F y ^ 2 → F y ^ 2 ≤ 3 →
      ∀ u : 𝔤, m₁ * ‖euclEquiv 𝔤 u‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F y u u ∧
        FinslerGeometry.fundamentalTensor F y u u ≤ m₂ * ‖euclEquiv 𝔤 u‖ ^ 2 := by
  let K : Set 𝔤 := {y : 𝔤 | 1 / 2 ≤ F y ^ 2 ∧ F y ^ 2 ≤ 3}
  let S : Set 𝔤 := (euclEquiv 𝔤) ⁻¹' Metric.sphere 0 1
  have hS_comp : IsCompact S :=
    (euclEquiv 𝔤).toHomeomorph.isCompact_preimage.mpr (isCompact_sphere 0 1)
  have hSne : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : 𝔤)
    have hz : euclEquiv 𝔤 y₀ ≠ 0 :=
      fun h ↦ hy₀ ((euclEquiv 𝔤).injective (by simpa using h))
    refine ⟨(euclEquiv 𝔤).symm (‖euclEquiv 𝔤 y₀‖⁻¹ • euclEquiv 𝔤 y₀), ?_⟩
    simp only [S, mem_preimage, ContinuousLinearEquiv.apply_symm_apply, Metric.mem_sphere,
      dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let q : 𝔤 × 𝔤 → ℝ := fun p ↦ FinslerGeometry.fundamentalTensor F p.1 p.2 p.2
  have hq_cont : ContinuousOn q (K ×ˢ S) := by
    have hg_cont : ContinuousOn (fun p : 𝔤 × 𝔤 ↦ FinslerGeometry.fundamentalTensor F p.1)
        (K ×ˢ S) :=
      hF.contDiffOn_fundamentalTensor.continuousOn.comp continuous_fst.continuousOn
        fun _ hp ↦ annulus_subset_compl_zero hF hp.1
    exact (hg_cont.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨p₁, hp₁, hp₁min⟩ :=
    ((isCompact_annulus hF).prod hS_comp).exists_isMinOn ((annulus_nonempty hF).prod hSne) hq_cont
  obtain ⟨p₂, hp₂, hp₂max⟩ :=
    ((isCompact_annulus hF).prod hS_comp).exists_isMaxOn ((annulus_nonempty hF).prod hSne) hq_cont
  have hp₁_ne : p₁.1 ≠ 0 := annulus_subset_compl_zero hF hp₁.1
  have hp₁_u : p₁.2 ≠ 0 := fun h0 ↦ by
    have hs := hp₁.2
    simp only [S, mem_preimage, h0, map_zero, Metric.mem_sphere, dist_zero_right, norm_zero] at hs
    exact one_ne_zero hs.symm
  refine ⟨q p₁, q p₂, hF.fundamentalTensor_pos hp₁_ne hp₁_u, hp₁min hp₂, fun y hy1 hy3 u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp
  · have hr : 0 < ‖euclEquiv 𝔤 u‖ := norm_pos_iff.mpr
      fun h0 ↦ hu ((euclEquiv 𝔤).injective (by simpa using h0))
    let u' : 𝔤 := ‖euclEquiv 𝔤 u‖⁻¹ • u
    have hu'S : u' ∈ S := by
      simp only [S, mem_preimage, u', map_smul, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    have hq_eq : q (y, u) = ‖euclEquiv 𝔤 u‖ ^ 2 * q (y, u') := by
      have hu_eq : u = ‖euclEquiv 𝔤 u‖ • u' := by simp [u', smul_smul, mul_inv_cancel₀ hr.ne']
      conv_lhs => rw [hu_eq]
      simp only [q, map_smul, smul_apply, smul_eq_mul]; ring
    change q p₁ * ‖euclEquiv 𝔤 u‖ ^ 2 ≤ q (y, u) ∧ q (y, u) ≤ q p₂ * ‖euclEquiv 𝔤 u‖ ^ 2
    rw [hq_eq, mul_comm (q p₁), mul_comm (q p₂)]
    exact ⟨mul_le_mul_of_nonneg_left (hp₁min ⟨⟨hy1, hy3⟩, hu'S⟩) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (hp₂max ⟨⟨hy1, hy3⟩, hu'S⟩) (sq_nonneg _)⟩

private lemma exists_annulus_radius_bound {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {y₀ : 𝔤} (hFy₀ : F y₀ = 1) {M_norm : ℝ}
    (hM : 0 ≤ M_norm) :
    ∃ m₁ R : ℝ, 0 < m₁ ∧
      (∀ z : 𝔤, 1 / 2 ≤ F z ^ 2 → F z ^ 2 ≤ 3 → ∀ x : 𝔤,
        m₁ * ‖euclEquiv 𝔤 x‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F z x x) ∧
      (∀ x : 𝔤, ‖euclEquiv 𝔤 x‖ ^ 2 ≤ M_norm →
        FinslerGeometry.fundamentalTensor F y₀ x x < m₁ * R ^ 2) := by
  obtain ⟨m₁, m₂, hm₁, hm₁₂, hbounds⟩ := exists_bilin_bounds_on_annulus hF
  have hm₂ : 0 ≤ m₂ := hm₁.le.trans hm₁₂
  let R : ℝ := Real.sqrt ((m₂ / m₁) * M_norm + 1)
  have hR_sq : R ^ 2 = (m₂ / m₁) * M_norm + 1 := Real.sq_sqrt (by positivity)
  refine ⟨m₁, R, hm₁, fun z h1 h2 x ↦ (hbounds z h1 h2 x).1, fun x hx ↦ ?_⟩
  have hup := (hbounds y₀ (by rw [hFy₀]; norm_num) (by rw [hFy₀]; norm_num) x).2
  have hle : m₂ * ‖euclEquiv 𝔤 x‖ ^ 2 ≤ m₂ * M_norm := mul_le_mul_of_nonneg_left hx hm₂
  rw [hR_sq]
  have h1 : m₁ * ((m₂ / m₁) * M_norm + 1) = m₂ * M_norm + m₁ := by field_simp [hm₁.ne']
  linarith [hup, hle, h1]

private noncomputable def cutY {𝔤 : Type*} (F : 𝔤 → ℝ) (y : 𝔤) : ℝ :=
  Real.smoothTransition (4 * (2 * FinslerGeometry.halfSq F y) - 1) *
    Real.smoothTransition (4 - 2 * FinslerGeometry.halfSq F y)

private lemma cutY_eq_zero_of_sq_le {𝔤 : Type*} (F : 𝔤 → ℝ) {y : 𝔤} (hy : F y ^ 2 ≤ 1 / 4) :
    cutY F y = 0 := by
  have hle : 4 * (2 * FinslerGeometry.halfSq F y) - 1 ≤ 0 := by
    rw [FinslerGeometry.two_mul_halfSq]
    linarith
  simp only [cutY, Real.smoothTransition.zero_of_nonpos hle, zero_mul]

private lemma cutY_eq_zero_of_le_sq {𝔤 : Type*} (F : 𝔤 → ℝ) {y : 𝔤} (hy : 4 ≤ F y ^ 2) :
    cutY F y = 0 := by
  have hle : 4 - 2 * FinslerGeometry.halfSq F y ≤ 0 := by
    rw [FinslerGeometry.two_mul_halfSq]
    linarith
  simp only [cutY, Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma cutY_eq_one_of_mem {𝔤 : Type*} (F : 𝔤 → ℝ) {y : 𝔤} (h1 : 1 / 2 ≤ F y ^ 2)
    (h2 : F y ^ 2 ≤ 3) : cutY F y = 1 := by
  have ha : 1 ≤ 4 * (2 * FinslerGeometry.halfSq F y) - 1 := by
    rw [FinslerGeometry.two_mul_halfSq]
    linarith
  have hb : 1 ≤ 4 - 2 * FinslerGeometry.halfSq F y := by
    rw [FinslerGeometry.two_mul_halfSq]
    linarith
  simp only [cutY, Real.smoothTransition.one_of_one_le ha,
    Real.smoothTransition.one_of_one_le hb, mul_one]

private lemma contDiff_cutY {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiff ℝ ∞ (cutY F) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hU : IsOpen {z : 𝔤 | F z ^ 2 < 1 / 4} :=
      isOpen_lt ((isMinkowskiNorm_continuous hF).pow 2) continuous_const
    have h0 : (0 : 𝔤) ∈ {z : 𝔤 | F z ^ 2 < 1 / 4} := by simp [hF.map_zero]
    exact contDiffAt_const.congr_of_eventuallyEq <| by
      filter_upwards [hU.mem_nhds h0] with z hz
      exact cutY_eq_zero_of_sq_le F hz.le
  · have hsq : ContDiffOn ℝ ∞ (fun z ↦ 2 * FinslerGeometry.halfSq F z) ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
      contDiffOn_const.mul hF.contDiffOn_halfSq
    have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
    have hcd : ContDiffOn ℝ ∞ (cutY F) ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
      (hst.comp_contDiffOn ((contDiffOn_const.mul hsq).sub contDiffOn_const)).mul
        (hst.comp_contDiffOn (contDiffOn_const.sub hsq))
    exact hcd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)

private noncomputable def cutU (𝔤 : Type*) [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (R : ℝ) (u : 𝔤) : ℝ :=
  Real.smoothTransition (R ^ 2 + 1 - ‖euclEquiv 𝔤 u‖ ^ 2)

private lemma cutU_eq_one_of_le {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (R : ℝ) {u : 𝔤} (hu : ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R ^ 2) :
    cutU 𝔤 R u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma cutU_eq_zero_of_le {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (R : ℝ) {u : 𝔤} (hu : R ^ 2 + 1 ≤ ‖euclEquiv 𝔤 u‖ ^ 2) :
    cutU 𝔤 R u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma contDiff_cutU {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (R : ℝ) : ContDiff ℝ ∞ (cutU 𝔤 R) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub (contDiff_euclNormSq (𝔤 := 𝔤)))

end CutoffsAndBounds

/-! ### 3. Global Smooth Cutoff Flow for Geodesics and Parallel Transport -/

section CutoffFlow

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

private noncomputable def vecY (F : 𝔤 → ℝ) (y : 𝔤) : 𝔤 := by
  classical
  exact if y = 0 then 0 else -(cutY F y • sprayVec F y)

private noncomputable def vecR2 (F : 𝔤 → ℝ) (R : ℝ) (p : 𝔤 × 𝔤) : 𝔤 := by
  classical
  exact if p.1 = 0 then 0 else -((cutY F p.1 * cutU 𝔤 R p.2) • berwaldConnLie F p.1 p.1 p.2)

private noncomputable def vecR (F : 𝔤 → ℝ) (R : ℝ) (p : 𝔤 × 𝔤) : 𝔤 × 𝔤 :=
  (vecY F p.1, vecR2 F R p)

private lemma vecY_apply_ne {F : 𝔤 → ℝ} {y : 𝔤} (hy : y ≠ 0) :
    vecY F y = -(cutY F y • sprayVec F y) := by
  unfold vecY
  split_ifs with h
  · exact absurd h hy
  · rfl

private lemma vecY_zero {F : 𝔤 → ℝ} : vecY F 0 = 0 := by
  unfold vecY
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma vecR2_apply_ne {F : 𝔤 → ℝ} (R : ℝ) {p : 𝔤 × 𝔤} (hp : p.1 ≠ 0) :
    vecR2 F R p = -((cutY F p.1 * cutU 𝔤 R p.2) • berwaldConnLie F p.1 p.1 p.2) := by
  unfold vecR2
  split_ifs with h
  · exact absurd h hp
  · rfl

private lemma vecR2_zero_fst {F : 𝔤 → ℝ} (R : ℝ) {p : 𝔤 × 𝔤} (hp : p.1 = 0) :
    vecR2 F R p = 0 := by
  unfold vecR2
  split_ifs
  rfl

private lemma contDiff_vecY {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ContDiff ℝ ∞ (vecY F) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hU : IsOpen {z : 𝔤 | F z ^ 2 < 1 / 4} :=
      isOpen_lt ((isMinkowskiNorm_continuous hF).pow 2) continuous_const
    have h0 : (0 : 𝔤) ∈ {z : 𝔤 | F z ^ 2 < 1 / 4} := by simp [hF.map_zero]
    exact contDiffAt_const.congr_of_eventuallyEq <| by
      filter_upwards [hU.mem_nhds h0] with z hz
      by_cases hz0 : z = 0
      · subst hz0; exact vecY_zero
      · rw [vecY_apply_ne hz0, cutY_eq_zero_of_sq_le F hz.le, zero_smul, neg_zero]
  · have hcd : ContDiffOn ℝ ∞ (fun z ↦ -(cutY F z • sprayVec F z)) ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
      ((contDiff_cutY hF).contDiffOn.smul (contDiffOn_sprayVector hF)).neg
    exact (hcd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      exact vecY_apply_ne hz

private lemma contDiff_vecR2 {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) (R : ℝ) :
    ContDiff ℝ ∞ (vecR2 F R) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1 = 0
  · have hU : IsOpen {q : 𝔤 × 𝔤 | F q.1 ^ 2 < 1 / 4} :=
      isOpen_lt (((isMinkowskiNorm_continuous hF).comp continuous_fst).pow 2) continuous_const
    have hpU : p ∈ {q : 𝔤 × 𝔤 | F q.1 ^ 2 < 1 / 4} := by simp [hp, hF.map_zero]
    exact contDiffAt_const.congr_of_eventuallyEq <| by
      filter_upwards [hU.mem_nhds hpU] with q hq
      by_cases hq0 : q.1 = 0
      · exact vecR2_zero_fst R hq0
      · rw [vecR2_apply_ne R hq0, cutY_eq_zero_of_sq_le F hq.le, zero_mul, zero_smul, neg_zero]
  · let S : Set (𝔤 × 𝔤) := {q : 𝔤 × 𝔤 | q.1 ≠ 0}
    have hS : IsOpen S := isOpen_compl_singleton.preimage continuous_fst
    have hcdB : ContDiffOn ℝ ∞ (fun q : 𝔤 × 𝔤 ↦ berwaldConnLie F q.1 q.1 q.2) S :=
      (((contDiffOn_berwaldConnLie hF).comp contDiffOn_fst fun _ hq ↦ hq).clm_apply
        contDiffOn_fst).clm_apply contDiffOn_snd
    have hcdC : ContDiff ℝ ∞ (fun q : 𝔤 × 𝔤 ↦ cutY F q.1 * cutU 𝔤 R q.2) :=
      ((contDiff_cutY hF).comp contDiff_fst).mul ((contDiff_cutU R).comp contDiff_snd)
    have hcd : ContDiffOn ℝ ∞
        (fun q : 𝔤 × 𝔤 ↦ -((cutY F q.1 * cutU 𝔤 R q.2) • berwaldConnLie F q.1 q.1 q.2)) S :=
      (hcdC.contDiffOn.smul hcdB).neg
    exact (hcd.contDiffAt (hS.mem_nhds hp)).congr_of_eventuallyEq <| by
      filter_upwards [hS.mem_nhds hp] with q hq
      exact vecR2_apply_ne R hq

private lemma contDiff_vecR {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) (R : ℝ) :
    ContDiff ℝ ∞ (vecR F R) :=
  ((contDiff_vecY hF).comp contDiff_fst).prodMk (contDiff_vecR2 hF R)

private lemma exists_lipschitzWith_vecY [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) :
    ∃ K : ℝ≥0, LipschitzWith K (vecY F) := by
  let Kset : Set 𝔤 := {y : 𝔤 | F y ^ 2 ≤ 4}
  have hcd := contDiff_vecY hF
  obtain ⟨y₀, -, hy₀max⟩ := (isCompact_sublevel_sq hF 4).exists_isMaxOn
    ⟨0, by change F 0 ^ 2 ≤ 4; rw [hF.map_zero]; norm_num⟩
    (hcd.continuous_fderiv (by simp)).nnNorm.continuousOn
  refine ⟨‖fderiv ℝ (vecY F) y₀‖₊,
    lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable (by simp)) fun y ↦ ?_⟩
  by_cases hy : y ∈ Kset
  · exact hy₀max hy
  · have hU : IsOpen {z : 𝔤 | 4 < F z ^ 2} :=
      isOpen_lt continuous_const ((isMinkowskiNorm_continuous hF).pow 2)
    have hev : vecY F =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds (show 4 < F y ^ 2 from not_le.mp hy)] with z hz
      by_cases hz0 : z = 0
      · subst hz0; exact vecY_zero
      · rw [vecY_apply_ne hz0, cutY_eq_zero_of_le_sq F hz.le, zero_smul, neg_zero]
    simp [hev.fderiv_eq]

private lemma exists_lipschitzWith_vecR [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (vecR F R) := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_vecY hF
  let KY : Set 𝔤 := {y : 𝔤 | F y ^ 2 ≤ 4}
  let KU : Set 𝔤 := {u : 𝔤 | ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R ^ 2 + 1}
  have hK_ne : (KY ×ˢ KU).Nonempty := ⟨(0, 0),
    by change F 0 ^ 2 ≤ 4; rw [hF.map_zero]; norm_num,
    by change ‖euclEquiv 𝔤 0‖ ^ 2 ≤ R ^ 2 + 1; rw [map_zero, norm_zero, zero_pow (by norm_num)]
       positivity⟩
  have hcd2 := contDiff_vecR2 hF R
  obtain ⟨p₀, -, hp₀max⟩ := ((isCompact_sublevel_sq hF 4).prod
    (isCompact_euclSublevel (R ^ 2 + 1))).exists_isMaxOn hK_ne
    (hcd2.continuous_fderiv (by simp)).nnNorm.continuousOn
  let K₂ := ‖fderiv ℝ (vecR2 F R) p₀‖₊
  have h2_bound : ∀ p : 𝔤 × 𝔤, ‖fderiv ℝ (vecR2 F R) p‖₊ ≤ K₂ := fun p ↦ by
    by_cases hp : p ∈ KY ×ˢ KU
    · exact hp₀max hp
    · have hor : 4 < F p.1 ^ 2 ∨ R ^ 2 + 1 < ‖euclEquiv 𝔤 p.2‖ ^ 2 := by
        rw [mem_prod] at hp; push Not at hp
        by_cases hp1 : F p.1 ^ 2 ≤ 4
        · exact Or.inr (not_le.mp (hp hp1))
        · exact Or.inl (not_le.mp hp1)
      have hU : IsOpen ({q : 𝔤 × 𝔤 | 4 < F q.1 ^ 2} ∪
          {q : 𝔤 × 𝔤 | R ^ 2 + 1 < ‖euclEquiv 𝔤 q.2‖ ^ 2}) :=
        (isOpen_lt continuous_const (((isMinkowskiNorm_continuous hF).comp
          continuous_fst).pow 2)).union
          (isOpen_lt continuous_const (contDiff_euclNormSq.continuous.comp continuous_snd))
      have hev : vecR2 F R =ᶠ[𝓝 p] fun _ ↦ 0 := by
        filter_upwards [hU.mem_nhds hor] with q hq
        by_cases hq0 : q.1 = 0
        · exact vecR2_zero_fst R hq0
        · rcases hq with hq1 | hq2
          · rw [vecR2_apply_ne R hq0, cutY_eq_zero_of_le_sq F hq1.le, zero_mul, zero_smul,
              neg_zero]
          · rw [vecR2_apply_ne R hq0, cutU_eq_zero_of_le R hq2.le, mul_zero, zero_smul, neg_zero]
      simp [hev.fderiv_eq]
  have hcd := contDiff_vecR hF R
  have hdiff1 : Differentiable ℝ (fun p : 𝔤 × 𝔤 ↦ vecY F p.1) :=
    (contDiff_vecY hF).differentiable (by simp) |>.comp differentiable_fst
  have hfd : ∀ p, fderiv ℝ (vecR F R) p =
      (fderiv ℝ (fun q : 𝔤 × 𝔤 ↦ vecY F q.1) p).prod
        (fderiv ℝ (vecR2 F R) p) := fun p ↦
    ((hdiff1 p).hasFDerivAt.prodMk (hcd2.differentiable (by simp) p).hasFDerivAt).fderiv
  refine ⟨max K₁ K₂, lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable (by simp)) fun p ↦ ?_⟩
  rw [hfd p, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_max]
  refine ContinuousLinearMap.opNorm_le_iff (le_max_of_le_left K₁.2) |>.mpr fun v ↦ ?_
  change max ‖fderiv ℝ (fun q : 𝔤 × 𝔤 ↦ vecY F q.1) p v‖ ‖fderiv ℝ (vecR2 F R) p v‖ ≤
    max (K₁ : ℝ) (K₂ : ℝ) * ‖v‖
  refine max_le ?_ ?_
  · have h1 : fderiv ℝ (fun q : 𝔤 × 𝔤 ↦ vecY F q.1) p v = fderiv ℝ (vecY F) p.1 v.1 :=
      DFunLike.congr_fun (((contDiff_vecY hF).differentiable (by simp) p.1).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt).fderiv v
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hK₁) (norm_fst_le v) (norm_nonneg _) K₁.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (h2_bound p)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma flowOfLipschitz_vecR_fst {F : 𝔤 → ℝ} {R : ℝ} {KY KR : ℝ≥0}
    (hVY : LipschitzWith KY (vecY F)) (hVR : LipschitzWith KR (vecR F R))
    (y₀ u₀ : 𝔤) (t : ℝ) :
    (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u₀)).1 =
      TauCeti.flowOfLipschitz (vecY F) hVY t y₀ := by
  have hder : ∀ τ : ℝ, HasDerivAt (fun s ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR s (y₀, u₀)).1)
      (vecY F (TauCeti.flowOfLipschitz (vecR F R) hVR τ (y₀, u₀)).1) τ := fun τ ↦
    (ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt τ
      (TauCeti.hasDerivAt_flowOfLipschitz hVR (y₀, u₀) τ)
  simpa only [Flow.map_zero_apply] using TauCeti.eq_flowOfLipschitz hVY hder t

private lemma F_flowOfLipschitz_vecY_eq {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    {KY : ℝ≥0} (hVY : LipschitzWith KY (vecY F)) (y₀ : 𝔤) (t : ℝ) :
    F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀) = F y₀ := by
  by_cases hy₀ : y₀ = 0
  · subst hy₀
    have hrest := (TauCeti.forall_flowOfLipschitz_eq_self_iff hVY 0).mpr vecY_zero
    rw [hrest t]
  · let Y := fun s ↦ TauCeti.flowOfLipschitz (vecY F) hVY s y₀
    let S : Set ℝ := {s : ℝ | FinslerGeometry.halfSq F (Y s) = FinslerGeometry.halfSq F y₀}
    have hYcont : Continuous Y :=
      (TauCeti.flowOfLipschitz (vecY F) hVY).continuous continuous_id continuous_const
    have hclosed : IsClosed S :=
      isClosed_eq (((isMinkowskiNorm_continuous hF).comp hYcont).pow 2 |>.const_mul _)
        continuous_const
    have hopen : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro τ hτ
      have hpos : 0 < FinslerGeometry.halfSq F (Y τ) := by
        rw [hτ, FinslerGeometry.halfSq_apply]
        have := hF.pos_of_ne_zero hy₀
        positivity
      have hne : Y τ ≠ 0 := fun h0' ↦ by
        rw [h0', FinslerGeometry.halfSq_apply, hF.map_zero] at hpos
        simp at hpos
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (hYcont.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hne))
      refine ⟨ε, hε, fun s hs ↦ ?_⟩
      have hder : ∀ r ∈ Metric.ball τ ε,
          HasDerivAt (fun x ↦ FinslerGeometry.halfSq F (Y x)) 0 r := fun r hr ↦ by
        have hYr : Y r ≠ 0 := hball r hr
        have hcomp :=
          ((hF.contDiffAt_halfSq hYr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            r (TauCeti.hasDerivAt_flowOfLipschitz hVY y₀ r)
        have hval : fderiv ℝ (FinslerGeometry.halfSq F) (Y r) (vecY F (Y r)) = 0 := by
          rw [← hF.fundamentalTensor_apply_self_left hYr, vecY_apply_ne hYr, map_neg, map_smul,
            smul_eq_mul]
          have hsp : FinslerGeometry.fundamentalTensor F (Y r) (sprayVec F (Y r)) (Y r) = 0 := by
            simpa only [sprayVec, lie_self, ZeroMemClass.coe_zero, map_zero] using
              fundamentalTensor_sprayVector
                (LieAlgebra.isReductiveDecomposition_bot_top (R := ℝ) (L := 𝔤)) hF hYr
                ⟨Y r, Submodule.mem_top⟩
          rw [hF.fundamentalTensor_symm hYr (Y r) (sprayVec F (Y r)), hsp]
          ring
        change HasDerivAt (fun x ↦ FinslerGeometry.halfSq F (Y x))
          (fderiv ℝ (FinslerGeometry.halfSq F) (Y r) (vecY F (Y r))) r at hcomp
        rwa [hval] at hcomp
      have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball τ ε).isPreconnected
        (fun r hr ↦ (hder r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hder r hr).deriv) hs (Metric.mem_ball_self hε)
      change FinslerGeometry.halfSq F (Y s) = FinslerGeometry.halfSq F y₀
      rw [hconst]
      exact hτ
    have ht : t ∈ S := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, by simp [S, Y]⟩) ▸ mem_univ t
    simp only [S, mem_ofPred_eq, FinslerGeometry.halfSq_apply] at ht
    exact (sq_eq_sq₀ (hF.nonneg _) (hF.nonneg _)).mp (by linarith)

private lemma hasDerivAt_flowOfLipschitz_vecY_of_mem {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {KY : ℝ≥0} (hVY : LipschitzWith KY (vecY F))
    {y₀ : 𝔤} (h1 : 1 / 2 ≤ F y₀ ^ 2) (h2 : F y₀ ^ 2 ≤ 3) (t : ℝ) :
    TauCeti.flowOfLipschitz (vecY F) hVY t y₀ ≠ 0 ∧
      cutY F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀) = 1 ∧
      HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz (vecY F) hVY s y₀)
        (-sprayVec F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀)) t := by
  have hFeq : F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀) = F y₀ :=
    F_flowOfLipschitz_vecY_eq hF hVY y₀ t
  have hne : TauCeti.flowOfLipschitz (vecY F) hVY t y₀ ≠ 0 := fun h0 ↦ by
    rw [h0, hF.map_zero] at hFeq
    rw [← hFeq] at h1
    norm_num at h1
  have hcut : cutY F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀) = 1 :=
    cutY_eq_one_of_mem F (hFeq ▸ h1) (hFeq ▸ h2)
  have hder := TauCeti.hasDerivAt_flowOfLipschitz hVY y₀ t
  change HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz (vecY F) hVY s y₀)
    (vecY F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀)) t at hder
  rw [vecY_apply_ne hne, hcut, one_smul] at hder
  exact ⟨hne, hcut, hder⟩

private lemma flowOfLipschitz_vecR_invariant {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) {R : ℝ} {KY KR : ℝ≥0}
    (hVY : LipschitzWith KY (vecY F)) (hVR : LipschitzWith KR (vecR F R))
    {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hlow : ∀ y : 𝔤, 1 / 2 ≤ F y ^ 2 → F y ^ 2 ≤ 3 →
      ∀ u : 𝔤, m₁ * ‖euclEquiv 𝔤 u‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F y u u)
    {y₀ u₀ : 𝔤} (h1 : 1 / 2 ≤ F y₀ ^ 2) (h2 : F y₀ ^ 2 ≤ 3)
    (hR : FinslerGeometry.fundamentalTensor F y₀ u₀ u₀ < m₁ * R ^ 2) (t : ℝ) :
    FinslerGeometry.fundamentalTensor F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀)
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u₀)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u₀)).2 =
      FinslerGeometry.fundamentalTensor F y₀ u₀ u₀ ∧
    ‖euclEquiv 𝔤 (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u₀)).2‖ ^ 2 < R ^ 2 ∧
    cutU 𝔤 R (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u₀)).2 = 1 ∧
    HasDerivAt (fun s ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR s (y₀, u₀)).2)
      (-berwaldConnLie F (TauCeti.flowOfLipschitz (vecY F) hVY t y₀)
        (TauCeti.flowOfLipschitz (vecY F) hVY t y₀)
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u₀)).2) t := by
  let Y := fun s ↦ TauCeti.flowOfLipschitz (vecY F) hVY s y₀
  let U := fun s ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR s (y₀, u₀)).2
  have hYprop : ∀ s : ℝ, Y s ≠ 0 ∧ 1 / 2 ≤ F (Y s) ^ 2 ∧ F (Y s) ^ 2 ≤ 3 ∧
      cutY F (Y s) = 1 ∧ HasDerivAt Y (-sprayVec F (Y s)) s := fun s ↦ by
    have hFeq := F_flowOfLipschitz_vecY_eq hF hVY y₀ s
    obtain ⟨hne, hcut, hder⟩ := hasDerivAt_flowOfLipschitz_vecY_of_mem hF hVY h1 h2 s
    exact ⟨hne, hFeq ▸ h1, hFeq ▸ h2, hcut, hder⟩
  have hYcont : Continuous Y :=
    (TauCeti.flowOfLipschitz (vecY F) hVY).continuous continuous_id continuous_const
  have hUcont : Continuous U :=
    continuous_snd.comp ((TauCeti.flowOfLipschitz (vecR F R) hVR).continuous continuous_id
      continuous_const)
  have hgcont : Continuous (fun s ↦ FinslerGeometry.fundamentalTensor F (Y s) (U s) (U s)) := by
    have hgY : Continuous (fun s ↦ FinslerGeometry.fundamentalTensor F (Y s)) :=
      hF.contDiffOn_fundamentalTensor.continuousOn.comp_continuous hYcont fun s ↦ (hYprop s).1
    exact (hgY.clm_apply hUcont).clm_apply hUcont
  let S : Set ℝ := {s : ℝ | FinslerGeometry.fundamentalTensor F (Y s) (U s) (U s) =
      FinslerGeometry.fundamentalTensor F y₀ u₀ u₀}
  have hclosed : IsClosed S := isClosed_eq hgcont continuous_const
  have hU_ode : ∀ r : ℝ, ‖euclEquiv 𝔤 (U r)‖ ^ 2 < R ^ 2 →
      HasDerivAt U (-berwaldConnLie F (Y r) (Y r) (U r)) r := fun r hr_lt ↦ by
    have hfl := (ContinuousLinearMap.snd ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt r
      (TauCeti.hasDerivAt_flowOfLipschitz hVR (y₀, u₀) r)
    change HasDerivAt U (vecR2 F R (TauCeti.flowOfLipschitz (vecR F R) hVR r (y₀, u₀))) r at hfl
    have hfst := flowOfLipschitz_vecR_fst hVY hVR y₀ u₀ r
    rw [vecR2_apply_ne R (hfst ▸ (hYprop r).1), hfst, (hYprop r).2.2.2.1,
      show (TauCeti.flowOfLipschitz (vecR F R) hVR r (y₀, u₀)).2 = U r from rfl,
      cutU_eq_one_of_le R hr_lt.le, mul_one, one_smul] at hfl
    exact hfl
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro τ hτ
    have hltτ : ‖euclEquiv 𝔤 (U τ)‖ ^ 2 < R ^ 2 := by
      have hm := hlow (Y τ) (hYprop τ).2.1 (hYprop τ).2.2.1 (U τ)
      rw [show FinslerGeometry.fundamentalTensor F (Y τ) (U τ) (U τ) =
        FinslerGeometry.fundamentalTensor F y₀ u₀ u₀ from hτ] at hm
      exact lt_of_mul_lt_mul_left (hm.trans_lt hR) hm₁.le
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((contDiff_euclNormSq.continuous.comp hUcont).continuousAt.eventually
        (isOpen_Iio.mem_nhds hltτ))
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    have hder : ∀ r ∈ Metric.ball τ ε,
        HasDerivAt (fun x ↦ FinslerGeometry.fundamentalTensor F (Y x) (U x) (U x)) 0 r := by
      intro r hr
      have hd := hasDerivAt_comp_clm_apply2
        (diffAt_compl_zero hF.contDiffOn_fundamentalTensor (hYprop r).1)
        (hYprop r).2.2.2.2 (hU_ode r (hball r hr)) (hU_ode r (hball r hr))
      have hzero : fderiv ℝ (FinslerGeometry.fundamentalTensor F) (Y r) (-sprayVec F (Y r))
            (U r) (U r) +
          FinslerGeometry.fundamentalTensor F (Y r) (-berwaldConnLie F (Y r) (Y r) (U r)) (U r) +
          FinslerGeometry.fundamentalTensor F (Y r) (U r)
            (-berwaldConnLie F (Y r) (Y r) (U r)) = 0 := by
        rw [map_neg, neg_apply, neg_apply, fderiv_fundamentalTensor_apply hF (hYprop r).1, map_neg,
          neg_apply, map_neg]
        linarith [fundamentalTensor_berwaldConnLie_self_add hF (hYprop r).1 (U r) (U r)]
      rwa [hzero] at hd
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball τ ε).isPreconnected
      (fun r hr ↦ (hder r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hder r hr).deriv) hs (Metric.mem_ball_self hε)
    change FinslerGeometry.fundamentalTensor F (Y s) (U s) (U s) =
      FinslerGeometry.fundamentalTensor F y₀ u₀ u₀
    rw [hconst]
    exact hτ
  have htS : t ∈ S := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, by simp [S, Y, U]⟩) ▸ mem_univ t
  have ht_mem : FinslerGeometry.fundamentalTensor F (Y t) (U t) (U t) =
      FinslerGeometry.fundamentalTensor F y₀ u₀ u₀ := htS
  have hlt_t : ‖euclEquiv 𝔤 (U t)‖ ^ 2 < R ^ 2 := by
    have hm := hlow (Y t) (hYprop t).2.1 (hYprop t).2.2.1 (U t)
    rw [ht_mem] at hm
    exact lt_of_mul_lt_mul_left (hm.trans_lt hR) hm₁.le
  exact ⟨ht_mem, hlt_t, cutU_eq_one_of_le R hlt_t.le, hU_ode t hlt_t⟩

private lemma fderiv_vecR_of_mem {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F) (R : ℝ)
    {y u : 𝔤} (hy1 : 1 / 2 < F y ^ 2) (hy3 : F y ^ 2 < 3) (hu : ‖euclEquiv 𝔤 u‖ ^ 2 < R ^ 2)
    (W δu : 𝔤) :
    fderiv ℝ (vecR F R) (y, u) (W, δu) =
      (-((2 : ℝ) • connectionCLM F y W + ⁅y, W⁆),
        -(berwaldConnLie F y W u + berwaldConnLie F y y δu)) := by
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, hF.map_zero] at hy1; norm_num at hy1
  let Ω : Set (𝔤 × 𝔤) :=
    {q : 𝔤 × 𝔤 | (1 / 2 < F q.1 ^ 2 ∧ F q.1 ^ 2 < 3) ∧ ‖euclEquiv 𝔤 q.2‖ ^ 2 < R ^ 2}
  have hΩ : IsOpen Ω :=
    ((isOpen_lt continuous_const (((isMinkowskiNorm_continuous hF).comp
      continuous_fst).pow 2)).inter
      (isOpen_lt (((isMinkowskiNorm_continuous hF).comp continuous_fst).pow 2)
        continuous_const)).inter
      (isOpen_lt (contDiff_euclNormSq.continuous.comp continuous_snd) continuous_const)
  have hev : vecR F R =ᶠ[𝓝 (y, u)] fun q ↦ (-sprayVec F q.1, -berwaldConnLie F q.1 q.1 q.2) := by
    filter_upwards [hΩ.mem_nhds ⟨⟨hy1, hy3⟩, hu⟩] with q hq
    have hq_ne : q.1 ≠ 0 := fun h0 ↦ by
      have h1 := hq.1.1; rw [h0, hF.map_zero] at h1; norm_num at h1
    simp only [vecR, vecY_apply_ne hq_ne, vecR2_apply_ne R hq_ne,
      cutY_eq_one_of_mem F hq.1.1.le hq.1.2.le, cutU_eq_one_of_le R hq.2.le, mul_one, one_smul]
  have h1 := ((diffAt_compl_zero (contDiffOn_sprayVector hF) hy_ne).hasFDerivAt.comp (y, u)
    (ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt).neg
  have hB1 := ((diffAt_compl_zero (contDiffOn_berwaldConnLie hF) hy_ne).hasFDerivAt.comp (y, u)
    (ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt).clm_apply
    (ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt
  have h2 := (hB1.clm_apply (ContinuousLinearMap.snd ℝ 𝔤 𝔤).hasFDerivAt).neg
  have hval := DFunLike.congr_fun (hev.fderiv_eq.trans (h1.prodMk h2).fderiv) (W, δu)
  simp only [ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
    ContinuousLinearMap.flip_apply] at hval
  rw [hval]
  ext1
  · simp only [neg_inj]
    exact fderiv_sprayVector_apply hF hy_ne W
  · have hb : fderiv ℝ (berwaldConnLie F) y W y u = 0 := by
      rw [← berwaldCurvLie_apply]
      exact berwaldCurvLie_apply_self_2 hF hy_ne W u
    change -(berwaldConnLie F y y δu +
        (berwaldConnLie F y W u + fderiv ℝ (berwaldConnLie F) y W y u)) = _
    rw [hb, add_zero, add_comm]

end CutoffFlow

/-! ### 4. Variational ODE Identifications and Flatness Vanishing Theorems -/

section MainTheorems

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤]

private lemma norm_le_of_euclNormSq_le {R : ℝ} {x : 𝔤} (hx : ‖euclEquiv 𝔤 x‖ ^ 2 ≤ R ^ 2) :
    ‖x‖ ≤ ‖(euclEquiv 𝔤).symm.toContinuousLinearMap‖ * |R| := by
  have he : ‖euclEquiv 𝔤 x‖ ≤ |R| := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hx
  calc ‖x‖ = ‖(euclEquiv 𝔤).symm.toContinuousLinearMap (euclEquiv 𝔤 x)‖ := by
        simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖(euclEquiv 𝔤).symm.toContinuousLinearMap‖ * ‖euclEquiv 𝔤 x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(euclEquiv 𝔤).symm.toContinuousLinearMap‖ * |R| :=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)

private lemma exists_cartanTensor_abs_bound [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (R : ℝ) :
    ∃ M : ℝ, ∀ y l u v : 𝔤, 1 / 2 ≤ F y ^ 2 → F y ^ 2 ≤ 3 →
      ‖euclEquiv 𝔤 l‖ ^ 2 ≤ R ^ 2 → ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R ^ 2 → ‖euclEquiv 𝔤 v‖ ^ 2 ≤ R ^ 2 →
      |FinslerGeometry.cartanTensor F y u v l| ≤ M := by
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_annulus hF).exists_isMaxOn (annulus_nonempty hF)
    ((contDiffOn_cartanTensor hF).continuousOn.mono (annulus_subset_compl_zero hF)).norm
  let B : ℝ := ‖(euclEquiv 𝔤).symm.toContinuousLinearMap‖ * |R|
  refine ⟨‖FinslerGeometry.cartanTensor F y₀‖ * B * B * B, fun y l u v hy1 hy3 hl hu hv ↦ ?_⟩
  have hle : ‖FinslerGeometry.cartanTensor F y u v l‖ ≤
      ((‖FinslerGeometry.cartanTensor F y‖ * ‖u‖) * ‖v‖) * ‖l‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) (norm_nonneg _)
  rw [Real.norm_eq_abs] at hle
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have hn : ‖FinslerGeometry.cartanTensor F y‖ ≤ ‖FinslerGeometry.cartanTensor F y₀‖ :=
    hy₀ ⟨hy1, hy3⟩
  have := norm_le_of_euclNormSq_le hu; have := norm_le_of_euclNormSq_le hv
  have := norm_le_of_euclNormSq_le hl; exact hle.trans (by gcongr)

private lemma exists_fderiv_cartanTensor_abs_bound [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F) (R : ℝ) :
    ∃ M : ℝ, ∀ y l u v w : 𝔤, 1 / 2 ≤ F y ^ 2 → F y ^ 2 ≤ 3 →
      ‖euclEquiv 𝔤 l‖ ^ 2 ≤ R ^ 2 → ‖euclEquiv 𝔤 u‖ ^ 2 ≤ R ^ 2 →
      ‖euclEquiv 𝔤 v‖ ^ 2 ≤ R ^ 2 → ‖euclEquiv 𝔤 w‖ ^ 2 ≤ R ^ 2 →
      |fderiv ℝ (FinslerGeometry.cartanTensor F) y l u v w| ≤ M := by
  have hcd := (contDiffOn_cartanTensor hF).fderiv_of_isOpen isOpen_compl_singleton (m :=
    ∞) (by simp)
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_annulus hF).exists_isMaxOn (annulus_nonempty hF)
    (hcd.continuousOn.mono (annulus_subset_compl_zero hF)).norm
  let B : ℝ := ‖(euclEquiv 𝔤).symm.toContinuousLinearMap‖ * |R|
  refine ⟨‖fderiv ℝ (FinslerGeometry.cartanTensor F) y₀‖ * B * B * B * B,
    fun y l u v w hy1 hy3 hl hu hv hw ↦ ?_⟩
  have hle : ‖fderiv ℝ (FinslerGeometry.cartanTensor F) y l u v w‖ ≤
      (((‖fderiv ℝ (FinslerGeometry.cartanTensor F) y‖ * ‖l‖) * ‖u‖) * ‖v‖) * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)
  rw [Real.norm_eq_abs] at hle
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have hn : ‖fderiv ℝ (FinslerGeometry.cartanTensor F) y‖ ≤
      ‖fderiv ℝ (FinslerGeometry.cartanTensor F) y₀‖ := hy₀ ⟨hy1, hy3⟩
  have := norm_le_of_euclNormSq_le hl; have := norm_le_of_euclNormSq_le hu
  have := norm_le_of_euclNormSq_le hv; have := norm_le_of_euclNormSq_le hw
  exact hle.trans (by gcongr)

private lemma variation_fst_eq_of_flat [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {yt lt Wt : ℝ → 𝔤}
    (hyt_mem : ∀ t, 1 / 2 ≤ F (yt t) ^ 2 ∧ F (yt t) ^ 2 ≤ 3)
    (hyt_der : ∀ t, HasDerivAt yt (-sprayVec F (yt t)) t)
    (hlt_der : ∀ t, HasDerivAt lt (-berwaldConnLie F (yt t) (yt t) (lt t)) t)
    (hWt_der : ∀ t, HasDerivAt Wt (-((2 : ℝ) • connectionCLM F (yt t) (Wt t) + ⁅yt t, Wt t⁆)) t)
    (hWt0 : Wt 0 = lt 0) (t : ℝ) :
    Wt t = lt t - t • connectionCLM F (yt t) (lt t) := by
  let L₁ : 𝔤 → 𝔤 →L[ℝ] 𝔤 := fun z ↦ -((2 : ℝ) • connectionCLM F z + lieBracketCLM 𝔤 z)
  have hL₁_cont : ContinuousOn L₁ ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    (((contDiffOn_connectionCLM hF).continuousOn.const_smul (2 : ℝ)).add
      (lieBracketCLM 𝔤).continuous.continuousOn).neg
  obtain ⟨z₀, -, hz₀max⟩ := (isCompact_annulus hF).exists_isMaxOn ⟨yt 0, hyt_mem 0⟩
    (hL₁_cont.mono (annulus_subset_compl_zero hF)).nnNorm
  let K₁ : ℝ≥0 := ‖L₁ z₀‖₊
  have hLip : ∀ s : ℝ, LipschitzWith K₁ (fun x ↦ L₁ (yt s) x) := fun s ↦ by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hnorm : ‖L₁ (yt s)‖ ≤ K₁ := by
      rw [← coe_nnNorm]; exact NNReal.coe_le_coe.mpr (hz₀max (hyt_mem s))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  let Wcand : ℝ → 𝔤 := fun s ↦ lt s - s • connectionCLM F (yt s) (lt s)
  have hWcand_der : ∀ s : ℝ, HasDerivAt Wcand (L₁ (yt s) (Wcand s)) s := fun s ↦ by
    have hy_ne : yt s ≠ 0 := annulus_subset_compl_zero hF (hyt_mem s)
    have hNl_der : HasDerivAt (fun r ↦ connectionCLM F (yt r) (lt r))
        (L₁ (yt s) (connectionCLM F (yt s) (lt s))) s := by
      have hd := hasDerivAt_comp_clm_apply1 (diffAt_compl_zero (contDiffOn_connectionCLM hF) hy_ne)
        (hyt_der s) (hlt_der s)
      have hrc := riemannCurvature_eq_connectionCLM hF hy_ne (lt s)
      rw [hflat (yt s) hy_ne, LinearMap.zero_apply] at hrc
      change 0 = fderiv ℝ (fun z ↦ connectionCLM F z (lt s)) (yt s) (sprayVec F (yt s)) -
        connectionCLM F (yt s) (connectionCLM F (yt s) (lt s)) +
        connectionCLM F (yt s) ⁅yt s, lt s⁆ - ⁅yt s, connectionCLM F (yt s) (lt s)⁆ at hrc
      have hfd_val : fderiv ℝ (connectionCLM F) (yt s) (-sprayVec F (yt s)) (lt s) =
          -(fderiv ℝ (fun z ↦ connectionCLM F z (lt s)) (yt s) (sprayVec F (yt s))) := by
        rw [map_neg, neg_apply]
        congr 1
        exact DFunLike.congr_fun
          (((ContinuousLinearMap.apply ℝ 𝔤 (lt s)).hasFDerivAt.comp (yt s)
            (diffAt_compl_zero (contDiffOn_connectionCLM hF) hy_ne).hasFDerivAt).fderiv.symm)
          (sprayVec F (yt s))
      refine hd.congr_deriv ?_
      rw [hfd_val, berwaldConnLie_apply_self_left hF hy_ne (lt s), map_neg, map_add]
      simp only [L₁, neg_apply, add_apply, smul_apply, lieBracketCLM_apply]
      have hsum : fderiv ℝ (fun z ↦ connectionCLM F z (lt s)) (yt s) (sprayVec F (yt s)) =
          (fderiv ℝ (fun z ↦ connectionCLM F z (lt s)) (yt s) (sprayVec F (yt s)) -
            connectionCLM F (yt s) (connectionCLM F (yt s) (lt s)) +
            connectionCLM F (yt s) ⁅yt s, lt s⁆ - ⁅yt s, connectionCLM F (yt s) (lt s)⁆) +
            (connectionCLM F (yt s) (connectionCLM F (yt s) (lt s)) -
              connectionCLM F (yt s) ⁅yt s, lt s⁆ + ⁅yt s, connectionCLM F (yt s) (lt s)⁆) := by
        abel
      rw [hsum, ← hrc, zero_add]; module
    refine ((hlt_der s).sub ((hasDerivAt_id' s).smul hNl_der)).congr_deriv ?_
    rw [berwaldConnLie_apply_self_left hF hy_ne (lt s)]
    simp only [L₁, Wcand, neg_apply, add_apply, smul_apply, lieBracketCLM_apply, one_smul,
      map_sub, map_smul]; module
  have hWt_der' : ∀ s : ℝ, HasDerivAt Wt (L₁ (yt s) (Wt s)) s := fun s ↦ by
    simpa only [L₁, neg_apply, add_apply, smul_apply, lieBracketCLM_apply] using hWt_der s
  exact congrFun (ODE_solution_unique_univ (t₀ := (0 : ℝ)) (fun s ↦ (hLip s).lipschitzOnWith)
    (fun s ↦ ⟨hWt_der' s, mem_univ _⟩) (fun s ↦ ⟨hWcand_der s, mem_univ _⟩)
    (by dsimp only [Wcand]; rw [zero_smul, sub_zero, hWt0])) t

private lemma variation_snd_eq_of_flat [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {yt lt ut δut : ℝ → 𝔤}
    (hyt_mem : ∀ t, 1 / 2 ≤ F (yt t) ^ 2 ∧ F (yt t) ^ 2 ≤ 3)
    (hyt_der : ∀ t, HasDerivAt yt (-sprayVec F (yt t)) t)
    (hlt_der : ∀ t, HasDerivAt lt (-berwaldConnLie F (yt t) (yt t) (lt t)) t)
    (hut_der : ∀ t, HasDerivAt ut (-berwaldConnLie F (yt t) (yt t) (ut t)) t)
    (hδ_der : ∀ t, HasDerivAt δut
      (-(berwaldConnLie F (yt t) (lt t - t • connectionCLM F (yt t) (lt t)) (ut t) +
        berwaldConnLie F (yt t) (yt t) (δut t))) t)
    (hδ0 : δut 0 = 0) (t : ℝ) :
    δut t = -(t • berwaldConnLie F (yt t) (lt t) (ut t)) := by
  let L₂ : 𝔤 → 𝔤 →L[ℝ] 𝔤 := fun z ↦ -berwaldConnLie F z z
  have hL₂_cont : ContinuousOn L₂ ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    ((contDiffOn_berwaldConnLie hF).continuousOn.clm_apply continuousOn_id).neg
  obtain ⟨z₀, -, hz₀max⟩ := (isCompact_annulus hF).exists_isMaxOn ⟨yt 0, hyt_mem 0⟩
    (hL₂_cont.mono (annulus_subset_compl_zero hF)).nnNorm
  let K₂ : ℝ≥0 := ‖L₂ z₀‖₊
  let Wt : ℝ → 𝔤 := fun s ↦ lt s - s • connectionCLM F (yt s) (lt s)
  let rhs : ℝ → 𝔤 → 𝔤 := fun s x ↦ L₂ (yt s) x - berwaldConnLie F (yt s) (Wt s) (ut s)
  have hLip : ∀ s : ℝ, LipschitzWith K₂ (rhs s) := fun s ↦ by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show rhs s a - rhs s b = L₂ (yt s) (a - b) by
      dsimp only [rhs]; rw [sub_sub_sub_cancel_right, ← map_sub]]
    have hnorm : ‖L₂ (yt s)‖ ≤ K₂ := by
      rw [← coe_nnNorm]; exact NNReal.coe_le_coe.mpr (hz₀max (hyt_mem s))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  let δcand : ℝ → 𝔤 := fun s ↦ -(s • berwaldConnLie F (yt s) (lt s) (ut s))
  have hδcand_der : ∀ s : ℝ, HasDerivAt δcand (rhs s (δcand s)) s := fun s ↦ by
    have hy_ne : yt s ≠ 0 := annulus_subset_compl_zero hF (hyt_mem s)
    have hB_der : HasDerivAt (fun r ↦ berwaldConnLie F (yt r) (lt r) (ut r))
        (-(berwaldConnLie F (yt s) (yt s) (berwaldConnLie F (yt s) (lt s) (ut s)) +
          berwaldConnLie F (yt s) (connectionCLM F (yt s) (lt s)) (ut s))) s := by
      have hd := hasDerivAt_comp_clm_apply2 (diffAt_compl_zero (contDiffOn_berwaldConnLie hF) hy_ne)
        (hyt_der s) (hlt_der s) (hut_der s)
      have h0 := berwaldRiemCurvLie_eq_zero_of_flat hF hflat hy_ne (yt s) (lt s) (ut s)
      rw [berwaldRiemCurvLie_apply, berwaldCurvLie_apply_self_2 hF hy_ne, zero_sub,
        connectionCLM_apply_self hF hy_ne] at h0
      have hbr : ⁅yt s, lt s⁆ =
          berwaldConnLie F (yt s) (yt s) (lt s) - connectionCLM F (yt s) (lt s) := by
        rw [berwaldConnLie_apply_self_left hF hy_ne (lt s)]; abel
      refine hd.congr_deriv ?_
      rw [map_neg, neg_apply, neg_apply, ← berwaldCurvLie_apply, map_neg, neg_apply, map_neg]
      change -berwaldCurvLie F (yt s) (sprayVec F (yt s)) (lt s) (ut s) +
          berwaldConnLie F (yt s) (yt s) (berwaldConnLie F (yt s) (lt s) (ut s)) -
          berwaldConnLie F (yt s) (lt s) (berwaldConnLie F (yt s) (yt s) (ut s)) -
          berwaldConnLie F (yt s) ⁅yt s, lt s⁆ (ut s) = 0 at h0
      rw [hbr, map_sub, sub_apply] at h0
      have heq : -berwaldCurvLie F (yt s) (sprayVec F (yt s)) (lt s) (ut s) +
            -berwaldConnLie F (yt s) (berwaldConnLie F (yt s) (yt s) (lt s)) (ut s) +
            -berwaldConnLie F (yt s) (lt s) (berwaldConnLie F (yt s) (yt s) (ut s)) =
          -(berwaldConnLie F (yt s) (yt s) (berwaldConnLie F (yt s) (lt s) (ut s)) +
            berwaldConnLie F (yt s) (connectionCLM F (yt s) (lt s)) (ut s)) +
          (-berwaldCurvLie F (yt s) (sprayVec F (yt s)) (lt s) (ut s) +
            berwaldConnLie F (yt s) (yt s) (berwaldConnLie F (yt s) (lt s) (ut s)) -
            berwaldConnLie F (yt s) (lt s) (berwaldConnLie F (yt s) (yt s) (ut s)) -
            (berwaldConnLie F (yt s) (berwaldConnLie F (yt s) (yt s) (lt s)) (ut s) -
              berwaldConnLie F (yt s) (connectionCLM F (yt s) (lt s)) (ut s))) := by abel
      rw [heq, h0, add_zero]
    refine (((hasDerivAt_id' s).smul hB_der).neg).congr_deriv ?_
    simp only [rhs, L₂, Wt, δcand, neg_apply, one_smul, map_sub, sub_apply, map_smul, smul_apply,
      map_neg]; module
  have hδ_der' : ∀ s : ℝ, HasDerivAt δut (rhs s (δut s)) s := fun s ↦ by
    simpa only [rhs, L₂, Wt, neg_apply, sub_eq_add_neg, add_comm, neg_add] using hδ_der s
  exact congrFun (ODE_solution_unique_univ (t₀ := (0 : ℝ)) (fun s ↦ (hLip s).lipschitzOnWith)
    (fun s ↦ ⟨hδ_der' s, mem_univ _⟩) (fun s ↦ ⟨hδcand_der s, mem_univ _⟩)
    (by dsimp only [δcand]; rw [zero_smul, neg_zero, hδ0])) t

private lemma fderiv_flowOfLipschitz_vecR_fst_snd [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {R : ℝ} {KY KR : ℝ≥0} (hVY : LipschitzWith KY (vecY F))
    (hVR : LipschitzWith KR (vecR F R)) {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hlow : ∀ y : 𝔤, 1 / 2 ≤ F y ^ 2 → F y ^ 2 ≤ 3 →
      ∀ u : 𝔤, m₁ * ‖euclEquiv 𝔤 u‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F y u u)
    {y l x : 𝔤} (hy1 : 1 / 2 < F y ^ 2) (hy3 : F y ^ 2 < 3)
    (hlR : FinslerGeometry.fundamentalTensor F y l l < m₁ * R ^ 2)
    (hxR : FinslerGeometry.fundamentalTensor F y x x < m₁ * R ^ 2) (t : ℝ) :
    fderiv ℝ (TauCeti.flowOfLipschitz (vecR F R) hVR t) (y, x) (l, 0) =
      ((TauCeti.flowOfLipschitz (vecR F R) hVR t (y, l)).2 -
          t • connectionCLM F (TauCeti.flowOfLipschitz (vecY F) hVY t y)
            (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, l)).2,
        -(t • berwaldConnLie F (TauCeti.flowOfLipschitz (vecY F) hVY t y)
            (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, l)).2
            (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, x)).2)) := by
  let Φ := TauCeti.flowOfLipschitz (vecR F R) hVR
  let yt := fun s ↦ TauCeti.flowOfLipschitz (vecY F) hVY s y
  let lt := fun s ↦ (Φ s (y, l)).2
  let xt := fun s ↦ (Φ s (y, x)).2
  have hyt_mem : ∀ s, 1 / 2 ≤ F (yt s) ^ 2 ∧ F (yt s) ^ 2 ≤ 3 := fun s ↦ by
    have hFeq := F_flowOfLipschitz_vecY_eq hF hVY y s
    exact ⟨hFeq ▸ hy1.le, hFeq ▸ hy3.le⟩
  have hyt_der : ∀ s, HasDerivAt yt (-sprayVec F (yt s)) s := fun s ↦
    (hasDerivAt_flowOfLipschitz_vecY_of_mem hF hVY hy1.le hy3.le s).2.2
  have hinv_l : ∀ s, HasDerivAt lt (-berwaldConnLie F (yt s) (yt s) (lt s)) s := fun s ↦
    (flowOfLipschitz_vecR_invariant hF hVY hVR hm₁ hlow hy1.le hy3.le hlR s).2.2.2
  have hinv_x : ∀ s, ‖euclEquiv 𝔤 (xt s)‖ ^ 2 < R ^ 2 ∧
      HasDerivAt xt (-berwaldConnLie F (yt s) (yt s) (xt s)) s := fun s ↦ by
    obtain ⟨-, h1, -, h2⟩ := flowOfLipschitz_vecR_invariant hF hVY hVR hm₁ hlow
      hy1.le hy3.le hxR s
    exact ⟨h1, h2⟩
  let δ1 := fun s ↦ (fderiv ℝ (Φ s) (y, x) (l, 0)).1
  let δ2 := fun s ↦ (fderiv ℝ (Φ s) (y, x) (l, 0)).2
  have hder_full : ∀ s, HasDerivAt (fun r ↦ fderiv ℝ (Φ r) (y, x) (l, 0))
      (fderiv ℝ (vecR F R) (Φ s (y, x)) (fderiv ℝ (Φ s) (y, x) (l, 0))) s := fun s ↦
    TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hVR ((contDiff_vecR hF R).of_le (by simp))
      (y, x) (l, 0) s
  have hfd_val : ∀ s, fderiv ℝ (vecR F R) (Φ s (y, x)) (fderiv ℝ (Φ s) (y, x) (l, 0)) =
      (-((2 : ℝ) • connectionCLM F (yt s) (δ1 s) + ⁅yt s, δ1 s⁆),
        -(berwaldConnLie F (yt s) (δ1 s) (xt s) + berwaldConnLie F (yt s) (yt s) (δ2 s))) :=
    fun s ↦ by
      have hfst : (Φ s (y, x)).1 = yt s := flowOfLipschitz_vecR_fst hVY hVR y x s
      have hFeq : F (yt s) = F y := F_flowOfLipschitz_vecY_eq hF hVY y s
      have hη := fderiv_vecR_of_mem hF R (y := (Φ s (y, x)).1)
        (by rw [hfst, hFeq]; exact hy1) (by rw [hfst, hFeq]; exact hy3) (hinv_x s).1
        (δ1 s) (δ2 s)
      rw [← hfst]
      exact hη
  have hδ1_der : ∀ s, HasDerivAt δ1
      (-((2 : ℝ) • connectionCLM F (yt s) (δ1 s) + ⁅yt s, δ1 s⁆)) s := fun s ↦
    ((ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt s (hder_full s)).congr_deriv
      (by change (fderiv ℝ (vecR F R) (Φ s (y, x)) _).1 = _; rw [hfd_val s])
  have hΦ0 : Φ 0 = id := funext (Flow.map_zero_apply Φ)
  have hδ1_0 : δ1 0 = lt 0 := by
    change (fderiv ℝ (Φ 0) (y, x) (l, 0)).1 = (Φ 0 (y, l)).2; rw [hΦ0, fderiv_id]; rfl
  have hδ1_eq : ∀ s, δ1 s = lt s - s • connectionCLM F (yt s) (lt s) :=
    variation_fst_eq_of_flat hF hflat hyt_mem hyt_der hinv_l hδ1_der hδ1_0
  have hδ2_der : ∀ s, HasDerivAt δ2
      (-(berwaldConnLie F (yt s) (lt s - s • connectionCLM F (yt s) (lt s)) (xt s) +
        berwaldConnLie F (yt s) (yt s) (δ2 s))) s := fun s ↦
    ((ContinuousLinearMap.snd ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt s (hder_full s)).congr_deriv
      (by change (fderiv ℝ (vecR F R) (Φ s (y, x)) _).2 = _; rw [hfd_val s, hδ1_eq s])
  have hδ2_0 : δ2 0 = 0 := by
    change (fderiv ℝ (Φ 0) (y, x) (l, 0)).2 = 0; rw [hΦ0, fderiv_id]; rfl
  have hδ2_eq : δ2 t = -(t • berwaldConnLie F (yt t) (lt t) (xt t)) :=
    variation_snd_eq_of_flat hF hflat hyt_mem hyt_der hinv_l (fun s ↦ (hinv_x s).2) hδ2_der hδ2_0 t
  exact Prod.ext (hδ1_eq t) hδ2_eq

private lemma landsbergLie_eq_zero_along_flow [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {R : ℝ} {KY KR : ℝ≥0} (hVY : LipschitzWith KY (vecY F))
    (hVR : LipschitzWith KR (vecR F R)) {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hlow : ∀ z : 𝔤, 1 / 2 ≤ F z ^ 2 → F z ^ 2 ≤ 3 → ∀ x : 𝔤,
      m₁ * ‖euclEquiv 𝔤 x‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F z x x)
    {y₀ l u v : 𝔤} (hFy₀ : F y₀ = 1)
    (hlR : FinslerGeometry.fundamentalTensor F y₀ l l < m₁ * R ^ 2)
    (huR : FinslerGeometry.fundamentalTensor F y₀ u u < m₁ * R ^ 2)
    (hvR : FinslerGeometry.fundamentalTensor F y₀ v v < m₁ * R ^ 2) :
    landsbergLie F y₀ l u v = 0 := by
  let yt := fun t ↦ TauCeti.flowOfLipschitz (vecY F) hVY t y₀
  let lt := fun t ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, l)).2
  let ut := fun t ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u)).2
  let vt := fun t ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, v)).2
  have hY : ∀ t, (1 / 2 ≤ F (yt t) ^ 2 ∧ F (yt t) ^ 2 ≤ 3) ∧ yt t ≠ 0 ∧
      HasDerivAt yt (-sprayVec F (yt t)) t := fun t ↦ by
    have hFeq := F_flowOfLipschitz_vecY_eq hF hVY y₀ t
    obtain ⟨hne, -, hder⟩ := hasDerivAt_flowOfLipschitz_vecY_of_mem hF hVY
      (by rw [hFy₀]; norm_num) (by rw [hFy₀]; norm_num) t
    exact ⟨⟨by rw [hFeq, hFy₀]; norm_num, by rw [hFeq, hFy₀]; norm_num⟩, hne, hder⟩
  have hinv (x : 𝔤) (hx : FinslerGeometry.fundamentalTensor F y₀ x x < m₁ * R ^ 2) (t : ℝ) :
      ‖euclEquiv 𝔤 (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, x)).2‖ ^ 2 ≤ R ^ 2 ∧
      HasDerivAt (fun s ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR s (y₀, x)).2)
        (-berwaldConnLie F (yt t) (yt t)
          (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, x)).2) t := by
    obtain ⟨-, hlt, -, hder⟩ := flowOfLipschitz_vecR_invariant hF hVY hVR hm₁ hlow
      (by rw [hFy₀]; norm_num) (by rw [hFy₀]; norm_num) hx t
    exact ⟨hlt.le, hder⟩
  have hL := hinv l hlR
  have hU := hinv u huR
  have hV := hinv v hvR
  let φ := fun t ↦ landsbergLie F (yt t) (lt t) (ut t) (vt t)
  let ψ := fun t ↦ FinslerGeometry.cartanTensor F (yt t) (ut t) (vt t) (lt t)
  have hφ_const : ∀ t, φ t = φ 0 := fun t ↦ by
    have hd : ∀ s, HasDerivAt φ 0 s := fun s ↦
      hasDerivAt_landsbergLie_eq_zero_of_flat hF hflat (hY s).2.1 (hY s).2.2
        (hU s).2 (hV s).2 (hL s).2
    exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  have hψ_lin : ∀ t, ψ t = ψ 0 - t * φ 0 := fun t ↦ by
    have hd : ∀ s, HasDerivAt (fun r ↦ ψ r + r * φ 0) 0 s := fun s ↦ by
      have h1 := hasDerivAt_cartanTensor_along hF (hY s).2.1 (hY s).2.2
        (hU s).2 (hV s).2 (hL s).2
      have h2 := (hasDerivAt_id' s).mul_const (φ 0)
      refine (h1.fun_add h2).congr_deriv ?_
      change -landsbergLie F (yt s) (lt s) (ut s) (vt s) + 1 * φ 0 = 0
      rw [← hφ_const s]
      change -φ s + 1 * φ s = 0
      ring
    have hc0 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    simp only [zero_mul, add_zero] at hc0
    linarith
  obtain ⟨M, hM⟩ := exists_cartanTensor_abs_bound hF R
  have h0 : φ 0 = 0 := eq_zero_of_affine_bounded hψ_lin (M := M) fun t ↦
    hM (yt t) (lt t) (ut t) (vt t) (hY t).1.1 (hY t).1.2 (hL t).1 (hU t).1 (hV t).1
  simpa only [φ, yt, lt, ut, vt, Flow.map_zero_apply] using h0

/-- **Theorem 1 (Vanishing of `landsbergLie`)**: If `riemannCurvature F y = 0` for all `y ≠ 0`,
then `landsbergLie F y l u v = 0` for all `y ≠ 0` and `l, u, v : 𝔤`. -/
theorem landsbergLie_eq_zero_of_flat {F : 𝔤 → ℝ} (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0) {y : 𝔤} (hy : y ≠ 0) (l u v : 𝔤) :
    landsbergLie F y l u v = 0 := by
  have : Nontrivial 𝔤 := ⟨⟨y, 0, hy⟩⟩
  let c := (F y)⁻¹
  have hc : 0 < c := inv_pos.mpr (hF.pos_of_ne_zero hy)
  let y₀ : 𝔤 := c • y
  have hFy₀ : F y₀ = 1 := by
    simp [y₀, c, hF.smul_pos hc, inv_mul_cancel₀ (hF.pos_of_ne_zero hy).ne']
  rw [← landsbergLie_smul_pos hF hy hc l u v]
  change landsbergLie F y₀ l u v = 0
  let M_norm := max (‖euclEquiv 𝔤 l‖ ^ 2) (max (‖euclEquiv 𝔤 u‖ ^ 2) (‖euclEquiv 𝔤 v‖ ^ 2))
  have hM : 0 ≤ M_norm := le_max_of_le_left (sq_nonneg _)
  obtain ⟨m₁, R, hm₁, hlow, hR_lt⟩ := exists_annulus_radius_bound hF hFy₀ hM
  obtain ⟨KY, hVY⟩ := exists_lipschitzWith_vecY hF
  obtain ⟨KR, hVR⟩ := exists_lipschitzWith_vecR hF R
  exact landsbergLie_eq_zero_along_flow hF hflat hVY hVR hm₁ hlow hFy₀
    (hR_lt l (le_max_left _ _))
    (hR_lt u ((le_max_left _ _).trans (le_max_right _ _)))
    (hR_lt v ((le_max_right _ _).trans (le_max_right _ _)))

private lemma cartanTensor_flow_eventuallyEq {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {R : ℝ} {KY KR : ℝ≥0} (hVY : LipschitzWith KY (vecY F))
    (hVR : LipschitzWith KR (vecR F R)) {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hlow : ∀ y : 𝔤, 1 / 2 ≤ F y ^ 2 → F y ^ 2 ≤ 3 →
      ∀ u : 𝔤, m₁ * ‖euclEquiv 𝔤 u‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F y u u)
    {y l u v w : 𝔤} (hy1 : 1 / 2 < F y ^ 2) (hy3 : F y ^ 2 < 3)
    (huR : FinslerGeometry.fundamentalTensor F y u u < m₁ * R ^ 2)
    (hvR : FinslerGeometry.fundamentalTensor F y v v < m₁ * R ^ 2)
    (hwR : FinslerGeometry.fundamentalTensor F y w w < m₁ * R ^ 2) (t : ℝ) :
    (fun s : ℝ ↦ FinslerGeometry.cartanTensor F (TauCeti.flowOfLipschitz (vecY F) hVY t (y + s • l))
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y + s • l, u)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y + s • l, v)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y + s • l, w)).2) =ᶠ[𝓝 0]
      fun s : ℝ ↦ FinslerGeometry.cartanTensor F (y + s • l) u v w := by
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, hF.map_zero] at hy1; norm_num at hy1
  have hline_cont : Continuous fun s : ℝ ↦ y + s • l :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hFsq_cont : Continuous fun s : ℝ ↦ F (y + s • l) ^ 2 :=
    ((isMinkowskiNorm_continuous hF).comp hline_cont).pow 2
  have hg_cont (x : 𝔤) : ContinuousAt (fun s : ℝ ↦
      FinslerGeometry.fundamentalTensor F (y + s • l) x x) 0 := by
    have hline_at : ContinuousAt (fun s : ℝ ↦ y + s • l) 0 := hline_cont.continuousAt
    rw [ContinuousAt, zero_smul, add_zero] at hline_at
    have hg_at : ContinuousAt (fun z ↦ FinslerGeometry.fundamentalTensor F z x x) y :=
      (((hF.contDiffOn_fundamentalTensor.continuousOn.clm_apply continuousOn_const).clm_apply
        continuousOn_const).continuousAt (isOpen_compl_singleton.mem_nhds hy_ne))
    change Tendsto (fun s : ℝ ↦ FinslerGeometry.fundamentalTensor F (y + s • l) x x) (𝓝 0)
      (𝓝 (FinslerGeometry.fundamentalTensor F (y + (0 : ℝ) • l) x x))
    rw [zero_smul, add_zero]
    exact hg_at.tendsto.comp hline_at
  have hev_all : ∀ᶠ s : ℝ in 𝓝 0,
      (1 / 2 < F (y + s • l) ^ 2 ∧ F (y + s • l) ^ 2 < 3) ∧
      FinslerGeometry.fundamentalTensor F (y + s • l) u u < m₁ * R ^ 2 ∧
      FinslerGeometry.fundamentalTensor F (y + s • l) v v < m₁ * R ^ 2 ∧
      FinslerGeometry.fundamentalTensor F (y + s • l) w w < m₁ * R ^ 2 :=
    ((hFsq_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using hy1))).and
      (hFsq_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hy3)))).and
      (((hg_cont u).eventually (isOpen_Iio.mem_nhds (by simpa using huR))).and
        (((hg_cont v).eventually (isOpen_Iio.mem_nhds (by simpa using hvR))).and
          ((hg_cont w).eventually (isOpen_Iio.mem_nhds (by simpa using hwR)))))
  filter_upwards [hev_all] with s hs
  let Ys := fun r ↦ TauCeti.flowOfLipschitz (vecY F) hVY r (y + s • l)
  let Us := fun r ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR r (y + s • l, u)).2
  let Vs := fun r ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR r (y + s • l, v)).2
  let Ws := fun r ↦ (TauCeti.flowOfLipschitz (vecR F R) hVR r (y + s • l, w)).2
  have hC_der : ∀ r : ℝ, HasDerivAt
      (fun τ ↦ FinslerGeometry.cartanTensor F (Ys τ) (Us τ) (Vs τ) (Ws τ)) 0 r := fun r ↦ by
    obtain ⟨hYne, -, hYder⟩ := hasDerivAt_flowOfLipschitz_vecY_of_mem hF hVY hs.1.1.le hs.1.2.le r
    have hU {x : 𝔤} (hx : FinslerGeometry.fundamentalTensor F (y + s • l) x x < m₁ * R ^ 2) :=
      (flowOfLipschitz_vecR_invariant hF hVY hVR hm₁ hlow hs.1.1.le hs.1.2.le hx r).2.2.2
    have hc := hasDerivAt_cartanTensor_along hF hYne hYder (hU hs.2.1) (hU hs.2.2.1) (hU hs.2.2.2)
    rwa [landsbergLie_eq_zero_of_flat hF hflat hYne (Ws r) (Us r) (Vs r), neg_zero] at hc
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hC_der r).differentiableAt)
    (fun r ↦ (hC_der r).deriv) t 0
  simpa only [Ys, Us, Vs, Ws, Flow.map_zero_apply] using hconst

private lemma covDeriv_flow_identity [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {R : ℝ} {KY KR : ℝ≥0} (hVY : LipschitzWith KY (vecY F))
    (hVR : LipschitzWith KR (vecR F R)) {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hlow : ∀ y : 𝔤, 1 / 2 ≤ F y ^ 2 → F y ^ 2 ≤ 3 →
      ∀ u : 𝔤, m₁ * ‖euclEquiv 𝔤 u‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F y u u)
    {y l u v w : 𝔤} (hy1 : 1 / 2 < F y ^ 2) (hy3 : F y ^ 2 < 3)
    (hlR : FinslerGeometry.fundamentalTensor F y l l < m₁ * R ^ 2)
    (huR : FinslerGeometry.fundamentalTensor F y u u < m₁ * R ^ 2)
    (hvR : FinslerGeometry.fundamentalTensor F y v v < m₁ * R ^ 2)
    (hwR : FinslerGeometry.fundamentalTensor F y w w < m₁ * R ^ 2) (t : ℝ) :
    fderiv ℝ (FinslerGeometry.cartanTensor F) y l u v w =
      fderiv ℝ (FinslerGeometry.cartanTensor F)
        (TauCeti.flowOfLipschitz (vecY F) hVY t y)
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, l)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, u)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, v)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, w)).2 +
      t * covDerivCartanLie F
        (TauCeti.flowOfLipschitz (vecY F) hVY t y)
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, l)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, u)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, v)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y, w)).2 := by
  let Φ := TauCeti.flowOfLipschitz (vecR F R) hVR
  let yt := TauCeti.flowOfLipschitz (vecY F) hVY t y
  let lt := (Φ t (y, l)).2
  let ut := (Φ t (y, u)).2
  let vt := (Φ t (y, v)).2
  let wt := (Φ t (y, w)).2
  have hΦ_diff : Differentiable ℝ (Φ t) :=
    (TauCeti.contDiff_flowOfLipschitz_apply 1 (vecR F R) hVR
      ((contDiff_vecR hF R).of_le (by simp)) t).differentiable (by simp)
  have hcomp (x : 𝔤) (hxR : FinslerGeometry.fundamentalTensor F y x x < m₁ * R ^ 2) :
      HasDerivAt (fun s : ℝ ↦ Φ t (y + s • l, x))
        (lt - t • connectionCLM F yt lt, -(t • berwaldConnLie F yt lt (Φ t (y, x)).2)) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ (y + s • l, x)) (l, 0) (0 : ℝ) := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const l).const_add y
      refine (h1.prodMk (hasDerivAt_const (0 : ℝ) x)).congr_deriv ?_
      simp only [one_smul]
    have hΦ_at : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) (y + (0 : ℝ) • l, x))
        (y + (0 : ℝ) • l, x) := by
      rw [zero_smul, add_zero]; exact (hΦ_diff (y, x)).hasFDerivAt
    have hhd := hΦ_at.comp_hasDerivAt (0 : ℝ) hline
    have hvar := fderiv_flowOfLipschitz_vecR_fst_snd hF hflat hVY hVR hm₁ hlow hy1 hy3 hlR hxR t
    rw [zero_smul, add_zero] at hhd
    exact hhd.congr_deriv hvar
  let ys := fun s : ℝ ↦ TauCeti.flowOfLipschitz (vecY F) hVY t (y + s • l)
  let us := fun s : ℝ ↦ (Φ t (y + s • l, u)).2
  let vs := fun s : ℝ ↦ (Φ t (y + s • l, v)).2
  let ws := fun s : ℝ ↦ (Φ t (y + s • l, w)).2
  have hys_der : HasDerivAt ys (lt - t • connectionCLM F yt lt) 0 := by
    have heq : ys = fun s ↦ (Φ t (y + s • l, u)).1 := funext fun s ↦
      (flowOfLipschitz_vecR_fst hVY hVR (y + s • l) u t).symm
    rw [heq]
    exact (ContinuousLinearMap.fst ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hcomp u huR)
  have hus_der : HasDerivAt us (-(t • berwaldConnLie F yt lt ut)) 0 :=
    (ContinuousLinearMap.snd ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hcomp u huR)
  have hvs_der : HasDerivAt vs (-(t • berwaldConnLie F yt lt vt)) 0 :=
    (ContinuousLinearMap.snd ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hcomp v hvR)
  have hws_der : HasDerivAt ws (-(t • berwaldConnLie F yt lt wt)) 0 :=
    (ContinuousLinearMap.snd ℝ 𝔤 𝔤).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hcomp w hwR)
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, hF.map_zero] at hy1; norm_num at hy1
  have hyt_ne : yt ≠ 0 := (hasDerivAt_flowOfLipschitz_vecY_of_mem hF hVY hy1.le hy3.le t).1
  have hys0 : ys 0 = yt := by simp only [ys, yt, zero_smul, add_zero]
  have hus0 : us 0 = ut := by simp only [us, ut, zero_smul, add_zero]
  have hvs0 : vs 0 = vt := by simp only [vs, vt, zero_smul, add_zero]
  have hws0 : ws 0 = wt := by simp only [ws, wt, zero_smul, add_zero]
  have hlhs := hasDerivAt_comp_clm_apply3
    (diffAt_compl_zero (contDiffOn_cartanTensor hF) (by rw [hys0]; exact hyt_ne))
    hys_der hus_der hvs_der hws_der
  have hrhs : HasDerivAt (fun s : ℝ ↦ FinslerGeometry.cartanTensor F (y + s • l) u v w)
      (fderiv ℝ (FinslerGeometry.cartanTensor F) y l u v w) 0 := by
    have hline_y : HasDerivAt (fun s : ℝ ↦ y + s • l) l 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const l).const_add y
    have hy0_ne : y + (0 : ℝ) • l ≠ 0 := by simpa only [zero_smul, add_zero] using hy_ne
    simpa only [zero_smul, add_zero, map_zero, zero_apply] using
      hasDerivAt_comp_clm_apply3 (diffAt_compl_zero (contDiffOn_cartanTensor hF) hy0_ne)
        hline_y (hasDerivAt_const 0 u) (hasDerivAt_const 0 v) (hasDerivAt_const 0 w)
  have heq_deriv := (hlhs.congr_of_eventuallyEq (cartanTensor_flow_eventuallyEq hF hflat hVY hVR
    hm₁ hlow (l := l) hy1 hy3 huR hvR hwR t).symm).unique hrhs
  rw [hys0, hus0, hvs0, hws0] at heq_deriv
  change fderiv ℝ (FinslerGeometry.cartanTensor F) y l u v w =
    fderiv ℝ (FinslerGeometry.cartanTensor F) yt lt ut vt wt +
      t * covDerivCartanLie F yt lt ut vt wt
  simp only [covDerivCartanLie_apply]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply]
    at heq_deriv
  linarith

private lemma covDerivCartanLie_eq_zero_along_flow [Nontrivial 𝔤] {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    {R : ℝ} {KY KR : ℝ≥0} (hVY : LipschitzWith KY (vecY F))
    (hVR : LipschitzWith KR (vecR F R)) {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hlow : ∀ z : 𝔤, 1 / 2 ≤ F z ^ 2 → F z ^ 2 ≤ 3 → ∀ x : 𝔤,
      m₁ * ‖euclEquiv 𝔤 x‖ ^ 2 ≤ FinslerGeometry.fundamentalTensor F z x x)
    {y₀ l u v w : 𝔤} (hFy₀ : F y₀ = 1)
    (hlR : FinslerGeometry.fundamentalTensor F y₀ l l < m₁ * R ^ 2)
    (huR : FinslerGeometry.fundamentalTensor F y₀ u u < m₁ * R ^ 2)
    (hvR : FinslerGeometry.fundamentalTensor F y₀ v v < m₁ * R ^ 2)
    (hwR : FinslerGeometry.fundamentalTensor F y₀ w w < m₁ * R ^ 2) :
    covDerivCartanLie F y₀ l u v w = 0 := by
  have hy₀1 : 1 / 2 < F y₀ ^ 2 := by rw [hFy₀]; norm_num
  have hy₀3 : F y₀ ^ 2 < 3 := by rw [hFy₀]; norm_num
  let Φ := TauCeti.flowOfLipschitz (vecR F R) hVR
  let yt := fun t ↦ TauCeti.flowOfLipschitz (vecY F) hVY t y₀
  let lt := fun t ↦ (Φ t (y₀, l)).2
  let ut := fun t ↦ (Φ t (y₀, u)).2
  let vt := fun t ↦ (Φ t (y₀, v)).2
  let wt := fun t ↦ (Φ t (y₀, w)).2
  let χ : ℝ → ℝ := fun t ↦
    fderiv ℝ (FinslerGeometry.cartanTensor F) (yt t) (lt t) (ut t) (vt t) (wt t)
  have hinv (x : 𝔤) (hx : FinslerGeometry.fundamentalTensor F y₀ x x < m₁ * R ^ 2) (t : ℝ) :
      FinslerGeometry.fundamentalTensor F (yt t) (Φ t (y₀, x)).2 (Φ t (y₀, x)).2 =
        FinslerGeometry.fundamentalTensor F y₀ x x ∧
      ‖euclEquiv 𝔤 (Φ t (y₀, x)).2‖ ^ 2 ≤ R ^ 2 := by
    obtain ⟨h1, h2, -, -⟩ := flowOfLipschitz_vecR_invariant hF hVY hVR hm₁ hlow
      hy₀1.le hy₀3.le hx t
    exact ⟨h1, h2.le⟩
  have hχ_lin : ∀ t : ℝ, χ t = χ 0 - t * covDerivCartanLie F y₀ l u v w := fun t ↦ by
    have hFeq : F (yt t) = F y₀ := F_flowOfLipschitz_vecY_eq hF hVY y₀ t
    have hyt1 : 1 / 2 < F (yt t) ^ 2 := by rw [hFeq, hFy₀]; norm_num
    have hyt3 : F (yt t) ^ 2 < 3 := by rw [hFeq, hFy₀]; norm_num
    have hid := covDeriv_flow_identity hF hflat hVY hVR hm₁ hlow hyt1 hyt3
      ((hinv l hlR t).1.symm ▸ hlR) ((hinv u huR t).1.symm ▸ huR)
      ((hinv v hvR t).1.symm ▸ hvR) ((hinv w hwR t).1.symm ▸ hwR) (-t)
    have hby : TauCeti.flowOfLipschitz (vecY F) hVY (-t) (yt t) = y₀ := by
      simp only [yt, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    have hbx (x : 𝔤) : (Φ (-t) (yt t, (Φ t (y₀, x)).2)).2 = x := by
      have hfst : yt t = (Φ t (y₀, x)).1 := (flowOfLipschitz_vecR_fst hVY hVR y₀ x t).symm
      rw [hfst, Prod.mk.eta, Flow.map_neg_apply_map]
    rw [hby, hbx l, hbx u, hbx v, hbx w] at hid
    have hχ0 : χ 0 = fderiv ℝ (FinslerGeometry.cartanTensor F) y₀ l u v w := by
      simp only [χ, yt, lt, ut, vt, wt, Φ, Flow.map_zero_apply]
    have hχt : fderiv ℝ (FinslerGeometry.cartanTensor F) (yt t)
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, l)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, u)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, v)).2
        (TauCeti.flowOfLipschitz (vecR F R) hVR t (y₀, w)).2 = χ t := rfl
    rw [hχt, ← hχ0] at hid
    linarith [hid]
  obtain ⟨M, hM⟩ := exists_fderiv_cartanTensor_abs_bound hF R
  exact eq_zero_of_affine_bounded hχ_lin (M := M) fun t ↦ by
    have hFeq : F (yt t) = F y₀ := F_flowOfLipschitz_vecY_eq hF hVY y₀ t
    exact hM (yt t) (lt t) (ut t) (vt t) (wt t)
      (by rw [hFeq, hFy₀]; norm_num) (by rw [hFeq, hFy₀]; norm_num)
      (hinv l hlR t).2 (hinv u huR t).2 (hinv v hvR t).2 (hinv w hwR t).2

/-- **Theorem 2 (Vanishing of `covDerivCartanLie`)**: If `riemannCurvature F y = 0` for all
`y ≠ 0`, then `covDerivCartanLie F y l u v w = 0` for all `y ≠ 0` and `l, u, v, w : 𝔤`. -/
theorem covDerivCartanLie_eq_zero_of_flat {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0) {y : 𝔤} (hy : y ≠ 0)
    (l u v w : 𝔤) :
    covDerivCartanLie F y l u v w = 0 := by
  have : Nontrivial 𝔤 := ⟨⟨y, 0, hy⟩⟩
  let c := (F y)⁻¹
  have hc : 0 < c := inv_pos.mpr (hF.pos_of_ne_zero hy)
  let y₀ : 𝔤 := c • y
  have hFy₀ : F y₀ = 1 := by
    simp [y₀, c, hF.smul_pos hc, inv_mul_cancel₀ (hF.pos_of_ne_zero hy).ne']
  rw [← mul_eq_zero_iff_left (inv_ne_zero hc.ne'), ← covDerivCartanLie_smul_pos hF hy hc]
  change covDerivCartanLie F y₀ l u v w = 0
  let M_norm := max (‖euclEquiv 𝔤 l‖ ^ 2)
    (max (‖euclEquiv 𝔤 u‖ ^ 2) (max (‖euclEquiv 𝔤 v‖ ^ 2) (‖euclEquiv 𝔤 w‖ ^ 2)))
  have hM : 0 ≤ M_norm := le_max_of_le_left (sq_nonneg _)
  obtain ⟨m₁, R, hm₁, hlow, hR_lt⟩ := exists_annulus_radius_bound hF hFy₀ hM
  obtain ⟨KY, hVY⟩ := exists_lipschitzWith_vecY hF
  obtain ⟨KR, hVR⟩ := exists_lipschitzWith_vecR hF R
  exact covDerivCartanLie_eq_zero_along_flow hF hflat hVY hVR hm₁ hlow hFy₀
    (hR_lt l (le_max_left _ _))
    (hR_lt u ((le_max_left _ _).trans (le_max_right _ _)))
    (hR_lt v (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    (hR_lt w (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))

/-- **Theorem 3 (Constancy of the Berwald Connection)**: If `1 < Module.rank ℝ 𝔤` and
`riemannCurvature F y = 0` for all `y ≠ 0`, then `berwaldConnLie F` is constant on `𝔤 \ {0}`. -/
theorem exists_berwaldConnLie_eq_const_of_flat {F : 𝔤 → ℝ}
    (hF : FinslerGeometry.IsMinkowskiNorm F)
    (hflat : ∀ y : 𝔤, y ≠ 0 → riemannCurvature F y = 0)
    (hdim : 1 < Module.rank ℝ 𝔤) :
    ∃ U : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤, ∀ y : 𝔤, y ≠ 0 → berwaldConnLie F y = U := by
  have hL : ∀ z : 𝔤, z ≠ 0 → ∀ a b c : 𝔤, landsbergLie F z a b c = 0 :=
    fun _ hz a b c ↦ landsbergLie_eq_zero_of_flat hF hflat hz a b c
  have hDC : ∀ z : 𝔤, z ≠ 0 → ∀ l u v w : 𝔤, covDerivCartanLie F z l u v w = 0 :=
    fun _ hz l u v w ↦ covDerivCartanLie_eq_zero_of_flat hF hflat hz l u v w
  have hB' : Set.EqOn (fderiv ℝ (berwaldConnLie F))
      (fun _ ↦ (0 : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)) ({(0 : 𝔤)}ᶜ : Set 𝔤) := fun z hz ↦ by
    ext a b c
    simpa only [← berwaldCurvLie_apply, zero_apply] using
      DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun
        (berwaldCurvLie_eq_zero_of_landsberg_of_covDerivCartanLie hF hL hz (hDC z hz)) a) b) c
  have hconn := isConnected_compl_singleton_of_one_lt_rank hdim (0 : 𝔤)
  have hdiff : DifferentiableOn ℝ (berwaldConnLie F) ({(0 : 𝔤)}ᶜ : Set 𝔤) :=
    (contDiffOn_berwaldConnLie hF).differentiableOn (by simp)
  obtain ⟨U, hU⟩ := isOpen_compl_singleton.exists_is_const_of_fderiv_eq_zero hconn.isPreconnected
    hdiff hB'
  exact ⟨U, fun z hz ↦ hU z hz⟩

end MainTheorems

end

end Papers.arxiv_2304_01034
