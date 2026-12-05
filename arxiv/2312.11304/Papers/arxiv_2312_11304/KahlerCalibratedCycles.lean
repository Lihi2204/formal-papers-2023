module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Chihara, "Proximal algorithm and
   calibrated cycles", arXiv:2312.11304, https://arxiv.org/abs/2312.11304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.HopfLift
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import Papers.arxiv_2312_11304.CalibratedCycles

import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass
import TauCeti.Geometry.Symplectic.Orientation

/-!
# Kähler Calibrated Cycles and `ℂP²` Fubini–Study Instantiation

Formalizes the Kähler manifold specialization of Remark 4.3 (`main.tex:262–263`) from
Ryohei Chihara, *Proximal algorithm and calibrated cycles* (`arXiv:2312.11304v1`) under standard
Lean axioms:

1. **Kähler calibrations and `4`-manifold self-duality**: `kahlerCalibration`,
   `formHodgeStar_fundamentalTwoForm_eq_self`, and `hodgeStar_fundamentalTwoForm_eq_self`.
2. **Closed pointwise-calibrated forms and Kähler `4`-manifold convergence**:
   `isL2CalibratedCycle_toH_of_closed_of_calibrated`,
   `isL2CalibratedCycle_toH_fundamentalTwoForm`,
   `inner_toH_fundamentalTwoForm_eq_l1MassNorm_of_mem`, and
   `theorem_kahler_four_proximal_convergence`.
3. **Unconditional `ℂP²` Fubini–Study witnesses**: `cpTwo_fubiniStudy_isKahlerStructure`,
   `cpTwoOrientation`, `cpTwoFubiniStudyCalibration`,
   `cpTwo_fubiniStudy_isL2CalibratedCycle_ne_zero`, `cpTwo_fubiniStudy_proximal_convergence`,
   `cpTwo_fubiniStudy_exists_proximalStepSeq_witness`, `cpTwo_fubiniStudy_unitSlice_nonempty`, and
   `cpTwo_fubiniStudy_exists_unitSlice_proximalStepSeq_witness`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2312.11304v1`, Section 4,
Remark 4.3, `main.tex:262–265`):
* `isL2CalibratedCycle_toH_of_closed_of_calibrated`, `kahlerCalibration`,
  `isL2CalibratedCycle_toH_fundamentalTwoForm`, `theorem_kahler_four_proximal_convergence`,
  `cpTwo_fubiniStudy_proximal_convergence`, `cpTwo_fubiniStudy_exists_proximalStepSeq_witness`,
  `cpTwo_fubiniStudy_exists_unitSlice_proximalStepSeq_witness`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11304

open Bundle DifferentialForm ExteriorCalculus Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### Section 1: Kähler Calibrations and Self-Duality on Kähler `4`-Manifolds -/

section KahlerCalibrationForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma fundamentalTwoForm_eq_alternatingFormEquiv_kahlerForm
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hJ : J.IsRiemannianHermitian) (x : M) :
    J.fundamentalTwoForm.1 x =
      TauCeti.alternatingFormEquiv (TangentSpace I x) 2
        ((J.almostComplexStructureAt x).kahlerForm) := by
  have hk : ((TauCeti.alternatingFormEquiv (TangentSpace I x) 2).symm
      (J.fundamentalTwoForm.1 x)) = (J.almostComplexStructureAt x).kahlerForm := by
    refine (TauCeti.AlmostComplexStructure.kahlerForm_eq_of_inner_eq (V := TangentSpace I x)
      (J := J.almostComplexStructureAt x) fun u v ↦ ?_).symm
    let α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := J.fundamentalTwoForm.1 x
    change ⟪u, v⟫ =
      ⟪(TauCeti.alternatingFormEquiv (TangentSpace I x) 2).symm α,
        exteriorPower.ιMulti ℝ 2 ![u, (J.almostComplexStructureAt x) v]⟫
    rw [TauCeti.inner_alternatingFormEquiv_symm_ιMulti,
      TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      ← TauCeti.SmoothBundleForm.eval₂_apply]
    exact (hJ.fundamentalTwoForm_eval₂_apply_right x u v).symm
  rw [← hk, LinearEquiv.apply_symm_apply]

/-- **Kähler calibration**: on any Riemannian manifold carrying a Kähler structure `J`, the
fundamental two-form `J.fundamentalTwoForm` is a smooth calibration of degree `2`. -/
def kahlerCalibration {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) : Calibration I M 2 where
  toSmoothForm := J.fundamentalTwoForm
  opNorm_le_one x := by
    rw [ContinuousForm.ofSmoothForm_apply,
      fundamentalTwoForm_eq_alternatingFormEquiv_kahlerForm hK.isRiemannianHermitian x]
    exact TauCeti.AlmostComplexStructure.norm_alternatingFormEquiv_kahlerForm_le fun u v ↦ by
      simp only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
      exact hK.isRiemannianHermitian.inner_apply x u v
  closed := by
    apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply, Submodule.coe_zero]
    exact (TauCeti.SmoothForm.isClosed_def _).mp hK.isClosed_fundamentalTwoForm

/-- Pointwise self-duality of `J.fundamentalTwoForm` on a `4`-dimensional Kähler manifold under the
symplectic orientation induced by `J.fundamentalTwoForm`. -/
theorem formHodgeStar_fundamentalTwoForm_eq_self
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    let o := hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim
    let _ := o.fact_finrank_tangentSpace x
    (o.orientationAt x).formHodgeStar
        (by rw [(o.fact_finrank_tangentSpace x).out] :
          2 + 2 = Module.finrank ℝ (TangentSpace I x))
        (J.fundamentalTwoForm.1 x) =
      J.fundamentalTwoForm.1 x := by
  intro o _
  let hnd := hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm
  let Jx := J.almostComplexStructureAt x
  have hnorm : ∀ v : TangentSpace I x, ‖Jx.toLinearMap v‖ = ‖v‖ := fun v ↦ by
    simpa only [Jx, TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ContinuousLinearMap.coe_coe] using hK.isRiemannianHermitian.norm_apply x v
  have hdim_T : Module.finrank ℝ (TangentSpace I x) = 2 * 2 := by
    rw [(o.fact_finrank_tangentSpace x).out]
  obtain ⟨b, hb⟩ := TauCeti.AlmostComplexStructure.exists_adapted_orthonormalBasis Jx hnorm 2 hdim_T
  let b2 : Module.Basis (Fin 2 × Fin 2) ℝ (TangentSpace I x) :=
    b.toBasis.reindex (finProdFinEquiv.trans (finCongr rfl)).symm
  have hb2 : ∀ i : Fin 2, b2 (i, 1) = Jx (b2 (i, 0)) := fun i ↦ by
    have hidx (a : Fin 2) :
        (finProdFinEquiv.trans (finCongr (rfl : 2 * 2 = 4))) (i, a) =
          ⟨2 * (i : ℕ) + (a : ℕ), by omega⟩ := by
      fin_cases i <;> fin_cases a <;> rfl
    dsimp only [b2]
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      OrthonormalBasis.coe_toBasis, hidx 1, hidx 0]
    exact hb i
  have htame : (hnd.symplecticFormAt x).Tames Jx :=
    (hnd.tames_iff.mp hK.isRiemannianHermitian.tames_fundamentalTwoForm) x
  have hb_ori : b.toBasis.orientation = o.orientationAt x := by
    have hre : b2.reindex (finProdFinEquiv.trans (finCongr (rfl : 2 * 2 = 4))) = b.toBasis := by
      ext i
      simp only [b2, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    rw [← hre, TauCeti.SymplecticForm.Tames.orientation_reindex htame hb2
        (by rw [(o.fact_finrank_tangentSpace x).out]) rfl,
      ← TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation hnd hdim x]
  have hJ0 : Jx (b 0) = b 1 := by
    have h0 := hb 0
    simpa using h0.symm
  have hJ2 : Jx (b 2) = b 3 := by
    have h1 := hb 1
    simpa using h1.symm
  rw [fundamentalTwoForm_eq_alternatingFormEquiv_kahlerForm hK.isRiemannianHermitian x,
    Orientation.formHodgeStar_alternatingFormEquiv,
    TauCeti.AlmostComplexStructure.hodgeStar_kahlerForm hJ0 hJ2 _ hb_ori]

/-- Global self-duality `⋆ω = ω` on a Kähler `4`-manifold. -/
theorem hodgeStar_fundamentalTwoForm_eq_self
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : Module.finrank ℝ E = 4) :
    let o := hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim
    TauCeti.SmoothForm.hodgeStar o (by rfl : 2 + 2 = 4) J.fundamentalTwoForm =
      J.fundamentalTwoForm := by
  intro o
  apply Subtype.ext
  funext x
  rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
  exact formHodgeStar_fundamentalTwoForm_eq_self hK hdim x

end KahlerCalibrationForm

/-! ### Section 2: Compact Kähler `4`-Manifold Proximal Convergence -/

section KahlerCalibratedCycles

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Any closed smooth `l`-form `α` pointwise calibrated by `φ` defines an `L²` calibrated cycle
`TauCeti.toH o hlk α` on a compact closed oriented Riemannian `m`-manifold. -/
theorem isL2CalibratedCycle_toH_of_closed_of_calibrated [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {m k l : ℕ} [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (α : TauCeti.SmoothForm I M ℝ l)
    (hclosed : TauCeti.mextDerivₗ I l α = 0)
    (hcal : ∀ x : M,
      let _ := o.fact_finrank_tangentSpace x
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((φ.toSmoothForm.1 x).wedge (α.1 x)) = (α.1 x).massNorm) :
    IsL2CalibratedCycle o hkl hlk φ (TauCeti.toH o hlk α) := by
  rw [isL2CalibratedCycle_iff_isCycle_and_mem_calibratedHodgeL2Cone]
  refine ⟨(isCycle_currentOfHodgeL2_toH_iff o hkl hlk α).mpr hclosed, ?_⟩
  rw [mem_calibratedHodgeL2Cone_iff]
  filter_upwards [hodgeL2SectionRep_toH o hlk α] with x hx
  let _ := o.fact_finrank_tangentSpace x
  rw [hx, ContinuousForm.ofSmoothForm_apply]
  exact hcal x

/-- **Remark 4.3 (`main.tex:262`)**: on a compact boundaryless Hausdorff Kähler `4`-manifold
`(M, g, J)`, the Kähler form `ω = TauCeti.toH o _ J.fundamentalTwoForm` is an `L²` calibrated
cycle for `kahlerCalibration hK` (and is non-zero whenever `M` is nonempty). -/
theorem isL2CalibratedCycle_toH_fundamentalTwoForm [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) (hdim : Module.finrank ℝ E = 4) :
    let o := hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim
    IsL2CalibratedCycle o (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
      (kahlerCalibration hK) (TauCeti.toH o (by rfl : 2 + 2 = 4) J.fundamentalTwoForm) := by
  intro o
  refine isL2CalibratedCycle_toH_of_closed_of_calibrated o rfl rfl (kahlerCalibration hK)
    J.fundamentalTwoForm ?_ fun x ↦ ?_
  · apply Subtype.ext
    rw [TauCeti.mextDerivₗ_apply, Submodule.coe_zero]
    exact (TauCeti.SmoothForm.isClosed_def _).mp hK.isClosed_fundamentalTwoForm
  · let _ := o.fact_finrank_tangentSpace x
    have hself := formHodgeStar_fundamentalTwoForm_eq_self hK hdim x
    change topFormCoeff (o.orientationAt x)
        ((by rfl : 2 + 2 = 4).trans (o.fact_finrank_tangentSpace x).out.symm)
        ((J.fundamentalTwoForm.1 x).wedge (J.fundamentalTwoForm.1 x)) =
      (J.fundamentalTwoForm.1 x).massNorm
    rw [topFormCoeff_wedge_eq_inner_formHodgeStar, hself,
      fundamentalTwoForm_eq_alternatingFormEquiv_kahlerForm hK.isRiemannianHermitian x,
      TauCeti.alternatingFormInner_alternatingFormEquiv,
      TauCeti.AlmostComplexStructure.inner_kahlerForm_self (fun u v ↦ by
        simp only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
        exact hK.isRiemannianHermitian.inner_apply x u v),
      ContinuousAlternatingMap.massNorm_alternatingFormEquiv, exteriorPower.massNorm_def,
      TauCeti.AlmostComplexStructure.norm_formDualEquiv_kahlerForm (fun u v ↦ by
        simp only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
        exact hK.isRiemannianHermitian.inner_apply x u v)]

/-- On a compact Kähler `4`-manifold, the `L²` inner product of any calibrated `L²` `2`-form
`w ∈ l2CalibratedCone` against the Kähler form `ω` equals its `L¹` mass norm `l1MassNorm o _ w`,
and is strictly positive whenever `w ≠ 0`. -/
theorem inner_toH_fundamentalTwoForm_eq_l1MassNorm_of_mem [T2Space M] [CompactSpace M]
    {J : TauCeti.SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : Module.finrank ℝ E = 4) :
    let o := hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim
    let ωK := TauCeti.toH o (by rfl : 2 + 2 = 4) J.fundamentalTwoForm
    ∀ w : TauCeti.HodgeL2 o (by rfl : 2 + 2 = 4),
      w ∈ l2CalibratedCone o (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
        (kahlerCalibration hK) →
      ⟪ωK, w⟫ = l1MassNorm o (by rfl : 2 + 2 = 4) w ∧ (w ≠ 0 → 0 < ⟪ωK, w⟫) := by
  intro o ωK w hw
  have hstar_eq : (ContinuousForm.ofSmoothForm J.fundamentalTwoForm).hodgeStar o
      (by rfl : 2 + 2 = 4) = ContinuousForm.ofSmoothForm J.fundamentalTwoForm := by
    rw [ContinuousForm.hodgeStar_ofSmoothForm, hodgeStar_fundamentalTwoForm_eq_self hK hdim]
  have hinner : ⟪ωK, w⟫ = l1MassNorm o (by rfl : 2 + 2 = 4) w := by
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    dsimp only [ωK]
    rw [← ContinuousForm.toHodgeL2_ofSmoothForm o (by rfl : 2 + 2 = 4) J.fundamentalTwoForm,
      ← hstar_eq,
      ← continuousFormHodgePairing_apply o (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
        (ContinuousForm.ofSmoothForm J.fundamentalTwoForm) w,
      continuousFormHodgePairing_eq_integral_hodgeL2SectionRep, l1MassNorm_def]
    exact integral_congr_ae ((mem_l2CalibratedCone_iff o rfl rfl (kahlerCalibration hK) w).mp hw)
  refine ⟨hinner, fun hne ↦ ?_⟩
  rw [hinner]
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hnn : 0 ≤ l1MassNorm o (by rfl : 2 + 2 = 4) w := l1MassNorm_nonneg o rfl w
  refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
  have h0_eq : ∫ x, (hodgeL2SectionRep o (by rfl : 2 + 2 = 4) w x).massNorm
      ∂(manifoldMeasure I M) = 0 := by
    simpa only [l1MassNorm_def] using h0.symm
  have hae_mass0 : ∀ᵐ x ∂(manifoldMeasure I M),
      (hodgeL2SectionRep o (by rfl : 2 + 2 = 4) w x).massNorm = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ ContinuousAlternatingMap.massNorm_nonneg _)
      (integrable_massNorm_hodgeL2SectionRep o rfl w)).mp h0_eq
  have hae_norm0 : ∀ᵐ x ∂(manifoldMeasure I M),
      fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o (by rfl : 2 + 2 = 4) w x) ^ 2 =
        0 := by
    filter_upwards [hae_mass0] with x hx
    rw [ContinuousAlternatingMap.massNorm_eq_zero_iff.mp hx, fiberEuclidNorm_zero, sq, mul_zero]
  have hnorm_sq : ‖w‖ ^ 2 = 0 := by
    rw [norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep o rfl w,
      integral_eq_zero_of_ae hae_norm0]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- **Remark 4.3 (`main.tex:262–263`)**: on any compact boundaryless Hausdorff Kähler `4`-manifold
`(M, g, J)`, every constrained calibrated proximal sequence (`0 < h`) starting at a non-zero
initial `L²` calibrated current `seq 0 ∈ l2CalibratedCone` converges weakly in `TauCeti.HodgeL2`
to a unique non-zero `L²` calibrated cycle `w_inf`. -/
theorem theorem_kahler_four_proximal_convergence [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {J : TauCeti.SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) (hdim : Module.finrank ℝ E = 4)
    {h : ℝ≥0} (hh : 0 < h)
    {seq : ℕ → TauCeti.HodgeL2
      (hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim)
      (by rfl : 2 + 2 = 4)}
    (hseq0 : seq 0 ∈ l2CalibratedCone
      (hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim)
      (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4) (kahlerCalibration hK))
    (hseq0_ne : seq 0 ≠ 0)
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy
          (hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim)
          (by rfl : 1 + 1 + 2 = 4) (by rfl : 2 + 2 = 4) u +
        TauCeti.erealIndicator
          (l2CalibratedCone
            (hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim)
            (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4) (kahlerCalibration hK) : Set _) u) h seq) :
    let o := hK.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm.orientation hdim
    let ωK := TauCeti.toH o (by rfl : 2 + 2 = 4) J.fundamentalTwoForm
    (∀ j : ℕ, seq j ∈ l2CalibratedCone o (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
      (kahlerCalibration hK)) ∧
      ∃! w_inf : TauCeti.HodgeL2 o (by rfl : 2 + 2 = 4),
        IsL2CalibratedCycle o (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
          (kahlerCalibration hK) w_inf ∧
        Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (seq j)) Filter.atTop
          (𝓝 (toWeakSpace ℝ _ w_inf)) ∧
        ⟪ωK, seq 0⟫ ≤ ⟪ωK, w_inf⟫ ∧ w_inf ≠ 0 := by
  intro o ωK
  have hcyc := isL2CalibratedCycle_toH_fundamentalTwoForm hK hdim
  have hpos_inner := (inner_toH_fundamentalTwoForm_eq_l1MassNorm_of_mem hK hdim (seq 0) hseq0).2
    hseq0_ne
  rw [inner_eq_integral_hodgeL2SectionRep o rfl ωK (seq 0)] at hpos_inner
  exact theorem_calibrated_proximal_convergence o (by rfl : 1 + 1 + 2 = 4) rfl rfl
    (kahlerCalibration hK) hh hcyc hseq0 hseq hpos_inner

end KahlerCalibratedCycles

/-! ### Section 3: Unconditional `ℂP²` Fubini–Study Instantiation and Witnesses -/

section CP2Witness

open scoped TauCeti.ComplexManifold

local instance instCP2ContinuousRiemannian :
    IsContinuousRiemannianBundle (Fin 2 → ℂ)
      (fun p : TauCeti.ComplexProjectiveSpace 2 ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Fin 2 → ℂ)) (n := ∞)

private lemma cpTwo_finrank_real : Module.finrank ℝ (Fin 2 → ℂ) = 4 := by
  rw [finrank_real_of_complex, finrank_pi, Fintype.card_fin]

private lemma cpTwo_fundamentalTwoForm_eq :
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ)
      (TauCeti.ComplexProjectiveSpace 2)).fundamentalTwoForm =
      TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2 := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ)
    (TauCeti.ComplexProjectiveSpace 2)
  have hHerm := TauCeti.ComplexProjectiveSpace.isRiemannianHermitian_ofComplexManifold 2
  have hinv := TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyKahlerFormFour 2 |>.invariant
  refine TauCeti.SmoothBundleForm.ext_eval₂ fun p u v ↦ ?_
  rw [hHerm.fundamentalTwoForm_eval₂_eq p u v,
    TauCeti.ComplexProjectiveSpace.inner_tangentSpace_eq_eval₂ 2 p (J p u) v]
  exact TauCeti.SmoothTwoForm.invariant_iff.mp hinv p u v

/-- Unconditional Kähler structure on `ℂP² = TauCeti.ComplexProjectiveSpace 2` equipped with the
Fubini–Study Riemannian metric. -/
theorem cpTwo_fubiniStudy_isKahlerStructure :
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ)
      (TauCeti.ComplexProjectiveSpace 2)).IsKahlerStructure := by
  rw [TauCeti.SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff
    (TauCeti.ComplexProjectiveSpace.isRiemannianHermitian_ofComplexManifold 2),
    cpTwo_fundamentalTwoForm_eq]
  exact TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyKahlerFormFour 2

/-- Canonical complex-manifold orientation on `ℂP² = TauCeti.ComplexProjectiveSpace 2` indexed
by `Fin 4`. -/
def cpTwoOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℂ)
      (TauCeti.ComplexProjectiveSpace 2) (Fin 4) :=
  (TauCeti.complexManifoldOrientation (Fin 2 → ℂ) (TauCeti.ComplexProjectiveSpace 2)).reindex
    (finCongr (by rw [finrank_pi, Fintype.card_fin]))

private lemma cpTwo_orientation_eq :
    (cpTwo_fubiniStudy_isKahlerStructure.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm
      ).orientation cpTwo_finrank_real = cpTwoOrientation := by
  have htame :=
    cpTwo_fubiniStudy_isKahlerStructure.isRiemannianHermitian.tames_fundamentalTwoForm
  exact TauCeti.SmoothTwoForm.Tames.orientation_eq_complexManifoldOrientation htame
    (n := 2) (by rw [finrank_pi, Fintype.card_fin])

/-- Canonical Fubini–Study Kähler calibration on `ℂP²`. -/
def cpTwoFubiniStudyCalibration :
    Calibration 𝓘(ℝ, Fin 2 → ℂ) (TauCeti.ComplexProjectiveSpace 2) 2 :=
  kahlerCalibration cpTwo_fubiniStudy_isKahlerStructure

/-- Unconditional instantiation on `ℂP²`: the Fubini–Study Kähler form `ω_FS` is a non-zero `L²`
calibrated cycle for `cpTwoFubiniStudyCalibration` under `cpTwoOrientation`. -/
theorem cpTwo_fubiniStudy_isL2CalibratedCycle_ne_zero :
    let ωFS := TauCeti.toH cpTwoOrientation (by rfl : 2 + 2 = 4)
      (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2)
    IsL2CalibratedCycle cpTwoOrientation (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
        cpTwoFubiniStudyCalibration ωFS ∧ ωFS ≠ 0 := by
  have ho : cpTwoOrientation =
      (cpTwo_fubiniStudy_isKahlerStructure.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm
        ).orientation cpTwo_finrank_real :=
    cpTwo_orientation_eq.symm
  have hcyc := isL2CalibratedCycle_toH_fundamentalTwoForm cpTwo_fubiniStudy_isKahlerStructure
    cpTwo_finrank_real
  change IsL2CalibratedCycle _ (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
    cpTwoFubiniStudyCalibration _ at hcyc
  rw [← ho, cpTwo_fundamentalTwoForm_eq] at hcyc
  refine ⟨hcyc, fun h0 ↦ ?_⟩
  have hform0 : TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2 = 0 :=
    TauCeti.toH_injective cpTwoOrientation (rfl : 2 + 2 = 4) (h0.trans (map_zero _).symm)
  have hne : (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2).1
      (Classical.arbitrary (TauCeti.ComplexProjectiveSpace 2)) ≠ 0 :=
    (TauCeti.ComplexProjectiveSpace.isNondegenerate_fubiniStudyKahlerFormFour 2).apply_ne_zero _
  exact hne (by rw [hform0]; rfl)

private lemma cpTwo_fubiniStudy_proximal_convergence_aux
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℂ) (TauCeti.ComplexProjectiveSpace 2)
      (Fin 4))
    (ho : TauCeti.SmoothTwoForm.IsNondegenerate.orientation
      cpTwo_fubiniStudy_isKahlerStructure.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm
      cpTwo_finrank_real = o)
    {h : ℝ≥0} (hh : 0 < h)
    {seq : ℕ → TauCeti.HodgeL2 o (rfl : 2 + 2 = 4)}
    (hseq0 : seq 0 ∈ l2CalibratedCone o (k := 2) (l := 2) (rfl : 2 + 2 = 4)
      (rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration)
    (hseq0_ne : seq 0 ≠ 0)
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy o (rfl : 1 + 1 + 2 = 4) (rfl : 2 + 2 = 4) u +
        TauCeti.erealIndicator
          (l2CalibratedCone o (rfl : 2 + 2 = 4) (rfl : 2 + 2 = 4)
            cpTwoFubiniStudyCalibration : Set _) u) h seq) :
    let ωFS := TauCeti.toH o (rfl : 2 + 2 = 4)
      (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2)
    (∀ j : ℕ, seq j ∈ l2CalibratedCone o (k := 2) (l := 2) (rfl : 2 + 2 = 4)
      (rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration) ∧
      ∃! w_inf : TauCeti.HodgeL2 o (rfl : 2 + 2 = 4),
        IsL2CalibratedCycle o (rfl : 2 + 2 = 4) (rfl : 2 + 2 = 4)
          cpTwoFubiniStudyCalibration w_inf ∧
        Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (seq j)) Filter.atTop
          (𝓝 (toWeakSpace ℝ _ w_inf)) ∧
        ⟪ωFS, seq 0⟫ ≤ ⟪ωFS, w_inf⟫ ∧ w_inf ≠ 0 := by
  subst ho
  dsimp only [cpTwoFubiniStudyCalibration] at hseq0 hseq ⊢
  rw [← cpTwo_fundamentalTwoForm_eq]
  exact theorem_kahler_four_proximal_convergence cpTwo_fubiniStudy_isKahlerStructure
    cpTwo_finrank_real hh hseq0 hseq0_ne hseq

/-- Unconditional Kähler proximal convergence on `ℂP²`: any constrained proximal sequence starting
at a non-zero `L²` calibrated current converges weakly to a unique non-zero `L²` calibrated
cycle. -/
theorem cpTwo_fubiniStudy_proximal_convergence {h : ℝ≥0} (hh : 0 < h)
    {seq : ℕ → TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4)}
    (hseq0 : seq 0 ∈ l2CalibratedCone cpTwoOrientation (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
      cpTwoFubiniStudyCalibration)
    (hseq0_ne : seq 0 ≠ 0)
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4)
          (by rfl : 2 + 2 = 4) u +
        TauCeti.erealIndicator
          (l2CalibratedCone cpTwoOrientation (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
            cpTwoFubiniStudyCalibration : Set _) u) h seq) :
    let ωFS := TauCeti.toH cpTwoOrientation (by rfl : 2 + 2 = 4)
      (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2)
    (∀ j : ℕ, seq j ∈ l2CalibratedCone cpTwoOrientation (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
      cpTwoFubiniStudyCalibration) ∧
      ∃! w_inf : TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4),
        IsL2CalibratedCycle cpTwoOrientation (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
          cpTwoFubiniStudyCalibration w_inf ∧
        Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (seq j)) Filter.atTop
          (𝓝 (toWeakSpace ℝ _ w_inf)) ∧
        ⟪ωFS, seq 0⟫ ≤ ⟪ωFS, w_inf⟫ ∧ w_inf ≠ 0 :=
  cpTwo_fubiniStudy_proximal_convergence_aux cpTwoOrientation cpTwo_orientation_eq
    hh hseq0 hseq0_ne hseq

/-- Joint non-vacuity witness for Theorem 4.2 on `ℂP²`: starting at the Fubini–Study form
`ω_FS`, the iterated constrained proximal sequence exists and satisfies every hypothesis of
`theorem_calibrated_proximal_convergence` and `cpTwo_fubiniStudy_proximal_convergence`. -/
theorem cpTwo_fubiniStudy_exists_proximalStepSeq_witness :
    let ωFS := TauCeti.toH cpTwoOrientation (by rfl : 2 + 2 = 4)
      (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2)
    ∃ seq : ℕ → TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4),
      seq 0 = ωFS ∧ seq 0 ≠ 0 ∧ seq 0 ∈ l2CalibratedCone cpTwoOrientation
        (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration ∧
      VariationalAnalysis.IsProximalStepSeq
        (fun u ↦ totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4)
            (by rfl : 2 + 2 = 4) u +
          TauCeti.erealIndicator
            (l2CalibratedCone cpTwoOrientation (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
              cpTwoFubiniStudyCalibration : Set _) u) (1 : ℝ≥0) seq ∧
      ∃! w_inf : TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4),
        IsL2CalibratedCycle cpTwoOrientation (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4)
          cpTwoFubiniStudyCalibration w_inf ∧
        Filter.Tendsto (fun j ↦ toWeakSpace ℝ _ (seq j)) Filter.atTop
          (𝓝 (toWeakSpace ℝ _ w_inf)) ∧
        ⟪ωFS, seq 0⟫ ≤ ⟪ωFS, w_inf⟫ ∧ w_inf ≠ 0 := by
  let ωFS := TauCeti.toH cpTwoOrientation (by rfl : 2 + 2 = 4)
    (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2)
  let f : TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4) → EReal :=
    fun u ↦ totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl u +
      TauCeti.erealIndicator
        (l2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration : Set _) u
  let seq : ℕ → TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4) :=
    fun k ↦ (TauCeti.proximalMap f (1 : ℝ≥0))^[k] ωFS
  obtain ⟨hcyc, hne⟩ := cpTwo_fubiniStudy_isL2CalibratedCycle_ne_zero
  obtain ⟨hωC, -⟩ :=
    (isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero cpTwoOrientation
      (by rfl : 1 + 1 + 2 = 4) rfl rfl cpTwoFubiniStudyCalibration ωFS).mp hcyc
  have hseq : VariationalAnalysis.IsProximalStepSeq f (1 : ℝ≥0) seq :=
    VariationalAnalysis.isProximalStepSeq_iterate_proximalMap
      (VariationalAnalysis.isProper_add_erealIndicator
        (totalVariationEnergy_ne_bot cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (l2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration).zero_mem
        (totalVariationEnergy_ne_top_zero cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl))
      (VariationalAnalysis.convex_epigraph_add_erealIndicator
        (totalVariationEnergy_ne_bot cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (convex_epigraph_totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (l2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration).convex)
      (VariationalAnalysis.lowerSemicontinuous_add_erealIndicator
        (totalVariationEnergy_ne_bot cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (lowerSemicontinuous_totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (isClosed_l2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration))
      zero_lt_one ωFS
  have hconv := cpTwo_fubiniStudy_proximal_convergence zero_lt_one hωC hne hseq
  exact ⟨seq, rfl, hne, hωC, hseq, hconv.2⟩

private lemma cpTwo_fubiniStudy_pairing_pos_aux
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 2 → ℂ) (TauCeti.ComplexProjectiveSpace 2)
      (Fin 4))
    (ho : TauCeti.SmoothTwoForm.IsNondegenerate.orientation
      cpTwo_fubiniStudy_isKahlerStructure.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm
      cpTwo_finrank_real = o) :
    0 < DifferentialForm.continuousFormHodgePairing o (rfl : 2 + 2 = 4)
      (rfl : 2 + 2 = 4)
      (ContinuousForm.ofSmoothForm cpTwoFubiniStudyCalibration.toSmoothForm)
      (TauCeti.toH o (rfl : 2 + 2 = 4)
        (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2)) := by
  subst ho
  set J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ)
    (TauCeti.ComplexProjectiveSpace 2)
  set o₀ := TauCeti.SmoothTwoForm.IsNondegenerate.orientation
    cpTwo_fubiniStudy_isKahlerStructure.isRiemannianHermitian.isNondegenerate_fundamentalTwoForm
    cpTwo_finrank_real
  have hcyc := isL2CalibratedCycle_toH_fundamentalTwoForm cpTwo_fubiniStudy_isKahlerStructure
    cpTwo_finrank_real
  obtain ⟨hωC, -⟩ :=
    (isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero o₀
      (rfl : 1 + 1 + 2 = 4) rfl rfl (kahlerCalibration cpTwo_fubiniStudy_isKahlerStructure)
      _).mp hcyc
  have hne : TauCeti.toH o₀ (rfl : 2 + 2 = 4) J.fundamentalTwoForm ≠ 0 := by
    intro h0
    have hform0 := TauCeti.toH_injective o₀ (rfl : 2 + 2 = 4) (h0.trans (map_zero _).symm)
    rw [cpTwo_fundamentalTwoForm_eq] at hform0
    have hnd :=
      (TauCeti.ComplexProjectiveSpace.isNondegenerate_fubiniStudyKahlerFormFour 2).apply_ne_zero
        (Classical.arbitrary (TauCeti.ComplexProjectiveSpace 2))
    exact hnd (by rw [hform0]; rfl)
  have h1 := (inner_toH_fundamentalTwoForm_eq_l1MassNorm_of_mem
    cpTwo_fubiniStudy_isKahlerStructure cpTwo_finrank_real _ hωC).2 hne
  have hstar : (ContinuousForm.ofSmoothForm J.fundamentalTwoForm).hodgeStar o₀
      (rfl : 2 + 2 = 4) = ContinuousForm.ofSmoothForm J.fundamentalTwoForm := by
    rw [ContinuousForm.hodgeStar_ofSmoothForm]
    exact congrArg ContinuousForm.ofSmoothForm
      (hodgeStar_fundamentalTwoForm_eq_self cpTwo_fubiniStudy_isKahlerStructure
        cpTwo_finrank_real)
  change 0 < DifferentialForm.continuousFormHodgePairing o₀ (rfl : 2 + 2 = 4)
    (rfl : 2 + 2 = 4) (ContinuousForm.ofSmoothForm J.fundamentalTwoForm)
    (TauCeti.toH o₀ (rfl : 2 + 2 = 4)
      (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2))
  rw [continuousFormHodgePairing_apply, hstar,
    ContinuousForm.toHodgeL2_ofSmoothForm o₀ (rfl : 2 + 2 = 4), ← cpTwo_fundamentalTwoForm_eq]
  exact h1

/-- Non-emptiness of `unitSliceL2CalibratedCone` with finite total variation energy on `ℂP²` by
rescaling the Fubini–Study Kähler form. -/
theorem cpTwo_fubiniStudy_unitSlice_nonempty :
    ∃ w₀ : TauCeti.HodgeL2 cpTwoOrientation (rfl : 2 + 2 = 4),
      w₀ ∈ unitSliceL2CalibratedCone cpTwoOrientation (k := 2) (l := 2)
        (rfl : 2 + 2 = 4) (rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration ∧
      totalVariationEnergy cpTwoOrientation (rfl : 1 + 1 + 2 = 4) (rfl : 2 + 2 = 4)
        w₀ ≠ ⊤ := by
  let ωFS := TauCeti.toH cpTwoOrientation (rfl : 2 + 2 = 4)
    (TauCeti.ComplexProjectiveSpace.fubiniStudyKahlerFormFour 2)
  obtain ⟨hcyc, -⟩ := cpTwo_fubiniStudy_isL2CalibratedCycle_ne_zero
  obtain ⟨hωC, hωE⟩ :=
    (isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero cpTwoOrientation
      (rfl : 1 + 1 + 2 = 4) rfl rfl cpTwoFubiniStudyCalibration ωFS).mp hcyc
  have hpair_pos : 0 < DifferentialForm.continuousFormHodgePairing cpTwoOrientation
      (rfl : 2 + 2 = 4) rfl
      (ContinuousForm.ofSmoothForm cpTwoFubiniStudyCalibration.toSmoothForm) ωFS :=
    cpTwo_fubiniStudy_pairing_pos_aux cpTwoOrientation cpTwo_orientation_eq
  let c : ℝ := (DifferentialForm.continuousFormHodgePairing cpTwoOrientation
    (rfl : 2 + 2 = 4) rfl
    (ContinuousForm.ofSmoothForm cpTwoFubiniStudyCalibration.toSmoothForm) ωFS)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hpair_pos
  refine ⟨c • ωFS, (mem_unitSliceL2CalibratedCone_iff cpTwoOrientation (by rfl : 2 + 2 = 4)
      (by rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration (c • ωFS)).mpr
      ⟨(l2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration).smul_mem
        hc_pos.le hωC, ?_⟩, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpair_pos.ne']
  · rw [totalVariationEnergy_smul_of_nonneg cpTwoOrientation (rfl : 1 + 1 + 2 = 4) rfl
      hc_pos.le ωFS, hωE, mul_zero]
    exact EReal.zero_ne_top

/-- Joint non-vacuity witness on `ℂP²` for the unit-slice weak-* subsequence compactness
theorem (`exists_strictMono_tendsto_weakDual_unitSlice_proximalStepSeq`). -/
theorem cpTwo_fubiniStudy_exists_unitSlice_proximalStepSeq_witness :
    let φ₀ := ContinuousForm.ofSmoothForm cpTwoFubiniStudyCalibration.toSmoothForm
    ∃ seq : ℕ → TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4),
      VariationalAnalysis.IsProximalStepSeq
        (fun u ↦ totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4)
            (by rfl : 2 + 2 = 4) u +
          TauCeti.erealIndicator
            (unitSliceL2CalibratedCone cpTwoOrientation (by rfl : 2 + 2 = 4)
              (by rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration) u) (1 : ℝ≥0) seq ∧
      (∀ j : ℕ, seq (j + 1) ∈ unitSliceL2CalibratedCone cpTwoOrientation
        (by rfl : 2 + 2 = 4) (by rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration) ∧
      ∃ (b : ℕ → ℕ) (T : CurrentSpace 𝓘(ℝ, Fin 2 → ℂ)
        (TauCeti.ComplexProjectiveSpace 2) 2), StrictMono b ∧
        T ∈ calibratedCurrents cpTwoOrientation (by rfl : 2 + 2 = 4)
          (by rfl : 2 + 2 = 4) cpTwoFubiniStudyCalibration ∧ T ≠ 0 ∧ T φ₀ = 1 ∧
        Filter.Tendsto (fun j ↦ currentOfHodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4)
          (by rfl : 2 + 2 = 4) (seq (b j))) Filter.atTop (𝓝 T) := by
  obtain ⟨w₀, hw₀_mem, hw₀_fin⟩ := cpTwo_fubiniStudy_unitSlice_nonempty
  let f : TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4) → EReal :=
    fun u ↦ totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl u +
      TauCeti.erealIndicator
        (unitSliceL2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration) u
  let seq : ℕ → TauCeti.HodgeL2 cpTwoOrientation (by rfl : 2 + 2 = 4) :=
    fun k ↦ (TauCeti.proximalMap f (1 : ℝ≥0))^[k] w₀
  have hseq : VariationalAnalysis.IsProximalStepSeq f (1 : ℝ≥0) seq :=
    VariationalAnalysis.isProximalStepSeq_iterate_proximalMap
      (VariationalAnalysis.isProper_add_erealIndicator
        (totalVariationEnergy_ne_bot cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        hw₀_mem hw₀_fin)
      (VariationalAnalysis.convex_epigraph_add_erealIndicator
        (totalVariationEnergy_ne_bot cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (convex_epigraph_totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (convex_unitSliceL2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration))
      (VariationalAnalysis.lowerSemicontinuous_add_erealIndicator
        (totalVariationEnergy_ne_bot cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (lowerSemicontinuous_totalVariationEnergy cpTwoOrientation (by rfl : 1 + 1 + 2 = 4) rfl)
        (isClosed_unitSliceL2CalibratedCone cpTwoOrientation rfl rfl cpTwoFubiniStudyCalibration))
      zero_lt_one w₀
  obtain ⟨hall, b, T, hb_mono, hTC, hT_ne, hT_one, htend⟩ :=
    exists_strictMono_tendsto_weakDual_unitSlice_proximalStepSeq cpTwoOrientation
      (r := 1) (by rfl : 1 + 1 + 2 = 4) rfl rfl cpTwoFubiniStudyCalibration
      zero_lt_one ⟨w₀, hw₀_mem, hw₀_fin⟩ hseq
  exact ⟨seq, hseq, hall, b, T, hb_mono, hTC, hT_ne, hT_one, htend⟩

end CP2Witness

end Papers.arxiv_2312_11304

end
