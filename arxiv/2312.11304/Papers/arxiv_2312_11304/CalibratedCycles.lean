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

public import Papers.arxiv_2312_11304.CalibratedCurrents
public import Papers.arxiv_2312_11304.TotalVariationDenoising

/-!
# Calibrated Cycles via the Constrained Proximal Algorithm

Formalizes Section 4 (`§4`, `main.tex:231–265`) of Ryohei Chihara, *Proximal algorithm and
calibrated cycles* (`arXiv:2312.11304v1`) under standard Lean axioms (with the Kähler `4`-manifold
and `ℂP²` specialization in `KahlerCalibratedCycles` and the `S²` zero-limit witness in
`SphereCalibratedWitness`):

1. **Constrained feasible cone and cycle-energy equivalence**: `l2CalibratedCone`
   (`C = {ω ∈ H | T_ω ∈ C_φ}`), `totalVariationEnergy_eq_zero_iff_isCycle`,
   `isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero`, and variational characterization
   `isProximalStepSeq_constrained_calibrated_iff` of the constrained proximal sequence.
2. **Bochner inner-product identity, Proposition 4.1, and Theorem 4.2**:
   `inner_eq_integral_hodgeL2SectionRep`, `monotone_inner_calibrated_proximalStepSeq` and
   `proposition_calibrated_proximal_inner_monotone` (Proposition 4.1, `main.tex:249–254`), and
   `theorem_calibrated_proximal_convergence` (Theorem 4.2, `main.tex:258–260`).
3. **Remark 4.3 (`main.tex:262–265`, general theory)**:
   * Weak convergence to `0` when no non-zero `L²` calibrated cycles exist
     (`tendsto_toWeakSpace_calibrated_proximalStepSeq_zero_of_no_l2CalibratedCycle`) and obstruction
     for exact calibrations (`eq_zero_of_isCalibratedCycle_of_eq_mextDeriv`).
   * Weak-* sequential compactness on the unit-pairing slice `unitSliceL2CalibratedCone`
     (`exists_strictMono_tendsto_weakDual_of_unit_calibration_pairing` and
     `exists_strictMono_tendsto_weakDual_unitSlice_proximalStepSeq`).

## Source correspondence
Corresponds to `main.tex` (`arXiv:2312.11304v1`, Section 4,
`main.tex:231–265`):
* `main.tex:232–248`: `l2CalibratedCone`, `totalVariationEnergy_eq_zero_iff_isCycle`,
  `isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero`,
  `isProximalStepSeq_constrained_calibrated_iff`.
* `main.tex:249–254` (Proposition 4.1): `monotone_inner_calibrated_proximalStepSeq`,
  `proposition_calibrated_proximal_inner_monotone`.
* `main.tex:258–260` (Theorem 4.2): `theorem_calibrated_proximal_convergence`.
* `main.tex:263–265` (Remark 4.3):
  `tendsto_toWeakSpace_calibrated_proximalStepSeq_zero_of_no_l2CalibratedCycle`,
  `unitSliceL2CalibratedCone`, `exists_strictMono_tendsto_weakDual_unitSlice_proximalStepSeq`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11304

open Bundle DifferentialForm ExteriorCalculus Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### Section 1: Constrained Feasible Cone and Variational Setup (`main.tex:231–248`) -/

section ConstrainedSetup

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l r : ℕ} [NeZero m]

/-- The feasible closed convex cone `C = {ω ∈ H | T_ω is a calibrated current}` in
`TauCeti.HodgeL2 o hlk`. -/
def l2CalibratedCone (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    PointedCone ℝ (TauCeti.HodgeL2 o hlk) :=
  calibratedHodgeL2Cone o hkl hlk φ

/-- Definitional formula for `l2CalibratedCone`. -/
theorem l2CalibratedCone_def (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    l2CalibratedCone o hkl hlk φ = calibratedHodgeL2Cone o hkl hlk φ := by
  rfl

/-- Membership in `l2CalibratedCone` is equivalent to `currentOfHodgeL2 o hkl hlk w` being a
calibrated current. -/
theorem mem_l2CalibratedCone_iff_mem_calibratedCurrents [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (w : TauCeti.HodgeL2 o hlk) :
    w ∈ l2CalibratedCone o hkl hlk φ ↔
      currentOfHodgeL2 o hkl hlk w ∈ calibratedCurrents o hkl hlk φ :=
  (currentOfHodgeL2_mem_calibratedCurrents_iff o hkl hlk φ w).symm

/-- Pointwise almost-everywhere characterization of `l2CalibratedCone`. -/
theorem mem_l2CalibratedCone_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k)
    (w : TauCeti.HodgeL2 o hlk) :
    w ∈ l2CalibratedCone o hkl hlk φ ↔
      ∀ᵐ x ∂(manifoldMeasure I M),
        let _ := o.fact_finrank_tangentSpace x
        topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          ((ContinuousForm.ofSmoothForm φ.toSmoothForm x).wedge
            (hodgeL2SectionRep o hlk w x)) =
          (hodgeL2SectionRep o hlk w x).massNorm :=
  mem_calibratedHodgeL2Cone_iff o hkl hlk φ w

/-- `l2CalibratedCone` is norm-closed in `TauCeti.HodgeL2 o hlk`. -/
theorem isClosed_l2CalibratedCone (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    IsClosed (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) :=
  isClosed_calibratedHodgeL2Cone o hkl hlk φ

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M] in
private lemma continuousForm_cast_mextDeriv_eq (r' k : ℕ) (hr' : r' + 1 = k)
    (γ : TauCeti.SmoothForm I M ℝ r') :
    ContinuousForm.ofSmoothForm
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) hr'
          (TauCeti.mextDerivₗ I r' γ)) =
      match hr' with
      | rfl => ContinuousForm.ofSmoothForm (TauCeti.mextDerivₗ I r' γ) := by
  subst hr'
  ext x v
  rw [ContinuousForm.ofSmoothForm_apply, ContinuousForm.ofSmoothForm_apply,
    TauCeti.SmoothForm.cast_apply]
  rfl

/-- An `L²` form `w` has zero total variation energy (`E(w) = 0`) if and only if its induced
current `currentOfHodgeL2 o hkl hlk w` is a cycle (`∂T_w = 0`). -/
theorem totalVariationEnergy_eq_zero_iff_isCycle
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hlk) :
    totalVariationEnergy o hrl hlk w = 0 ↔ IsCycle (currentOfHodgeL2 o hkl hlk w) := by
  obtain rfl : k = r + 1 := by omega
  rw [totalVariationEnergy_eq_zero_iff_forall_pairing o hrl hlk w, isCycle_def]
  simp only [hodgeL2Cast_rfl, currentOfHodgeL2_apply]
  constructor
  · intro h r' hr' γ
    obtain rfl : r' = r := by omega
    rw [continuousForm_cast_mextDeriv_eq r' (r' + 1) rfl γ]
    exact h γ
  · intro h γ
    have h0 := h r rfl γ
    rwa [continuousForm_cast_mextDeriv_eq r (r + 1) rfl γ] at h0

/-- `w` is an `L²` calibrated cycle if and only if `w ∈ l2CalibratedCone o hkl hlk φ` and
`totalVariationEnergy o hrl hlk w = 0`. -/
theorem isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (w : TauCeti.HodgeL2 o hlk) :
    IsL2CalibratedCycle o hkl hlk φ w ↔
      w ∈ l2CalibratedCone o hkl hlk φ ∧ totalVariationEnergy o hrl hlk w = 0 := by
  rw [isL2CalibratedCycle_iff_isCycle_and_mem_calibratedHodgeL2Cone,
    ← l2CalibratedCone_def, totalVariationEnergy_eq_zero_iff_isCycle o hrl hkl hlk w, and_comm]

/-- Minimizers of `totalVariationEnergy` constrained to `l2CalibratedCone` are precisely the `L²`
calibrated cycles. -/
theorem mem_and_isMinOn_totalVariationEnergy_l2CalibratedCone_iff [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (w : TauCeti.HodgeL2 o hlk) :
    w ∈ (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) ∧
        IsMinOn (totalVariationEnergy o hrl hlk)
          (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) w ↔
      IsL2CalibratedCycle o hkl hlk φ w := by
  rw [isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero o hrl hkl hlk φ w]
  refine and_congr_right fun _ ↦ ⟨fun hmin ↦ ?_, fun h0 u _ ↦ ?_⟩
  · refine le_antisymm ?_ (totalVariationEnergy_nonneg o hrl hlk w)
    have hle : totalVariationEnergy o hrl hlk w ≤ totalVariationEnergy o hrl hlk 0 :=
      hmin (l2CalibratedCone o hkl hlk φ).zero_mem
    rwa [totalVariationEnergy_zero] at hle
  · rw [h0]
    exact totalVariationEnergy_nonneg o hrl hlk u

/-- Variational equivalence for the cone-constrained proximal algorithm: `seq` is a proximal step
sequence for `E + erealIndicator C` iff `seq (j + 1) ∈ C` and `seq (j + 1)` minimizes
`w ↦ E(w) + ‖w - seq j‖² / (2 * h)` over `w ∈ C` at every step `j`. -/
theorem isProximalStepSeq_constrained_calibrated_iff
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {h : ℝ≥0} (hh : 0 < h) (seq : ℕ → TauCeti.HodgeL2 o hlk) :
    VariationalAnalysis.IsProximalStepSeq
        (fun u ↦ totalVariationEnergy o hrl hlk u +
          TauCeti.erealIndicator
            (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) u) h seq ↔
      ∀ j : ℕ, seq (j + 1) ∈ l2CalibratedCone o hkl hlk φ ∧
        IsMinOn (fun w : TauCeti.HodgeL2 o hlk ↦
            totalVariationEnergy o hrl hlk w + ((‖w - seq j‖ ^ 2 / (2 * h) : ℝ) : EReal))
          (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) (seq (j + 1)) := by
  rw [VariationalAnalysis.isProximalStepSeq_iff]
  refine forall_congr' fun j ↦ ?_
  rw [VariationalAnalysis.mem_moreauYosidaResolvent_add_erealIndicator_iff
    (totalVariationEnergy_ne_bot o hrl hlk) (l2CalibratedCone o hkl hlk φ).zero_mem
    (totalVariationEnergy_ne_top_zero o hrl hlk) hh]
  refine and_congr Iff.rfl ?_
  simp only [dist_eq_norm, norm_sub_rev]

/-- Every successor iterate `seq (j + 1)` of a constrained calibrated proximal step sequence belongs
to `l2CalibratedCone`. -/
theorem mem_l2CalibratedCone_succ_of_isProximalStepSeq
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {h : ℝ≥0} (hh : 0 < h) {seq : ℕ → TauCeti.HodgeL2 o hlk}
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy o hrl hlk u +
        TauCeti.erealIndicator
          (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) u) h seq)
    (j : ℕ) :
    seq (j + 1) ∈ l2CalibratedCone o hkl hlk φ :=
  ((isProximalStepSeq_constrained_calibrated_iff o hrl hkl hlk φ hh seq).mp hseq j).1

end ConstrainedSetup

/-! ### Section 2: Bochner Inner-Product Identity, Proposition 4.1, and Theorem 4.2 -/

section Prop41AndThm42

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l r : ℕ} [NeZero m]

private lemma hodgeL2SectionRep_sub (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (u v : TauCeti.HodgeL2 o hkl) :
    ∀ᵐ x ∂(manifoldMeasure I M),
      hodgeL2SectionRep o hkl (u - v) x =
        hodgeL2SectionRep o hkl u x - hodgeL2SectionRep o hkl v x := by
  have hadd := hodgeL2SectionRep_add o hkl u (-v)
  have hneg := hodgeL2SectionRep_smul o hkl (-1 : ℝ) v
  rw [neg_one_smul] at hneg
  filter_upwards [hadd, hneg] with x h1 h2
  rw [sub_eq_add_neg, h1, h2, neg_one_smul, ← sub_eq_add_neg]

private lemma polarization_hodgeL2SectionRep (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (u v : TauCeti.HodgeL2 o hkl) :
    ∀ᵐ x ∂(manifoldMeasure I M),
      TauCeti.alternatingFormInner (TangentSpace I x) k
          (hodgeL2SectionRep o hkl u x) (hodgeL2SectionRep o hkl v x) =
        (4 : ℝ)⁻¹ *
          (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl (u + v) x) ^ 2 -
            fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl (u - v) x) ^ 2) := by
  filter_upwards [hodgeL2SectionRep_add o hkl u v, hodgeL2SectionRep_sub o hkl u v]
    with x hadd hsub
  rw [hadd, hsub, fiberEuclidNorm_sq, fiberEuclidNorm_sq]
  set A := hodgeL2SectionRep o hkl u x
  set B := hodgeL2SectionRep o hkl v x
  have h1 : TauCeti.alternatingFormInner (TangentSpace I x) k (A + B) (A + B) =
      TauCeti.alternatingFormInner (TangentSpace I x) k A A +
        2 * TauCeti.alternatingFormInner (TangentSpace I x) k A B +
        TauCeti.alternatingFormInner (TangentSpace I x) k B B := by
    simp only [map_add, LinearMap.add_apply, TauCeti.alternatingFormInner_comm B A]
    ring
  have h2 : TauCeti.alternatingFormInner (TangentSpace I x) k (A - B) (A - B) =
      TauCeti.alternatingFormInner (TangentSpace I x) k A A -
        2 * TauCeti.alternatingFormInner (TangentSpace I x) k A B +
        TauCeti.alternatingFormInner (TangentSpace I x) k B B := by
    simp only [map_sub, LinearMap.sub_apply, TauCeti.alternatingFormInner_comm B A]
    ring
  rw [h1, h2]
  ring

/-- The pointwise alternating inner product of `hodgeL2SectionRep o hkl u` and
`hodgeL2SectionRep o hkl v` is integrable against `manifoldMeasure I M`. -/
theorem integrable_alternatingFormInner_hodgeL2SectionRep
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u v : TauCeti.HodgeL2 o hkl) :
    let _ : MeasurableSpace M := borel M
    Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
      (hodgeL2SectionRep o hkl u x) (hodgeL2SectionRep o hkl v x))
      (manifoldMeasure I M) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hpol_int : Integrable (fun x ↦ (4 : ℝ)⁻¹ *
      (fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl (u + v) x) ^ 2 -
        fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hkl (u - v) x) ^ 2))
      (manifoldMeasure I M) :=
    ((integrable_fiberEuclidNorm_sq_hodgeL2SectionRep o hkl (u + v)).sub
      (integrable_fiberEuclidNorm_sq_hodgeL2SectionRep o hkl (u - v))).const_mul _
  exact hpol_int.congr ((polarization_hodgeL2SectionRep o hkl u v).mono fun _ h ↦ h.symm)

/-- Hilbert inner product of `u, v : TauCeti.HodgeL2 o hkl` expressed as the Bochner integral
`∫_M ⟨u, v⟩ vol_M`. -/
theorem inner_eq_integral_hodgeL2SectionRep
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (u v : TauCeti.HodgeL2 o hkl) :
    ⟪u, v⟫ =
      @MeasureTheory.integral M ℝ _ _ (borel M) (manifoldMeasure I M)
        (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          (hodgeL2SectionRep o hkl u x) (hodgeL2SectionRep o hkl v x)) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have h1 := integrable_fiberEuclidNorm_sq_hodgeL2SectionRep o hkl (u + v)
  have h2 := integrable_fiberEuclidNorm_sq_hodgeL2SectionRep o hkl (u - v)
  rw [integral_congr_ae (polarization_hodgeL2SectionRep o hkl u v),
    integral_const_mul, integral_sub h1 h2,
    ← norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep o hkl (u + v),
    ← norm_sq_eq_integral_fiberEuclidNorm_hodgeL2SectionRep o hkl (u - v),
    norm_add_sq_real, norm_sub_sq_real]
  ring

/-- **Proposition 4.1 (`main.tex:249–254`, Hilbert inner-product form)**: for any calibrated `L²`
form `w ∈ l2CalibratedCone` with `E(w) = 0` (`0 < h`), the sequence `j ↦ ⟪w, seq j⟫` is
monotonically increasing along every constrained calibrated proximal sequence `seq`. -/
theorem monotone_inner_calibrated_proximalStepSeq
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {h : ℝ≥0} (hh : 0 < h)
    {w : TauCeti.HodgeL2 o hlk} (hwC : w ∈ l2CalibratedCone o hkl hlk φ)
    (hwE : totalVariationEnergy o hrl hlk w = 0)
    {seq : ℕ → TauCeti.HodgeL2 o hlk}
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy o hrl hlk u +
        TauCeti.erealIndicator
          (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) u) h seq) :
    Monotone (fun j ↦ ⟪w, seq j⟫) :=
  VariationalAnalysis.monotone_inner_constrained_proximalStepSeq
    (totalVariationEnergy_ne_bot o hrl hlk)
    (totalVariationEnergy_ne_top_zero o hrl hlk)
    (convex_epigraph_totalVariationEnergy o hrl hlk)
    (lowerSemicontinuous_totalVariationEnergy o hrl hlk)
    (isClosed_l2CalibratedCone o hkl hlk φ) hh hwC
    (fun u _ ↦ (totalVariationEnergy_add_le o hrl hlk u w).trans_eq (by rw [hwE, add_zero]))
    hseq

/-- **Proposition 4.1 (`main.tex:249–254`, Bochner-integral form)**: along any constrained
calibrated proximal sequence `seq`, `j ↦ ∫_M ⟨w, seq j⟩ vol_M` is monotonically increasing for
every `w ∈ l2CalibratedCone` with `E(w) = 0`. -/
theorem proposition_calibrated_proximal_inner_monotone
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {h : ℝ≥0} (hh : 0 < h)
    {w : TauCeti.HodgeL2 o hlk} (hwC : w ∈ l2CalibratedCone o hkl hlk φ)
    (hwE : totalVariationEnergy o hrl hlk w = 0)
    {seq : ℕ → TauCeti.HodgeL2 o hlk}
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy o hrl hlk u +
        TauCeti.erealIndicator
          (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) u) h seq) :
    let _ : MeasurableSpace M := borel M
    Monotone (fun j ↦ @MeasureTheory.integral M ℝ _ _ (borel M) (manifoldMeasure I M)
      (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) l
        (hodgeL2SectionRep o hlk w x) (hodgeL2SectionRep o hlk (seq j) x))) := by
  intro _
  simpa only [← inner_eq_integral_hodgeL2SectionRep o hlk w] using
    monotone_inner_calibrated_proximalStepSeq o hrl hkl hlk φ hh hwC hwE hseq

/-- **Theorem 4.2 (`main.tex:258–260`)**: if `w` is an `L²` calibrated cycle and `seq` is a
constrained calibrated proximal sequence (`0 < h`) starting at an initial `L²` calibrated current
`seq 0 ∈ l2CalibratedCone` satisfying `0 < ∫_M ⟨w, seq 0⟩ vol_M`, then every iterate `seq j` lies
in `l2CalibratedCone` and `seq` converges weakly in `TauCeti.HodgeL2 o hlk` to a unique non-zero
`L²` calibrated cycle `w_inf` with `⟪w, seq 0⟫ ≤ ⟪w, w_inf⟫`. -/
theorem theorem_calibrated_proximal_convergence [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {h : ℝ≥0} (hh : 0 < h)
    {w : TauCeti.HodgeL2 o hlk} (hw : IsL2CalibratedCycle o hkl hlk φ w)
    {seq : ℕ → TauCeti.HodgeL2 o hlk}
    (hseq0 : seq 0 ∈ l2CalibratedCone o hkl hlk φ)
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy o hrl hlk u +
        TauCeti.erealIndicator
          (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) u) h seq)
    (hpos : 0 < @MeasureTheory.integral M ℝ _ _ (borel M) (manifoldMeasure I M)
      (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) l
        (hodgeL2SectionRep o hlk w x) (hodgeL2SectionRep o hlk (seq 0) x))) :
    (∀ j : ℕ, seq j ∈ l2CalibratedCone o hkl hlk φ) ∧
      ∃! w_inf : TauCeti.HodgeL2 o hlk, IsL2CalibratedCycle o hkl hlk φ w_inf ∧
        Filter.Tendsto (fun j ↦ toWeakSpace ℝ (TauCeti.HodgeL2 o hlk) (seq j))
          Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.HodgeL2 o hlk) w_inf)) ∧
        ⟪w, seq 0⟫ ≤ ⟪w, w_inf⟫ ∧ w_inf ≠ 0 := by
  obtain ⟨hwC, hwE⟩ :=
    (isL2CalibratedCycle_iff_mem_and_totalVariationEnergy_eq_zero o hrl hkl hlk φ w).mp hw
  have hw_fin : totalVariationEnergy o hrl hlk w ≠ ⊤ := by
    rw [hwE]; exact EReal.zero_ne_top
  have hw_min : IsMinOn (totalVariationEnergy o hrl hlk)
      (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) w :=
    ((mem_and_isMinOn_totalVariationEnergy_l2CalibratedCone_iff o hrl hkl hlk φ w).mpr hw).2
  have hinner_pos : 0 < ⟪w, seq 0⟫ := by
    rwa [inner_eq_integral_hodgeL2SectionRep o hlk w (seq 0)]
  obtain ⟨w_inf, ⟨hmem, hmin, hweak, hle, hne⟩, huniq⟩ :=
    VariationalAnalysis.existsUnique_tendsto_toWeakSpace_constrained_proximalStepSeq_ne_zero
      (totalVariationEnergy_ne_bot o hrl hlk)
      (convex_epigraph_totalVariationEnergy o hrl hlk)
      (lowerSemicontinuous_totalVariationEnergy o hrl hlk)
      (isClosed_l2CalibratedCone o hkl hlk φ) hh hwC hw_fin hw_min
      (fun u _ ↦ (totalVariationEnergy_add_le o hrl hlk u w).trans_eq (by rw [hwE, add_zero]))
      hseq hinner_pos
  have hall : ∀ j : ℕ, seq j ∈ l2CalibratedCone o hkl hlk φ := fun j ↦ by
    cases j with
    | zero => exact hseq0
    | succ j => exact mem_l2CalibratedCone_succ_of_isProximalStepSeq o hrl hkl hlk φ hh hseq j
  refine ⟨hall, w_inf, ?_, ?_⟩
  · refine ⟨(mem_and_isMinOn_totalVariationEnergy_l2CalibratedCone_iff
        o hrl hkl hlk φ w_inf).mp ⟨hmem, hmin⟩, hweak, hle, hne⟩
  · rintro y ⟨hy_cyc, hy_weak, hy_le, hy_ne⟩
    obtain ⟨hy_mem, hy_min⟩ :=
      (mem_and_isMinOn_totalVariationEnergy_l2CalibratedCone_iff o hrl hkl hlk φ y).mpr hy_cyc
    exact huniq y ⟨hy_mem, hy_min, hy_weak, hy_le, hy_ne⟩

end Prop41AndThm42

/-! ### Section 3: Zero-Cycle Convergence and Unit-Slice Subsequence Compactness (Remark 4.3) -/

section RemarkZeroAndUnitSlice

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l r : ℕ} [NeZero m]

/-- **Remark 4.3 (`main.tex:263–264`)**: if a calibrated manifold `(M, φ)` admits no non-zero `L²`
calibrated cycles, then every constrained calibrated proximal sequence `seq` converges weakly in
`TauCeti.HodgeL2 o hlk` to `0`. -/
theorem tendsto_toWeakSpace_calibrated_proximalStepSeq_zero_of_no_l2CalibratedCycle [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {h : ℝ≥0} (hh : 0 < h)
    (hno : ∀ w : TauCeti.HodgeL2 o hlk, IsL2CalibratedCycle o hkl hlk φ w → w = 0)
    {seq : ℕ → TauCeti.HodgeL2 o hlk}
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy o hrl hlk u +
        TauCeti.erealIndicator
          (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) u) h seq) :
    Filter.Tendsto (fun j ↦ toWeakSpace ℝ (TauCeti.HodgeL2 o hlk) (seq j))
      Filter.atTop (𝓝 (toWeakSpace ℝ (TauCeti.HodgeL2 o hlk) (0 : TauCeti.HodgeL2 o hlk))) := by
  let C : Set (TauCeti.HodgeL2 o hlk) := l2CalibratedCone o hkl hlk φ
  have hprop := VariationalAnalysis.isProper_add_erealIndicator
    (totalVariationEnergy_ne_bot o hrl hlk) (l2CalibratedCone o hkl hlk φ).zero_mem
    (totalVariationEnergy_ne_top_zero o hrl hlk)
  have hconv := VariationalAnalysis.convex_epigraph_add_erealIndicator
    (totalVariationEnergy_ne_bot o hrl hlk) (convex_epigraph_totalVariationEnergy o hrl hlk)
    (l2CalibratedCone o hkl hlk φ).convex
  have hlsc := VariationalAnalysis.lowerSemicontinuous_add_erealIndicator
    (totalVariationEnergy_ne_bot o hrl hlk) (lowerSemicontinuous_totalVariationEnergy o hrl hlk)
    (isClosed_l2CalibratedCone o hkl hlk φ)
  have hzero_min : IsMinOn (fun u ↦ totalVariationEnergy o hrl hlk u +
      TauCeti.erealIndicator C u) Set.univ (0 : TauCeti.HodgeL2 o hlk) := by
    rw [VariationalAnalysis.isMinOn_univ_add_erealIndicator_iff
      (totalVariationEnergy_ne_bot o hrl hlk) (l2CalibratedCone o hkl hlk φ).zero_mem
      (totalVariationEnergy_ne_top_zero o hrl hlk)]
    exact ⟨(l2CalibratedCone o hkl hlk φ).zero_mem, fun u _ ↦ by
      rw [totalVariationEnergy_zero]; exact totalVariationEnergy_nonneg o hrl hlk u⟩
  have huniq : ∀ u : TauCeti.HodgeL2 o hlk,
      IsMinOn (fun v ↦ totalVariationEnergy o hrl hlk v + TauCeti.erealIndicator C v)
        Set.univ u → u = 0 := by
    intro u hu
    rw [VariationalAnalysis.isMinOn_univ_add_erealIndicator_iff
      (totalVariationEnergy_ne_bot o hrl hlk) (l2CalibratedCone o hkl hlk φ).zero_mem
      (totalVariationEnergy_ne_top_zero o hrl hlk)] at hu
    exact hno u
      ((mem_and_isMinOn_totalVariationEnergy_l2CalibratedCone_iff o hrl hkl hlk φ u).mp hu)
  exact VariationalAnalysis.tendsto_toWeakSpace_proximalStepSeq_zero_of_unique_isMinOn
    hprop hconv hlsc hh hzero_min huniq hseq

/-- An exact calibration `φ = dη` admits no non-zero calibrated cycles (`IsCalibratedCycle`). -/
theorem eq_zero_of_isCalibratedCycle_of_eq_mextDeriv [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (hr : r + 1 = k) (η : TauCeti.SmoothForm I M ℝ r)
    (hφ : φ.toSmoothForm =
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) hr
        (TauCeti.mextDerivₗ I r η))
    {T : CurrentSpace I M k} (hT : IsCalibratedCycle o hkl hlk φ T) :
    T = 0 := by
  rw [isCalibratedCycle_def, isCycle_def] at hT
  by_contra hne
  have hpos := (proposition_calcomp o hkl hlk φ).2.1 T hT.2 hne
  have hzero : T (ContinuousForm.ofSmoothForm φ.toSmoothForm) = 0 := by
    rw [hφ]
    exact hT.1 r hr η
  linarith

/-- An exact calibration `φ = dη` admits no non-zero `L²` calibrated cycles. -/
theorem eq_zero_of_isL2CalibratedCycle_of_eq_mextDeriv [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) (hr : r + 1 = k) (η : TauCeti.SmoothForm I M ℝ r)
    (hφ : φ.toSmoothForm =
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ TauCeti.SmoothForm I M ℝ q) hr
        (TauCeti.mextDerivₗ I r η))
    {w : TauCeti.HodgeL2 o hlk} (hw : IsL2CalibratedCycle o hkl hlk φ w) :
    w = 0 := by
  rw [isL2CalibratedCycle_def] at hw
  have hT0 : currentOfHodgeL2 o hkl hlk w = 0 :=
    eq_zero_of_isCalibratedCycle_of_eq_mextDeriv o hkl hlk φ hr η hφ
      ((isCalibratedCycle_def o hkl hlk φ _).mpr hw)
  exact currentOfHodgeL2_injective o hkl hlk (hT0.trans (map_zero _).symm)

/-- Unit-pairing calibrated `L²` slice
`C₁ = {ω ∈ l2CalibratedCone o hkl hlk φ | ∫_M φ ∧ ω = 1}`. -/
def unitSliceL2CalibratedCone (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    Set (TauCeti.HodgeL2 o hlk) :=
  {w : TauCeti.HodgeL2 o hlk |
    w ∈ l2CalibratedCone o hkl hlk φ ∧
      DifferentialForm.continuousFormHodgePairing o hkl hlk
        (ContinuousForm.ofSmoothForm φ.toSmoothForm) w = 1}

theorem mem_unitSliceL2CalibratedCone_iff (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) (w : TauCeti.HodgeL2 o hlk) :
    w ∈ unitSliceL2CalibratedCone o hkl hlk φ ↔
      w ∈ l2CalibratedCone o hkl hlk φ ∧
        DifferentialForm.continuousFormHodgePairing o hkl hlk
          (ContinuousForm.ofSmoothForm φ.toSmoothForm) w = 1 :=
  Iff.rfl

/-- `unitSliceL2CalibratedCone` is norm-closed in `TauCeti.HodgeL2 o hlk`. -/
theorem isClosed_unitSliceL2CalibratedCone (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    IsClosed (unitSliceL2CalibratedCone o hkl hlk φ) := by
  have heq : unitSliceL2CalibratedCone o hkl hlk φ =
      (l2CalibratedCone o hkl hlk φ : Set (TauCeti.HodgeL2 o hlk)) ∩
        (DifferentialForm.continuousFormHodgePairing o hkl hlk
          (ContinuousForm.ofSmoothForm φ.toSmoothForm)) ⁻¹' ({1} : Set ℝ) := by
    ext w
    simp only [mem_unitSliceL2CalibratedCone_iff, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact (isClosed_l2CalibratedCone o hkl hlk φ).inter
    (isClosed_singleton.preimage
      (DifferentialForm.continuousFormHodgePairing o hkl hlk
        (ContinuousForm.ofSmoothForm φ.toSmoothForm)).continuous)

/-- `unitSliceL2CalibratedCone` is convex in `TauCeti.HodgeL2 o hlk`. -/
theorem convex_unitSliceL2CalibratedCone (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (φ : Calibration I M k) :
    Convex ℝ (unitSliceL2CalibratedCone o hkl hlk φ) := by
  rintro u ⟨huC, hu1⟩ v ⟨hvC, hv1⟩ a b ha hb hab
  refine ⟨(l2CalibratedCone o hkl hlk φ).convex huC hvC ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, hu1, hv1, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

/-- **Remark 4.3 (`main.tex:264–265`, sequence form)**: any sequence `seq` in
`unitSliceL2CalibratedCone` admits a subsequence `seq ∘ a` (`StrictMono a`) whose induced currents
`currentOfHodgeL2 o hkl hlk (seq (a j))` weak-* converge in `CurrentSpace I M k` to a non-zero
calibrated current `T` satisfying `T φ₀ = 1`. -/
theorem exists_strictMono_tendsto_weakDual_of_unit_calibration_pairing [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {seq : ℕ → TauCeti.HodgeL2 o hlk}
    (hseq : ∀ j : ℕ, seq j ∈ unitSliceL2CalibratedCone o hkl hlk φ) :
    let φ₀ := ContinuousForm.ofSmoothForm φ.toSmoothForm
    ∃ (a : ℕ → ℕ) (T : CurrentSpace I M k), StrictMono a ∧
      T ∈ calibratedCurrents o hkl hlk φ ∧ T ≠ 0 ∧ T φ₀ = 1 ∧
      Filter.Tendsto (fun j ↦ currentOfHodgeL2 o hkl hlk (seq (a j))) Filter.atTop (𝓝 T) := by
  intro φ₀
  let K : Set (CurrentSpace I M k) :=
    {T : CurrentSpace I M k | T φ₀ = 1} ∩
      (calibratedCurrents o hkl hlk φ : Set (CurrentSpace I M k))
  have hK_sub : K ⊆ {T : CurrentSpace I M k |
      WeakDual.toStrongDual T ∈ Metric.closedBall (0 : StrongCurrentSpace I M k) 1} := by
    rintro T ⟨hT1, hTC⟩
    rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    have hT_le := norm_toStrongDual_le_of_mem_calibratedCurrents o hkl hlk φ hTC
    have hTeq : T φ₀ = 1 := by simpa only [Set.mem_ofPred_eq] using hT1
    rwa [hTeq] at hT_le
  have hK_closed : IsClosed K :=
    (isClosed_singleton.preimage (WeakDual.eval_continuous φ₀)).inter
      (proposition_calcomp o hkl hlk φ).1
  have hmem : ∀ j : ℕ, currentOfHodgeL2 o hkl hlk (seq j) ∈ K := fun j ↦ by
    refine ⟨?_, (mem_l2CalibratedCone_iff_mem_calibratedCurrents o hkl hlk φ _).mp (hseq j).1⟩
    rw [Set.mem_ofPred_eq, currentOfHodgeL2_apply]
    exact (hseq j).2
  obtain ⟨T, -, a, ha_mono, ha_tend⟩ :=
    (DifferentialForm.isSeqCompact_weakDual_closedBall (I := I) (M := M) (k := k) 1)
      fun j ↦ hK_sub (hmem j)
  have hTK : T ∈ K := hK_closed.mem_of_tendsto ha_tend (Eventually.of_forall fun j ↦ hmem (a j))
  have hT_one : T φ₀ = 1 := by simpa only [Set.mem_ofPred_eq] using hTK.1
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h0' : T φ₀ = 0 := by rw [h0]; rfl
    linarith
  exact ⟨a, T, ha_mono, hTK.2, hT_ne, hT_one, ha_tend⟩

/-- **Remark 4.3 (`main.tex:264–265`, proximal form)**: for any constrained proximal sequence `seq`
on `unitSliceL2CalibratedCone` (assuming `unitSliceL2CalibratedCone` contains a form of finite
total variation energy), every `seq (j + 1)` lies in `unitSliceL2CalibratedCone` and a subsequence
`seq ∘ b` (`StrictMono b`) weak-* converges in `CurrentSpace I M k` to a non-zero calibrated current
`T` satisfying `T φ₀ = 1`. -/
theorem exists_strictMono_tendsto_weakDual_unitSlice_proximalStepSeq [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hrl : r + 1 + l = m) (hkl : k + l = m) (hlk : l + k = m)
    (φ : Calibration I M k) {h : ℝ≥0} (hh : 0 < h)
    (hfin : ∃ w₀ ∈ unitSliceL2CalibratedCone o hkl hlk φ,
      totalVariationEnergy o hrl hlk w₀ ≠ ⊤)
    {seq : ℕ → TauCeti.HodgeL2 o hlk}
    (hseq : VariationalAnalysis.IsProximalStepSeq
      (fun u ↦ totalVariationEnergy o hrl hlk u +
        TauCeti.erealIndicator (unitSliceL2CalibratedCone o hkl hlk φ) u) h seq) :
    let φ₀ := ContinuousForm.ofSmoothForm φ.toSmoothForm
    (∀ j : ℕ, seq (j + 1) ∈ unitSliceL2CalibratedCone o hkl hlk φ) ∧
      ∃ (b : ℕ → ℕ) (T : CurrentSpace I M k), StrictMono b ∧
        T ∈ calibratedCurrents o hkl hlk φ ∧ T ≠ 0 ∧ T φ₀ = 1 ∧
        Filter.Tendsto (fun j ↦ currentOfHodgeL2 o hkl hlk (seq (b j))) Filter.atTop (𝓝 T) := by
  intro φ₀
  rcases hfin with ⟨w₀, hw₀_mem, hw₀_fin⟩
  have hmem_succ : ∀ j : ℕ, seq (j + 1) ∈ unitSliceL2CalibratedCone o hkl hlk φ := fun j ↦
    ((VariationalAnalysis.mem_moreauYosidaResolvent_add_erealIndicator_iff
      (totalVariationEnergy_ne_bot o hrl hlk) hw₀_mem hw₀_fin hh).mp
      ((VariationalAnalysis.isProximalStepSeq_iff.mp hseq) j)).1
  obtain ⟨a, T, ha_mono, hTC, hT_ne, hT_one, ha_tend⟩ :=
    exists_strictMono_tendsto_weakDual_of_unit_calibration_pairing o hkl hlk φ
      (seq := fun j ↦ seq (j + 1)) hmem_succ
  exact ⟨hmem_succ, fun j ↦ a j + 1, T, fun i j hij ↦ Nat.add_lt_add_right (ha_mono hij) 1,
    hTC, hT_ne, hT_one, ha_tend⟩

end RemarkZeroAndUnitSlice

end Papers.arxiv_2312_11304

end
