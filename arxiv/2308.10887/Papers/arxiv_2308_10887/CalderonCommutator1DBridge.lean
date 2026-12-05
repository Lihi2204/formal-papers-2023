module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.TLTheorem
public import Papers.arxiv_2308_10887.CalderonCommutatorL2

import PaperLib.Analysis.HarmonicAnalysis.DavidJourneCorollaries

/-!
# One-Dimensional Operator Bridge for Hilbert Transform and Calderón Commutators

This module bridges real $L^2(\mathbb{R}; \mathbb{R})$ Calderón–Zygmund operators with Vasin's
`IsVasinCZOperator` framework on `EuclideanSpace ℝ (Fin 1)` (`RSpace 1`), constructs the real
Hilbert transform `hilbertL2Real` and its 1D transports `hilbert1D` and `hilbertRaw1D`, establishes
`IsVasinCZOperator` for both the $\pi^{-1}$-normalized and raw 1D Hilbert transforms and Calderón
commutators, and proves scalar scaling laws for `localCZBounded`, `opBMOSeminorm`, and
`tildeCZOp`. All results are proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.e1D`, `Papers.arxiv_2308_10887.l2ToReal1D`,
  `Papers.arxiv_2308_10887.realToL21D`, `Papers.arxiv_2308_10887.transportOp1D`,
  `Papers.arxiv_2308_10887.transportKernel1D`,
  `Papers.arxiv_2308_10887.isVasinCZOperator_transportOp1D`: canonical $L^2(\mathbb{R}^1) \simeq
  L^2(\mathbb{R})$ operator and Vasin kernel transport.
* `Papers.arxiv_2308_10887.hilbertL2Real`, `Papers.arxiv_2308_10887.hilbert1D`,
  `Papers.arxiv_2308_10887.hilbertRaw1D`, `Papers.arxiv_2308_10887.isVasinCZOperator_hilbert1D`,
  `Papers.arxiv_2308_10887.isVasinCZOperator_hilbertRaw1D`: real 1D Hilbert transforms.
* `Papers.arxiv_2308_10887.calderonCommutator1D`,
  `Papers.arxiv_2308_10887.calderonCommutatorRaw1D`,
  `Papers.arxiv_2308_10887.isVasinCZOperator_calderonCommutator1D`,
  `Papers.arxiv_2308_10887.isVasinCZOperator_calderonCommutatorRaw1D`: 1D Calderón commutators in
  both $\pi^{-1}$-normalized and unnormalized (raw) normalizations.
* `Papers.arxiv_2308_10887.IsVasinCZOperator.const_smul`,
  `Papers.arxiv_2308_10887.opBMOSeminorm_smul_op`,
  `Papers.arxiv_2308_10887.memLMO_tildeCZOp_one_smul_iff`: scalar scaling compatibility.

## Source correspondence

* `main.tex`: §1.4 and §4.1–4.2 (1D Calderón commutators
  $\mathcal{C}_A$ and Hilbert transform $\mathcal{H}$ on $\mathbb{R}$).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_10887

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)
local notation "L2Space" d:arg => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### 1. Linear Isometric and Measure-Preserving Bridge `RSpace 1 ≃ ℝ` -/

section SpaceBridge1D

/-- Linear isometric equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
@[expose] noncomputable def e1D : RSpace 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [LinearEquiv.coe_mk, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
    rfl

@[simp] theorem e1D_apply (x : RSpace 1) : e1D x = x 0 := rfl

@[simp] theorem e1D_symm_apply (t : ℝ) : e1D.symm t = WithLp.toLp 2 fun _ ↦ t := rfl

theorem dist_e1D_eq (x y : RSpace 1) : dist x y = |x 0 - y 0| := by
  rw [← e1D.isometry.dist_eq x y, Real.dist_eq, e1D_apply, e1D_apply]

/-- Measurable equivalence induced by `e1D`. -/
@[expose] noncomputable def e1DMeas : RSpace 1 ≃ᵐ ℝ :=
  e1D.toHomeomorph.toMeasurableEquiv

@[simp] theorem e1DMeas_apply (x : RSpace 1) : e1DMeas x = x 0 := rfl

@[simp] theorem e1DMeas_symm_apply (t : ℝ) : e1DMeas.symm t = WithLp.toLp 2 fun _ ↦ t := rfl

/-- Lebesgue measure preservation for `e1D : RSpace 1 → ℝ`. -/
theorem measurePreserving_e1D : MeasurePreserving (e1D : RSpace 1 → ℝ) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 1))

/-- Lebesgue measure preservation for `e1D.symm : ℝ → RSpace 1`. -/
theorem measurePreserving_e1D_symm : MeasurePreserving (e1D.symm : ℝ → RSpace 1) volume volume := by
  refine ⟨e1D.symm.continuous.measurable, ?_⟩
  have h1 : (volume : Measure (RSpace 1)).map e1DMeas = volume := measurePreserving_e1D.map_eq
  calc (volume : Measure ℝ).map e1D.symm
      = ((volume : Measure (RSpace 1)).map e1DMeas).map e1DMeas.symm := by rw [h1]; rfl
    _ = volume := MeasurableEquiv.map_symm_map e1DMeas

/-- Coordinate-interval description of a 1D cube `Q.toSet`. -/
theorem cube1D_toSet_eq_preimage (Q : Cube 1) :
    Q.toSet = (e1D : RSpace 1 → ℝ) ⁻¹' Set.Icc (Q.c 0 - Q.ℓ / 2) (Q.c 0 + Q.ℓ / 2) := by
  ext x
  simp only [Cube.mem_toSet, mem_preimage, e1D_apply, mem_Icc, Fin.forall_fin_one, Fin.isValue]
  rw [abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Coordinate-interval description of a doubled 1D cube `(Q.dilate 2 two_pos).toSet`. -/
theorem cube1D_dilate_two_toSet_eq_preimage (Q : Cube 1) :
    (Q.dilate 2 two_pos).toSet = (e1D : RSpace 1 → ℝ) ⁻¹' Set.Icc (Q.c 0 - Q.ℓ) (Q.c 0 + Q.ℓ) := by
  rw [cube1D_toSet_eq_preimage, Cube.dilate_c, Cube.dilate_ℓ,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Pullback operator from `L2Space 1` to `Lp ℝ 2 (volume : Measure ℝ)` along `e1D.symm`. -/
@[expose] noncomputable def l2ToReal1D : L2Space 1 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
    (e1D.symm : ℝ → RSpace 1) measurePreserving_e1D_symm).toContinuousLinearMap

/-- Pullback operator from `Lp ℝ 2 (volume : Measure ℝ)` to `L2Space 1` along `e1D`. -/
@[expose] noncomputable def realToL21D : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] L2Space 1 :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
    (e1D : RSpace 1 → ℝ) measurePreserving_e1D).toContinuousLinearMap

theorem l2ToReal1D_def :
    l2ToReal1D = (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
      (e1D.symm : ℝ → RSpace 1) measurePreserving_e1D_symm).toContinuousLinearMap := rfl

theorem realToL21D_def :
    realToL21D = (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
      (e1D : RSpace 1 → ℝ) measurePreserving_e1D).toContinuousLinearMap := rfl

theorem coeFn_l2ToReal1D (f : L2Space 1) :
    (l2ToReal1D f : ℝ → ℝ) =ᵐ[volume] fun t : ℝ ↦ f (e1D.symm t) := by
  rw [l2ToReal1D_def]
  exact Lp.coeFn_compMeasurePreserving f measurePreserving_e1D_symm

theorem coeFn_realToL21D (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (realToL21D g : RSpace 1 → ℝ) =ᵐ[volume] fun x : RSpace 1 ↦ g (x 0) := by
  rw [realToL21D_def]
  exact Lp.coeFn_compMeasurePreserving g measurePreserving_e1D

theorem realToL21D_l2ToReal1D (f : L2Space 1) : realToL21D (l2ToReal1D f) = f := by
  apply Lp.ext
  have h1 := measurePreserving_e1D.quasiMeasurePreserving.ae (coeFn_l2ToReal1D f)
  filter_upwards [coeFn_realToL21D (l2ToReal1D f), h1] with x hx1 hx2
  rw [hx1, ← e1D_apply, hx2, e1D.symm_apply_apply]

theorem l2ToReal1D_realToL21D (g : Lp ℝ 2 (volume : Measure ℝ)) :
    l2ToReal1D (realToL21D g) = g := by
  apply Lp.ext
  have h1 := measurePreserving_e1D_symm.quasiMeasurePreserving.ae (coeFn_realToL21D g)
  filter_upwards [coeFn_l2ToReal1D (realToL21D g), h1] with t ht1 ht2
  rw [ht1]
  simpa only [e1D_symm_apply, Fin.isValue] using ht2

/-- Conjugated transport of a real $L^2(\mathbb{R})$ operator to `L2Space 1`. -/
@[expose] noncomputable def transportOp1D
    (Tℝ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    L2Space 1 →L[ℝ] L2Space 1 :=
  realToL21D.comp (Tℝ.comp l2ToReal1D)

theorem transportOp1D_def
    (Tℝ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :
    transportOp1D Tℝ = realToL21D.comp (Tℝ.comp l2ToReal1D) := rfl

@[simp, grind =]
theorem transportOp1D_apply
    (Tℝ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (f : L2Space 1) :
    transportOp1D Tℝ f = realToL21D (Tℝ (l2ToReal1D f)) := rfl

theorem coeFn_transportOp1D
    (Tℝ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (f : L2Space 1) :
    (transportOp1D Tℝ f : RSpace 1 → ℝ) =ᵐ[volume] fun x : RSpace 1 ↦ (Tℝ (l2ToReal1D f)) (x 0) :=
  coeFn_realToL21D (Tℝ (l2ToReal1D f))

/-- Pullback of a scalar kernel on `ℝ × ℝ` to `RSpace 1 × RSpace 1`. -/
@[expose] def transportKernel1D (Kℝ : ℝ → ℝ → ℝ) (x y : RSpace 1) : ℝ :=
  Kℝ (x 0) (y 0)

theorem transportKernel1D_def (Kℝ : ℝ → ℝ → ℝ) (x y : RSpace 1) :
    transportKernel1D Kℝ x y = Kℝ (x 0) (y 0) := rfl

@[simp, grind =]
theorem transportKernel1D_apply (Kℝ : ℝ → ℝ → ℝ) (x y : RSpace 1) :
    transportKernel1D Kℝ x y = Kℝ (x 0) (y 0) := rfl

/-- Transport of real 1D Vasin kernel estimates and off-compact-set $L^2$ kernel representation to
`IsVasinCZOperator (transportOp1D Tℝ) (transportKernel1D Kℝ)` on `L2Space 1`. -/
theorem isVasinCZOperator_transportOp1D
    {Tℝ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {Kℝ : ℝ → ℝ → ℝ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hKm : StronglyMeasurable (Function.uncurry Kℝ)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsz : ∀ x y : ℝ, x ≠ y → |Kℝ x y| ≤ C₀ * |x - y| ^ (-(1 : ℝ)))
    (hsm : ∀ x₁ x₂ y : ℝ, 2 * |x₁ - x₂| ≤ |x₁ - y| →
      |Kℝ x₁ y - Kℝ x₂ y| ≤ C * (|x₁ - x₂| ^ δ * |x₁ - y| ^ (-((1 : ℝ) + δ))))
    (hrep : ∀ (g : Lp ℝ 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → g x = 0) → ∀ᵐ x, x ∉ s → Tℝ g x = ∫ y, Kℝ x y * g y) :
    IsVasinCZOperator (transportOp1D Tℝ) (transportKernel1D Kℝ) := by
  refine ⟨⟨C₀, C, δ, ?_, hδ0, hδ1, fun x y hxy ↦ ?_, fun x₁ x₂ y h ↦ ?_⟩, fun f s hs hf ↦ ?_⟩
  · exact hKm.comp_measurable
      ((e1D.continuous.comp continuous_fst).measurable.prodMk
        (e1D.continuous.comp continuous_snd).measurable)
  · rw [transportKernel1D_apply, dist_e1D_eq, Nat.cast_one]
    exact hsz (x 0) (y 0) fun heq ↦ hxy (by ext i; fin_cases i; exact heq)
  · rw [transportKernel1D_apply, transportKernel1D_apply, dist_e1D_eq, dist_e1D_eq, Nat.cast_one]
    rw [dist_e1D_eq, dist_e1D_eq] at h
    exact hsm (x₁ 0) (x₂ 0) (y 0) h
  · let sℝ : Set ℝ := (e1D : RSpace 1 → ℝ) '' s
    have hsℝ : IsCompact sℝ := hs.image e1D.continuous
    have hvan : ∀ᵐ t : ℝ, t ∉ sℝ → l2ToReal1D f t = 0 := by
      have hpre := measurePreserving_e1D_symm.quasiMeasurePreserving.ae hf
      filter_upwards [coeFn_l2ToReal1D f, hpre] with t ht1 ht2 hnot
      rw [ht1]
      apply ht2
      intro hm
      exact hnot ⟨e1D.symm t, hm, by simp⟩
    have hrep_pre :=
      measurePreserving_e1D.quasiMeasurePreserving.ae (hrep (l2ToReal1D f) sℝ hsℝ hvan)
    filter_upwards [coeFn_transportOp1D Tℝ f, hrep_pre] with x hxT hxrep hxs
    have hx_not : x 0 ∉ sℝ := by
      rintro ⟨y, hys, hyx⟩
      apply hxs
      convert hys using 1
      ext i; fin_cases i; exact hyx.symm
    rw [hxT, ← e1D_apply, hxrep hx_not, e1D_apply]
    have hmp_meas : MeasurePreserving (e1DMeas.symm : ℝ → RSpace 1) volume volume :=
      measurePreserving_e1D_symm
    have hcov := hmp_meas.integral_comp'
      (g := fun y : RSpace 1 ↦ Kℝ (x 0) (y 0) * f y)
    simp_rw [transportKernel1D_apply]
    rw [← hcov]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_l2ToReal1D f] with t ht
    rw [ht]
    simp

/-- Scalar scaling invariance for `IsVasinCZOperator`. -/
theorem IsVasinCZOperator.const_smul {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (c : ℝ) :
    IsVasinCZOperator (c • T) (fun x y ↦ c * K x y) := by
  rcases hT with ⟨⟨C₀, C, δ, hK⟩, hrep⟩
  refine ⟨⟨‖c‖₊ * C₀, ‖c‖₊ * C, δ, ?_, hK.delta_pos, hK.delta_le_one, fun x y hxy ↦ ?_,
      fun x₁ x₂ y h ↦ ?_⟩, fun f s hs hf ↦ ?_⟩
  · exact (continuous_const.mul continuous_id :
      Continuous fun t : ℝ ↦ c * t).comp_stronglyMeasurable hK.stronglyMeasurable
  · rw [abs_mul, NNReal.coe_mul, mul_assoc, coe_nnNorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK.abs_le hxy) (abs_nonneg c)
  · rw [← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc, coe_nnNorm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK.abs_sub_le h) (abs_nonneg c)
  · filter_upwards [hrep f s hs hf, Lp.coeFn_smul c (T f)] with x hx hsm hxs
    rw [smul_apply, hsm, Pi.smul_apply, smul_eq_mul, hx hxs, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; ring

theorem ae_localCZBounded_smul_op {d : ℕ}
    (T : L2Space d →L[ℝ] L2Space d) (K : RSpace d → RSpace d → ℝ) (c : ℝ)
    (Q : Cube d) (f : RSpace d → ℝ) :
    localCZBounded (c • T) (fun x y ↦ c * K x y) Q f =ᵐ[volume]
      fun x ↦ c * localCZBounded T K Q f x := by
  filter_upwards [Lp.coeFn_smul c (T (indicatorTwoCubeLp Q f))] with x hx
  have heq : (fun y ↦ (c * K x y - c * K Q.c y) * f y) =
      fun y ↦ c * ((K x y - K Q.c y) * f y) := by ext y; ring
  rw [localCZBounded_def, localCZBounded_def, smul_apply, hx, Pi.smul_apply, smul_eq_mul,
    localCZTail_def, localCZTail_def, heq, integral_const_mul, mul_add]

theorem cubeOsc_localCZBounded_smul_op {d : ℕ}
    (T : L2Space d →L[ℝ] L2Space d) (K : RSpace d → RSpace d → ℝ) (c : ℝ)
    (Q : Cube d) (f : RSpace d → ℝ) :
    cubeOsc (localCZBounded (c • T) (fun x y ↦ c * K x y) Q f) Q =
      ‖c‖ₑ * cubeOsc (localCZBounded T K Q f) Q := by
  rw [cubeOsc_congr_ae (ae_localCZBounded_smul_op T K c Q f) Q]
  exact cubeOsc_const_smul c (localCZBounded T K Q f) Q

theorem ae_localCZBMO_smul_op {d : ℕ}
    (T : L2Space d →L[ℝ] L2Space d) (K : RSpace d → RSpace d → ℝ) (c : ℝ)
    (Q : Cube d) (f : RSpace d → ℝ) :
    localCZBMO (c • T) (fun x y ↦ c * K x y) Q f =ᵐ[volume]
      fun x ↦ c * localCZBMO T K Q f x := by
  filter_upwards [ae_localCZBounded_smul_op T K c Q (fun _ ↦ 1),
    ae_localCZBounded_smul_op T K c Q (fun y ↦ f y - cubeAvg f (Q.dilate 2 two_pos))]
    with x h1 h2
  rw [localCZBMO_def, localCZBMO_def, localCZBoundedSubAvg_def, localCZBoundedSubAvg_def, h1, h2]
  ring

theorem opBMOSeminorm_smul_op {d : ℕ}
    (T : L2Space d →L[ℝ] L2Space d) (K : RSpace d → RSpace d → ℝ) (c : ℝ) (f : RSpace d → ℝ) :
    opBMOSeminorm (c • T) (fun x y ↦ c * K x y) f = ‖c‖ₑ * opBMOSeminorm T K f := by
  rw [opBMOSeminorm_def, opBMOSeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun Q ↦ ?_
  rw [cubeOsc_congr_ae (ae_localCZBMO_smul_op T K c Q f) Q]
  change cubeOsc (c • localCZBMO T K Q f) Q = ‖c‖ₑ * cubeOsc (localCZBMO T K Q f) Q
  exact cubeOsc_const_smul c (localCZBMO T K Q f) Q

theorem memLMO_tildeCZOp_one_smul_iff {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {c : ℝ} (hc : c ≠ 0) :
    MemLMO (tildeCZOp (c • T) (fun x y ↦ c * K x y) (fun _ ↦ 1)) ↔
      MemLMO (tildeCZOp T K (fun _ ↦ 1)) := by
  rw [memLMO_tildeCZOp_one_iff (hT.const_smul c), memLMO_tildeCZOp_one_iff hT]
  have hsup : (⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) *
        cubeOsc (localCZBounded (c • T) (fun x y ↦ c * K x y) Q (fun _ ↦ 1)) Q) =
      ‖c‖ₑ * ⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) *
        cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q := by
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun Q ↦ ?_
    rw [cubeOsc_localCZBounded_smul_op]; ac_rfl
  rw [hsup]
  have hc_pos : (0 : ℝ≥0∞) < ‖c‖ₑ := eNorm_pos.mpr hc
  have hc_top : ‖c‖ₑ ≠ ∞ := eNorm_ne_top
  constructor
  · intro hlt
    by_contra hnot
    have htop : (⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) *
        cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q) = ∞ := by
      simpa using hnot
    rw [htop, ENNReal.mul_top hc_pos.ne'] at hlt
    exact (lt_self_iff_false ∞).mp hlt
  · intro hlt
    exact ENNReal.mul_lt_top hc_top.lt_top hlt

end SpaceBridge1D

/-! ### 2. Real Hilbert Transform on $L^2(\mathbb{R})$ and `RSpace 1` -/

section Hilbert1D

private lemma integrable_bounded_mul_compact_lp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Lp E 2 (volume : Measure ℝ)) {s : Set ℝ} (hs : IsCompact s)
    (hf : ∀ᵐ y, y ∉ s → f y = 0) {K : ℝ → ℝ} (hKm : Measurable K)
    {M : ℝ} (hM : ∀ y ∈ s, |K y| ≤ M) :
    Integrable (fun y : ℝ ↦ K y • f y) volume := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
  have hf_int_s : IntegrableOn (f : ℝ → E) s volume :=
    ((Lp.memLp f).restrict s).integrable (by norm_num)
  have hf_int : Integrable (f : ℝ → E) volume := by
    have hi : Integrable (s.indicator (f : ℝ → E)) volume :=
      (integrable_indicator_iff hs.measurableSet).2 hf_int_s
    refine hi.congr ?_
    filter_upwards [hf] with y hy
    by_cases hym : y ∈ s
    · simp [hym]
    · simp [hym, hy hym]
  refine (hf_int.norm.const_mul (max M 0)).mono'
    (hKm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hf] with y hy
  by_cases hym : y ∈ s
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM y hym).trans (le_max_left M 0)) (norm_nonneg (f y))
  · simp [hy hym]

/-- Real-valuedness of `MeasureTheory.hilbertTransform` on real $L^2$ inputs. -/
theorem hilbertTransform_real_im_eq_zero (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, (MeasureTheory.hilbertTransform (realToComplexLp f) x).im = 0 := by
  let conjCLM : ℂ →L⋆[ℂ] ℂ :=
    { toFun := starRingEnd ℂ
      map_add' := map_add _
      map_smul' _ _ := by simp
      cont := Complex.continuous_conj }
  let J : Lp ℂ 2 (volume : Measure ℝ) →SL[starRingEnd ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    conjCLM.compLpL 2 (volume : Measure ℝ)
  have hJ_ae : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
      (J u : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ starRingEnd ℂ (u x) := fun u ↦
    (ContinuousLinearMap.coeFn_compLpL conjCLM u).mono fun x hx ↦ by simpa [conjCLM] using hx
  let S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun u := J (MeasureTheory.hilbertTransform (J u))
      map_add' _ _ := by simp [map_add]
      map_smul' _ _ := by simp [map_smulₛₗ]
      cont := J.continuous.comp (MeasureTheory.hilbertTransform.continuous.comp J.continuous) }
  have hS_eq : S = MeasureTheory.hilbertTransform := by
    refine MeasureTheory.eq_hilbertTransform_of_distributional_pairing fun φ ψ ↦ ?_
    rw [MeasureTheory.lpToDistribution_apply, MeasureTheory.hilbertDistOp_apply]
    have hJ_φ : J (MeasureTheory.testFunctionToLpComplex φ) =
        MeasureTheory.testFunctionToLpComplex φ := by
      apply Lp.ext
      filter_upwards [hJ_ae (MeasureTheory.testFunctionToLpComplex φ),
        MeasureTheory.coeFn_testFunctionToLpComplex φ] with x h1 h2
      rw [h1, h2, Complex.conj_ofReal]
    have hpair_real :
        starRingEnd ℂ (∫ x : ℝ, MeasureTheory.hilbertTransform
          (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ)) =
          ∫ x : ℝ, MeasureTheory.hilbertTransform
            (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ) := by
      have hint_real : Integrable (fun x : ℝ ↦ hilbertSmoothApply φ x * ψ x) volume :=
        ((continuous_hilbertSmoothApply φ).mul ψ.continuous).integrable_of_hasCompactSupport
          ψ.hasCompactSupport.mul_left
      have hcongr : ∫ x : ℝ, MeasureTheory.hilbertTransform
          (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ) =
          ∫ x : ℝ, ((hilbertSmoothApply φ x * ψ x : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_hilbertTransform_testFunction_eq φ] with x hx
        rw [hx, Complex.ofReal_mul]
      have hclm := Complex.ofRealCLM.integral_comp_comm hint_real
      simp only [Complex.ofRealCLM_apply] at hclm
      rw [hcongr, hclm, Complex.conj_ofReal]
    have hS_int : ∫ x : ℝ, S (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ) =
        starRingEnd ℂ (∫ x : ℝ, MeasureTheory.hilbertTransform
          (MeasureTheory.testFunctionToLpComplex φ) x * (ψ x : ℂ)) := by
      change ∫ x : ℝ, J (MeasureTheory.hilbertTransform
        (J (MeasureTheory.testFunctionToLpComplex φ))) x * (ψ x : ℂ) = _
      rw [hJ_φ, ← MeasureTheory.inner_testFunctionToLpComplex,
        ← MeasureTheory.inner_testFunctionToLpComplex, L2.inner_def, L2.inner_def,
        ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [MeasureTheory.coeFn_testFunctionToLpComplex ψ,
        hJ_ae (MeasureTheory.hilbertTransform
          (MeasureTheory.testFunctionToLpComplex φ))] with x h1 h2
      rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2]
      simp [mul_comm]
    rw [hS_int, hpair_real]
  have hJf : J (realToComplexLp f) = realToComplexLp f := by
    apply Lp.ext
    filter_upwards [hJ_ae (realToComplexLp f), coeFn_realToComplexLp f] with x h1 h2
    rw [h1, h2, Complex.conj_ofReal]
  have hcomm : J (MeasureTheory.hilbertTransform (realToComplexLp f)) =
      MeasureTheory.hilbertTransform (realToComplexLp f) := by
    have h1 := DFunLike.congr_fun hS_eq (realToComplexLp f)
    dsimp [S] at h1
    rwa [hJf] at h1
  filter_upwards [Lp.ext_iff.mp hcomm,
    hJ_ae (MeasureTheory.hilbertTransform (realToComplexLp f))] with x h1 h2
  rw [h2] at h1
  have him := congrArg Complex.im h1
  simp only [Complex.conj_im] at him
  linarith

/-- Real-valued bounded Hilbert transform
$H_{\mathbb{R}} : L^2(\mathbb{R}; \mathbb{R}) \toL[\mathbb{R}] L^2(\mathbb{R}; \mathbb{R})$. -/
@[expose] noncomputable def hilbertL2Real :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  complexToRealLp.comp (MeasureTheory.hilbertTransform.restrictScalars ℝ |>.comp realToComplexLp)

theorem hilbertL2Real_def :
    hilbertL2Real = complexToRealLp.comp
      (MeasureTheory.hilbertTransform.restrictScalars ℝ |>.comp realToComplexLp) := rfl

@[simp, grind =]
theorem hilbertL2Real_apply (f : Lp ℝ 2 (volume : Measure ℝ)) :
    hilbertL2Real f = complexToRealLp (MeasureTheory.hilbertTransform (realToComplexLp f)) := rfl

theorem coeFn_hilbertL2Real (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (hilbertL2Real f : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ (MeasureTheory.hilbertTransform (realToComplexLp f) x).re := by
  rw [hilbertL2Real_apply]
  exact coeFn_complexToRealLp _

theorem coeFn_realToComplexLp_hilbertL2Real (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (realToComplexLp (hilbertL2Real f) : ℝ → ℂ) =ᵐ[volume]
      (MeasureTheory.hilbertTransform (realToComplexLp f) : ℝ → ℂ) := by
  filter_upwards [coeFn_realToComplexLp (hilbertL2Real f), coeFn_hilbertL2Real f,
    hilbertTransform_real_im_eq_zero f] with x h1 h2 him
  rw [h1, h2]
  exact Complex.ext rfl (by simp [him])

/-- Real $\pi^{-1}$-normalized Hilbert kernel $(\pi (x - y))^{-1}$. -/
@[expose] noncomputable def hilbertKernelReal (x y : ℝ) : ℝ :=
  (Real.pi * (x - y))⁻¹

theorem hilbertKernelReal_def (x y : ℝ) :
    hilbertKernelReal x y = (Real.pi * (x - y))⁻¹ := rfl

/-- Raw (unnormalized) real Hilbert kernel $(x - y)^{-1}$. -/
@[expose] noncomputable def hilbertRawKernelReal (x y : ℝ) : ℝ :=
  (x - y)⁻¹

theorem hilbertRawKernelReal_def (x y : ℝ) :
    hilbertRawKernelReal x y = (x - y)⁻¹ := rfl

theorem hilbertRawKernelReal_eq_pi_mul (x y : ℝ) :
    hilbertRawKernelReal x y = Real.pi * hilbertKernelReal x y := by
  rw [hilbertRawKernelReal_def, hilbertKernelReal_def, mul_inv]
  rcases eq_or_ne (x - y) 0 with h0 | hne
  · simp [h0]
  · field_simp [Real.pi_ne_zero, hne]

/-- Off-support singular integral formula for `hilbertL2Real`. -/
theorem ae_hilbertL2Real_eq_integral (f : Lp ℝ 2 (volume : Measure ℝ)) {s : Set ℝ}
    (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → hilbertL2Real f x = ∫ y, hilbertKernelReal x y * f y := by
  have hfC : ∀ᵐ x : ℝ, x ∉ s → (realToComplexLp f) x = 0 := by
    filter_upwards [coeFn_realToComplexLp f, hf] with x h1 h2 hx
    rw [h1, h2 hx, Complex.ofReal_zero]
  filter_upwards [coeFn_hilbertL2Real f,
    MeasureTheory.ae_hilbertTransform_eq_integral (realToComplexLp f) hs hfC] with x hxR hxC hxs
  rw [hxR, hxC hxs]
  have hint_c : Integrable (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) • realToComplexLp f y)
      volume := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact integrable_bounded_mul_compact_lp (realToComplexLp f) hs hfC
        (continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv
        (M := 0) fun _ hm ↦ False.elim hm
    · have hδ : 0 < Metric.infDist x s :=
        (hs.isClosed.notMem_iff_infDist_pos hne).1 hxs
      refine integrable_bounded_mul_compact_lp (realToComplexLp f) hs hfC
        (continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv
        (M := (Real.pi * Metric.infDist x s)⁻¹) fun y hy ↦ ?_
      rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos]
      have hdist : Metric.infDist x s ≤ |x - y| := by
        simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem hy
      exact inv_anti₀ (mul_pos Real.pi_pos hδ)
        (mul_le_mul_of_nonneg_left hdist Real.pi_pos.le)
  have hcomp := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hcomp
  rw [← hcomp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_realToComplexLp f] with y hy
  simp only [hy, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, hilbertKernelReal_def]

/-- 1D transport of `hilbertL2Real` to `L2Space 1`. -/
@[expose] noncomputable def hilbert1D : L2Space 1 →L[ℝ] L2Space 1 :=
  transportOp1D hilbertL2Real

/-- 1D transport of `hilbertKernelReal` to `RSpace 1`. -/
@[expose] noncomputable def hilbertKernel1D : RSpace 1 → RSpace 1 → ℝ :=
  transportKernel1D hilbertKernelReal

theorem hilbert1D_def : hilbert1D = transportOp1D hilbertL2Real := rfl

theorem hilbertKernel1D_def : hilbertKernel1D = transportKernel1D hilbertKernelReal := rfl

/-- Raw (unnormalized) real Hilbert transform $\pi \cdot H_{\mathbb{R}}$ on $L^2(\mathbb{R})$. -/
@[expose] noncomputable def hilbertRawL2Real :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Real.pi • hilbertL2Real

/-- 1D transport of `hilbertRawL2Real` to `L2Space 1`. -/
@[expose] noncomputable def hilbertRaw1D : L2Space 1 →L[ℝ] L2Space 1 :=
  transportOp1D hilbertRawL2Real

/-- 1D transport of `hilbertRawKernelReal` to `RSpace 1`. -/
@[expose] noncomputable def hilbertRawKernel1D : RSpace 1 → RSpace 1 → ℝ :=
  transportKernel1D hilbertRawKernelReal

theorem hilbertRawL2Real_def : hilbertRawL2Real = Real.pi • hilbertL2Real := rfl
theorem hilbertRaw1D_def : hilbertRaw1D = transportOp1D hilbertRawL2Real := rfl
theorem hilbertRawKernel1D_def :
    hilbertRawKernel1D = transportKernel1D hilbertRawKernelReal := rfl

theorem hilbertRaw1D_eq_pi_smul : hilbertRaw1D = Real.pi • hilbert1D := by
  ext f : 1
  simp [hilbertRaw1D_def, hilbert1D_def, hilbertRawL2Real_def, transportOp1D_apply]

theorem hilbertRawKernel1D_eq_pi_mul (x y : RSpace 1) :
    hilbertRawKernel1D x y = Real.pi * hilbertKernel1D x y :=
  hilbertRawKernelReal_eq_pi_mul (x 0) (y 0)

/-- `hilbert1D` is a Vasin Calderón–Zygmund operator on `L2Space 1` with kernel `hilbertKernel1D`
and smoothness exponent `δ = 1`. -/
theorem isVasinCZOperator_hilbert1D : IsVasinCZOperator hilbert1D hilbertKernel1D := by
  have hKm : StronglyMeasurable (Function.uncurry hilbertKernelReal) :=
    ((continuous_const.mul (continuous_fst.sub continuous_snd)).measurable.inv).stronglyMeasurable
  have hsz : ∀ x y : ℝ, x ≠ y →
      |hilbertKernelReal x y| ≤ Real.pi⁻¹.toNNReal * |x - y| ^ (-(1 : ℝ)) :=
    fun x y hxy ↦ by
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      rw [hilbertKernelReal_def, Real.coe_toNNReal _ (inv_nonneg.mpr Real.pi_pos.le), abs_inv,
        abs_mul, abs_of_pos Real.pi_pos, mul_inv, Real.rpow_neg_one]
  have hsm : ∀ x₁ x₂ y : ℝ, 2 * |x₁ - x₂| ≤ |x₁ - y| →
      |hilbertKernelReal x₁ y - hilbertKernelReal x₂ y| ≤
        (2 * Real.pi⁻¹).toNNReal * (|x₁ - x₂| ^ (1 : ℝ) * |x₁ - y| ^ (-((1 : ℝ) + 1))) :=
    fun x₁ x₂ y h ↦ by
      rcases eq_or_lt_of_le (abs_nonneg (x₁ - x₂)) with h0 | hpos
      · have heq : x₁ = x₂ := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
        subst heq; simp [Real.rpow_one]
      · have h1y : 0 < |x₁ - y| := lt_of_lt_of_le (by positivity) h
        have h2y_ge : |x₁ - y| / 2 ≤ |x₂ - y| := by
          have htri : |x₁ - y| ≤ |x₁ - x₂| + |x₂ - y| := by
            simpa [Real.dist_eq] using dist_triangle x₁ x₂ y
          linarith
        have h2y : 0 < |x₂ - y| := lt_of_lt_of_le (half_pos h1y) h2y_ge
        have h1ne : x₁ - y ≠ 0 := fun hz ↦ h1y.ne' (by rw [hz, abs_zero])
        have h2ne : x₂ - y ≠ 0 := fun hz ↦ h2y.ne' (by rw [hz, abs_zero])
        rw [hilbertKernelReal_def, hilbertKernelReal_def,
          Real.coe_toNNReal _ (by positivity), Real.rpow_one,
          show -((1 : ℝ) + 1) = -(2 : ℝ) by ring, Real.rpow_neg (abs_nonneg _), Real.rpow_two]
        have heq : (Real.pi * (x₁ - y))⁻¹ - (Real.pi * (x₂ - y))⁻¹ =
            Real.pi⁻¹ * ((x₂ - x₁) / ((x₁ - y) * (x₂ - y))) := by
          field_simp [Real.pi_ne_zero, h1ne, h2ne]; ring
        rw [heq, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_mul,
          abs_sub_comm x₂ x₁]
        have hden : |x₁ - y| ^ 2 / 2 ≤ |x₁ - y| * |x₂ - y| := by nlinarith
        calc Real.pi⁻¹ * (|x₁ - x₂| / (|x₁ - y| * |x₂ - y|))
            ≤ Real.pi⁻¹ * (|x₁ - x₂| / (|x₁ - y| ^ 2 / 2)) := by gcongr
          _ = 2 * Real.pi⁻¹ * (|x₁ - x₂| * (|x₁ - y| ^ 2)⁻¹) := by
              field_simp [Real.pi_ne_zero, h1y.ne']
  exact isVasinCZOperator_transportOp1D hKm zero_lt_one le_rfl hsz hsm ae_hilbertL2Real_eq_integral

/-- `hilbertRaw1D` is a Vasin Calderón–Zygmund operator on `L2Space 1` with kernel
`hilbertRawKernel1D`. -/
theorem isVasinCZOperator_hilbertRaw1D : IsVasinCZOperator hilbertRaw1D hilbertRawKernel1D := by
  have heq : hilbertRawKernel1D = fun x y ↦ Real.pi * hilbertKernel1D x y := by
    ext x y; exact hilbertRawKernel1D_eq_pi_mul x y
  rw [hilbertRaw1D_eq_pi_smul, heq]
  exact isVasinCZOperator_hilbert1D.const_smul Real.pi

end Hilbert1D

/-! ### 3. 1D Calderón Commutator Operators on `L2Space 1` -/

section CalderonCommutator1D

/-- Real $\pi^{-1}$-normalized first Calderón commutator kernel on `ℝ`. -/
@[expose] noncomputable def calderonCommutatorKernelReal (A : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2)

theorem calderonCommutatorKernelReal_def (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorKernelReal A x y = Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2) := rfl

/-- Raw (unnormalized) real first Calderón commutator kernel $(A(x) - A(y)) / (x - y)^2$ on `ℝ`. -/
@[expose] noncomputable def calderonCommutatorRawKernelReal (A : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (A x - A y) / (x - y) ^ 2

theorem calderonCommutatorRawKernelReal_def (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorRawKernelReal A x y = (A x - A y) / (x - y) ^ 2 := rfl

theorem calderonCommutatorRawKernelReal_eq_pi_mul (A : ℝ → ℝ) (x y : ℝ) :
    calderonCommutatorRawKernelReal A x y = Real.pi * calderonCommutatorKernelReal A x y := by
  rw [calderonCommutatorRawKernelReal_def, calderonCommutatorKernelReal_def]
  field_simp [Real.pi_ne_zero]

/-- Off-support singular integral formula for `calderonCommutatorL2Real A hA`. -/
theorem ae_calderonCommutatorL2Real_eq_integral (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (f : Lp ℝ 2 (volume : Measure ℝ)) {s : Set ℝ} (hs : IsCompact s)
    (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → calderonCommutatorL2Real A hA f x =
      ∫ y, calderonCommutatorKernelReal A x y * f y := by
  have hrep := (isCalderonZygmundOperator_calderonCommutatorL2 A hA).2.1
  have hfC : ∀ᵐ x : ℝ, x ∉ s → (realToComplexLp f) x = 0 := by
    filter_upwards [coeFn_realToComplexLp f, hf] with x h1 h2 hx
    rw [h1, h2 hx, Complex.ofReal_zero]
  filter_upwards [coeFn_calderonCommutatorL2Real A hA f,
    hrep (realToComplexLp f) s hs hfC] with x hxR hxC hxs
  have hxC' := hxC hxs
  change (calderonCommutatorL2 A hA (realToComplexLp f) : ℝ → ℂ) x = _ at hxC'
  rw [hxR, hxC']
  have hint_c : Integrable (fun y : ℝ ↦
      (calderonCommutatorKernel A x y • ContinuousLinearMap.id ℝ ℂ) (realToComplexLp f y))
      volume := by
    have hK_m : Measurable fun y : ℝ ↦ Real.pi⁻¹ * ((A x - A y) / (x - y) ^ 2) :=
      continuous_const.measurable.mul
        (((continuous_const.sub hA.continuous).measurable).div
          ((continuous_const.sub continuous_id).pow 2).measurable)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine (integrable_bounded_mul_compact_lp (realToComplexLp f) hs hfC hK_m
        (M := 0) fun _ hm ↦ False.elim hm).congr (.of_forall fun y ↦ ?_)
      simp [calderonCommutatorKernel_apply, Complex.real_smul]
    · have hδ : 0 < Metric.infDist x s :=
        (hs.isClosed.notMem_iff_infDist_pos hne).1 hxs
      refine (integrable_bounded_mul_compact_lp (realToComplexLp f) hs hfC hK_m
        (M := Real.pi⁻¹ * (L : ℝ) * (Metric.infDist x s)⁻¹) fun y hy ↦ ?_).congr
        (.of_forall fun y ↦ ?_)
      · have hdist : Metric.infDist x s ≤ |x - y| := by
          simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem hy
        have hxy_pos : 0 < |x - y| := hδ.trans_le hdist
        have hlip : |A x - A y| ≤ (L : ℝ) * |x - y| := by
          simpa [Real.dist_eq] using hA.dist_le_mul x y
        rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_pow]
        calc Real.pi⁻¹ * (|A x - A y| / |x - y| ^ 2)
            ≤ Real.pi⁻¹ * (((L : ℝ) * |x - y|) / |x - y| ^ 2) := by gcongr
          _ = Real.pi⁻¹ * (L : ℝ) * |x - y|⁻¹ := by
              rw [sq]; field_simp [hxy_pos.ne']
          _ ≤ Real.pi⁻¹ * (L : ℝ) * (Metric.infDist x s)⁻¹ := by
              gcongr
      · simp [calderonCommutatorKernel_apply, Complex.real_smul]
  have hcomp := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hcomp
  rw [← hcomp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_realToComplexLp f] with y hy
  simp only [smul_apply, ContinuousLinearMap.id_apply, calderonCommutatorKernel_apply,
    smul_eq_mul, hy, ← Complex.ofReal_mul, Complex.ofReal_re,
    calderonCommutatorKernelReal_def]

/-- 1D transport of `calderonCommutatorL2Real A hA` to `L2Space 1`. -/
@[expose] noncomputable def calderonCommutator1D (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    L2Space 1 →L[ℝ] L2Space 1 :=
  transportOp1D (calderonCommutatorL2Real A hA)

/-- 1D transport of `calderonCommutatorKernelReal A` to `RSpace 1`. -/
@[expose] noncomputable def calderonCommutatorKernel1D (A : ℝ → ℝ) : RSpace 1 → RSpace 1 → ℝ :=
  transportKernel1D (calderonCommutatorKernelReal A)

theorem calderonCommutator1D_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonCommutator1D A hA = transportOp1D (calderonCommutatorL2Real A hA) := rfl

theorem calderonCommutatorKernel1D_def (A : ℝ → ℝ) :
    calderonCommutatorKernel1D A = transportKernel1D (calderonCommutatorKernelReal A) := rfl

/-- Raw (unnormalized) real first Calderón commutator $\pi \cdot \mathcal{C}_A^{\mathbb{R}}$ on
$L^2(\mathbb{R})$. -/
@[expose] noncomputable def calderonCommutatorRawL2Real (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Real.pi • calderonCommutatorL2Real A hA

/-- 1D transport of `calderonCommutatorRawL2Real A hA` to `L2Space 1`. -/
@[expose] noncomputable def calderonCommutatorRaw1D (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    L2Space 1 →L[ℝ] L2Space 1 :=
  transportOp1D (calderonCommutatorRawL2Real A hA)

/-- 1D transport of `calderonCommutatorRawKernelReal A` to `RSpace 1`. -/
@[expose] noncomputable def calderonCommutatorRawKernel1D (A : ℝ → ℝ) : RSpace 1 → RSpace 1 → ℝ :=
  transportKernel1D (calderonCommutatorRawKernelReal A)

theorem calderonCommutatorRawL2Real_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonCommutatorRawL2Real A hA = Real.pi • calderonCommutatorL2Real A hA := rfl

theorem calderonCommutatorRaw1D_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonCommutatorRaw1D A hA = transportOp1D (calderonCommutatorRawL2Real A hA) := rfl

theorem calderonCommutatorRawKernel1D_def (A : ℝ → ℝ) :
    calderonCommutatorRawKernel1D A = transportKernel1D (calderonCommutatorRawKernelReal A) := rfl

theorem calderonCommutatorRaw1D_eq_pi_smul (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    calderonCommutatorRaw1D A hA = Real.pi • calderonCommutator1D A hA := by
  ext f : 1
  simp [calderonCommutatorRaw1D_def, calderonCommutator1D_def, calderonCommutatorRawL2Real_def,
    transportOp1D_apply]

theorem calderonCommutatorRawKernel1D_eq_pi_mul (A : ℝ → ℝ) (x y : RSpace 1) :
    calderonCommutatorRawKernel1D A x y = Real.pi * calderonCommutatorKernel1D A x y :=
  calderonCommutatorRawKernelReal_eq_pi_mul A (x 0) (y 0)

/-- `calderonCommutator1D A hA` is a Vasin Calderón–Zygmund operator on `L2Space 1` with kernel
`calderonCommutatorKernel1D A` and smoothness exponent `δ = 1`. -/
theorem isVasinCZOperator_calderonCommutator1D (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    IsVasinCZOperator (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) := by
  have hK_c := isStandardCZKernel_calderonCommutatorKernel hA
  have hKm : StronglyMeasurable (Function.uncurry (calderonCommutatorKernelReal A)) := by
    have hme : Measurable (Function.uncurry (calderonCommutatorKernelReal A)) :=
      continuous_const.measurable.mul
        (((hA.continuous.comp continuous_fst).measurable.sub
          (hA.continuous.comp continuous_snd).measurable).div
          ((continuous_fst.sub continuous_snd).pow 2).measurable)
    exact hme.stronglyMeasurable
  have hsz : ∀ x y : ℝ, x ≠ y → |calderonCommutatorKernelReal A x y| ≤
      (Real.pi⁻¹.toNNReal * L : ℝ≥0) * |x - y| ^ (-(1 : ℝ)) := fun x y hxy ↦ by
    have h1 := hK_c.2.2.2.1 x y hxy
    rw [calderonCommutatorKernel_apply, Complex.norm_real, Real.norm_eq_abs, Module.finrank_self,
      Nat.cast_one, Real.dist_eq] at h1
    rw [calderonCommutatorKernelReal_def]
    exact h1
  have hsm : ∀ x₁ x₂ y : ℝ, 2 * |x₁ - x₂| ≤ |x₁ - y| →
      |calderonCommutatorKernelReal A x₁ y - calderonCommutatorKernelReal A x₂ y| ≤
        (max (Real.pi⁻¹.toNNReal * (14 * L))
          ((Real.pi⁻¹.toNNReal * L) * (1 + 2 ^ 1) * 2) : ℝ≥0) *
          (|x₁ - x₂| ^ (1 : ℝ) * |x₁ - y| ^ (-((1 : ℝ) + 1))) := fun x₁ x₂ y h ↦ by
    rcases lt_or_eq_of_le h with hlt | heq
    · have h2 := hK_c.2.2.2.2.2 x₂ x₁ y (by rw [dist_comm, Real.dist_eq]; exact hlt)
      rw [calderonCommutatorKernel_apply, calderonCommutatorKernel_apply, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, Module.finrank_self, Nat.cast_one,
        dist_comm x₂ x₁, Real.dist_eq, Real.dist_eq] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
      exact_mod_cast le_max_left (Real.pi⁻¹.toNNReal * (14 * L)) _
    · rcases eq_or_lt_of_le (abs_nonneg (x₁ - x₂)) with h0 | hpos
      · have hxeq : x₁ = x₂ := sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
        subst hxeq; simp
      · have h1y : 0 < |x₁ - y| := by linarith
        have h2y_ge : |x₁ - y| / 2 ≤ |x₂ - y| := by
          have htri : |x₁ - y| ≤ |x₁ - x₂| + |x₂ - y| := by
            simpa [Real.dist_eq] using dist_triangle x₁ x₂ y
          linarith
        have h2y : 0 < |x₂ - y| := lt_of_lt_of_le (half_pos h1y) h2y_ge
        have hsum : |calderonCommutatorKernelReal A x₁ y - calderonCommutatorKernelReal A x₂ y| ≤
            ((Real.pi⁻¹.toNNReal * L : ℝ≥0) : ℝ) * (1 + 2 ^ 1) * |x₁ - y| ^ (-(1 : ℝ)) := by
          have hs1 := hsz x₁ y (fun hz ↦ h1y.ne' (by rw [sub_eq_zero.mpr hz, abs_zero]))
          have hs2 : |calderonCommutatorKernelReal A x₂ y| ≤
              ((Real.pi⁻¹.toNNReal * L : ℝ≥0) : ℝ) * (2 ^ 1 * |x₁ - y| ^ (-(1 : ℝ))) := by
            refine (hsz x₂ y (fun hz ↦ h2y.ne' (by rw [sub_eq_zero.mpr hz, abs_zero]))).trans
              (mul_le_mul_of_nonneg_left ?_ NNReal.zero_le_coe)
            have hr := Real.rpow_le_rpow_of_nonpos (half_pos h1y) h2y_ge
              (by norm_num : -(1 : ℝ) ≤ 0)
            rw [div_eq_mul_inv, Real.mul_rpow h1y.le (by norm_num),
              show (2⁻¹ : ℝ) ^ (-(1 : ℝ)) = 2 ^ 1 by norm_num, mul_comm] at hr
            exact hr
          calc |calderonCommutatorKernelReal A x₁ y - calderonCommutatorKernelReal A x₂ y|
              ≤ |calderonCommutatorKernelReal A x₁ y| + |calderonCommutatorKernelReal A x₂ y| :=
                abs_sub _ _
            _ ≤ _ := add_le_add hs1 hs2
            _ = _ := by ring
        have hscale :
            |x₁ - y| ^ (-(1 : ℝ)) = 2 * (|x₁ - x₂| ^ (1 : ℝ) * |x₁ - y| ^ (-((1 : ℝ) + 1))) := by
          rw [Real.rpow_neg h1y.le, Real.rpow_neg h1y.le,
            show ((1 : ℝ) + 1) = 2 by ring]
          simp only [Real.rpow_one, Real.rpow_two]
          rw [← heq]
          field_simp
        calc |calderonCommutatorKernelReal A x₁ y - calderonCommutatorKernelReal A x₂ y|
            ≤ ((Real.pi⁻¹.toNNReal * L : ℝ≥0) : ℝ) * (1 + 2 ^ 1) *
                (2 * (|x₁ - x₂| ^ (1 : ℝ) * |x₁ - y| ^ (-((1 : ℝ) + 1)))) := by
              rw [← hscale]; exact hsum
          _ = (((Real.pi⁻¹.toNNReal * L) * (1 + 2 ^ 1) * 2 : ℝ≥0) : ℝ) *
                (|x₁ - x₂| ^ (1 : ℝ) * |x₁ - y| ^ (-((1 : ℝ) + 1))) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_max_right (Real.pi⁻¹.toNNReal * (14 * L)) _)
                (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  exact isVasinCZOperator_transportOp1D hKm zero_lt_one le_rfl hsz hsm
    (ae_calderonCommutatorL2Real_eq_integral A hA)

/-- `calderonCommutatorRaw1D A hA` is a Vasin Calderón–Zygmund operator on `L2Space 1` with
kernel `calderonCommutatorRawKernel1D A`. -/
theorem isVasinCZOperator_calderonCommutatorRaw1D (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) :
    IsVasinCZOperator (calderonCommutatorRaw1D A hA) (calderonCommutatorRawKernel1D A) := by
  have heq : calderonCommutatorRawKernel1D A =
      fun x y ↦ Real.pi * calderonCommutatorKernel1D A x y := by
    ext x y; exact calderonCommutatorRawKernel1D_eq_pi_mul A x y
  rw [calderonCommutatorRaw1D_eq_pi_smul A hA, heq]
  exact (isVasinCZOperator_calderonCommutator1D A hA).const_smul Real.pi

end CalderonCommutator1D

end Papers.arxiv_2308_10887

end
