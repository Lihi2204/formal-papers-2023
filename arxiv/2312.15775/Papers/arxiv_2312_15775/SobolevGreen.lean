module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import Papers.arxiv_2312_15775.RealSobolev

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Unit-Interval Sobolev Space, Green's Formulas, and Operator Criteria

Distributional first-order Sobolev space `H¹(0, 1)` on `L²((0, 1); ℂ)`, sesquilinear Green's
integration-by-parts formulas on `H¹(ℝ \ {0})`, `H¹(ℝ)`, and `H¹(0, 1)`, and general
shifted-surjectivity self-adjointness and resolvent criteria for partial linear maps.

## Main declarations

* `Papers.«arxiv-2312.15775».IsInH1Unit`, `Papers.«arxiv-2312.15775».h1UnitSubmodule`,
  `Papers.«arxiv-2312.15775».unitWeakDeriv`, `Papers.«arxiv-2312.15775».unitRep`,
  `Papers.«arxiv-2312.15775».unitTrace0`, `Papers.«arxiv-2312.15775».unitTrace1`,
  `Papers.«arxiv-2312.15775».isInH1Unit_of_isInH1Interval`,
  `Papers.«arxiv-2312.15775».isInH1Unit_of_hasDerivAt_off_countable`: unit-interval Sobolev space
  `H¹(0, 1) ⊆ L²((0, 1); ℂ)`, continuous representative, endpoint traces `ψ(0)`, `ψ(1)`, and
  constructors.
* `Papers.«arxiv-2312.15775».greenFormulaSplit`, `Papers.«arxiv-2312.15775».greenFormulaReal`,
  `Papers.«arxiv-2312.15775».greenFormulaUnit`: Green's identities for `i d/dx` on `H¹(ℝ \ {0})`,
  `H¹(ℝ)`, and `H¹(0, 1)`.
* `Papers.«arxiv-2312.15775».isSelfAdjoint_of_surjective_sub_smul`,
  `Papers.«arxiv-2312.15775».subInv_eq_of_rightInverse`,
  `Papers.«arxiv-2312.15775».eq_of_isSelfAdjoint_of_subInv_eq`: general Von Neumann
  shifted-surjectivity, right-inverse resolvent identification, and resolvent uniqueness lemmas.

## Source correspondence

* Supports `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Green's
  formula `(2.4)`, Section 5 unit-interval Sobolev identities `(21.2)`, and self-adjoint resolvent
  criteria throughout Sections 2–6).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap

private lemma integrableOn_Ioo_of_memLp_unit {f : ℝ → ℂ} (hf : MemLp f 2 unitMeasure) :
    IntegrableOn f (Ioo (0 : ℝ) 1) volume :=
  TauCeti.IsInL2Interval.integrableOn (TauCeti.isInL2Interval_iff.2 hf)

/-- Any function continuous on `[0, 1]` is square-integrable on `(0, 1)`. -/
theorem unitMemLp_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 unitMeasure :=
  TauCeti.isInL2Interval_iff.1 (TauCeti.isInL2Interval_of_continuousOn hf)

private lemma hasWeakLineDerivOn_add_unit {ψ₁ ψ₂ g₁ g₂ : L2Unit}
    (h₁ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ₁) (⇑g₁) 1)
    (h₂ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ₂) (⇑g₂) 1) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑(ψ₁ + ψ₂)) (⇑(g₁ + g₂)) 1 :=
  ((h₁.add h₂).congr_ae (Lp.coeFn_add ψ₁ ψ₂).symm).congr_ae_deriv (Lp.coeFn_add g₁ g₂).symm

private lemma hasWeakLineDerivOn_smul_unit (c : ℂ) {ψ g : L2Unit}
    (h : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ) (⇑g) 1) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑(c • ψ)) (⇑(c • g)) 1 :=
  ((h.clm_comp ((ContinuousLinearMap.mul ℝ ℂ) c)).congr_ae
    (Lp.coeFn_smul c ψ).symm).congr_ae_deriv (Lp.coeFn_smul c g).symm

/-! ### Unit-interval Sobolev space `H¹(0, 1)` -/

section UnitSobolev

/-- Membership predicate for the unit-interval Sobolev space `H¹(0, 1) ⊆ L²((0, 1); ℂ)`. -/
def IsInH1Unit (ψ : L2Unit) : Prop :=
  ∃ g : L2Unit, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ) (⇑g) 1

/-- Definitional unfolding of `IsInH1Unit`. -/
theorem isInH1Unit_def (ψ : L2Unit) :
    IsInH1Unit ψ =
      (∃ g : L2Unit, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ) (⇑g) 1) := by
  rfl

@[simp, grind =] theorem isInH1Unit_iff {ψ : L2Unit} :
    IsInH1Unit ψ ↔
      ∃ g : L2Unit, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ) (⇑g) 1 :=
  Iff.rfl

private theorem has_zero_weak_unit :
    ∃ g : L2Unit,
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑(0 : L2Unit)) (⇑g) 1 :=
  ⟨0, ((TauCeti.hasWeakLineDerivOn_zero (μ := (volume : Measure ℝ))
    (Ω := unitOpens) (v := (1 : ℝ))).congr_ae
    (Lp.coeFn_zero ℂ 2 unitMeasure).symm).congr_ae_deriv (Lp.coeFn_zero ℂ 2 unitMeasure).symm⟩

/-- The complex Sobolev subspace `H¹(0, 1) ⊆ L²((0, 1); ℂ)`. -/
def h1UnitSubmodule : Submodule ℂ L2Unit where
  carrier := {ψ | IsInH1Unit ψ}
  zero_mem' := has_zero_weak_unit
  add_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₁ + g₂, hasWeakLineDerivOn_add_unit h₁ h₂⟩
  smul_mem' := fun c _ ⟨g, h⟩ ↦ ⟨c • g, hasWeakLineDerivOn_smul_unit c h⟩

/-- Definitional unfolding of `h1UnitSubmodule`. -/
theorem h1UnitSubmodule_def :
    (h1UnitSubmodule : Set L2Unit) = {ψ | IsInH1Unit ψ} := by
  rfl

@[simp, grind =] theorem mem_h1UnitSubmodule_iff {ψ : L2Unit} :
    ψ ∈ h1UnitSubmodule ↔ IsInH1Unit ψ := Iff.rfl

private theorem eq_of_hasWeakLineDerivOn_unitOpens {ψ g₁ g₂ : L2Unit}
    (h₁ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ) (⇑g₁) 1)
    (h₂ : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑ψ) (⇑g₂) 1) :
    g₁ = g₂ :=
  Lp.ext (h₁.ae_eq h₂)

/-- The weak derivative linear map `H¹(0, 1) →ₗ[ℂ] L²((0, 1); ℂ)`. -/
def unitWeakDeriv : h1UnitSubmodule →ₗ[ℂ] L2Unit where
  toFun ψ := Classical.choose ψ.2
  map_add' ψ₁ ψ₂ :=
    eq_of_hasWeakLineDerivOn_unitOpens (Classical.choose_spec (ψ₁ + ψ₂).2)
      (hasWeakLineDerivOn_add_unit (Classical.choose_spec ψ₁.2) (Classical.choose_spec ψ₂.2))
  map_smul' c ψ :=
    eq_of_hasWeakLineDerivOn_unitOpens (Classical.choose_spec (c • ψ).2)
      (hasWeakLineDerivOn_smul_unit c (Classical.choose_spec ψ.2))

/-- Every element of `h1UnitSubmodule` has `unitWeakDeriv ψ` as its weak derivative on
`unitOpens`. -/
theorem unitWeakDeriv_hasWeakLineDerivOn (ψ : h1UnitSubmodule) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens
      (⇑(ψ : L2Unit)) (⇑(unitWeakDeriv ψ)) 1 :=
  Classical.choose_spec ψ.2

/-- Uniqueness characterization of `unitWeakDeriv`. -/
theorem unitWeakDeriv_eq_of_hasWeakLineDerivOn {ψ : h1UnitSubmodule} {g : L2Unit}
    (hg : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑(ψ : L2Unit)) (⇑g) 1) :
    unitWeakDeriv ψ = g :=
  eq_of_hasWeakLineDerivOn_unitOpens (unitWeakDeriv_hasWeakLineDerivOn ψ) hg

private lemma integrableOn_unitWeakDeriv_Ioo (ψ : h1UnitSubmodule) :
    IntegrableOn (⇑(unitWeakDeriv ψ) : ℝ → ℂ) (Ioo 0 1) volume :=
  integrableOn_Ioo_of_memLp_unit (Lp.memLp (unitWeakDeriv ψ))

private lemma exists_rep_unit (ψ : h1UnitSubmodule) :
    ∃ v : ℝ → ℂ, ContinuousOn v (Icc 0 1) ∧
      (⇑(ψ : L2Unit) : ℝ → ℂ) =ᵐ[unitMeasure] v :=
  (unitWeakDeriv_hasWeakLineDerivOn ψ).exists_continuousOn_ae_eq (integrableOn_unitWeakDeriv_Ioo ψ)

private def unitSeed (ψ : h1UnitSubmodule) : ℂ :=
  Classical.choose (exists_rep_unit ψ) 0

private def unitIntegrand (ψ : h1UnitSubmodule) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator (⇑(unitWeakDeriv ψ) : ℝ → ℂ)

private lemma intervalIntegrable_unitIntegrand (ψ : h1UnitSubmodule) (a b : ℝ) :
    IntervalIntegrable (unitIntegrand ψ) volume a b :=
  ((integrableOn_unitWeakDeriv_Ioo ψ).integrable_indicator measurableSet_Ioo).intervalIntegrable

/-- Canonical globally continuous representative on `ℝ` (representing `ψ` on `[0, 1]`) of
`ψ ∈ H¹(0, 1)`. -/
def unitRep (ψ : h1UnitSubmodule) (x : ℝ) : ℂ :=
  unitSeed ψ + ∫ t in (0 : ℝ)..x, unitIntegrand ψ t

/-- `unitRep ψ` is continuous on `ℝ`. -/
theorem continuous_unitRep (ψ : h1UnitSubmodule) : Continuous (unitRep ψ) :=
  continuous_const.add
    (intervalIntegral.continuous_primitive (intervalIntegrable_unitIntegrand ψ) 0)

/-- `unitRep ψ` agrees almost everywhere on `(0, 1)` with `ψ`. -/
theorem unitRep_ae_eq (ψ : h1UnitSubmodule) :
    unitRep ψ =ᵐ[unitMeasure] (⇑(ψ : L2Unit) : ℝ → ℂ) := by
  let v := Classical.choose (exists_rep_unit ψ)
  obtain ⟨hv_cont, hv_ae⟩ := Classical.choose_spec (exists_rep_unit ψ)
  have hw := unitWeakDeriv_hasWeakLineDerivOn ψ
  filter_upwards [hv_ae, ae_restrict_mem measurableSet_Ioo] with t hvt ht
  have hftc := hw.integral_eq_sub (integrableOn_unitWeakDeriv_Ioo ψ) hv_cont hv_ae
    ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht)
  have hcongr : ∫ s in (0 : ℝ)..t, unitIntegrand ψ s =
      ∫ s in (0 : ℝ)..t, (⇑(unitWeakDeriv ψ) : ℝ → ℂ) s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le ht.1.le, mem_Ioc] at hs
    exact Set.indicator_of_mem (⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ : s ∈ Ioo (0 : ℝ) 1) _
  rw [hvt, unitRep, hcongr, hftc]
  change v 0 + (v t - v 0) = v t
  ring

/-- Any function continuous on `[0, 1]` agreeing a.e. on `(0, 1)` with `ψ ∈ H¹(0, 1)` coincides
with `unitRep ψ` on `[0, 1]`. -/
theorem unitRep_eq_of_continuousOn_ae_eq (ψ : h1UnitSubmodule) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hae : (⇑(ψ : L2Unit) : ℝ → ℂ) =ᵐ[unitMeasure] f)
    {x : ℝ} (hx : x ∈ Icc 0 1) : unitRep ψ x = f x := by
  have hae' : unitRep ψ =ᵐ[volume.restrict (Icc 0 1)] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (unitRep_ae_eq ψ).trans hae
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae' (continuous_unitRep ψ).continuousOn hf hx

/-- `unitRep ψ` belongs to `TauCeti.IsInH1Interval 0 1`. -/
theorem isInH1Interval_unitRep (ψ : h1UnitSubmodule) :
    TauCeti.IsInH1Interval 0 1 (unitRep ψ) := by
  refine TauCeti.isInH1Interval_of_integral_eq_sub
    (continuous_unitRep ψ).continuousOn (Lp.memLp (unitWeakDeriv ψ)) fun t ht ↦ ?_
  have hcongr : ∫ s in (0 : ℝ)..t, (⇑(unitWeakDeriv ψ) : ℝ → ℂ) s =
      ∫ s in (0 : ℝ)..t, unitIntegrand ψ s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le ht.1.le, mem_Ioc] at hs
    exact (Set.indicator_of_mem (⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ : s ∈ Ioo (0 : ℝ) 1) _).symm
  simp only [unitRep, hcongr, add_sub_add_left_eq_sub, intervalIntegral.integral_same, sub_zero]

/-- On `(0, 1)`, `deriv (unitRep ψ)` agrees a.e. with `unitWeakDeriv ψ`. -/
theorem deriv_unitRep_ae_eq (ψ : h1UnitSubmodule) :
    deriv (unitRep ψ) =ᵐ[unitMeasure] (⇑(unitWeakDeriv ψ) : ℝ → ℂ) := by
  have hw := (unitWeakDeriv_hasWeakLineDerivOn ψ).congr_ae (unitRep_ae_eq ψ).symm
  exact ((isInH1Interval_unitRep ψ).ae_eq_deriv hw).symm

/-- Endpoint trace `ψ(0)` for `ψ ∈ H¹(0, 1)`. -/
def unitTrace0 : h1UnitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := unitRep ψ 0
  map_add' ψ₁ ψ₂ := by
    refine unitRep_eq_of_continuousOn_ae_eq (ψ₁ + ψ₂)
      ((continuous_unitRep ψ₁).add (continuous_unitRep ψ₂)).continuousOn ?_ ⟨le_rfl, zero_le_one⟩
    filter_upwards [Lp.coeFn_add (ψ₁ : L2Unit) (ψ₂ : L2Unit),
      unitRep_ae_eq ψ₁, unitRep_ae_eq ψ₂] with t ht h1 h2
    exact ht.trans (by simp [h1, h2])
  map_smul' c ψ := by
    change unitRep (c • ψ) 0 = c * unitRep ψ 0
    refine unitRep_eq_of_continuousOn_ae_eq (c • ψ)
      (continuous_const.mul (continuous_unitRep ψ)).continuousOn ?_ ⟨le_rfl, zero_le_one⟩
    filter_upwards [Lp.coeFn_smul c (ψ : L2Unit), unitRep_ae_eq ψ] with t ht h1
    exact ht.trans (by simp [h1])

/-- Definitional unfolding of `unitTrace0`. -/
theorem unitTrace0_def (ψ : h1UnitSubmodule) : unitTrace0 ψ = unitRep ψ 0 := by rfl

/-- Endpoint trace `ψ(1)` for `ψ ∈ H¹(0, 1)`. -/
def unitTrace1 : h1UnitSubmodule →ₗ[ℂ] ℂ where
  toFun ψ := unitRep ψ 1
  map_add' ψ₁ ψ₂ := by
    refine unitRep_eq_of_continuousOn_ae_eq (ψ₁ + ψ₂)
      ((continuous_unitRep ψ₁).add (continuous_unitRep ψ₂)).continuousOn ?_ ⟨zero_le_one, le_rfl⟩
    filter_upwards [Lp.coeFn_add (ψ₁ : L2Unit) (ψ₂ : L2Unit),
      unitRep_ae_eq ψ₁, unitRep_ae_eq ψ₂] with t ht h1 h2
    exact ht.trans (by simp [h1, h2])
  map_smul' c ψ := by
    change unitRep (c • ψ) 1 = c * unitRep ψ 1
    refine unitRep_eq_of_continuousOn_ae_eq (c • ψ)
      (continuous_const.mul (continuous_unitRep ψ)).continuousOn ?_ ⟨zero_le_one, le_rfl⟩
    filter_upwards [Lp.coeFn_smul c (ψ : L2Unit), unitRep_ae_eq ψ] with t ht h1
    exact ht.trans (by simp [h1])

/-- Definitional unfolding of `unitTrace1`. -/
theorem unitTrace1_def (ψ : h1UnitSubmodule) : unitTrace1 ψ = unitRep ψ 1 := by rfl

@[simp, grind =] theorem unitRep_zero {x : ℝ} (hx : x ∈ Icc 0 1) : unitRep 0 x = 0 :=
  unitRep_eq_of_continuousOn_ae_eq 0 continuousOn_const (Lp.coeFn_zero ℂ 2 unitMeasure) hx

@[simp, grind =] theorem unitRep_add (ψ₁ ψ₂ : h1UnitSubmodule) {x : ℝ} (hx : x ∈ Icc 0 1) :
    unitRep (ψ₁ + ψ₂) x = unitRep ψ₁ x + unitRep ψ₂ x := by
  refine unitRep_eq_of_continuousOn_ae_eq (ψ₁ + ψ₂)
    ((continuous_unitRep ψ₁).add (continuous_unitRep ψ₂)).continuousOn ?_ hx
  filter_upwards [Lp.coeFn_add (ψ₁ : L2Unit) (ψ₂ : L2Unit),
    unitRep_ae_eq ψ₁, unitRep_ae_eq ψ₂] with t ht h1 h2
  exact ht.trans (by simp [h1, h2])

@[simp, grind =] theorem unitRep_neg (ψ : h1UnitSubmodule) {x : ℝ} (hx : x ∈ Icc 0 1) :
    unitRep (-ψ) x = -unitRep ψ x := by
  refine unitRep_eq_of_continuousOn_ae_eq (-ψ) (continuous_unitRep ψ).neg.continuousOn ?_ hx
  filter_upwards [Lp.coeFn_neg (ψ : L2Unit), unitRep_ae_eq ψ] with t ht h1
  exact ht.trans (by simp [h1])

@[simp, grind =] theorem unitRep_sub (ψ₁ ψ₂ : h1UnitSubmodule) {x : ℝ} (hx : x ∈ Icc 0 1) :
    unitRep (ψ₁ - ψ₂) x = unitRep ψ₁ x - unitRep ψ₂ x := by
  rw [sub_eq_add_neg, unitRep_add _ _ hx, unitRep_neg _ hx, sub_eq_add_neg]

@[simp, grind =] theorem unitRep_smul (c : ℂ) (ψ : h1UnitSubmodule) {x : ℝ} (hx : x ∈ Icc 0 1) :
    unitRep (c • ψ) x = c * unitRep ψ x := by
  refine unitRep_eq_of_continuousOn_ae_eq (c • ψ)
    (continuous_const.mul (continuous_unitRep ψ)).continuousOn ?_ hx
  filter_upwards [Lp.coeFn_smul c (ψ : L2Unit), unitRep_ae_eq ψ] with t ht h1
  exact ht.trans (by simp [h1])

/-- Identifying `unitTrace0 ψ` from any continuous representative on `[0, 1]`. -/
theorem unitTrace0_eq_of_continuousOn_ae_eq (ψ : h1UnitSubmodule) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hae : (⇑(ψ : L2Unit) : ℝ → ℂ) =ᵐ[unitMeasure] f) :
    unitTrace0 ψ = f 0 :=
  (unitTrace0_def ψ).trans (unitRep_eq_of_continuousOn_ae_eq ψ hf hae ⟨le_rfl, zero_le_one⟩)

/-- Identifying `unitTrace1 ψ` from any continuous representative on `[0, 1]`. -/
theorem unitTrace1_eq_of_continuousOn_ae_eq (ψ : h1UnitSubmodule) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hae : (⇑(ψ : L2Unit) : ℝ → ℂ) =ᵐ[unitMeasure] f) :
    unitTrace1 ψ = f 1 :=
  (unitTrace1_def ψ).trans (unitRep_eq_of_continuousOn_ae_eq ψ hf hae ⟨zero_le_one, le_rfl⟩)

/-- Embedding `TauCeti.IsInH1Interval 0 1` into `h1UnitSubmodule`. -/
theorem isInH1Unit_of_isInH1Interval {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval 0 1 f) :
    (TauCeti.isInL2Interval_iff.1 hf.isInL2Interval).toLp f ∈ h1UnitSubmodule := by
  refine ⟨hf.memLp_deriv.toLp (deriv f), ?_⟩
  have hmem := TauCeti.isInL2Interval_iff.1 hf.isInL2Interval
  exact (hf.hasWeakLineDerivOn_deriv.congr_ae hmem.coeFn_toLp.symm).congr_ae_deriv
    hf.memLp_deriv.coeFn_toLp.symm

/-- Weak derivative of a function imported via `isInH1Unit_of_isInH1Interval`. -/
theorem unitWeakDeriv_of_isInH1Interval {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval 0 1 f) :
    unitWeakDeriv ⟨(TauCeti.isInL2Interval_iff.1 hf.isInL2Interval).toLp f,
        isInH1Unit_of_isInH1Interval hf⟩ =
      hf.memLp_deriv.toLp (deriv f) := by
  refine unitWeakDeriv_eq_of_hasWeakLineDerivOn ?_
  have hmem := TauCeti.isInL2Interval_iff.1 hf.isInL2Interval
  exact (hf.hasWeakLineDerivOn_deriv.congr_ae hmem.coeFn_toLp.symm).congr_ae_deriv
    hf.memLp_deriv.coeFn_toLp.symm

/-- Left endpoint trace `unitTrace0` of `f ∈ TauCeti.IsInH1Interval 0 1` equals `f 0`. -/
theorem unitTrace0_of_isInH1Interval {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval 0 1 f) :
    unitTrace0 ⟨(TauCeti.isInL2Interval_iff.1 hf.isInL2Interval).toLp f,
      isInH1Unit_of_isInH1Interval hf⟩ = f 0 :=
  unitTrace0_eq_of_continuousOn_ae_eq _ hf.continuousOn
    (TauCeti.isInL2Interval_iff.1 hf.isInL2Interval).coeFn_toLp

/-- Right endpoint trace `unitTrace1` of `f ∈ TauCeti.IsInH1Interval 0 1` equals `f 1`. -/
theorem unitTrace1_of_isInH1Interval {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval 0 1 f) :
    unitTrace1 ⟨(TauCeti.isInL2Interval_iff.1 hf.isInL2Interval).toLp f,
      isInH1Unit_of_isInH1Interval hf⟩ = f 1 :=
  unitTrace1_eq_of_continuousOn_ae_eq _ hf.continuousOn
    (TauCeti.isInL2Interval_iff.1 hf.isInL2Interval).coeFn_toLp

/-- Countable-exception constructor for `H¹(0, 1)`. -/
theorem isInH1Unit_of_hasDerivAt_off_countable {f f' : ℝ → ℂ} {s : Set ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hs : s.Countable)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1 \ s, HasDerivAt f (f' t) t)
    (hf'_mem : MemLp f' 2 unitMeasure) :
    (unitMemLp_of_continuousOn hf_cont).toLp f ∈ h1UnitSubmodule :=
  isInH1Unit_of_isInH1Interval
    (TauCeti.isInH1Interval_of_hasDerivAt_off_countable hf_cont hs hd hf'_mem)

/-- Weak-derivative formula for `isInH1Unit_of_hasDerivAt_off_countable`. -/
theorem unitWeakDeriv_of_hasDerivAt_off_countable {f f' : ℝ → ℂ} {s : Set ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hs : s.Countable)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1 \ s, HasDerivAt f (f' t) t)
    (hf'_mem : MemLp f' 2 unitMeasure) :
    unitWeakDeriv ⟨(unitMemLp_of_continuousOn hf_cont).toLp f,
        isInH1Unit_of_hasDerivAt_off_countable hf_cont hs hd hf'_mem⟩ =
      hf'_mem.toLp f' := by
  have hf := TauCeti.isInH1Interval_of_hasDerivAt_off_countable hf_cont hs hd hf'_mem
  have hae : deriv f =ᵐ[unitMeasure] f' := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hs.ae_notMem volume] with t hts htI
    exact (hd t ⟨htI, hts⟩).deriv
  exact (unitWeakDeriv_of_isInH1Interval hf).trans
    (Lp.ext ((hf.memLp_deriv.coeFn_toLp).trans (hae.trans hf'_mem.coeFn_toLp.symm)))

end UnitSobolev

/-! ### Green's integration-by-parts formulas -/

section GreenFormulas

private lemma integrable_split_ibp_sum (ψ φ : h1SplitSubmodule) :
    Integrable (fun x : ℝ ↦
      (⇑(splitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Real) : ℝ → ℂ) x) +
      (⇑(ψ : L2Real) : ℝ → ℂ) x * star ((⇑(splitWeakDeriv φ) : ℝ → ℂ) x)) volume :=
  ((Lp.memLp (splitWeakDeriv ψ)).integrable_mul (Lp.memLp (φ : L2Real)).star).add
    ((Lp.memLp (ψ : L2Real)).integrable_mul (Lp.memLp (splitWeakDeriv φ)).star)

private lemma split_ibp_integral (ψ φ : h1SplitSubmodule) :
    ∫ x : ℝ, ((⇑(splitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Real) : ℝ → ℂ) x) +
        (⇑(ψ : L2Real) : ℝ → ℂ) x * star ((⇑(splitWeakDeriv φ) : ℝ → ℂ) x)) =
      splitTraceMinus ψ * star (splitTraceMinus φ) -
        splitTracePlus ψ * star (splitTracePlus φ) := by
  set F : ℝ → ℂ := fun x ↦
    (⇑(splitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Real) : ℝ → ℂ) x) +
    (⇑(ψ : L2Real) : ℝ → ℂ) x * star ((⇑(splitWeakDeriv φ) : ℝ → ℂ) x)
  have hint : Integrable F volume := integrable_split_ibp_sum ψ φ
  have hsplit : ∫ x : ℝ, F x = (∫ x in Iic (0 : ℝ), F x) + ∫ x in Ioi (0 : ℝ), F x := by
    rw [← compl_Iic]
    exact (integral_add_compl measurableSet_Iic hint).symm
  have hpos : ∫ x in Ioi (0 : ℝ), F x = -(splitTracePlus ψ * star (splitTracePlus φ)) := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, F x) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), F x)) :=
      intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id
    have hval : Tendsto (fun R : ℝ ↦
        splitRightRep ψ R * star (splitRightRep φ R) -
          splitTracePlus ψ * star (splitTracePlus φ)) atTop
        (𝓝 (-(splitTracePlus ψ * star (splitTracePlus φ)))) := by
      have h0 : Tendsto (fun R : ℝ ↦ splitRightRep ψ R * star (splitRightRep φ R)) atTop
          (𝓝 (0 * star 0)) :=
        (tendsto_splitRightRep_atTop ψ).mul (continuous_star.tendsto 0 |>.comp
          (tendsto_splitRightRep_atTop φ))
      simpa using h0.sub tendsto_const_nhds
    have hev : ∀ᶠ R in atTop, ∫ x in (0 : ℝ)..R, F x =
        splitRightRep ψ R * star (splitRightRep φ R) -
          splitTracePlus ψ * star (splitTracePlus φ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hR
        (isInH1Interval_splitRightRep ψ) (isInH1Interval_splitRightRep φ)
      have hae : (fun x ↦ deriv (splitRightRep ψ) x * star (splitRightRep φ x) +
            splitRightRep ψ x * star (deriv (splitRightRep φ) x)) =ᵐ[volume.restrict (Ioc 0 R)]
          F := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have haeR : ∀ (u : h1SplitSubmodule),
            splitRightRep u =ᵐ[volume.restrict (Ioo 0 R)] (⇑(u : L2Real) : ℝ → ℂ) := fun u ↦
          ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.1) (splitRightRep_ae_eq u)
        filter_upwards [deriv_splitRightRep_ae_eq ψ le_rfl, deriv_splitRightRep_ae_eq φ le_rfl,
          haeR ψ, haeR φ] with x hx1 hx2 hx3 hx4
        simp only [F, hx1, hx2, hx3, hx4]
      have hd1 : IntervalIntegrable
          (fun t ↦ deriv (splitRightRep ψ) t * star (splitRightRep φ t)) volume 0 R :=
        TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hR
          (TauCeti.isInL2Interval_iff.2 (isInH1Interval_splitRightRep ψ).memLp_deriv)
          (isInH1Interval_splitRightRep φ).isInL2Interval
      have hd2 : IntervalIntegrable
          (fun t ↦ splitRightRep ψ t * star (deriv (splitRightRep φ) t)) volume 0 R :=
        TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hR
          (isInH1Interval_splitRightRep ψ).isInL2Interval
          (TauCeti.isInL2Interval_iff.2 (isInH1Interval_splitRightRep φ).memLp_deriv)
      rw [intervalIntegral.integral_of_le hR, ← integral_congr_ae hae,
        ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_add hd1 hd2, hibp,
        ← splitTracePlus_def, ← splitTracePlus_def]
    exact tendsto_nhds_unique htend (hval.congr' (hev.mono fun _ h ↦ h.symm))
  have hneg : ∫ x in Iic (0 : ℝ), F x = splitTraceMinus ψ * star (splitTraceMinus φ) := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ x in R..0, F x) atBot
        (𝓝 (∫ x in Iic (0 : ℝ), F x)) :=
      intervalIntegral_tendsto_integral_Iic 0 hint.integrableOn tendsto_id
    have hval : Tendsto (fun R : ℝ ↦
        splitTraceMinus ψ * star (splitTraceMinus φ) -
          splitLeftRep ψ R * star (splitLeftRep φ R)) atBot
        (𝓝 (splitTraceMinus ψ * star (splitTraceMinus φ))) := by
      have h0 : Tendsto (fun R : ℝ ↦ splitLeftRep ψ R * star (splitLeftRep φ R)) atBot
          (𝓝 (0 * star 0)) :=
        (tendsto_splitLeftRep_atBot ψ).mul (continuous_star.tendsto 0 |>.comp
          (tendsto_splitLeftRep_atBot φ))
      simpa using tendsto_const_nhds.sub h0
    have hev : ∀ᶠ R in atBot, ∫ x in R..0, F x =
        splitTraceMinus ψ * star (splitTraceMinus φ) -
          splitLeftRep ψ R * star (splitLeftRep φ R) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with R hR
      have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hR
        (isInH1Interval_splitLeftRep ψ) (isInH1Interval_splitLeftRep φ)
      have hae : (fun x ↦ deriv (splitLeftRep ψ) x * star (splitLeftRep φ x) +
            splitLeftRep ψ x * star (deriv (splitLeftRep φ) x)) =ᵐ[volume.restrict (Ioc R 0)]
          F := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have haeL : ∀ (u : h1SplitSubmodule),
            splitLeftRep u =ᵐ[volume.restrict (Ioo R 0)] (⇑(u : L2Real) : ℝ → ℂ) := fun u ↦
          ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ hx.2) (splitLeftRep_ae_eq u)
        filter_upwards [deriv_splitLeftRep_ae_eq ψ le_rfl, deriv_splitLeftRep_ae_eq φ le_rfl,
          haeL ψ, haeL φ] with x hx1 hx2 hx3 hx4
        simp only [F, hx1, hx2, hx3, hx4]
      have hd1 : IntervalIntegrable
          (fun t ↦ deriv (splitLeftRep ψ) t * star (splitLeftRep φ t)) volume R 0 :=
        TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hR
          (TauCeti.isInL2Interval_iff.2 (isInH1Interval_splitLeftRep ψ).memLp_deriv)
          (isInH1Interval_splitLeftRep φ).isInL2Interval
      have hd2 : IntervalIntegrable
          (fun t ↦ splitLeftRep ψ t * star (deriv (splitLeftRep φ) t)) volume R 0 :=
        TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hR
          (isInH1Interval_splitLeftRep ψ).isInL2Interval
          (TauCeti.isInL2Interval_iff.2 (isInH1Interval_splitLeftRep φ).memLp_deriv)
      rw [intervalIntegral.integral_of_le hR, ← integral_congr_ae hae,
        ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_add hd1 hd2, hibp,
        ← splitTraceMinus_def, ← splitTraceMinus_def]
    exact tendsto_nhds_unique htend (hval.congr' (hev.mono fun _ h ↦ h.symm))
  rw [hsplit, hneg, hpos]
  ring

/-- **Green's formula on `H¹(ℝ \ {0})`**: for `ψ, φ ∈ H¹(ℝ \ {0})`,
`⟨i ψ', φ⟩ - ⟨ψ, i φ'⟩ = i (ψ(-0) conj(φ(-0)) - ψ(+0) conj(φ(+0)))`. -/
theorem greenFormulaSplit (ψ φ : h1SplitSubmodule) :
    ⟪(φ : L2Real), I • splitWeakDeriv ψ⟫_ℂ - ⟪I • splitWeakDeriv φ, (ψ : L2Real)⟫_ℂ =
      I * (splitTraceMinus ψ * star (splitTraceMinus φ) -
        splitTracePlus ψ * star (splitTracePlus φ)) := by
  rw [← integral_mul_star_eq_inner (I • splitWeakDeriv ψ) (φ : L2Real),
    ← integral_mul_star_eq_inner (ψ : L2Real) (I • splitWeakDeriv φ)]
  have h1 : Integrable (fun x : ℝ ↦
      (⇑(I • splitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Real) : ℝ → ℂ) x)) volume :=
    (Lp.memLp (I • splitWeakDeriv ψ)).integrable_mul (Lp.memLp (φ : L2Real)).star
  have h2 : Integrable (fun x : ℝ ↦
      (⇑(ψ : L2Real) : ℝ → ℂ) x * star ((⇑(I • splitWeakDeriv φ) : ℝ → ℂ) x)) volume :=
    (Lp.memLp (ψ : L2Real)).integrable_mul (Lp.memLp (I • splitWeakDeriv φ)).star
  rw [← integral_sub h1 h2]
  have hae : (fun x : ℝ ↦
      (⇑(I • splitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Real) : ℝ → ℂ) x) -
      (⇑(ψ : L2Real) : ℝ → ℂ) x * star ((⇑(I • splitWeakDeriv φ) : ℝ → ℂ) x)) =ᵐ[volume]
      fun x : ℝ ↦ I * ((⇑(splitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Real) : ℝ → ℂ) x) +
        (⇑(ψ : L2Real) : ℝ → ℂ) x * star ((⇑(splitWeakDeriv φ) : ℝ → ℂ) x)) := by
    filter_upwards [Lp.coeFn_smul I (splitWeakDeriv ψ),
      Lp.coeFn_smul I (splitWeakDeriv φ)] with x hψ hφ
    rw [hψ, hφ]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
    ring
  rw [integral_congr_ae hae, MeasureTheory.integral_const_mul, split_ibp_integral]

/-- **Green's formula on `H¹(ℝ)`**: `i d/dx` is formally symmetric on `H¹(ℝ)`. -/
theorem greenFormulaReal (ψ φ : h1RealSubmodule) :
    ⟪(φ : L2Real), I • realWeakDeriv ψ⟫_ℂ - ⟪I • realWeakDeriv φ, (ψ : L2Real)⟫_ℂ = 0 := by
  let ψS : h1SplitSubmodule := ⟨(ψ : L2Real), h1RealSubmodule_le_h1SplitSubmodule ψ.2⟩
  let φS : h1SplitSubmodule := ⟨(φ : L2Real), h1RealSubmodule_le_h1SplitSubmodule φ.2⟩
  have hgr := greenFormulaSplit ψS φS
  rw [← realWeakDeriv_eq_splitWeakDeriv ψ, ← realWeakDeriv_eq_splitWeakDeriv φ] at hgr
  rw [hgr, splitTraceMinus_eq_realRep_zero, splitTracePlus_eq_realRep_zero,
    splitTraceMinus_eq_realRep_zero, splitTracePlus_eq_realRep_zero, sub_self, mul_zero]

/-- **Green's formula on `H¹(0, 1)`**: for `ψ, φ ∈ H¹(0, 1)`,
`⟨i ψ', φ⟩_{L²(0,1)} - ⟨ψ, i φ'⟩_{L²(0,1)} = i (ψ(1) conj(φ(1)) - ψ(0) conj(φ(0)))`. -/
theorem greenFormulaUnit (ψ φ : h1UnitSubmodule) :
    ⟪(φ : L2Unit), I • unitWeakDeriv ψ⟫_ℂ - ⟪I • unitWeakDeriv φ, (ψ : L2Unit)⟫_ℂ =
      I * (unitTrace1 ψ * star (unitTrace1 φ) - unitTrace0 ψ * star (unitTrace0 φ)) := by
  rw [← unitIntegral_mul_star_eq_inner (I • unitWeakDeriv ψ) (φ : L2Unit),
    ← unitIntegral_mul_star_eq_inner (ψ : L2Unit) (I • unitWeakDeriv φ)]
  have h1 : IntervalIntegrable (fun x : ℝ ↦
      (⇑(I • unitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Unit) : ℝ → ℂ) x)) volume 0 1 :=
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval zero_le_one
      (TauCeti.isInL2Interval_iff.2 (Lp.memLp _)) (TauCeti.isInL2Interval_iff.2 (Lp.memLp _))
  have h2 : IntervalIntegrable (fun x : ℝ ↦
      (⇑(ψ : L2Unit) : ℝ → ℂ) x * star ((⇑(I • unitWeakDeriv φ) : ℝ → ℂ) x)) volume 0 1 :=
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval zero_le_one
      (TauCeti.isInL2Interval_iff.2 (Lp.memLp _)) (TauCeti.isInL2Interval_iff.2 (Lp.memLp _))
  rw [← intervalIntegral.integral_sub h1 h2]
  have hae : (fun x : ℝ ↦
      (⇑(I • unitWeakDeriv ψ) : ℝ → ℂ) x * star ((⇑(φ : L2Unit) : ℝ → ℂ) x) -
      (⇑(ψ : L2Unit) : ℝ → ℂ) x * star ((⇑(I • unitWeakDeriv φ) : ℝ → ℂ) x)) =ᵐ[unitMeasure]
      fun x : ℝ ↦ I * (deriv (unitRep ψ) x * star (unitRep φ x) +
        unitRep ψ x * star (deriv (unitRep φ) x)) := by
    filter_upwards [Lp.coeFn_smul I (unitWeakDeriv ψ), Lp.coeFn_smul I (unitWeakDeriv φ),
      unitRep_ae_eq ψ, unitRep_ae_eq φ,
      deriv_unitRep_ae_eq ψ, deriv_unitRep_ae_eq φ] with x hψ hφ hrψ hrφ hdψ hdφ
    rw [hψ, hφ, hdψ, hdφ, ← hrψ, ← hrφ]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
    ring
  have hd1 : IntervalIntegrable (fun x ↦ deriv (unitRep ψ) x * star (unitRep φ x)) volume 0 1 :=
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval zero_le_one
      (TauCeti.isInL2Interval_iff.2 (isInH1Interval_unitRep ψ).memLp_deriv)
      (isInH1Interval_unitRep φ).isInL2Interval
  have hd2 : IntervalIntegrable (fun x ↦ unitRep ψ x * star (deriv (unitRep φ) x)) volume 0 1 :=
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval zero_le_one
      (isInH1Interval_unitRep ψ).isInL2Interval
      (TauCeti.isInL2Interval_iff.2 (isInH1Interval_unitRep φ).memLp_deriv)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hd1 hd2,
    TauCeti.integral_deriv_mul_star_add_mul_deriv_star zero_le_one
      (isInH1Interval_unitRep ψ) (isInH1Interval_unitRep φ),
    unitTrace1_def, unitTrace1_def, unitTrace0_def, unitTrace0_def]

end GreenFormulas

/-! ### Self-adjointness and resolvent identification criteria -/

section OperatorCriteria

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dense_domain_of_surjective_sub_smul (A : H →ₗ.[ℂ] H)
    (hsym : A.IsFormalAdjoint A) {z : ℂ} (hz : z.im ≠ 0)
    (hsub : ∀ φ : H, ∃ ψ : A.domain, A ψ - z • (ψ : H) = φ) :
    Dense (A.domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨ψ, hψ⟩ := hsub x
  have hx0 : ⟪(ψ : H), x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ x).mp hx (ψ : H) ψ.2
  have hIm : (⟪(ψ : H), A ψ⟫_ℂ).im = 0 := hsym.im_inner_self_apply ψ
  have hexp : ⟪(ψ : H), A ψ⟫_ℂ - z * ⟪(ψ : H), (ψ : H)⟫_ℂ = 0 := by
    rw [← hψ, inner_sub_right, inner_smul_right] at hx0; exact hx0
  have him : z.im * (⟪(ψ : H), (ψ : H)⟫_ℂ).re = 0 := by
    have hi := congrArg Complex.im hexp
    have hre : (⟪(ψ : H), (ψ : H)⟫_ℂ).im = 0 := by simp [← Complex.ofReal_pow]
    simp only [Complex.sub_im, Complex.mul_im, hIm, hre, mul_zero, zero_add, zero_sub,
      zero_im] at hi
    exact neg_eq_zero.mp hi
  have hψre : (⟪(ψ : H), (ψ : H)⟫_ℂ).re = 0 := (mul_eq_zero.mp him).resolve_left hz
  have hψ0 : (ψ : H) = 0 :=
    (re_inner_self_nonpos (𝕜 := ℂ) (x := (ψ : H))).mp (by simpa using hψre.le)
  have h0 : ψ = 0 := Subtype.ext hψ0
  rw [h0] at hψ
  simpa using hψ.symm

/-- **Von Neumann self-adjointness criterion** at an arbitrary nonreal shift `z`: a formally
self-adjoint operator `A` is self-adjoint if `A - z I` and `A - star z I` are surjective. -/
theorem isSelfAdjoint_of_surjective_sub_smul (A : H →ₗ.[ℂ] H) (hsym : A.IsFormalAdjoint A)
    {z : ℂ} (hz : z.im ≠ 0)
    (h1 : ∀ φ : H, ∃ ψ : A.domain, A ψ - z • (ψ : H) = φ)
    (h2 : ∀ φ : H, ∃ ψ : A.domain, A ψ - star z • (ψ : H) = φ) :
    IsSelfAdjoint A := by
  have hdense := dense_domain_of_surjective_sub_smul A hsym hz h1
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsym.le_adjoint hdense)
  have hker : ∀ w : A†.domain, A† w = star z • (w : H) → (w : H) = 0 := by
    intro w hw
    obtain ⟨v, hv⟩ := h1 (w : H)
    have hadj : ⟪A† w, (v : H)⟫_ℂ = ⟪(w : H), A v⟫_ℂ :=
      LinearPMap.adjoint_isFormalAdjoint hdense w v
    rw [hw, inner_smul_left, ← Complex.star_def, star_star] at hadj
    have key : ⟪(w : H), A v⟫_ℂ - z * ⟪(w : H), (v : H)⟫_ℂ = ⟪(w : H), (w : H)⟫_ℂ := by
      rw [← inner_smul_right, ← inner_sub_right, hv]
    have hww : ⟪(w : H), (w : H)⟫_ℂ = 0 := by rw [← key, ← hadj]; ring
    exact inner_self_eq_zero.mp hww
  apply LinearPMap.le_of_eqLocus_ge
  intro w hw
  set W : A†.domain := ⟨w, hw⟩ with hWdef
  obtain ⟨x, hx⟩ := h2 (A† W - star z • (W : H))
  have hxin : (x : H) ∈ A†.domain := (hsym.le_adjoint hdense).1 x.2
  have hxeq : A† ⟨(x : H), hxin⟩ = A x :=
    ((hsym.le_adjoint hdense).2 (x := x) (y := ⟨(x : H), hxin⟩) rfl).symm
  set W' : A†.domain := W - ⟨(x : H), hxin⟩ with hW'def
  have hW'val : (W' : H) = (W : H) - (x : H) := by simp only [hW'def, Submodule.coe_sub]
  have hAW' : A† W' = star z • (W' : H) := by
    have e1 : A† W' = A† W - A x := by rw [hW'def, LinearPMap.map_sub, hxeq]
    have hrearr : A† W - A x = star z • (W : H) - star z • (x : H) := by
      have h2eq : A† W = A x - star z • (x : H) + star z • (W : H) := by rw [hx]; abel
      rw [h2eq]; abel
    rw [e1, hrearr, hW'val, smul_sub]
  have hWx : (W : H) = (x : H) := sub_eq_zero.mp (hW'val ▸ hker W' hAW')
  have hwx : w = (x : H) := by
    have hWcoe : (W : H) = w := by rw [hWdef]
    rw [← hWcoe]; exact hWx
  subst hwx
  exact ⟨hw, x.2, hxeq⟩

omit [CompleteSpace H] in
/-- Identifying the shifted inverse `A.subInv z = (A - z • I)⁻¹` from any continuous right
inverse `R` mapping `H` into `A.domain` with `(A - z • I) (R y) = y`. -/
theorem subInv_eq_of_rightInverse {A : H →ₗ.[ℂ] H} {z : ℂ} (hz : z ∈ A.resolventSet)
    (R : H →L[ℂ] H) (hR_dom : ∀ y : H, R y ∈ A.domain)
    (hR_eq : ∀ y : H, A ⟨R y, hR_dom y⟩ - z • R y = y) :
    A.subInv z = R := by
  ext1 y
  calc A.subInv z y = A.subInv z (A ⟨R y, hR_dom y⟩ - z • R y) := by rw [hR_eq]
    _ = R y := A.subInv_apply_sub hz ⟨R y, hR_dom y⟩

/-- Two self-adjoint operators with equal shifted inverses `A.subInv z = B.subInv z` at some
nonreal `z` are equal. -/
theorem eq_of_isSelfAdjoint_of_subInv_eq {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {z : ℂ} (hz : z.im ≠ 0) (hsub : A.subInv z = B.subInv z) :
    A = B := by
  have hzA := hA.mem_resolventSet_of_im_ne_zero hz
  have hzB := hB.mem_resolventSet_of_im_ne_zero hz
  have hres : A.resolvent z = B.resolvent z := by
    have h1 := congrArg Neg.neg hsub
    rwa [LinearPMap.subInv_eq_neg_resolvent hzA, LinearPMap.subInv_eq_neg_resolvent hzB,
      neg_neg, neg_neg] at h1
  refine hA.eq_of_le hB ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hm := LinearPMap.resolvent_mem_domain hzB (z • x - A ⟨x, hx⟩)
    rwa [← hres, LinearPMap.resolvent_smul_sub_apply hzA ⟨x, hx⟩] at hm
  · have hval : B.resolvent z (z • (x : H) - A x) = (y : H) := by
      rw [← hres, LinearPMap.resolvent_smul_sub_apply hzA x, hxy]
    have hs := LinearPMap.smul_sub_apply_resolvent hzB (z • (x : H) - A x)
    rw [show (⟨B.resolvent z (z • (x : H) - A x), LinearPMap.resolvent_mem_domain hzB _⟩ :
        B.domain) = y from Subtype.ext hval, hval, hxy] at hs
    rw [show A x = z • (y : H) - (z • (y : H) - A x) by abel, ← hs]
    abel

end OperatorCriteria

end

end Papers.arxiv_2312_15775
