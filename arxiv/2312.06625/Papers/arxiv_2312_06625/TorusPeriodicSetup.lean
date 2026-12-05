module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v1), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2312_06625.EuclideanIdentifiability
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Torus Setup, Haar Equivalences, and Benchmark Potentials

This module formalizes lattice periodicity on `Fin d → ℝ`, unit-square domains `[0, 1]^2`,
`[0, 1)^2`, and `[-1/2, 1/2)^2`, Haar measure integral equivalences on `UnitAddTorus (Fin 2)`,
and the periodic smooth benchmark potentials `V_ex1`–`V_ex5` from Section 5 of Guo, Mou, Yang,
and Zhou, "Decoding Mean Field Games from Population and Environment Observations By Gaussian
Processes" (`arXiv:2312.06625v1`), under standard Lean axioms.

## Main declarations

* `IsLatticePeriodic`: `ℤ^d`-periodicity predicate and algebraic closure lemmas.
* `unitSquare01`, `unitSquare01Ico`, `unitSquareHalfIco`, `torusLift`: unit square domains and
  lifting from `UnitAddTorus d`.
* `integral_unitAddTorus_finTwo_eq_setIntegral_pi_Ioc`,
  `integral_unitAddTorus_finTwo_eq_setIntegral_unitSquare01`,
  `integral_unitAddTorus_finTwo_eq_setIntegral_unitSquareHalfIco`,
  `setIntegral_unitSquare01Ico_eq_unitSquare01`,
  `setIntegral_unitSquareHalfIco_eq_unitSquare01_of_periodic`: Haar integral bridges.
* `V_ex1`, `V_ex2`, `V_ex3`, `V_ex4`, `V_ex5`: benchmark potentials from Section 5.1–5.5
  together with lattice-periodicity and `ContDiff ℝ ⊤` smoothness proofs.

## Source correspondence

* Sections 5.1–5.5 (`arXiv:2312.06625v1`): periodic torus domains and benchmark potentials.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2312_06625

private theorem contDiff_coord_torus {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff

/-! ### Lattice periodicity and unit-square torus bridges -/

/-- `ℤ^d`-periodicity of a function on `Fin d → ℝ`. -/
def IsLatticePeriodic {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ k : Fin d → ℤ, Function.Periodic f (fun i ↦ (k i : ℝ))

theorem IsLatticePeriodic_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    IsLatticePeriodic f = (∀ k : Fin d → ℤ, Function.Periodic f (fun i ↦ (k i : ℝ))) := by rfl

@[simp] theorem IsLatticePeriodic_iff {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    IsLatticePeriodic f ↔ ∀ k : Fin d → ℤ, Function.Periodic f (fun i ↦ (k i : ℝ)) := Iff.rfl

theorem IsLatticePeriodic.add {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : IsLatticePeriodic f)
    (hg : IsLatticePeriodic g) : IsLatticePeriodic (fun x ↦ f x + g x) := fun k ↦ (hf k).add (hg k)

theorem IsLatticePeriodic.sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : IsLatticePeriodic f)
    (hg : IsLatticePeriodic g) : IsLatticePeriodic (fun x ↦ f x - g x) := fun k ↦ (hf k).sub (hg k)

theorem IsLatticePeriodic.const_add {d : ℕ} {f : (Fin d → ℝ) → ℝ} (c : ℝ)
    (hf : IsLatticePeriodic f) : IsLatticePeriodic (fun x ↦ f x + c) := fun k x ↦ by simp [hf k x]

theorem IsLatticePeriodic.const_mul {d : ℕ} {f : (Fin d → ℝ) → ℝ} (c : ℝ)
    (hf : IsLatticePeriodic f) : IsLatticePeriodic (fun x ↦ c * f x) := fun k x ↦ by simp [hf k x]

theorem IsLatticePeriodic.comp {d : ℕ} {f : (Fin d → ℝ) → ℝ} (g : ℝ → ℝ)
    (hf : IsLatticePeriodic f) : IsLatticePeriodic (fun x ↦ g (f x)) := fun k x ↦ by simp [hf k x]

theorem IsLatticePeriodic.coordLaplacian {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsLatticePeriodic u) : IsLatticePeriodic (coordLaplacian u) :=
  fun k ↦ coordLaplacian_periodic (hu k)

/-- The closed unit square `[0, 1]^2` in `Fin 2 → ℝ`. -/
def unitSquare01 : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) 1

theorem unitSquare01_def : unitSquare01 = Set.Icc (0 : Fin 2 → ℝ) 1 := by rfl

theorem mem_unitSquare01_iff (x : Fin 2 → ℝ) :
    x ∈ unitSquare01 ↔ (0 : Fin 2 → ℝ) ≤ x ∧ x ≤ 1 := Set.mem_Icc

/-- The half-open unit square `[0, 1) × [0, 1)` in `Fin 2 → ℝ`. -/
def unitSquare01Ico : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1

theorem unitSquare01Ico_def :
    unitSquare01Ico = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1 := by rfl

theorem mem_unitSquare01Ico_iff (x : Fin 2 → ℝ) :
    x ∈ unitSquare01Ico ↔ ∀ i : Fin 2, 0 ≤ x i ∧ x i < 1 := by simp [unitSquare01Ico_def]

/-- The centered half-open unit square `[-1/2, 1/2) × [-1/2, 1/2)` in `Fin 2 → ℝ`. -/
def unitSquareHalfIco : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)

theorem unitSquareHalfIco_def :
    unitSquareHalfIco = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by rfl

theorem mem_unitSquareHalfIco_iff (x : Fin 2 → ℝ) :
    x ∈ unitSquareHalfIco ↔ ∀ i : Fin 2, -(1 / 2 : ℝ) ≤ x i ∧ x i < 1 / 2 := by
  simp [unitSquareHalfIco_def]

/-- Lift of a function on `UnitAddTorus d` to `d → ℝ` via the quotient map. -/
def torusLift {d : Type*} (f : UnitAddTorus d → ℝ) (x : d → ℝ) : ℝ :=
  f fun i ↦ (x i : UnitAddCircle)

theorem torusLift_def {d : Type*} (f : UnitAddTorus d → ℝ) :
    torusLift f = fun x ↦ f fun i ↦ (x i : UnitAddCircle) := by rfl

@[simp] theorem torusLift_apply {d : Type*} (f : UnitAddTorus d → ℝ) (x : d → ℝ) :
    torusLift f x = f fun i ↦ (x i : UnitAddCircle) := by rfl

theorem isLatticePeriodic_torusLift {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) :
    IsLatticePeriodic (torusLift f) := fun k ↦ TauCeti.UnitAddTorus.periodic_comp_coe f k

private theorem pi_Ioc_ae_eq_Icc (a b : Fin 2 → ℝ) :
    (Set.pi Set.univ fun i : Fin 2 ↦ Set.Ioc (a i) (b i)) =ᵐ[volume] Set.Icc a b := by
  simpa [volume_pi] using
    (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ)) (f := a) (g := b))

private theorem pi_Ico_ae_eq_Ioc (a b : Fin 2 → ℝ) :
    (Set.pi Set.univ fun i : Fin 2 ↦ Set.Ico (a i) (b i)) =ᵐ[volume]
      (Set.pi Set.univ fun i : Fin 2 ↦ Set.Ioc (a i) (b i)) := by
  have h1 : (Set.pi Set.univ fun i : Fin 2 ↦ Set.Ico (a i) (b i)) =ᵐ[volume] Set.Icc a b := by
    simpa [volume_pi] using
      (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ)) (f := a) (g := b))
  exact h1.trans (pi_Ioc_ae_eq_Icc a b).symm

theorem setIntegral_unitSquare01Ico_eq_unitSquare01 (f : (Fin 2 → ℝ) → ℝ) :
    (∫ x in unitSquare01Ico, f x) = ∫ x in unitSquare01, f x := by
  rw [unitSquare01Ico_def, unitSquare01_def]
  exact setIntegral_congr_set ((pi_Ico_ae_eq_Ioc 0 1).trans (pi_Ioc_ae_eq_Icc 0 1))

private noncomputable def torusDescend {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (z : UnitAddTorus (Fin d)) : ℝ := g fun i ↦ (QuotientAddGroup.mk_surjective (z i)).choose

private theorem torusLift_torusDescend {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : IsLatticePeriodic g) :
    torusLift (torusDescend g) = g := by
  funext x; simp only [torusLift_apply, torusDescend]
  have hmem : ∀ i : Fin d, ∃ k : ℤ,
      (QuotientAddGroup.mk_surjective (x i : UnitAddCircle)).choose = x i + (k : ℝ) := fun i ↦ by
    have hdiff : (QuotientAddGroup.mk_surjective (x i : UnitAddCircle)).choose - x i ∈
        AddSubgroup.zmultiples (1 : ℝ) := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (QuotientAddGroup.mk_surjective (x i : UnitAddCircle)).choose_spec
    rcases AddSubgroup.mem_zmultiples_iff.1 hdiff with ⟨k, hk⟩
    have hk' : (QuotientAddGroup.mk_surjective (x i : UnitAddCircle)).choose - x i = (k : ℝ) := by
      simpa [zsmul_eq_mul, mul_one] using hk.symm
    exact ⟨k, by linarith⟩
  choose k hk using hmem
  rw [show (fun i ↦ (QuotientAddGroup.mk_surjective (x i : UnitAddCircle)).choose) =
      x + fun i ↦ (k i : ℝ) from funext hk, hg k x]

/-- Integrating a function on `UnitAddTorus (Fin 2)` against its Haar probability measure agrees
with integrating its periodic lift over `(t, t + 1]^2` for any base point `t : ℝ`. -/
theorem integral_unitAddTorus_finTwo_eq_setIntegral_pi_Ioc (t : ℝ)
    (f : UnitAddTorus (Fin 2) → ℝ) : (∫ z : UnitAddTorus (Fin 2), f z) =
      ∫ x in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioc t (t + 1)), torusLift f x := by
  let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc t (t + 1)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  let e : UnitAddTorus (Fin 2) ≃ᵐ (Fin 2 → Set.Ioc t (t + 1)) :=
    MeasurableEquiv.piCongrRight fun _ : Fin 2 ↦ AddCircle.measurableEquivIoc 1 t
  let eS : (Fin 2 → Set.Ioc t (t + 1)) ≃ᵐ S :=
    { toFun := fun w ↦ ⟨fun i ↦ (w i : ℝ), fun i _ ↦ (w i).2⟩
      invFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (measurable_pi_iff.2 fun i ↦
        measurable_subtype_coe.comp (measurable_pi_apply i)).subtype_mk
      measurable_invFun := measurable_pi_iff.2 fun i ↦
        ((measurable_pi_apply i).comp measurable_subtype_coe).subtype_mk }
  let μ_box : Measure (Fin 2 → Set.Ioc t (t + 1)) :=
    Measure.pi fun _ : Fin 2 ↦ (Measure.comap Subtype.val volume)
  have h_fin : ∀ _ : Fin 2, IsFiniteMeasure (Measure.comap (Subtype.val : Set.Ioc t (t + 1) → ℝ)
      volume) := fun _ ↦ ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ measurableSet_Ioc.subtype_image hs) _ MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype]
    change volume (Set.Ioc t (t + 1)) < ⊤; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmp : MeasurePreserving e volume μ_box := by
    have h0 : (volume : Measure (UnitAddTorus (Fin 2))) =
        Measure.pi fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      exact congrArg Measure.pi (funext fun _ ↦ by simp [AddCircle.volume_eq_smul_haarAddCircle])
    rw [h0]; exact measurePreserving_pi _ _ fun _ ↦ AddCircle.measurePreserving_equivIoc (T := 1)
  have hmpS : MeasurePreserving eS.symm (Measure.comap Subtype.val (volume : Measure (Fin 2 → ℝ)))
      μ_box := by
    refine ⟨eS.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hev : MeasurableSet (eS '' Set.pi Set.univ s) :=
      eS.measurableEmbedding.measurableSet_image.2 (MeasurableSet.univ_pi hs)
    have himg_eq : (Subtype.val : S → Fin 2 → ℝ) '' (eS '' Set.pi Set.univ s) =
        Set.pi Set.univ fun i ↦ (Subtype.val : Set.Ioc t (t + 1) → ℝ) '' s i := by
      ext x; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Subtype.exists]
      constructor
      · rintro ⟨w, hws, ⟨w', hw', hw'eq⟩, rfl⟩ i
        exact ⟨w' i, (w' i).2, hw' i, congrFun (congrArg Subtype.val hw'eq) i⟩
      · intro hx
        have hx' : ∀ i, ∃ h : x i ∈ Set.Ioc t (t + 1), (⟨x i, h⟩ : Set.Ioc t (t + 1)) ∈ s i :=
          fun i ↦ by rcases hx i with ⟨y, hy, hmem, rfl⟩; exact ⟨hy, hmem⟩
        exact ⟨x, fun i _ ↦ (hx' i).1, ⟨fun i ↦ ⟨x i, (hx' i).1⟩, fun i ↦ (hx' i).2,
          Subtype.ext rfl⟩, rfl⟩
    have hpre_eq : eS.symm ⁻¹' (Set.pi Set.univ s) = eS '' Set.pi Set.univ s := by
      ext x; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h ↦ ⟨eS.symm x, h, eS.apply_symm_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
    rw [Measure.map_apply eS.symm.measurable (MeasurableSet.univ_pi hs), hpre_eq,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hU ↦ hS_meas.subtype_image hU) _ hev, himg_eq, volume_pi, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hU ↦ measurableSet_Ioc.subtype_image hU) _ (hs i)).symm
  rw [(hmp.symm.integral_comp' f).symm, (hmpS.integral_comp' (fun w ↦ f (e.symm w))).symm,
    show (fun x : S ↦ f (e.symm (eS.symm x))) = fun x : S ↦ torusLift f (x : Fin 2 → ℝ) from
      funext fun x ↦ by simp only [torusLift_apply]; congr 1,
    integral_subtype_comap hS_meas (torusLift f)]

theorem integral_unitAddTorus_finTwo_eq_setIntegral_unitSquare01 (f : UnitAddTorus (Fin 2) → ℝ) :
    (∫ z : UnitAddTorus (Fin 2), f z) = ∫ x in unitSquare01, torusLift f x := by
  rw [integral_unitAddTorus_finTwo_eq_setIntegral_pi_Ioc 0 f, zero_add, unitSquare01_def]
  exact setIntegral_congr_set (pi_Ioc_ae_eq_Icc 0 1)

theorem integral_unitAddTorus_finTwo_eq_setIntegral_unitSquareHalfIco
    (f : UnitAddTorus (Fin 2) → ℝ) :
    (∫ z : UnitAddTorus (Fin 2), f z) = ∫ x in unitSquareHalfIco, torusLift f x := by
  rw [integral_unitAddTorus_finTwo_eq_setIntegral_pi_Ioc (-(1 / 2 : ℝ)) f, unitSquareHalfIco_def,
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  exact setIntegral_congr_set
    (pi_Ico_ae_eq_Ioc (fun _ : Fin 2 ↦ -(1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ))).symm

theorem setIntegral_unitSquareHalfIco_eq_unitSquare01_of_periodic {g : (Fin 2 → ℝ) → ℝ}
    (hg : IsLatticePeriodic g) : (∫ x in unitSquareHalfIco, g x) = ∫ x in unitSquare01, g x := by
  have h1 := integral_unitAddTorus_finTwo_eq_setIntegral_unitSquareHalfIco (torusDescend g)
  have h2 := integral_unitAddTorus_finTwo_eq_setIntegral_unitSquare01 (torusDescend g)
  rw [torusLift_torusDescend hg] at h1 h2; exact h1.symm.trans h2

theorem volume_unitSquare01 : volume unitSquare01 = 1 := by
  rw [unitSquare01_def, Real.volume_Icc_pi]; simp

theorem integral_unitSquare01_const (c : ℝ) : (∫ _ in unitSquare01, c) = c := by
  rw [setIntegral_const, Measure.real_def, volume_unitSquare01, ENNReal.toReal_one, one_smul]

theorem setIntegral_unitSquare01_sin_two_pi_zero :
    (∫ x in unitSquare01, Real.sin (2 * π * x 0)) = 0 := by
  let f₀ : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun r ↦ Real.sin (2 * π * r))
  let f₁ : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun _ ↦ (1 : ℝ))
  have h1 : (∫ x in unitSquare01, Real.sin (2 * π * x 0)) =
      ∫ x : Fin 2 → ℝ, f₀ (x 0) * f₁ (x 1) := by
    rw [unitSquare01_def, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases h : (0 : Fin 2 → ℝ) ≤ x ∧ x ≤ 1
    · have h0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨h.1 0, h.2 0⟩
      have h1' : x 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨h.1 1, h.2 1⟩
      simp [f₀, f₁, h, h0, h1']
    · have hnot : x 0 ∉ Set.Icc (0 : ℝ) 1 ∨ x 1 ∉ Set.Icc (0 : ℝ) 1 := by
        by_contra hc; push Not at hc
        exact h ⟨Fin.forall_fin_two.2 ⟨hc.1.1, hc.2.1⟩, Fin.forall_fin_two.2 ⟨hc.1.2, hc.2.2⟩⟩
      rcases hnot with h0 | h1' <;> simp [f₀, f₁, *]
  have hprod : (∫ x : Fin 2 → ℝ, f₀ (x 0) * f₁ (x 1)) = (∫ r, f₀ r) * ∫ r, f₁ r := by
    rw [show (fun x : Fin 2 → ℝ ↦ f₀ (x 0) * f₁ (x 1)) =
        fun x ↦ ∏ i : Fin 2, if i = 0 then f₀ (x i) else f₁ (x i) from
      funext fun x ↦ by simp [Fin.prod_univ_two],
      integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 2 ↦ ℝ)
        (fun i r ↦ if i = 0 then f₀ r else f₁ r), Fin.prod_univ_two]; simp
  have hint0 : (∫ r, f₀ r) = 0 := by
    rw [show (∫ r, f₀ r) = ∫ r in Set.Icc (0 : ℝ) 1, Real.sin (2 * π * r) from
        integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hF : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(Real.cos (2 * π * s)) / (2 * π)) (Real.sin (2 * π * r)) r :=
      fun r _ ↦ by
        convert (((hasDerivAt_id' r).const_mul (2 * π)).cos.neg).div_const (2 * π) using 1
        field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp [Real.cos_two_pi]
  rw [h1, hprod, hint0, zero_mul]

/-! ### Benchmark potentials `V_ex1`–`V_ex5` and their periodicity/smoothness -/

/-- Periodic potential `V(x, y) = sin(2πy) + sin(2πx) + cos(4πx)` on `ℝ²`. -/
def V_ex1 (x : Fin 2 → ℝ) : ℝ :=
  Real.sin (2 * π * x 1) + Real.sin (2 * π * x 0) + Real.cos (4 * π * x 0)

theorem V_ex1_def (x : Fin 2 → ℝ) :
    V_ex1 x = Real.sin (2 * π * x 1) + Real.sin (2 * π * x 0) + Real.cos (4 * π * x 0) := by rfl

@[simp] theorem V_ex1_apply (x : Fin 2 → ℝ) :
    V_ex1 x = Real.sin (2 * π * x 1) + Real.sin (2 * π * x 0) + Real.cos (4 * π * x 0) := by rfl

/-- Periodic potential `V(x, y) = cos(2πx) + sin(2πy) + sin(4πx)` on `ℝ²`. -/
def V_ex2 (x : Fin 2 → ℝ) : ℝ :=
  Real.cos (2 * π * x 0) + Real.sin (2 * π * x 1) + Real.sin (4 * π * x 0)

theorem V_ex2_def (x : Fin 2 → ℝ) :
    V_ex2 x = Real.cos (2 * π * x 0) + Real.sin (2 * π * x 1) + Real.sin (4 * π * x 0) := by rfl

@[simp] theorem V_ex2_apply (x : Fin 2 → ℝ) :
    V_ex2 x = Real.cos (2 * π * x 0) + Real.sin (2 * π * x 1) + Real.sin (4 * π * x 0) := by rfl

/-- Periodic potential `V(x, y) = sin(2πy) + sin(2πx) + cos(4πx)` on `ℝ²`. -/
def V_ex3 (x : Fin 2 → ℝ) : ℝ :=
  Real.sin (2 * π * x 1) + Real.sin (2 * π * x 0) + Real.cos (4 * π * x 0)

theorem V_ex3_def (x : Fin 2 → ℝ) :
    V_ex3 x = Real.sin (2 * π * x 1) + Real.sin (2 * π * x 0) + Real.cos (4 * π * x 0) := by rfl

@[simp] theorem V_ex3_apply (x : Fin 2 → ℝ) :
    V_ex3 x = Real.sin (2 * π * x 1) + Real.sin (2 * π * x 0) + Real.cos (4 * π * x 0) := by rfl

theorem V_ex3_eq_V_ex1 : V_ex3 = V_ex1 := by rfl

/-- Periodic potential `V(x, y) = cos(2πx) + cos(2πy) + cos(4πx)` on `ℝ²`. -/
def V_ex4 (x : Fin 2 → ℝ) : ℝ :=
  Real.cos (2 * π * x 0) + Real.cos (2 * π * x 1) + Real.cos (4 * π * x 0)

theorem V_ex4_def (x : Fin 2 → ℝ) :
    V_ex4 x = Real.cos (2 * π * x 0) + Real.cos (2 * π * x 1) + Real.cos (4 * π * x 0) := by rfl

@[simp] theorem V_ex4_apply (x : Fin 2 → ℝ) :
    V_ex4 x = Real.cos (2 * π * x 0) + Real.cos (2 * π * x 1) + Real.cos (4 * π * x 0) := by rfl

/-- Periodic potential `V(x) = 2 sin(2πx) + cos(2πx)` on `ℝ`. -/
def V_ex5 (x : Fin 1 → ℝ) : ℝ :=
  2 * Real.sin (2 * π * x 0) + Real.cos (2 * π * x 0)

theorem V_ex5_def (x : Fin 1 → ℝ) :
    V_ex5 x = 2 * Real.sin (2 * π * x 0) + Real.cos (2 * π * x 0) := by rfl

@[simp] theorem V_ex5_apply (x : Fin 1 → ℝ) :
    V_ex5 x = 2 * Real.sin (2 * π * x 0) + Real.cos (2 * π * x 0) := by rfl

theorem periodic_sin_two_mul_pi_coord {d : ℕ} (m₀ : ℤ) (j : Fin d) :
    IsLatticePeriodic (fun x : Fin d → ℝ ↦ Real.sin (2 * (m₀ : ℝ) * π * x j)) := fun k x ↦ by
  dsimp only; rw [Pi.add_apply, show 2 * (m₀ : ℝ) * π * (x j + (k j : ℝ)) =
      2 * (m₀ : ℝ) * π * x j + ((m₀ * k j : ℤ) : ℝ) * (2 * π) by push_cast; ring]
  exact Real.sin_add_int_mul_two_pi (2 * (m₀ : ℝ) * π * x j) (m₀ * k j)

theorem periodic_cos_two_mul_pi_coord {d : ℕ} (m₀ : ℤ) (j : Fin d) :
    IsLatticePeriodic (fun x : Fin d → ℝ ↦ Real.cos (2 * (m₀ : ℝ) * π * x j)) := fun k x ↦ by
  dsimp only; rw [Pi.add_apply, show 2 * (m₀ : ℝ) * π * (x j + (k j : ℝ)) =
      2 * (m₀ : ℝ) * π * x j + ((m₀ * k j : ℤ) : ℝ) * (2 * π) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi (2 * (m₀ : ℝ) * π * x j) (m₀ * k j)

theorem isLatticePeriodic_V_ex1 : IsLatticePeriodic V_ex1 := by
  have h1 := periodic_sin_two_mul_pi_coord (d := 2) 1 1
  have h2 := periodic_sin_two_mul_pi_coord (d := 2) 1 0
  have h3 := periodic_cos_two_mul_pi_coord (d := 2) 2 0
  simpa [V_ex1, mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using (h1.add h2).add h3

theorem isLatticePeriodic_V_ex2 : IsLatticePeriodic V_ex2 := by
  simpa [V_ex2, mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
    ((periodic_cos_two_mul_pi_coord (d := 2) 1 0).add
      (periodic_sin_two_mul_pi_coord (d := 2) 1 1)).add
      (periodic_sin_two_mul_pi_coord (d := 2) 2 0)

theorem isLatticePeriodic_V_ex3 : IsLatticePeriodic V_ex3 := isLatticePeriodic_V_ex1

theorem isLatticePeriodic_V_ex4 : IsLatticePeriodic V_ex4 := by
  simpa [V_ex4, mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using
    ((periodic_cos_two_mul_pi_coord (d := 2) 1 0).add
      (periodic_cos_two_mul_pi_coord (d := 2) 1 1)).add
      (periodic_cos_two_mul_pi_coord (d := 2) 2 0)

theorem isLatticePeriodic_V_ex5 : IsLatticePeriodic V_ex5 := by
  simpa [V_ex5] using
    ((periodic_sin_two_mul_pi_coord (d := 1) 1 0).const_mul 2).add
      (periodic_cos_two_mul_pi_coord (d := 1) 1 0)

theorem contDiff_V_ex1 : ContDiff ℝ ⊤ V_ex1 :=
  ((contDiff_const.mul (contDiff_coord_torus (d := 2) 1)).sin.add
    (contDiff_const.mul (contDiff_coord_torus (d := 2) 0)).sin).add
    (contDiff_const.mul (contDiff_coord_torus (d := 2) 0)).cos

theorem contDiff_V_ex2 : ContDiff ℝ ⊤ V_ex2 :=
  ((contDiff_const.mul (contDiff_coord_torus (d := 2) 0)).cos.add
    (contDiff_const.mul (contDiff_coord_torus (d := 2) 1)).sin).add
    (contDiff_const.mul (contDiff_coord_torus (d := 2) 0)).sin

theorem contDiff_V_ex3 : ContDiff ℝ ⊤ V_ex3 := contDiff_V_ex1

theorem contDiff_V_ex4 : ContDiff ℝ ⊤ V_ex4 :=
  ((contDiff_const.mul (contDiff_coord_torus (d := 2) 0)).cos.add
    (contDiff_const.mul (contDiff_coord_torus (d := 2) 1)).cos).add
    (contDiff_const.mul (contDiff_coord_torus (d := 2) 0)).cos

theorem contDiff_V_ex5 : ContDiff ℝ ⊤ V_ex5 :=
  (contDiff_const.mul (contDiff_const.mul (contDiff_coord_torus (d := 1) 0)).sin).add
    (contDiff_const.mul (contDiff_coord_torus (d := 1) 0)).cos

end Papers.arxiv_2312_06625

end
