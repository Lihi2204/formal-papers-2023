module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.TempelmanErgodic.RegularLattice
public import PaperLib.Probability.ExtremeValue.BreimanTail
public import PaperLib.Probability.ExtremeValue.MultivariateRegularVariation.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2301_10113.ClusterGeometry

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stochastic Volatility Field Assumptions, Spatial Ergodic Averages, and Ratio Bounds

Formalizes random field primitives, Assumption 2 (`\label{ass:randomfield}`, Section 3, L413–483),
the spatial Birkhoff–Khinchin ergodic theorem (Appendix A, Lemma 9 `\label{lem:ergodictheorem}`),
and the tail-ratio and extremal-approximation bounds (Section 5, Lemmas 1–2
`\label{lem:ratiobound}`) of Stehr & Rønn-Nielsen
(`arXiv:2301.10113v1`).
-/

public section
open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Pointwise symmDiff Topology
namespace Papers.arxiv_2301_10113
/-! ### 1. Random Field Primitives, Stationarity, Regular Variation, and Mixing -/
section FieldPrimitives
variable {Ω : Type*} {d : ℕ}
/-- The origin `0` belongs to `latticeCube 0 m` for every radius `m : ℕ`. -/
lemma zero_mem_latticeCube (m : ℕ) : (0 : Fin d → ℤ) ∈ latticeCube (0 : Fin d → ℤ) m :=
  self_mem_latticeCube 0 m
/-- Canonical `Nonempty` instance on `{z // z ∈ latticeCube v m}`. -/
instance instNonemptyLatticeCube (v : Fin d → ℤ) (m : ℕ) :
    Nonempty {z : Fin d → ℤ // z ∈ latticeCube v m} := ⟨⟨v, self_mem_latticeCube v m⟩⟩
/-- Unit sphere in `ℝ^{B^{(m)}}` equipped with the supremum norm. -/
abbrev CubeSphere (d m : ℕ) :=
  Metric.sphere (0 : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m} → ℝ) 1
/-- Sample-path realization map `ω ↦ (v ↦ R v ω)` of a random field on `ℤ^d`. -/
def fieldMap (R : (Fin d → ℤ) → Ω → ℝ) (ω : Ω) : (Fin d → ℤ) → ℝ := fun v ↦ R v ω
lemma fieldMap_def (R : (Fin d → ℤ) → Ω → ℝ) (ω : Ω) : fieldMap R ω = fun v ↦ R v ω := by rfl
@[simp, grind =] lemma fieldMap_apply (R : (Fin d → ℤ) → Ω → ℝ) (ω : Ω) (v : Fin d → ℤ) :
    fieldMap R ω v = R v ω := by rfl
@[simp] lemma fieldShift_fieldMap (R : (Fin d → ℤ) → Ω → ℝ) (v : Fin d → ℤ) (ω : Ω) :
    fieldShift d v (fieldMap R ω) = fieldMap (fun u ω' ↦ R (u + v) ω') ω := by rfl
/-- Non-exceedance event `{M_R(A) ≤ x}` (`Set.univ` for `A = ∅`). -/
def fieldMaxLe (R : (Fin d → ℤ) → Ω → ℝ) (A : Finset (Fin d → ℤ)) (x : ℝ) : Set Ω :=
  {ω | ∀ v ∈ A, R v ω ≤ x}
/-- Exceedance event `{M_R(A) > x}` (`∅` for `A = ∅`). -/
def fieldMaxGt (R : (Fin d → ℤ) → Ω → ℝ) (A : Finset (Fin d → ℤ)) (x : ℝ) : Set Ω :=
  {ω | ∃ v ∈ A, x < R v ω}
/-- Pointwise maximum `M_R(A)(ω) = max_{v ∈ A} R v ω` over a nonempty finite index set `A`. -/
def fieldMax (R : (Fin d → ℤ) → Ω → ℝ) (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (ω : Ω) : ℝ :=
  A.sup' hA fun v ↦ R v ω
section FieldMaxAPI
variable (R : (Fin d → ℤ) → Ω → ℝ)
lemma fieldMaxLe_def (A : Finset (Fin d → ℤ)) (x : ℝ) :
    fieldMaxLe R A x = {ω | ∀ v ∈ A, R v ω ≤ x} := by rfl
@[simp] lemma fieldMaxLe_empty (x : ℝ) : fieldMaxLe R ∅ x = Set.univ := by
  ext; simp [fieldMaxLe_def]
lemma fieldMaxLe_union (A B : Finset (Fin d → ℤ)) (x : ℝ) :
    fieldMaxLe R (A ∪ B) x = fieldMaxLe R A x ∩ fieldMaxLe R B x := by
  ext; simp [fieldMaxLe_def, or_imp, forall_and]
lemma fieldMaxGt_def (A : Finset (Fin d → ℤ)) (x : ℝ) :
    fieldMaxGt R A x = {ω | ∃ v ∈ A, x < R v ω} := by rfl
@[simp] lemma fieldMaxGt_empty (x : ℝ) : fieldMaxGt R ∅ x = ∅ := by ext; simp [fieldMaxGt_def]
lemma fieldMaxGt_union (A B : Finset (Fin d → ℤ)) (x : ℝ) :
    fieldMaxGt R (A ∪ B) x = fieldMaxGt R A x ∪ fieldMaxGt R B x := by
  ext; simp [fieldMaxGt_def, or_and_right, exists_or]
@[simp] lemma compl_fieldMaxLe (A : Finset (Fin d → ℤ)) (x : ℝ) :
    (fieldMaxLe R A x)ᶜ = fieldMaxGt R A x := by ext; simp [fieldMaxLe_def, fieldMaxGt_def]
@[simp] lemma compl_fieldMaxGt (A : Finset (Fin d → ℤ)) (x : ℝ) :
    (fieldMaxGt R A x)ᶜ = fieldMaxLe R A x := by ext; simp [fieldMaxLe_def, fieldMaxGt_def]
lemma fieldMax_def (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) (ω : Ω) :
    fieldMax R A hA ω = A.sup' hA fun v ↦ R v ω := by rfl
lemma fieldMaxLe_eq_fieldMax {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (x : ℝ) :
    fieldMaxLe R A x = {ω | fieldMax R A hA ω ≤ x} := by
  ext; simp [fieldMaxLe_def, fieldMax_def, Finset.sup'_le_iff]
lemma fieldMaxGt_eq_fieldMax {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (x : ℝ) :
    fieldMaxGt R A x = {ω | x < fieldMax R A hA ω} := by
  ext; simp [fieldMaxGt_def, fieldMax_def, Finset.lt_sup'_iff]
lemma measurableSet_fieldSigma_fieldMaxLe (y : (Fin d → ℤ) → ℝ) {A : Finset (Fin d → ℤ)}
    {B : Set (Fin d → ℤ)} (hAB : (A : Set (Fin d → ℤ)) ⊆ B) (x : ℝ) :
    MeasurableSet[fieldSigma R B] (fieldMaxLe (fun v ω ↦ y v * R v ω) A x) :=
  (show fieldMaxLe (fun v ω ↦ y v * R v ω) A x = ⋂ v ∈ A, {ω | y v * R v ω ≤ x} by
    ext; simp [fieldMaxLe_def]) ▸ Finset.measurableSet_biInter A fun v hv ↦
      measurableSet_Iic.preimage ((measurable_const_mul (y v)).comp
        (measurable_coord_fieldSigma (hAB hv)))
lemma measurableSet_fieldSigma_fieldMaxGt (y : (Fin d → ℤ) → ℝ) {A : Finset (Fin d → ℤ)}
    {B : Set (Fin d → ℤ)} (hAB : (A : Set (Fin d → ℤ)) ⊆ B) (x : ℝ) :
    MeasurableSet[fieldSigma R B] (fieldMaxGt (fun v ω ↦ y v * R v ω) A x) :=
  compl_fieldMaxLe (fun v ω ↦ y v * R v ω) A x ▸
    (measurableSet_fieldSigma_fieldMaxLe R y hAB x).compl
end FieldMaxAPI
@[simp, grind =] lemma mem_fieldMaxLe_iff {R : (Fin d → ℤ) → Ω → ℝ} {A : Finset (Fin d → ℤ)}
    {x : ℝ} {ω : Ω} : ω ∈ fieldMaxLe R A x ↔ ∀ v ∈ A, R v ω ≤ x := by rfl
lemma fieldMaxLe_anti {R : (Fin d → ℤ) → Ω → ℝ} {A B : Finset (Fin d → ℤ)} (h : A ⊆ B) (x : ℝ) :
    fieldMaxLe R B x ⊆ fieldMaxLe R A x := fun _ hω v hv ↦ hω v (h hv)
@[simp, grind =] lemma mem_fieldMaxGt_iff {R : (Fin d → ℤ) → Ω → ℝ} {A : Finset (Fin d → ℤ)}
    {x : ℝ} {ω : Ω} : ω ∈ fieldMaxGt R A x ↔ ∃ v ∈ A, x < R v ω := by rfl
lemma fieldMaxGt_mono {R : (Fin d → ℤ) → Ω → ℝ} {A B : Finset (Fin d → ℤ)} (h : A ⊆ B) (x : ℝ) :
    fieldMaxGt R A x ⊆ fieldMaxGt R B x := fun _ ⟨v, hv, hx⟩ ↦ ⟨v, h hv, hx⟩
variable [MeasurableSpace Ω]
lemma measurable_fieldMap {R : (Fin d → ℤ) → Ω → ℝ} (hR : ∀ v, Measurable (R v)) :
    Measurable (fieldMap R) := measurable_pi_iff.mpr hR
lemma aemeasurable_fieldMap {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
    (hR : ∀ v, AEMeasurable (R v) P) : AEMeasurable (fieldMap R) P := aemeasurable_pi_iff.mpr hR
/-- Distribution `P.map (fieldMap R)` of a random field `R` on `ℤ^d`. -/
noncomputable def fieldLaw (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ) :
    Measure ((Fin d → ℤ) → ℝ) := P.map (fieldMap R)
lemma fieldLaw_def (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ) :
    fieldLaw P R = P.map (fieldMap R) := by rfl
lemma isProbabilityMeasure_fieldLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : ∀ v, AEMeasurable (R v) P) :
    IsProbabilityMeasure (fieldLaw P R) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_fieldMap hR)).mpr inferInstance
/-- Strict stationarity of a random field `R` on `ℤ^d`. -/
def IsStationaryField (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ) : Prop :=
  (∀ v, AEMeasurable (R v) P) ∧ IsMeasurePreservingAddAction (fieldShift d) (fieldLaw P R)
@[simp, grind =] lemma isStationaryField_iff {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ} :
    IsStationaryField P R ↔
      (∀ v, AEMeasurable (R v) P) ∧ IsMeasurePreservingAddAction (fieldShift d) (fieldLaw P R) := by
  rfl
section StationaryAPI
variable {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
lemma IsStationaryField.aemeasurable (hR : IsStationaryField P R) (v : Fin d → ℤ) :
    AEMeasurable (R v) P := hR.1 v
lemma IsStationaryField.aemeasurable_fieldMap (hR : IsStationaryField P R) :
    AEMeasurable (fieldMap R) P := Papers.arxiv_2301_10113.aemeasurable_fieldMap hR.1
lemma IsStationaryField.isMeasurePreservingAddAction (hR : IsStationaryField P R) :
    IsMeasurePreservingAddAction (fieldShift d) (fieldLaw P R) := hR.2
lemma IsStationaryField.isProbabilityMeasure_fieldLaw [IsProbabilityMeasure P]
    (hR : IsStationaryField P R) : IsProbabilityMeasure (fieldLaw P R) :=
  Papers.arxiv_2301_10113.isProbabilityMeasure_fieldLaw hR.1
/-- Characterization of `IsStationaryField` via shift `IdentDistrib` of `fieldMap`. -/
theorem isStationaryField_iff_identDistrib_shift :
    IsStationaryField P R ↔ (∀ v, AEMeasurable (R v) P) ∧
      ∀ h : Fin d → ℤ, IdentDistrib (fun ω u ↦ R (u + h) ω) (fieldMap R) P P := by
  rw [isStationaryField_iff, isMeasurePreservingAddAction_fieldShift_iff]
  refine and_congr_right fun hR ↦ forall_congr' fun h ↦ ?_
  have hf := aemeasurable_fieldMap hR; have hsh := measurable_fieldShift d h
  have hmap := AEMeasurable.map_map_of_aemeasurable hsh.aemeasurable hf
  exact ⟨fun hmp ↦ ⟨hsh.comp_aemeasurable hf, hf, hmap.symm.trans hmp.map_eq⟩,
    fun hid ↦ ⟨hsh, hmap.trans hid.map_eq⟩⟩
theorem IsStationaryField.identDistrib_fieldMap_shift (hR : IsStationaryField P R) (h : Fin d → ℤ) :
    IdentDistrib (fun ω u ↦ R (u + h) ω) (fieldMap R) P P :=
  (isStationaryField_iff_identDistrib_shift.mp hR).2 h
theorem IsStationaryField.identDistrib_block (hR : IsStationaryField P R) {ι : Type*}
    (idx : ι → Fin d → ℤ) (h : Fin d → ℤ) :
    IdentDistrib (fun ω i ↦ R (idx i + h) ω) (fun ω i ↦ R (idx i) ω) P P :=
  (hR.identDistrib_fieldMap_shift h).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i))
theorem IsStationaryField.identDistrib_add (hR : IsStationaryField P R) (v h : Fin d → ℤ) :
    IdentDistrib (R (v + h)) (R v) P P :=
  (hR.identDistrib_fieldMap_shift h).comp (measurable_pi_apply v)
theorem IsStationaryField.identDistrib_zero (hR : IsStationaryField P R) (v : Fin d → ℤ) :
    IdentDistrib (R v) (R 0) P P := by simpa using hR.identDistrib_add 0 v
theorem IsStationaryField.comp_measurable (hR : IsStationaryField P R) {g : ℝ → ℝ}
    (hg : Measurable g) : IsStationaryField P (fun v ω ↦ g (R v ω)) :=
  isStationaryField_iff_identDistrib_shift.mpr ⟨fun v ↦ hg.comp_aemeasurable (hR.aemeasurable v),
    fun h ↦ (hR.identDistrib_fieldMap_shift h).comp
      (measurable_pi_iff.mpr fun u ↦ hg.comp (measurable_pi_apply u))⟩
theorem IsStationaryField.congr_ae {R' : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R)
    (h_ae : ∀ v, R v =ᵐ[P] R' v) : IsStationaryField P R' :=
  isStationaryField_iff_identDistrib_shift.mpr ⟨fun v ↦ (hR.aemeasurable v).congr (h_ae v), fun h ↦
    let hsh := hR.identDistrib_fieldMap_shift h
    ((IdentDistrib.of_ae_eq hsh.aemeasurable_fst ((ae_all_iff.mpr h_ae).mono fun _ hω ↦
      funext fun u ↦ hω (u + h))).symm.trans hsh).trans (IdentDistrib.of_ae_eq
        hR.aemeasurable_fieldMap ((ae_all_iff.mpr h_ae).mono fun _ hω ↦ funext fun v ↦ hω v))⟩
lemma IsStationaryField.measureReal_gt_eq (hR : IsStationaryField P R) (v : Fin d → ℤ) (x : ℝ) :
    P.real {ω | x < R v ω} = P.real {ω | x < R 0 ω} :=
  congrArg ENNReal.toReal ((hR.identDistrib_zero v).measure_mem_eq measurableSet_Ioi)
lemma IsStationaryField.measureReal_lt_eq (hR : IsStationaryField P R) (v : Fin d → ℤ) (x : ℝ) :
    P.real {ω | R v ω < x} = P.real {ω | R 0 ω < x} :=
  congrArg ENNReal.toReal ((hR.identDistrib_zero v).measure_mem_eq measurableSet_Iio)
lemma IsStationaryField.measureReal_abs_gt_eq (hR : IsStationaryField P R) (v : Fin d → ℤ) (x : ℝ) :
    P.real {ω | x < |R v ω|} = P.real {ω | x < |R 0 ω|} := congrArg ENNReal.toReal
  ((hR.identDistrib_zero v).measure_mem_eq (measurableSet_Ioi.preimage continuous_abs.measurable))
lemma IsStationaryField.measureReal_mul_gt_eq (hR : IsStationaryField P R) (v : Fin d → ℤ)
    (y x : ℝ) : P.real {ω | x < y * R v ω} = P.real {ω | x < y * R 0 ω} := congrArg ENNReal.toReal
  ((hR.identDistrib_zero v).measure_mem_eq (measurableSet_Ioi.preimage (measurable_const_mul y)))
lemma IsStationaryField.measureReal_finset_mul_gt_shift_eq (hR : IsStationaryField P R)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) (x : ℝ) :
    P.real {ω | ∃ u ∈ S, x < c u * R (u + v) ω} = P.real {ω | ∃ u ∈ S, x < c u * R u ω} :=
  let E : Set ((Fin d → ℤ) → ℝ) := ⋃ u ∈ S, {z | x < c u * z u}
  (show {ω | ∃ u ∈ S, x < c u * R (u + v) ω} = (fun ω u ↦ R (u + v) ω) ⁻¹' E by ext; simp [E]) ▸
  (show {ω | ∃ u ∈ S, x < c u * R u ω} = fieldMap R ⁻¹' E by ext; simp [E]) ▸
  congrArg ENNReal.toReal ((hR.identDistrib_fieldMap_shift v).measure_mem_eq <|
    Finset.measurableSet_biUnion S fun u _ ↦
      measurableSet_Ioi.preimage ((measurable_const_mul (c u)).comp (measurable_pi_apply u)))
end StationaryAPI
/-- Ergodicity of `Y` on `ℤ^d`: `0`/`1` triviality of `strictFieldInvariantSigma d`. -/
def IsErgodicField (P : Measure Ω) (Y : (Fin d → ℤ) → Ω → ℝ) : Prop := ∀ s : Set ((Fin d → ℤ) → ℝ),
  MeasurableSet[strictFieldInvariantSigma d] s → fieldLaw P Y s = 0 ∨ fieldLaw P Y s = 1
@[simp, grind =] lemma isErgodicField_iff {P : Measure Ω} {Y : (Fin d → ℤ) → Ω → ℝ} :
    IsErgodicField P Y ↔ ∀ s : Set ((Fin d → ℤ) → ℝ),
      MeasurableSet[strictFieldInvariantSigma d] s → fieldLaw P Y s = 0 ∨ fieldLaw P Y s = 1 := by
  rfl
/-- Multivariate regular variation of a random field `R` on `ℤ^d` with index `α > 0`. -/
def IsRegularlyVaryingField (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ) (α : ℝ)
    (Θ : ∀ m : ℕ, Measure (CubeSphere d m)) : Prop := ∀ m : ℕ, IsPiMultivariateRegularlyVarying P
  (fun ω (v : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m}) ↦ R v.1 ω) α (Θ m)
@[simp, grind =] lemma isRegularlyVaryingField_iff {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
    {α : ℝ} {Θ : ∀ m : ℕ, Measure (CubeSphere d m)} :
    IsRegularlyVaryingField P R α Θ ↔ ∀ m : ℕ, IsPiMultivariateRegularlyVarying P
      (fun ω (v : {v : Fin d → ℤ // v ∈ latticeCube (0 : Fin d → ℤ) m}) ↦ R v.1 ω) α (Θ m) := by rfl
lemma IsRegularlyVaryingField.pos {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ} {α : ℝ}
    {Θ : ∀ m : ℕ, Measure (CubeSphere d m)} (hR : IsRegularlyVaryingField P R α Θ) : 0 < α :=
  (isRegularlyVaryingField_iff.mp hR 0).pos
/-- Two-sided tail-balance condition `P(Z₀ < -x) / P(Z₀ > x) → (1 - p) / p` with `p ∈ (0, 1]`. -/
def HasTailBalance (P : Measure Ω) (Z₀ : Ω → ℝ) (p : ℝ) : Prop := p ∈ Set.Ioc 0 1 ∧
  Tendsto (fun x : ℝ ↦ P.real {ω | Z₀ ω < -x} / P.real {ω | x < Z₀ ω}) atTop (𝓝 ((1 - p) / p))
@[simp, grind =] lemma hasTailBalance_iff {P : Measure Ω} {Z₀ : Ω → ℝ} {p : ℝ} :
    HasTailBalance P Z₀ p ↔ p ∈ Set.Ioc 0 1 ∧ Tendsto
      (fun x : ℝ ↦ P.real {ω | Z₀ ω < -x} / P.real {ω | x < Z₀ ω}) atTop (𝓝 ((1 - p) / p)) := by rfl
lemma HasTailBalance.mem_Ioc {P : Measure Ω} {Z₀ : Ω → ℝ} {p : ℝ} (h : HasTailBalance P Z₀ p) :
    p ∈ Set.Ioc 0 1 := h.1
lemma HasTailBalance.pos {P : Measure Ω} {Z₀ : Ω → ℝ} {p : ℝ} (h : HasTailBalance P Z₀ p) :
    0 < p := h.1.1
lemma HasTailBalance.le_one {P : Measure Ω} {Z₀ : Ω → ℝ} {p : ℝ} (h : HasTailBalance P Z₀ p) :
    p ≤ 1 := h.1.2
lemma HasTailBalance.tendsto {P : Measure Ω} {Z₀ : Ω → ℝ} {p : ℝ} (h : HasTailBalance P Z₀ p) :
    Tendsto (fun x : ℝ ↦ P.real {ω | Z₀ ω < -x} / P.real {ω | x < Z₀ ω})
      atTop (𝓝 ((1 - p) / p)) := h.2
/-- Box-separated strong mixing (`α`-mixing) of a random field `R` on `ℤ^d`. -/
def IsBoxSeparatedStrongMixing (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ)
    (αMix : (Fin d → ℝ) → ℝ) : Prop := (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → 0 ≤ αMix h) ∧
  (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → ∀ a b : Fin d → ℤ, ∀ A B : Set (Fin d → ℤ),
    A ⊆ (Finset.Icc a b : Set (Fin d → ℤ)) → B ⊆ ((Finset.Icc a b : Set (Fin d → ℤ))ᶜ) →
    AreCoordSeparated h A B → ∀ E₁ E₂, MeasurableSet[fieldSigma R A] E₁ →
      MeasurableSet[fieldSigma R B] E₂ → |P.real (E₁ ∩ E₂) - P.real E₁ * P.real E₂| ≤ αMix h) ∧
  Tendsto αMix (Filter.pi fun _ ↦ atTop) (𝓝 0)
section MixingAPI
variable {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
@[simp, grind =] lemma isBoxSeparatedStrongMixing_iff {αMix : (Fin d → ℝ) → ℝ} :
    IsBoxSeparatedStrongMixing P R αMix ↔ (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → 0 ≤ αMix h) ∧
      (∀ h : Fin d → ℝ, (∀ l, 0 < h l) → ∀ a b : Fin d → ℤ, ∀ A B : Set (Fin d → ℤ),
        A ⊆ (Finset.Icc a b : Set (Fin d → ℤ)) → B ⊆ ((Finset.Icc a b : Set (Fin d → ℤ))ᶜ) →
        AreCoordSeparated h A B → ∀ E₁ E₂, MeasurableSet[fieldSigma R A] E₁ →
          MeasurableSet[fieldSigma R B] E₂ → |P.real (E₁ ∩ E₂) - P.real E₁ * P.real E₂| ≤ αMix h) ∧
      Tendsto αMix (Filter.pi fun _ ↦ atTop) (𝓝 0) := by rfl
theorem IsStrongMixingField.isBoxSeparatedStrongMixing {αMix : (Fin d → ℝ) → ℝ}
    (hmix : IsStrongMixingField P R αMix) : IsBoxSeparatedStrongMixing P R αMix :=
  let ⟨h0, hbd, hlim⟩ := isStrongMixingField_iff.mp hmix
  ⟨h0, fun h hh _ _ A B _ _ hsep E₁ E₂ hE₁ hE₂ ↦ hbd h hh A B hsep E₁ hE₁ E₂ hE₂, hlim⟩
theorem IsMDependentField.isBoxSeparatedStrongMixing [IsProbabilityMeasure P] {m : ℕ}
    (hm : IsMDependentField P R m) :
    IsBoxSeparatedStrongMixing P R (fun h ↦ if ∀ l, (m : ℝ) < h l then 0 else 1) :=
  hm.isStrongMixingField.isBoxSeparatedStrongMixing
theorem IsBoxSeparatedStrongMixing.tendsto_comp {αMix : (Fin d → ℝ) → ℝ}
    (hmix : IsBoxSeparatedStrongMixing P R αMix) {γ : ℕ → Fin d → ℝ} (hγ : TendstoCoordAtTop γ) :
    Tendsto (fun n ↦ αMix (γ n)) atTop (𝓝 0) := hmix.2.2.comp hγ.tendsto_pi_atTop
/-- Every `m`-dependent field satisfies the box-separated mixing-scale condition along `t_seq`. -/
theorem IsMDependentField.exists_mixingScale [IsProbabilityMeasure P] {m : ℕ}
    (hm : IsMDependentField P R m) (D : ℕ → Finset (Fin d → ℤ)) {t_seq : ℕ → Fin d → ℕ}
    (ht : TendstoCoordAtTop (fun n l ↦ (t_seq n l : ℝ))) :
    ∃ (αMix : (Fin d → ℝ) → ℝ) (γ_mix : ℕ → Fin d → ℝ),
      IsBoxSeparatedStrongMixing P R αMix ∧ TendstoCoordAtTop γ_mix ∧
      IsLittleOCoord γ_mix (fun n l ↦ (t_seq n l : ℝ)) ∧
      Tendsto (fun n ↦ αMix (γ_mix n) * ((D n).card : ℝ) / (coordProdNat (t_seq n) : ℝ))
        atTop (𝓝 0) := by
  classical
  have ht' := tendstoCoordAtTop_iff.mp ht
  refine ⟨fun h ↦ if ∀ l, (m : ℝ) < h l then 0 else 1, fun n l ↦ Real.sqrt (t_seq n l : ℝ),
    hm.isBoxSeparatedStrongMixing,
    tendstoCoordAtTop_iff.mpr fun l ↦ Real.tendsto_sqrt_atTop.comp (ht' l),
    isLittleOCoord_iff.mpr fun l ↦ (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (ht' l))).congr' ((ht' l).eventually_gt_atTop 0 |>.mono
        fun _ _ ↦ by simp only [Function.comp_apply, Real.sqrt_div_self]),
    tendsto_const_nhds.congr' (eventually_all.mpr (fun l ↦
      (Real.tendsto_sqrt_atTop.comp (ht' l)).eventually_gt_atTop (m : ℝ)) |>.mono fun _ hn ↦ by
        simp only [Function.comp_apply] at hn; simp [hn])⟩
end MixingAPI
private lemma measureReal_biUnion_finset_le (P : Measure Ω) [IsFiniteMeasure P]
    {ι : Type*} (A : Finset ι) (s : ι → Set Ω) : P.real (⋃ v ∈ A, s v) ≤ ∑ v ∈ A, P.real (s v) :=
  (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne
    (measure_biUnion_finset_le (μ := P) A _)).trans_eq
    (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)
lemma measureReal_fieldMaxGt_le (P : Measure Ω) [IsFiniteMeasure P] (R : (Fin d → ℤ) → Ω → ℝ)
    (A : Finset (Fin d → ℤ)) (x : ℝ) :
    P.real (fieldMaxGt R A x) ≤ ∑ v ∈ A, P.real {ω | x < R v ω} :=
  (show fieldMaxGt R A x = ⋃ v ∈ A, {ω | x < R v ω} by ext; simp [fieldMaxGt_def]) ▸
    measureReal_biUnion_finset_le P A _
lemma abs_measureReal_fieldMaxLe_sub_le (P : Measure Ω) [IsFiniteMeasure P]
    (R₁ R₂ : (Fin d → ℤ) → Ω → ℝ) (A : Finset (Fin d → ℤ)) (x : ℝ) :
    |P.real (fieldMaxLe R₁ A x) - P.real (fieldMaxLe R₂ A x)| ≤
      ∑ v ∈ A, (P.real {ω | x < R₂ v ω ∧ R₁ v ω ≤ x} + P.real {ω | x < R₁ v ω ∧ R₂ v ω ≤ x}) := by
  have hh (F₁ F₂ : (Fin d → ℤ) → Ω → ℝ) : P.real (fieldMaxLe F₁ A x) - P.real (fieldMaxLe F₂ A x) ≤
      ∑ v ∈ A, P.real {ω | x < F₂ v ω ∧ F₁ v ω ≤ x} :=
    have hsub : fieldMaxLe F₁ A x ⊆ fieldMaxLe F₂ A x ∪ ⋃ v ∈ A, {ω | x < F₂ v ω ∧ F₁ v ω ≤ x} :=
      fun _ h₁ ↦ (em _).imp_right fun h₂ ↦ by
        simp only [mem_fieldMaxLe_iff, not_forall, not_le] at h₂
        rcases h₂ with ⟨v, hv, hgt⟩; exact Set.mem_iUnion₂.mpr ⟨v, hv, hgt, h₁ v hv⟩
    by linarith [(measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _),
      measureReal_biUnion_finset_le P A fun v ↦ {ω | x < F₂ v ω ∧ F₁ v ω ≤ x}]
  rw [Finset.sum_add_distrib, abs_sub_le_iff]
  exact ⟨(hh R₁ R₂).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)),
    (hh R₂ R₁).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))⟩
private lemma measureReal_and_div_bounds (P : Measure Ω) (p₁ p₂ : Ω → Prop) :
    0 ≤ P.real {ω | p₁ ω ∧ p₂ ω} / P.real {ω | p₂ ω} ∧
      P.real {ω | p₁ ω ∧ p₂ ω} / P.real {ω | p₂ ω} ≤ 1 :=
  ⟨div_nonneg measureReal_nonneg measureReal_nonneg, if h0 : P.real {ω | p₂ ω} = 0 then by simp [h0]
    else (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))).mpr
      (ENNReal.toReal_mono (fun htop ↦ by simp [Measure.real, htop] at h0)
        (measure_mono fun _ hω ↦ hω.2))⟩
/-- Anti-clustering condition along `lo`, `t_seq`, and norming sequence `a`. -/
def SatisfiesAntiClustering (P : Measure Ω) (R : (Fin d → ℤ) → Ω → ℝ)
    (lo : LinearOrder (Fin d → ℤ)) (t_seq : ℕ → Fin d → ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ s > 0, Tendsto (fun m : ℕ ↦ limsup (fun n : ℕ ↦
    P.real ({ω | (∃ v ∈ futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0, s * a n < |R v ω|) ∧
      s * a n < |R 0 ω|}) / P.real {ω | s * a n < |R 0 ω|}) atTop) atTop (𝓝 0)
@[simp, grind =] lemma satisfiesAntiClustering_iff {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
    {lo : LinearOrder (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {a : ℕ → ℝ} :
    SatisfiesAntiClustering P R lo t_seq a ↔ ∀ s > 0, Tendsto (fun m : ℕ ↦ limsup (fun n : ℕ ↦
      P.real ({ω | (∃ v ∈ futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0, s * a n < |R v ω|) ∧
        s * a n < |R 0 ω|}) / P.real {ω | s * a n < |R 0 ω|}) atTop) atTop (𝓝 0) := by rfl
theorem satisfiesAntiClustering_iff_forall_eps {P : Measure Ω} {R : (Fin d → ℤ) → Ω → ℝ}
    {lo : LinearOrder (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {a : ℕ → ℝ} :
    SatisfiesAntiClustering P R lo t_seq a ↔ ∀ s > 0, ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∃ N : ℕ, ∀ n ≥ N,
      P.real ({ω | (∃ v ∈ futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0, s * a n < |R v ω|) ∧
        s * a n < |R 0 ω|}) / P.real {ω | s * a n < |R 0 ω|} < ε := by
  refine forall₂_congr fun s _ ↦ ?_
  let q m n := P.real ({ω | (∃ v ∈ futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0,
      s * a n < |R v ω|) ∧ s * a n < |R 0 ω|}) / P.real {ω | s * a n < |R 0 ω|}
  have hqb m n : 0 ≤ q m n ∧ q m n ≤ 1 := measureReal_and_div_bounds P _ _
  have hq1 m : IsBoundedUnder (· ≤ ·) atTop (q m) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ (hqb m n).2)⟩
  have hls0 m : 0 ≤ limsup (q m) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ (hqb m n).1) (hq1 m)
  rw [Metric.tendsto_nhds]; refine ⟨fun h ε hε ↦ let ⟨M, hM⟩ := eventually_atTop.mp (h ε hε)
    ⟨M, fun m hm ↦ eventually_atTop.mp (eventually_lt_of_limsup_lt (by
      have := hM m hm; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hls0 m)] at this) (hq1 m))⟩,
    fun h ε hε ↦ let ⟨M, hM⟩ := h (ε / 2) (half_pos hε)
    eventually_atTop.mpr ⟨M, fun m hm ↦ let ⟨N, hN⟩ := hM m hm; by
      have := limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ (hqb m n).1)
        (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).le⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hls0 m)]; linarith⟩⟩
/-- Stationary `m₀`-dependent fields satisfy `SatisfiesAntiClustering`. -/
theorem IsMDependentField.satisfiesAntiClustering [NeZero d] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : (Fin d → ℤ) → Ω → ℝ} {m₀ : ℕ} (hdep : IsMDependentField P R m₀)
    (hR : IsStationaryField P R) {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ}
    {x_seq : ℕ → Fin d → ℝ} (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (lo : LinearOrder (Fin d → ℤ)) {a : ℕ → ℝ} (ha_abs : ∀ s > 0, ∃ C : ℝ, ∀ᶠ n in atTop,
      ((D n).card : ℝ) * P.real {ω | s * a n < |R 0 ω|} ≤ C) :
    SatisfiesAntiClustering P R lo t_seq a := by
  rw [satisfiesAntiClustering_iff_forall_eps]; intro s hs ε hε; obtain ⟨C, hC⟩ := ha_abs s hs
  have hcf n : ((futureBox lo (t_seq n) 0).card : ℝ) ≤ (3 : ℝ) ^ d * coordProdNat (t_seq n) := by
    exact_mod_cast (futureBox_def .. ▸ (Finset.card_filter_le _ _).trans <| by
      rw [Pi.card_Icc, coordProdNat_def, show (3 : ℕ) ^ d = ∏ _ : Fin d, 3 by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun l _ ↦ by
        rw [Int.card_Icc]; have := (isBoxApproxGeometry_iff.mp hgeom).2.1 n l; dsimp; omega)
  have hlim0 : Tendsto (fun n ↦ (3 : ℝ) ^ d * (coordProdNat (t_seq n) : ℝ) *
      (max C 0 / ((D n).card : ℝ))) atTop (𝓝 0) :=
    (by simpa using (((isBoxApproxGeometry_iff.mp hgeom).2.2.2.2.1).const_mul
      ((3 : ℝ) ^ d)).mul_const (max C 0) : Tendsto (fun n ↦ (3 : ℝ) ^ d *
        ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) * max C 0) atTop (𝓝 0)).congr
      fun _ ↦ by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (hgeom.tendsto_card_atTop.eventually_gt_atTop 0).and
    (hC.and (hlim0.eventually (Iio_mem_nhds hε)))
  refine ⟨m₀, fun m hm ↦ ⟨N, fun n hn ↦ ?_⟩⟩; obtain ⟨hD, hCn, hlt⟩ := hN n hn
  by_cases hden : P.real {ω | s * a n < |R 0 ω|} = 0; · simp [hden, hε]
  let A := futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0
  have hsep : AreCoordSeparated (fun _ ↦ (m₀ : ℝ)) (A : Set (Fin d → ℤ)) {0} :=
    areCoordSeparated_iff.mpr fun v hv z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]; rcases Finset.mem_sdiff.mp hv with ⟨hvF, hvL⟩
      have hvC : ¬∀ l, |v l - 0| ≤ (m : ℤ) := fun hC ↦ hvL
        (mem_futureLocalBox_iff.mpr ⟨mem_latticeCube_iff.mpr hC, (mem_futureBox_iff.mp hvF).2⟩)
      push Not at hvC; rcases hvC with ⟨l, hl⟩
      exact ⟨l, by simpa [abs_neg] using (Nat.cast_le.mpr hm).trans_lt (by exact_mod_cast (by
        simpa using hl : (m : ℤ) < |v l|) : (m : ℝ) < |(v l : ℝ)|)⟩
  have hms {B : Set (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ B) :
      MeasurableSet[fieldSigma R B] {ω | s * a n < |R v ω|} :=
    (measurableSet_Ioi.preimage continuous_abs.measurable).preimage (measurable_coord_fieldSigma hv)
  let E₁ := {ω | ∃ v ∈ A, s * a n < |R v ω|}; let E₂ := {ω | s * a n < |R 0 ω|}
  have hri : P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ := by
    rw [Measure.real, (Indep_iff _ _ P).mp ((isMDependentField_iff.mp hdep) _ _ hsep) E₁ E₂
      ((show E₁ = ⋃ v ∈ A, {ω | s * a n < |R v ω|} by ext; simp [E₁]) ▸
        Finset.measurableSet_biUnion A fun _ hv ↦ hms hv) (hms (Set.mem_singleton 0)),
      ENNReal.toReal_mul]; rfl
  change P.real (E₁ ∩ E₂) / P.real E₂ < ε; rw [hri, mul_div_cancel_right₀ _ hden]
  exact (((measureReal_fieldMaxGt_le P (fun v ω ↦ |R v ω|) A (s * a n)).trans_eq (by
      simp_rw [hR.measureReal_abs_gt_eq _ (s * a n), Finset.sum_const, nsmul_eq_mul]; rfl)).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
      (Finset.card_le_card Finset.sdiff_subset)).trans (hcf n)) measureReal_nonneg)).trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' hD).mpr (hCn.trans (le_max_left C 0)))
      (by positivity)) |>.trans_lt hlt
/-! ### 2. Stochastic Volatility Model Assumptions and Marginal Consequences -/
/-- Model assumptions on `(Y_v Z_v)` and its approximating fields `(Z_v^t)` (Assumption 2). -/
structure SatisfiesSVFieldAssumptions (P : Measure Ω)
    (D : ℕ → Finset (Fin d → ℤ)) (t_seq : ℕ → Fin d → ℕ) (lo : LinearOrder (Fin d → ℤ))
    (Y Z : (Fin d → ℤ) → Ω → ℝ) (Zt : ℕ → (Fin d → ℤ) → Ω → ℝ) (α p : ℝ)
    (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)) (Cplus Cminus : ℕ → ℝ) : Prop where
  stationary_Z : IsStationaryField P Z
  tailBalance_Z : HasTailBalance P (Z 0) p
  stationary_Zt : ∀ t : ℕ, IsStationaryField P (Zt t)
  identDistrib_pair : ∀ (t : ℕ) (v : Fin d → ℤ),
    IdentDistrib (fun ω ↦ (Z v ω, Zt t v ω)) (fun ω ↦ (Z 0 ω, Zt t 0 ω)) P P
  regularlyVarying_Zt : ∀ t : ℕ, IsRegularlyVaryingField P (Zt t) α (Θt t)
  mixing_Zt : ∀ t : ℕ, ∃ (αMix : (Fin d → ℝ) → ℝ) (γ_mix : ℕ → Fin d → ℝ),
    IsBoxSeparatedStrongMixing P (Zt t) αMix ∧ TendstoCoordAtTop γ_mix ∧
    IsLittleOCoord γ_mix (fun n l ↦ (t_seq n l : ℝ)) ∧
    Tendsto (fun n ↦ αMix (γ_mix n) * ((D n).card : ℝ) / (coordProdNat (t_seq n) : ℝ)) atTop (𝓝 0)
  antiClustering_Zt : ∀ t : ℕ, ∃ a_t : ℕ → ℝ,
    Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a_t n < Zt t 0 ω}) atTop (𝓝 1) ∧
    SatisfiesAntiClustering P (Zt t) lo t_seq a_t
  pos_Cplus : ∀ t : ℕ, 0 < Cplus t
  pos_Cminus : ∀ t : ℕ, 0 < Cminus t
  tendsto_rightTail_ratio : ∀ t : ℕ,
    Tendsto (fun x : ℝ ↦ P.real {ω | x < Zt t 0 ω} / P.real {ω | x < Z 0 ω}) atTop (𝓝 (Cplus t))
  tendsto_leftTail_ratio_of_lt_one : p < 1 → ∀ t : ℕ,
    Tendsto (fun x : ℝ ↦ P.real {ω | Zt t 0 ω < -x} / P.real {ω | Z 0 ω < -x}) atTop (𝓝 (Cminus t))
  tendsto_leftTail_ratio_of_eq_one : p = 1 → ∀ t : ℕ,
    Tendsto (fun x : ℝ ↦ P.real {ω | Zt t 0 ω < -x} / P.real {ω | x < Z 0 ω}) atTop (𝓝 0)
  tendsto_Cplus : Tendsto Cplus atTop (𝓝 1)
  tendsto_Cminus : Tendsto Cminus atTop (𝓝 1)
  liminf_joint_rightTail : liminf (fun t : ℕ ↦ liminf (fun x : ℝ ↦
    P.real {ω | x < Zt t 0 ω ∧ x < Z 0 ω} / P.real {ω | x < Z 0 ω}) atTop) atTop = 1
  liminf_joint_leftTail : p < 1 → liminf (fun t : ℕ ↦ liminf (fun x : ℝ ↦
    P.real {ω | Zt t 0 ω < -x ∧ Z 0 ω < -x} / P.real {ω | Z 0 ω < -x}) atTop) atTop = 1
  stationary_Y : IsStationaryField P Y
  indep_Y : IndepFun (fieldMap Y) (fun ω ↦ (fieldMap Z ω, fun t : ℕ ↦ fieldMap (Zt t) ω)) P
  exists_moment_Y : ∃ γ > α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P
private lemma pos_and_pos_of_div_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hdiv : 0 < a / b) :
    0 < a ∧ 0 < b := ⟨lt_of_le_of_ne ha fun h0 ↦ by simp [← h0] at hdiv,
  lt_of_le_of_ne hb fun h0 ↦ by simp [← h0] at hdiv⟩
/-- Self-approximating specialization of `SatisfiesSVFieldAssumptions` (`Zt t = Z`). -/
theorem SatisfiesSVFieldAssumptions.of_self {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)}
    {t_seq : ℕ → Fin d → ℕ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
    {Θ : ∀ m : ℕ, Measure (CubeSphere d m)} (hZ_stat : IsStationaryField P Z)
    (hZ_bal : HasTailBalance P (Z 0) p) (hZ_pos : ∀ᶠ x : ℝ in atTop, 0 < P.real {ω | x < Z 0 ω})
    (hZ_rv : IsRegularlyVaryingField P Z α Θ)
    (hZ_mix : ∃ (αMix : (Fin d → ℝ) → ℝ) (γ_mix : ℕ → Fin d → ℝ),
      IsBoxSeparatedStrongMixing P Z αMix ∧ TendstoCoordAtTop γ_mix ∧
      IsLittleOCoord γ_mix (fun n l ↦ (t_seq n l : ℝ)) ∧
      Tendsto (fun n ↦ αMix (γ_mix n) * ((D n).card : ℝ) / (coordProdNat (t_seq n) : ℝ))
        atTop (𝓝 0)) (hZ_anti : ∃ a : ℕ → ℝ,
      Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1) ∧
      SatisfiesAntiClustering P Z lo t_seq a)
    (hY_stat : IsStationaryField P Y) (hYZ_indep : IndepFun (fieldMap Y) (fieldMap Z) P)
    (hY_mom : ∃ γ > α, Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) :
    SatisfiesSVFieldAssumptions P D t_seq lo Y Z (fun _ ↦ Z) α p (fun _ ↦ Θ)
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  have hL (hp : p < 1) :
      Tendsto (fun x : ℝ ↦ P.real {ω | Z 0 ω < -x} / P.real {ω | Z 0 ω < -x}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hZ_bal.tendsto.eventually
      (lt_mem_nhds (div_pos (sub_pos.mpr hp) hZ_bal.pos))).mono fun _ hx ↦
        (div_self (pos_and_pos_of_div_pos measureReal_nonneg measureReal_nonneg hx).1.ne').symm)
  have hR : Tendsto (fun x : ℝ ↦ P.real {ω | x < Z 0 ω} / P.real {ω | x < Z 0 ω}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hZ_pos.mono fun _ hx ↦ (div_self hx.ne').symm)
  { stationary_Z := hZ_stat, tailBalance_Z := hZ_bal, stationary_Zt := fun _ ↦ hZ_stat
    identDistrib_pair := fun _ v ↦
      (hZ_stat.identDistrib_zero v).comp (measurable_id.prodMk measurable_id)
    regularlyVarying_Zt := fun _ ↦ hZ_rv, mixing_Zt := fun _ ↦ hZ_mix
    antiClustering_Zt := fun _ ↦ hZ_anti, pos_Cplus := fun _ ↦ zero_lt_one
    pos_Cminus := fun _ ↦ zero_lt_one, tendsto_rightTail_ratio := fun _ ↦ hR
    tendsto_leftTail_ratio_of_lt_one := fun hp _ ↦ hL hp
    tendsto_leftTail_ratio_of_eq_one := fun hp _ ↦ by simpa [hp] using hZ_bal.tendsto
    tendsto_Cplus := tendsto_const_nhds, tendsto_Cminus := tendsto_const_nhds
    liminf_joint_rightTail := by simp only [and_self, hR.liminf_eq, liminf_const]
    liminf_joint_leftTail := fun hp ↦ by simp only [and_self, (hL hp).liminf_eq, liminf_const]
    stationary_Y := hY_stat, exists_moment_Y := hY_mom
    indep_Y := hYZ_indep.comp measurable_id
      (measurable_id.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_id)) }
section SVFieldConsequences
variable {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ}
  {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ}
  {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus : ℕ → ℝ}
  (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
include h
lemma SatisfiesSVFieldAssumptions.pos_alpha : 0 < α := (h.regularlyVarying_Zt 0).pos
lemma SatisfiesSVFieldAssumptions.indepFun_Y_Z : IndepFun (fieldMap Y) (fieldMap Z) P :=
  h.indep_Y.comp measurable_id measurable_fst
lemma SatisfiesSVFieldAssumptions.indepFun_Y_Zt (t : ℕ) :
    IndepFun (fieldMap Y) (fieldMap (Zt t)) P :=
  h.indep_Y.comp measurable_id ((measurable_pi_apply t).comp measurable_snd)
lemma SatisfiesSVFieldAssumptions.indepFun_Y0_Z0 : IndepFun (Y 0) (Z 0) P :=
  h.indepFun_Y_Z.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
/-- Upgraded mixing-scale witness with strictly positive coordinates `0 < γ_n l` for all `n, l`. -/
theorem SatisfiesSVFieldAssumptions.exists_pos_mixingScale (t : ℕ) :
    ∃ (αMix : (Fin d → ℝ) → ℝ) (γ_mix : ℕ → Fin d → ℝ),
      (∀ n l, 0 < γ_mix n l) ∧ IsBoxSeparatedStrongMixing P (Zt t) αMix ∧
      TendstoCoordAtTop γ_mix ∧ IsLittleOCoord γ_mix (fun n l ↦ (t_seq n l : ℝ)) ∧
      Tendsto (fun n ↦ αMix (γ_mix n) * ((D n).card : ℝ) / (coordProdNat (t_seq n) : ℝ))
        atTop (𝓝 0) := by
  classical
  obtain ⟨αMix, γ₀, hmix, hγ_top, hγ_o, hα_lim⟩ := h.mixing_Zt t
  have hev : ∀ᶠ n in atTop, ∀ i : Fin d, 0 < γ₀ n i :=
    eventually_all.mpr fun i ↦ ((tendstoCoordAtTop_iff.mp hγ_top) i).eventually_gt_atTop 0
  let γ n l := if ∀ i, 0 < γ₀ n i then γ₀ n l else 1
  refine ⟨αMix, γ, fun n l ↦ by dsimp [γ]; split_ifs with hp; exacts [hp l, zero_lt_one], hmix,
    tendstoCoordAtTop_iff.mpr fun l ↦
      ((tendstoCoordAtTop_iff.mp hγ_top) l).congr' (hev.mono fun _ hn ↦ by simp [γ, hn]),
    isLittleOCoord_iff.mpr fun l ↦
      ((isLittleOCoord_iff.mp hγ_o) l).congr' (hev.mono fun _ hn ↦ by simp [γ, hn]),
    hα_lim.congr' (hev.mono fun n hn ↦ by
      dsimp; rw [show γ n = γ₀ n from funext fun l ↦ by simp [γ, hn]])⟩
private lemma eventually_pos_tails (t : ℕ) : (∀ᶠ x : ℝ in atTop, 0 < P.real {ω | x < Z 0 ω}) ∧
    (∀ᶠ x : ℝ in atTop, 0 < P.real {ω | x < Zt t 0 ω}) :=
  have hev := (h.tendsto_rightTail_ratio t).eventually (lt_mem_nhds (h.pos_Cplus t))
  ⟨hev.mono fun _ hx ↦ (pos_and_pos_of_div_pos measureReal_nonneg measureReal_nonneg hx).2,
    hev.mono fun _ hx ↦ (pos_and_pos_of_div_pos measureReal_nonneg measureReal_nonneg hx).1⟩
private lemma absTailConst_pos (t : ℕ) :
    0 < 1 + if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0 := by
  split_ifs with hp
  · linarith [mul_pos (div_pos (h.pos_Cminus t) (h.pos_Cplus t))
      (div_pos (sub_pos.mpr hp) h.tailBalance_Z.pos)]
  · norm_num
private lemma tendsto_left_div_right_Zt (t : ℕ) :
    Tendsto (fun x : ℝ ↦ P.real {ω | Zt t 0 ω < -x} / P.real {ω | x < Zt t 0 ω}) atTop
      (𝓝 (if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0)) := by
  have hleft_Z : Tendsto (fun x : ℝ ↦ P.real {ω | Zt t 0 ω < -x} / P.real {ω | x < Z 0 ω}) atTop
      (𝓝 (if p < 1 then Cminus t * ((1 - p) / p) else 0)) := by
    split_ifs with hp
    · exact ((h.tendsto_leftTail_ratio_of_lt_one hp t).mul h.tailBalance_Z.tendsto).congr'
        ((h.tailBalance_Z.tendsto.eventually (lt_mem_nhds (div_pos (sub_pos.mpr hp)
          h.tailBalance_Z.pos))).mono fun _ hx ↦ div_mul_div_cancel₀
            (pos_and_pos_of_div_pos measureReal_nonneg measureReal_nonneg hx).1.ne')
    · exact h.tendsto_leftTail_ratio_of_eq_one (le_antisymm h.tailBalance_Z.le_one (not_lt.mp hp)) t
  have hdiv := hleft_Z.div (h.tendsto_rightTail_ratio t) (h.pos_Cplus t).ne'
  rw [show (if p < 1 then Cminus t * ((1 - p) / p) else 0) / Cplus t =
      if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0 by split_ifs <;> ring] at hdiv
  exact hdiv.congr' ((eventually_pos_tails h t).1.mono fun _ hx ↦
    div_div_div_cancel_right₀ hx.ne' _ _)
private lemma tendsto_abs_tail_div_Zt [IsProbabilityMeasure P] (t : ℕ) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < |Zt t 0 ω|} / P.real {ω | x < Zt t 0 ω}) atTop
      (𝓝 (1 + if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0)) := by
  refine (tendsto_const_nhds.add (tendsto_left_div_right_Zt h t)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), (eventually_pos_tails h t).2] with x _ hx_pos
  rw [show {ω | x < |Zt t 0 ω|} = {ω | x < Zt t 0 ω} ∪ {ω | Zt t 0 ω < -x} by
      ext; simp [lt_abs, lt_neg],
    measureReal_union₀ (nullMeasurableSet_lt ((h.stationary_Zt t).aemeasurable 0)
      aemeasurable_const) (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2; linarith).aedisjoint, add_div, div_self hx_pos.ne']
/-- Positivity `0 < 𝔼[(Θ_0^{t,m})_+^α]` of the origin spectral moment for every `t` and `m`. -/
theorem SatisfiesSVFieldAssumptions.spectral_zero_pos [IsProbabilityMeasure P] (t m : ℕ) :
    0 < ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂(Θt t m) := by
  have hrv := isRegularlyVaryingField_iff.mp (h.regularlyVarying_Zt t) m
  have hcoord := hrv.tendsto_prob_coord_gt_div_norm ⟨0, zero_mem_latticeCube m⟩ one_pos
  simp only [one_mul, Real.one_rpow] at hcoord
  let L : ℝ := 1 + if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0
  have := absTailConst_pos h t; let K : ℝ := ((2 * m + 1 : ℝ) ^ d) * (L + 1)
  have hK : 0 < K := by positivity
  refine (inv_pos.mpr hK).trans_le (ge_of_tendsto hcoord ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ), (eventually_pos_tails h t).2,
    hrv.eventually_pos_norm,
    (tendsto_abs_tail_div_Zt h t).eventually (Iio_mem_nhds (lt_add_one L))] with x hx0 hxp hn hlt
  rw [inv_le_comm₀ hK (div_pos hxp hn), inv_div, div_le_iff₀ hxp,
    show {ω | x < ‖fun v : {v // v ∈ latticeCube 0 m} ↦ Zt t v.1 ω‖} =
        fieldMaxGt (fun v ω ↦ |Zt t v ω|) (latticeCube 0 m) x by
      ext; simp only [Set.mem_ofPred_eq, mem_fieldMaxGt_iff]
      rw [← not_le, pi_norm_le_iff_of_nonneg hx0]; push Not; simp only [Real.norm_eq_abs]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.1, v.2, hv⟩, fun ⟨v, hv, hlt⟩ ↦ ⟨⟨v, hv⟩, hlt⟩⟩]
  refine ((measureReal_fieldMaxGt_le P (fun v ω ↦ |Zt t v ω|) (latticeCube 0 m) x).trans_eq (by
    simp_rw [(h.stationary_Zt t).measureReal_abs_gt_eq _ x, Finset.sum_const, card_latticeCube,
      nsmul_eq_mul]; push_cast; rfl)).trans ?_
  dsimp [K]; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hxp).mp hlt).le (by positivity)
omit [MeasurableSpace Ω] h in
private lemma isRegularlyVarying_of_tendsto_div {f g : ℝ → ℝ} {ρ c : ℝ} (hc : 0 < c)
    (hg : Asymptotics.IsRegularlyVarying g ρ) (hfg : Tendsto (fun x ↦ f x / g x) atTop (𝓝 c)) :
    Asymptotics.IsRegularlyVarying f ρ :=
  have hsc : Asymptotics.IsRegularlyVarying (fun x ↦ c * g x) ρ := by
    simpa only [zero_add] using (Asymptotics.isSlowlyVarying_const hc).isRegularlyVarying.mul hg
  hsc.of_isEquivalent ((Asymptotics.isEquivalent_iff_tendsto_one hsc.eventually_ne_zero).mpr
    ((by simpa [hc.ne'] using hfg.const_mul c⁻¹ : Tendsto (fun x ↦ c⁻¹ * (f x / g x)) atTop (𝓝 1))
      |>.congr' (hg.eventually_ne_zero.mono fun _ hx ↦ by
        simp only [Pi.div_apply]; field_simp [hc.ne', hx])))
/-- Marginal right-tail regular variation of `Zt t 0` with index `-α`. -/
theorem SatisfiesSVFieldAssumptions.isRegularlyVarying_rightTail_Zt [IsProbabilityMeasure P]
    (t : ℕ) : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Zt t 0 ω}) (-α) :=
  let hrv0 := isRegularlyVaryingField_iff.mp (h.regularlyVarying_Zt t) 0
  isRegularlyVarying_of_tendsto_div (h.spectral_zero_pos t 0) hrv0.isRegularlyVarying_norm
    (by simpa only [one_mul, Real.one_rpow] using
      hrv0.tendsto_prob_coord_gt_div_norm ⟨0, zero_mem_latticeCube 0⟩ one_pos)
/-- Marginal right-tail regular variation of `Z 0` with index `-α`. -/
theorem SatisfiesSVFieldAssumptions.isRegularlyVarying_rightTail_Z [IsProbabilityMeasure P] :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ P.real {ω | x < Z 0 ω}) (-α) :=
  isRegularlyVarying_of_tendsto_div (inv_pos.mpr (h.pos_Cplus 0))
    (h.isRegularlyVarying_rightTail_Zt 0)
    (((h.tendsto_rightTail_ratio 0).inv₀ (h.pos_Cplus 0).ne').congr fun _ ↦ inv_div _ _)
section NormingConsequences
variable [NeZero d] [IsProbabilityMeasure P] {x_seq : ℕ → Fin d → ℝ}
  (hgeom : IsBoxApproxGeometry D t_seq x_seq)
include hgeom
omit [MeasurableSpace Ω] [NeZero d] [IsProbabilityMeasure P] h hgeom in
private lemma tendsto_mul_of_ratio {s u : ℕ → ℝ} {f g : ℝ → ℝ} {c L : ℝ}
    (hu : Tendsto u atTop atTop) (hg_pos : ∀ᶠ r in atTop, 0 < g r)
    (hrat : Tendsto (fun r ↦ f r / g r) atTop (𝓝 c))
    (hsg : Tendsto (fun n ↦ s n * g (u n)) atTop (𝓝 L)) :
    Tendsto (fun n ↦ s n * f (u n)) atTop (𝓝 (c * L)) :=
  ((hrat.comp hu).mul hsg).congr' (hu.eventually hg_pos |>.mono fun _ hp ↦ by
    dsimp only [Function.comp_apply]; field_simp [hp.ne'])
section WithNormingSeq
variable {a : ℕ → ℝ}
  (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
include ha
/-- Norming sequence scaling `a_n → ∞` and `|D_n| P(Z_0 > a_n x) → x ^ (-α)`. -/
theorem SatisfiesSVFieldAssumptions.tendsto_normingSeq :
    Tendsto a atTop atTop ∧ ∀ x > 0,
      Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) atTop (𝓝 (x ^ (-α))) :=
  tendsto_mul_tail_of_isRegularlyVarying
    (fun _ _ hxy ↦ measureReal_mono (fun _ hlt ↦ hxy.trans_lt hlt) (measure_ne_top P _))
    h.isRegularlyVarying_rightTail_Z hgeom.tendsto_card_atTop ha
/-- Marginal absolute-tail scaling `|D_n| P(|Z_0| > a_n x) → p⁻¹ * x ^ (-α)` along `a`. -/
theorem SatisfiesSVFieldAssumptions.tendsto_norming_abs_Z {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < |Z 0 ω|})
      atTop (𝓝 (p⁻¹ * x ^ (-α))) := let ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  tendsto_mul_of_ratio (ha_top.atTop_mul_const hx) (eventually_pos_tails h 0).1
    (tendsto_abs_tail_div_rightTail (h.stationary_Z.aemeasurable 0)
      h.isRegularlyVarying_rightTail_Z h.tailBalance_Z.mem_Ioc h.tailBalance_Z.tendsto) (ha_x x hx)
/-- Marginal right-tail scaling `|D_n| P(Z_0^t > a_n x) → C_t^+ * x ^ (-α)` along `a`. -/
theorem SatisfiesSVFieldAssumptions.tendsto_norming_rightTail_Zt (t : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Zt t 0 ω})
      atTop (𝓝 (Cplus t * x ^ (-α))) := let ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha
  tendsto_mul_of_ratio (ha_top.atTop_mul_const hx) (eventually_pos_tails h t).1
    (h.tendsto_rightTail_ratio t) (ha_x x hx)
/-- Marginal absolute-tail scaling for `Zt t 0` along the common norming sequence `a`. -/
theorem SatisfiesSVFieldAssumptions.tendsto_norming_abs_Zt (t : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < |Zt t 0 ω|}) atTop
      (𝓝 ((Cplus t + if p < 1 then Cminus t * ((1 - p) / p) else 0) * x ^ (-α))) := by
  rw [show (Cplus t + if p < 1 then Cminus t * ((1 - p) / p) else 0) * x ^ (-α) =
      (1 + if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0) * (Cplus t * x ^ (-α)) by
    have hCp := (h.pos_Cplus t).ne'; split_ifs; exacts [by field_simp [hCp], by ring]]
  exact tendsto_mul_of_ratio ((h.tendsto_normingSeq hgeom ha).1.atTop_mul_const hx)
    (eventually_pos_tails h t).2 (tendsto_abs_tail_div_Zt h t)
    (h.tendsto_norming_rightTail_Zt hgeom ha t hx)
/-- Anti-clustering transfer from `a_t` to any common norming sequence `a`. -/
theorem SatisfiesSVFieldAssumptions.antiClustering_transfer (t : ℕ) :
    SatisfiesAntiClustering P (Zt t) lo t_seq a := by
  obtain ⟨b, hb_norm, hb_anti⟩ := h.antiClustering_Zt t
  have hf_anti : Antitone (fun x ↦ P.real {ω | x < Zt t 0 ω}) :=
    fun _ _ hxy ↦ measureReal_mono (fun _ hlt ↦ hxy.trans_lt hlt) (measure_ne_top P _)
  have hα := h.pos_alpha; have hCp := h.pos_Cplus t
  obtain ⟨hb_top, hb_x⟩ := tendsto_mul_tail_of_isRegularlyVarying hf_anti
    (h.isRegularlyVarying_rightTail_Zt t) hgeom.tendsto_card_atTop hb_norm
  have hpow {c : ℝ} (hc : 0 < c) : (c ^ (-1 / α)) ^ (-α) = c := by
    rw [← Real.rpow_mul hc.le, show -1 / α * -α = 1 by field_simp, Real.rpow_one]
  let r₁ := (Cplus t + 1) ^ (-1 / α); let r₂ := (Cplus t / 2) ^ (-1 / α)
  have hr₁ := Real.rpow_pos_of_pos (by linarith : 0 < Cplus t + 1) (-1 / α)
  have hr₂ := Real.rpow_pos_of_pos (half_pos hCp) (-1 / α)
  have hev_sand : ∀ᶠ n in atTop, b n * r₁ ≤ a n ∧ a n ≤ b n * r₂ := by
    filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0,
      (hb_x r₁ hr₁).eventually (Ioi_mem_nhds (by rw [hpow (by linarith)]; linarith :
        Cplus t + 1 / 2 < r₁ ^ (-α))),
      (by simpa using h.tendsto_norming_rightTail_Zt hgeom ha t one_pos :
        Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Zt t 0 ω}) atTop (𝓝 (Cplus t)))
        |>.eventually (Ioo_mem_nhds (by linarith : 3 / 4 * Cplus t < Cplus t)
          (by linarith : Cplus t < Cplus t + 1 / 2)),
      (hb_x r₂ hr₂).eventually (Iio_mem_nhds (by rw [hpow (half_pos hCp)]; linarith :
        r₂ ^ (-α) < 3 / 4 * Cplus t))] with n hD _ ⟨_, _⟩ _
    exact ⟨by by_contra! hlt; linarith [mul_le_mul_of_nonneg_left (hf_anti hlt.le) hD.le],
      by by_contra! hlt; linarith [mul_le_mul_of_nonneg_left (hf_anti hlt.le) hD.le]⟩
  rw [satisfiesAntiClustering_iff_forall_eps]; intro s hs ε hε
  let s₁ := s * r₁; let s₂ := s * r₂; have hs₁ := mul_pos hs hr₁; have hs₂ := mul_pos hs hr₂
  let L : ℝ := 1 + if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0
  have habs_b {r : ℝ} (hr : 0 < r) : Tendsto (fun n ↦
      ((D n).card : ℝ) * P.real {ω | r * b n < |Zt t 0 ω|}) atTop (𝓝 (L * r ^ (-α))) := by
    simpa [mul_comm r] using tendsto_mul_of_ratio (hb_top.atTop_mul_const hr)
      (eventually_pos_tails h t).2 (tendsto_abs_tail_div_Zt h t) (hb_x r hr)
  let B : ℝ := (L * s₁ ^ (-α)) / (L * s₂ ^ (-α)) + 1
  have hLs₁ := mul_pos (absTailConst_pos h t) (Real.rpow_pos_of_pos hs₁ (-α))
  have hLs₂ := mul_pos (absTailConst_pos h t) (Real.rpow_pos_of_pos hs₂ (-α))
  have hB : 0 < B := add_pos (div_pos hLs₁ hLs₂) zero_lt_one
  have hden_ratio : Tendsto (fun n ↦ P.real {ω | s₁ * b n < |Zt t 0 ω|} /
      P.real {ω | s₂ * b n < |Zt t 0 ω|}) atTop (𝓝 (B - 1)) :=
    (show B - 1 = (L * s₁ ^ (-α)) / (L * s₂ ^ (-α)) by dsimp [B]; ring) ▸
      ((habs_b hs₁).div (habs_b hs₂) hLs₂.ne').congr'
        (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono fun _ hD ↦
          mul_div_mul_left _ _ hD.ne')
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| hev_sand.and <|
    ((habs_b hs₁).eventually (Ioi_mem_nhds hLs₁)).and <|
    ((habs_b hs₂).eventually (Ioi_mem_nhds hLs₂)).and <|
    (hgeom.tendsto_card_atTop.eventually_gt_atTop 0).and <|
      hden_ratio.eventually (Iio_mem_nhds (by linarith : B - 1 < B))
  obtain ⟨M, hM⟩ := satisfiesAntiClustering_iff_forall_eps.mp hb_anti s₁ hs₁ (ε / B) (div_pos hε hB)
  refine ⟨M, fun m hm ↦ ?_⟩; obtain ⟨N₁, hN₁⟩ := hM m hm; refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  obtain ⟨⟨h_lo, h_hi⟩, hd₁, hd₂, hD, hrat⟩ := hN₀ n ((le_max_left N₀ N₁).trans hn)
  have hs₁_le : s₁ * b n ≤ s * a n := by dsimp [s₁]; nlinarith
  have hs₂_ge : s * a n ≤ s₂ * b n := by dsimp [s₂]; nlinarith
  have hd1 := pos_of_mul_pos_right hd₁ hD.le; have hd2 := pos_of_mul_pos_right hd₂ hD.le
  exact ((div_le_div₀ measureReal_nonneg (measureReal_mono
      (s₁ := {ω | (∃ v ∈ futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0, s * a n < |Zt t v ω|) ∧
        s * a n < |Zt t 0 ω|})
      (s₂ := {ω | (∃ v ∈ futureBox lo (t_seq n) 0 \ futureLocalBox lo m 0, s₁ * b n < |Zt t v ω|) ∧
        s₁ * b n < |Zt t 0 ω|}) (fun _ ⟨⟨v, hv, h1⟩, h2⟩ ↦
      ⟨⟨v, hv, hs₁_le.trans_lt h1⟩, hs₁_le.trans_lt h2⟩) (measure_ne_top P _)) hd2
    (measureReal_mono (fun _ hlt ↦ hs₂_ge.trans_lt hlt) (measure_ne_top P _))).trans_eq
    (div_mul_div_cancel₀ hd1.ne').symm).trans_lt ((mul_lt_mul''
      (hN₁ n ((le_max_right N₀ N₁).trans hn)) hrat
      (div_nonneg measureReal_nonneg measureReal_nonneg) (div_pos hd1 hd2).le).trans_eq
      (div_mul_cancel₀ ε hB.ne'))
end WithNormingSeq
/-- Existence of a norming sequence `a_n → ∞` with `|D_n| P(Z_0 > a_n x) → x ^ (-α)`. -/
theorem SatisfiesSVFieldAssumptions.exists_normingSeq :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧
      (Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1)) ∧
      ∀ x > 0, Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω})
        atTop (𝓝 (x ^ (-α))) :=
  let ⟨a, ha_top, ha1⟩ := exists_normingSeq_of_isRegularlyVarying
    (fun _ _ hxy ↦ measureReal_mono (fun _ hlt ↦ hxy.trans_lt hlt) (measure_ne_top P _))
    h.pos_alpha h.isRegularlyVarying_rightTail_Z hgeom.tendsto_card_atTop
  ⟨a, ha_top, ha1, (h.tendsto_normingSeq hgeom ha1).2⟩
end NormingConsequences
end SVFieldConsequences
end FieldPrimitives

/-! ### 3. Spatial Birkhoff–Khinchin Ergodic Theorem on Box-Approximated Lattice Sequences -/

section SpatialErgodic
variable {d : ℕ}
private lemma vadd_single_eq_image_add (S : Finset (Fin d → ℤ)) (l : Fin d) :
    (Pi.single l 1 : Fin d → ℤ) +ᵥ S = S.image (· + Pi.single l 1) := by
  ext; simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rwa [add_comm] at h⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rwa [add_comm]⟩⟩
private lemma card_symmDiff_shift_le_of_subset {A B : Finset (Fin d → ℤ)} (hAB : A ⊆ B)
    (e : Fin d → ℤ) : ((A ∆ A.image (· + e)).card : ℝ) ≤
      2 * ((B.card : ℝ) - (A.card : ℝ)) + ((B ∆ B.image (· + e)).card : ℝ) ∧
    ((B ∆ B.image (· + e)).card : ℝ) ≤
      2 * ((B.card : ℝ) - (A.card : ℝ)) + ((A ∆ A.image (· + e)).card : ℝ) := by
  have him := Finset.image_subset_image (f := (· + e)) hAB
  have hc1 := Finset.card_sdiff_of_subset hAB
  have hc2 : (B.image (· + e) \ A.image (· + e)).card = B.card - A.card := by
    rw [← Finset.image_sdiff _ _ (add_left_injective e),
      Finset.card_image_of_injective _ (add_left_injective e), hc1]
  have hmk (X Y : Finset (Fin d → ℤ)) (hsub : X ∆ X.image (· + e) ⊆
      (B \ A) ∪ ((Y ∆ Y.image (· + e)) ∪ (B.image (· + e) \ A.image (· + e)))) :
      ((X ∆ X.image (· + e)).card : ℝ) ≤
        2 * ((B.card : ℝ) - (A.card : ℝ)) + ((Y ∆ Y.image (· + e)).card : ℝ) := by
    have hcast : ((X ∆ X.image (· + e)).card : ℝ) ≤
        ((2 * (B.card - A.card) + (Y ∆ Y.image (· + e)).card : ℕ) : ℝ) := Nat.cast_le.mpr <|
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
        have := Finset.card_union_le (Y ∆ Y.image (· + e)) (B.image (· + e) \ A.image (· + e))
        omega))
    push_cast [Finset.card_le_card hAB] at hcast; linarith
  refine ⟨hmk A B fun u hu ↦ ?_, hmk B A fun u hu ↦ ?_⟩ <;>
    (simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_symmDiff] at hu ⊢;
     have := @hAB u; have := @him u; tauto)
private lemma ergodic_of_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : (Fin d → ℤ) → Ω → ℝ} {h : ((Fin d → ℤ) → ℝ) → ℝ}
    {S : ℕ → Finset (Fin d → ℤ)}
    (hS : IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (S n : Set (Fin d → ℤ))))
    (hY : IsStationaryField P Y) (hh_meas : Measurable h)
    (hh_int : Integrable (fun ω ↦ h (fieldMap Y ω)) P) :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun n ↦ ((S n).card : ℝ)⁻¹ * ∑ v ∈ S n, h (fieldShift d v y))
      atTop (𝓝 ((fieldLaw P Y)[h | strictFieldInvariantSigma d] y)) :=
  let _ := hY.isProbabilityMeasure_fieldLaw
  hS.ae_tendsto_fieldShift_avg_condExp hY.isMeasurePreservingAddAction
    ((integrable_map_measure hh_meas.aestronglyMeasurable hY.aemeasurable_fieldMap).mpr hh_int)
section BoxApproxSeq
variable [NeZero d] {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
theorem IsBoxApproxGeometry.isAddFoelner (hgeom : IsBoxApproxGeometry D t_seq x_seq) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (D n : Set (Fin d → ℤ))) :=
  isAddFoelner_fin_int_of_tendsto_single_finset D
    ((hgeom.tendsto_card_atTop.eventually_gt_atTop 0).mono fun _ hn ↦
      Finset.card_pos.mp (Nat.cast_pos.mp hn))
    fun l ↦ (hgeom.tendsto_card_symmDiff_single_div l).congr fun _ ↦ by
      rw [vadd_single_eq_image_add]
theorem IsBoxApproxGeometry.isPointwiseAveragingSetSeq (hgeom : IsBoxApproxGeometry D t_seq x_seq) :
    IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (D n : Set (Fin d → ℤ))) :=
  let ⟨_, _, _, _, hab, hmono, hsub, hreg, _⟩ :=
    isRegularLatticeSeq_iff.mp (isBoxApproxGeometry_iff.mp hgeom).1
  isPointwiseAveragingSetSeq_of_regular_isAddFoelner D hab hmono hsub hreg hgeom.isAddFoelner
private lemma isAddFoelner_of_subset_approx {S : ℕ → Finset (Fin d → ℤ)}
    (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (hS_div : Tendsto (fun n ↦ ((S n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 1))
    (hsub : ∀ n, S n ⊆ D n ∨ D n ⊆ S n) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (S n : Set (Fin d → ℤ))) := by
  have hS_pos : ∀ᶠ n in atTop, (0 : ℝ) < (S n).card :=
    (hgeom.tendsto_card_atTop.eventually_gt_atTop 0).and
      (hS_div.eventually (Ioi_mem_nhds zero_lt_one)) |>.mono fun _ ⟨hD, hgt⟩ ↦
        (div_pos_iff_of_pos_right hD).mp hgt
  refine isAddFoelner_fin_int_of_tendsto_single_finset S
    (hS_pos.mono fun _ h ↦ Finset.card_pos.mp (Nat.cast_pos.mp h)) fun l ↦ ?_
  have hdiff0 : Tendsto (fun n ↦ 2 * |((S n).card : ℝ) - ((D n).card : ℝ)| / ((D n).card : ℝ))
      atTop (𝓝 0) :=
    (by simpa using ((hS_div.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.const_mul 2) :
        Tendsto (fun n ↦ 2 * |((S n).card : ℝ) / ((D n).card : ℝ) - 1|) atTop (𝓝 0)).congr'
      (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono fun n hD ↦ by
        dsimp only; rw [show ((S n).card : ℝ) / ((D n).card : ℝ) - 1 =
          (((S n).card : ℝ) - ((D n).card : ℝ)) / ((D n).card : ℝ) by field_simp [hD.ne'],
          abs_div, abs_of_pos hD]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hdiff0.add (hgeom.tendsto_card_symmDiff_single_div l)).div hS_div one_ne_zero)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0, hS_pos] with n hD hS
  have hle : ((S n ∆ (S n).image (· + Pi.single l 1)).card : ℝ) ≤
      2 * |((S n).card : ℝ) - ((D n).card : ℝ)| +
        ((D n ∆ (D n).image (· + Pi.single l 1)).card : ℝ) := (hsub n).elim
    (fun h ↦ by
      have := (card_symmDiff_shift_le_of_subset h (Pi.single l 1)).1
      rwa [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (Finset.card_le_card h))), neg_sub])
    fun h ↦ by
      have := (card_symmDiff_shift_le_of_subset h (Pi.single l 1)).2
      rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card h)))]
  rw [vadd_single_eq_image_add]; refine (div_le_div_of_nonneg_right hle hS.le).trans_eq ?_
  have hpre : (D n).preimage (· + -Pi.single l 1) ((add_left_injective _).injOn) =
      (D n).image (· + Pi.single l 1) := by
    ext u; simp only [Finset.mem_preimage, Finset.mem_image]
    exact ⟨fun h ↦ ⟨u + -Pi.single l 1, h, by simp⟩, fun ⟨a, ha, h⟩ ↦ by simpa [← h] using ha⟩
  dsimp only [Pi.div_apply, Pi.add_apply]; rw [hpre]; field_simp [hD.ne', hS.ne']
theorem IsBoxApproxGeometry.isPointwiseAveragingSetSeq_innerApprox
    (hgeom : IsBoxApproxGeometry D t_seq x_seq) :
    IsPointwiseAveragingSetSeq.{0, 0} Measure.count
      (fun n ↦ (innerApprox (t_seq n) (x_seq n) (D n) : Set (Fin d → ℤ))) :=
  let ⟨_, _, c, _, hab, hmono, hsub, hreg, _⟩ :=
    isRegularLatticeSeq_iff.mp (isBoxApproxGeometry_iff.mp hgeom).1
  isPointwiseAveragingSetSeq_of_eventually_regular_isAddFoelner
    (fun n ↦ innerApprox (t_seq n) (x_seq n) (D n)) (c := 2 * c) (Eventually.of_forall hab)
    (Eventually.of_forall fun _ _ hmn ↦ hmono hmn)
    (Eventually.of_forall fun n ↦ (innerApprox_subset _ _ _).trans (hsub n))
    ((hgeom.tendsto_card_atTop.eventually_gt_atTop 0).and
      (hgeom.tendsto_card_innerApprox_div.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ)⁻¹ < 1)))
      |>.mono fun n ⟨hD, hgt⟩ ↦ by
        rw [inv_eq_one_div, div_lt_div_iff₀ two_pos hD] at hgt; exact (hreg n).trans (by nlinarith))
    (isAddFoelner_of_subset_approx hgeom hgeom.tendsto_card_innerApprox_div
      fun n ↦ Or.inl (innerApprox_subset _ _ _))
theorem IsBoxApproxGeometry.isPointwiseAveragingSetSeq_outerApprox
    (hgeom : IsBoxApproxGeometry D t_seq x_seq) :
    IsPointwiseAveragingSetSeq.{0, 0} Measure.count
      (fun n ↦ (outerApprox (t_seq n) (x_seq n) (D n) : Set (Fin d → ℤ))) := by
  let Dp n := outerApprox (t_seq n) (x_seq n) (D n)
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  rcases isRegularLatticeSeq_iff.mp (isBoxApproxGeometry_iff.mp hgeom).1 with
    ⟨a, b, c, hc_pos, hab, hmono, hsub, hreg, _⟩
  let a' n l := 2 * a n l - b n l; let b' n l := 2 * b n l - a n l
  exact isPointwiseAveragingSetSeq_of_eventually_regular_isAddFoelner Dp (a := a') (b := b')
    (c := (3 : ℝ) ^ d * c)
    (Eventually.of_forall fun n l ↦ by have := Pi.le_def.mp (hab n) l; dsimp [a', b']; omega)
    (Eventually.of_forall fun m n hmn u hu ↦ by
      have ham := (Finset.mem_Icc.mp (hmono hmn (Finset.left_mem_Icc.mpr (hab m)))).1
      have hbm := (Finset.mem_Icc.mp (hmono hmn (Finset.right_mem_Icc.mpr (hab m)))).2
      rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
      refine Finset.mem_Icc.mpr ⟨fun l ↦ ?_, fun l ↦ ?_⟩ <;>
        (have := Pi.le_def.mp ham l; have := Pi.le_def.mp hbm l;
         have := Pi.le_def.mp h1 l; have := Pi.le_def.mp h2 l; dsimp [a', b'] at *; omega))
    (((hgeom.tendsto_card_atTop.eventually_gt_atTop 0).and
      (hgeom.tendsto_card_innerApprox_div.eventually (Ioi_mem_nhds zero_lt_one))).mono
        fun n ⟨hD, hgt⟩ u hu ↦ by
      obtain ⟨_, hv₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((div_pos_iff_of_pos_right hD).mp hgt))
      rcases mem_innerApprox_iff.mp hv₀ with ⟨z₀, hz₀, _⟩
      have hz₀_sub := ((mem_innerBoxIndices_iff (ht_pos n)).mp hz₀).trans (hsub n)
      have hle_ep i : ⌈x_seq n i⌉ + (t_seq n i : ℤ) * z₀ i ≤
          ⌈x_seq n i⌉ + (t_seq n i : ℤ) * (z₀ i + 1) - 1 := by have := ht_pos n i; nlinarith
      have h1 := (Finset.mem_Icc.mp (hz₀_sub (gridBox_def .. ▸ Finset.left_mem_Icc.mpr hle_ep))).1
      have h2 := (Finset.mem_Icc.mp (hz₀_sub (gridBox_def .. ▸ Finset.right_mem_Icc.mpr hle_ep))).2
      rcases mem_outerApprox_iff.mp hu with ⟨_, hz, huJ⟩
      rcases mem_outerBoxIndices_iff.mp hz with ⟨w, hw⟩
      obtain ⟨hwJ, hwD⟩ := Finset.mem_inter.mp hw; have hw_ab := Finset.mem_Icc.mp (hsub n hwD)
      refine Finset.mem_Icc.mpr ⟨fun l ↦ ?_, fun l ↦ ?_⟩ <;>
        (have hdist : |u l - w l| < (t_seq n l : ℤ) := by
           exact_mod_cast abs_sub_lt_of_mem_gridBox huJ hwJ l
         have := Pi.le_def.mp hw_ab.1 l; have := Pi.le_def.mp hw_ab.2 l
         have := Pi.le_def.mp h1 l; have := Pi.le_def.mp h2 l; have := Pi.le_def.mp (hab n) l
         rw [abs_lt] at hdist; dsimp [a', b']; nlinarith))
    (Eventually.of_forall fun n ↦ by
      have hcb : (Finset.Icc (a' n) (b' n)).card ≤ 3 ^ d * (Finset.Icc (a n) (b n)).card := by
        rw [Pi.card_Icc, Pi.card_Icc, show (3 : ℕ) ^ d = ∏ _ : Fin d, 3 by simp,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod fun l _ ↦ by
          have := Pi.le_def.mp (hab n) l; rw [Int.card_Icc, Int.card_Icc]
          exact (Int.toNat_le_toNat (by dsimp [a', b']; omega :
            b' n l + 1 - a' n l ≤ 3 * (b n l + 1 - a n l))).trans_eq
              (by rw [Int.toNat_mul (by norm_num) (by omega)]; rfl)
      have hD_le : ((D n).card : ℝ) ≤ (Dp n).card :=
        Nat.cast_le.mpr (Finset.card_le_card (subset_outerApprox (ht_pos n) (x_seq n) (D n)))
      exact ((Nat.cast_le.mpr hcb).trans_eq (by push_cast; rfl)).trans
        ((mul_le_mul_of_nonneg_left ((hreg n).trans (mul_le_mul_of_nonneg_left hD_le hc_pos.le))
          (by positivity)).trans_eq (by ring)))
    (isAddFoelner_of_subset_approx hgeom hgeom.tendsto_card_outerApprox_div
      fun n ↦ Or.inr (subset_outerApprox (ht_pos n) (x_seq n) (D n)))
section ErgodicTheorems
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : (Fin d → ℤ) → Ω → ℝ} {h : ((Fin d → ℤ) → ℝ) → ℝ}
  (hgeom : IsBoxApproxGeometry D t_seq x_seq) (hY : IsStationaryField P Y)
  (hh_meas : Measurable h) (hh_int : Integrable (fun ω ↦ h (fieldMap Y ω)) P)
include hgeom hY hh_meas hh_int
/-- Spatial Birkhoff–Khinchin ergodic theorem along `(D_n)` under `IsBoxApproxGeometry`. -/
theorem lem_ergodicTheorem :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun n ↦ ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, h (fieldShift d v y))
      atTop (𝓝 ((fieldLaw P Y)[h | strictFieldInvariantSigma d] y)) :=
  ergodic_of_avg hgeom.isPointwiseAveragingSetSeq hY hh_meas hh_int
/-- Ergodic specialization of `lem_ergodicTheorem`. -/
theorem lem_ergodicTheorem_ergodic (herg : IsErgodicField P Y) :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun n ↦ ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, h (fieldShift d v y))
      atTop (𝓝 (∫ ω, h (fieldMap Y ω) ∂P)) := by
  let _ := hY.isProbabilityMeasure_fieldLaw
  filter_upwards [lem_ergodicTheorem hgeom hY hh_meas hh_int,
    condExp_strictFieldInvariantSigma_ae_eq_integral (fieldLaw P Y) (isErgodicField_iff.mp herg)
      ((integrable_map_measure hh_meas.aestronglyMeasurable
        hY.aemeasurable_fieldMap).mpr hh_int)] with y hy hce
  rwa [hce, fieldLaw_def, integral_map hY.aemeasurable_fieldMap hh_meas.aestronglyMeasurable] at hy
/-- Spatial Birkhoff–Khinchin ergodic theorem along the inner approximations `D_n^-`. -/
theorem lem_ergodicTheorem_innerApprox :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun n ↦ ((innerApprox (t_seq n) (x_seq n) (D n)).card : ℝ)⁻¹ *
        ∑ v ∈ innerApprox (t_seq n) (x_seq n) (D n), h (fieldShift d v y)) atTop
      (𝓝 ((fieldLaw P Y)[h | strictFieldInvariantSigma d] y)) :=
  ergodic_of_avg hgeom.isPointwiseAveragingSetSeq_innerApprox hY hh_meas hh_int
/-- Spatial Birkhoff–Khinchin ergodic theorem along the outer approximations `D_n^+`. -/
theorem lem_ergodicTheorem_outerApprox :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun n ↦ ((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ)⁻¹ *
        ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n), h (fieldShift d v y)) atTop
      (𝓝 ((fieldLaw P Y)[h | strictFieldInvariantSigma d] y)) :=
  ergodic_of_avg hgeom.isPointwiseAveragingSetSeq_outerApprox hY hh_meas hh_int
end ErgodicTheorems
end BoxApproxSeq
/-- Monotone-to-zero conditional expectation convergence. -/
theorem ae_tendsto_condExp_zero_of_antitone {α_sp : Type*} {m₀ m_sp : MeasurableSpace α_sp}
    (hm₀ : m₀ ≤ m_sp) {μ : @Measure α_sp m_sp} [IsFiniteMeasure μ] {f : ℕ → α_sp → ℝ}
    (hf_int : ∀ K, Integrable (f K) μ) (hf_nonneg : ∀ K, 0 ≤ᵐ[μ] f K)
    (hf_anti : ∀ K, f (K + 1) ≤ᵐ[μ] f K) (hf_lim : ∀ᵐ y ∂μ, Tendsto (fun K ↦ f K y) atTop (𝓝 0)) :
    ∀ᵐ y ∂μ, Tendsto (fun K ↦ μ[f K | m₀] y) atTop (𝓝 0) := by
  have hnn K := condExp_nonneg (m := m₀) (hf_nonneg K)
  have hanti K := condExp_mono (m := m₀) (hf_int (K + 1)) (hf_int K) (hf_anti K)
  have hae := (ae_all_iff.mpr hnn).and (ae_all_iff.mpr hanti)
  let L y := ⨅ K, max (μ[f K | m₀] y) 0
  have hsm K : AEStronglyMeasurable (fun y ↦ μ[f K | m₀] y) μ :=
    ((stronglyMeasurable_condExp (m := m₀) (f := f K) (μ := μ)).mono hm₀).aestronglyMeasurable
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun K ↦ μ[f K | m₀] y) atTop (𝓝 (L y)) := hae.mono fun y ⟨h0, ha⟩ ↦
    (show L y = ⨅ K, μ[f K | m₀] y by dsimp [L]; congr 1; funext K; exact max_eq_left (h0 K)) ▸
    tendsto_atTop_ciInf (antitone_nat_of_succ_le (f := fun K ↦ μ[f K | m₀] y) ha)
      ⟨0, mem_lowerBounds.mpr fun _ ⟨K, hK⟩ ↦ hK ▸ h0 K⟩
  have hL0 : 0 ≤ᵐ[μ] L := Eventually.of_forall fun _ ↦ le_ciInf fun _ ↦ le_max_right _ _
  have hdct {g : ℕ → α_sp → ℝ} {gl : α_sp → ℝ} (hs : ∀ K, AEStronglyMeasurable (g K) μ)
      (h0 : Integrable (g 0) μ) (hn : ∀ K, 0 ≤ᵐ[μ] g K) (ha : ∀ K, g (K + 1) ≤ᵐ[μ] g K)
      (hl : ∀ᵐ y ∂μ, Tendsto (fun K ↦ g K y) atTop (𝓝 (gl y))) :=
    tendsto_integral_of_dominated_convergence (fun y ↦ ‖g 0 y‖) hs h0.norm
      (fun K ↦ (hn K).and ((hn 0).and (ae_all_iff.mpr ha)) |>.mono fun y ⟨hK, h0y, hay⟩ ↦ by
        rw [Real.norm_of_nonneg hK, Real.norm_of_nonneg h0y]
        exact antitone_nat_of_succ_le (f := fun k ↦ g k y) hay (Nat.zero_le K)) hl
  have hf0 := hdct (fun K ↦ (hf_int K).aestronglyMeasurable) (hf_int 0) hf_nonneg hf_anti hf_lim
  rw [integral_zero] at hf0
  filter_upwards [hlim, (integral_eq_zero_iff_of_nonneg_ae hL0 (integrable_of_le_of_le
      (aestronglyMeasurable_of_tendsto_ae atTop hsm hlim) hL0
      (hae.mono fun y ⟨h0, _⟩ ↦ (ciInf_le ⟨0, mem_lowerBounds.mpr fun _ ⟨_, hK⟩ ↦
        hK ▸ le_max_right _ _⟩ 0).trans_eq (max_eq_left (h0 0)))
      (integrable_zero _ _ _) integrable_condExp)).mp (tendsto_nhds_unique
    (hdct hsm integrable_condExp hnn hanti hlim)
    (hf0.congr fun _ ↦ (integral_condExp hm₀).symm))] with y hy h0; rwa [h0] at hy
end SpatialErgodic

/-! ### 4. Tail-Ratio Bounds and Conditional Extremal Approximation -/

section TailRatioAndApprox
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
/-- Sum of one-coordinate exceedance discrepancies between `(y_v Z_v)` and `(y_v Z_v^t)`. -/
noncomputable def approxDiffSum (P : Measure Ω) (Z : (Fin d → ℤ) → Ω → ℝ)
    (Zt : ℕ → (Fin d → ℤ) → Ω → ℝ) (A : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) (t : ℕ)
    (r : ℝ) : ℝ := ∑ v ∈ A, (P.real {ω | r < y v * Zt t v ω ∧ y v * Z v ω ≤ r} +
  P.real {ω | r < y v * Z v ω ∧ y v * Zt t v ω ≤ r})
lemma approxDiffSum_def (P : Measure Ω) (Z : (Fin d → ℤ) → Ω → ℝ) (Zt : ℕ → (Fin d → ℤ) → Ω → ℝ)
    (A : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) (t : ℕ) (r : ℝ) :
    approxDiffSum P Z Zt A y t r = ∑ v ∈ A, (P.real {ω | r < y v * Zt t v ω ∧ y v * Z v ω ≤ r} +
      P.real {ω | r < y v * Z v ω ∧ y v * Zt t v ω ≤ r}) := by rfl
lemma approxDiffSum_nonneg (P : Measure Ω) (Z : (Fin d → ℤ) → Ω → ℝ) (Zt : ℕ → (Fin d → ℤ) → Ω → ℝ)
    (A : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) (t : ℕ) (r : ℝ) :
    0 ≤ approxDiffSum P Z Zt A y t r :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg
lemma abs_measureReal_fieldMaxLe_sub_le_approxDiffSum (P : Measure Ω) [IsFiniteMeasure P]
    (Z : (Fin d → ℤ) → Ω → ℝ) (Zt : ℕ → (Fin d → ℤ) → Ω → ℝ) (A : Finset (Fin d → ℤ))
    (y : (Fin d → ℤ) → ℝ) (t : ℕ) (r : ℝ) :
    |P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) A r) -
      P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) A r)| ≤ approxDiffSum P Z Zt A y t r :=
  abs_measureReal_fieldMaxLe_sub_le P (fun v ω ↦ y v * Z v ω) (fun v ω ↦ y v * Zt t v ω) A r
private lemma exists_ratioBound_sdiff {P : Measure Ω} [IsProbabilityMeasure P]
    {Xt : ℕ → Ω → ℝ} {X : Ω → ℝ} {C : ℕ → ℝ} (hXt : ∀ t, AEMeasurable (Xt t) P)
    (hX : AEMeasurable X P) (hpos : ∀ᶠ u : ℝ in atTop, 0 < P.real {ω | u < X ω})
    (hrat : ∀ t, Tendsto (fun u : ℝ ↦ P.real {ω | u < Xt t ω} / P.real {ω | u < X ω})
      atTop (𝓝 (C t))) (hC : Tendsto C atTop (𝓝 1)) (hlim : liminf (fun t : ℕ ↦ liminf (fun u : ℝ ↦
      P.real {ω | u < Xt t ω ∧ u < X ω} / P.real {ω | u < X ω}) atTop) atTop = 1) :
    ∃ eps : ℕ → ℝ, (∀ t, 0 < eps t) ∧ Tendsto eps atTop (𝓝 0) ∧
      ∀ t : ℕ, ∀ᶠ u : ℝ in atTop, 0 < P.real {ω | u < X ω} ∧
        P.real {ω | u < Xt t ω ∧ X ω ≤ u} / P.real {ω | u < X ω} ≤ eps t ∧
        P.real {ω | u < X ω ∧ Xt t ω ≤ u} / P.real {ω | u < X ω} ≤ eps t := by
  let q t u := P.real {ω | u < Xt t ω ∧ u < X ω} / P.real {ω | u < X ω}
  let u₀ t := liminf (q t) atTop
  have hqb t u := measureReal_and_div_bounds P (fun ω ↦ u < Xt t ω) (fun ω ↦ u < X ω)
  have hge0 t : IsBoundedUnder (· ≥ ·) atTop (q t) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun u ↦ (hqb t u).1)⟩
  have hu_b t : 0 ≤ u₀ t ∧ u₀ t ≤ 1 :=
    ⟨le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop fun u ↦ (hqb t u).2)
        (Eventually.of_forall fun u ↦ (hqb t u).1),
     liminf_le_of_frequently_le (Frequently.of_forall fun u ↦ (hqb t u).2) (hge0 t)⟩
  have hu_lim : Tendsto u₀ atTop (𝓝 1) := Metric.tendsto_nhds.mpr fun ε hε ↦
    (eventually_lt_of_lt_liminf (by linarith : 1 - ε < liminf u₀ atTop)
      ⟨0, eventually_map.mpr (Eventually.of_forall fun t ↦ (hu_b t).1)⟩).mono fun t ht ↦ by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hu_b t).2), neg_sub]; linarith
  let eps (t : ℕ) : ℝ := ((t : ℝ) + 1)⁻¹ + |C t - 1| + (1 - u₀ t)
  refine ⟨eps, fun t ↦ by have := sub_nonneg.mpr (hu_b t).2; dsimp [eps]; positivity, ?_,
    fun t ↦ ?_⟩
  · have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (by simpa using (hC.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs)).add
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_lim)
    rw [add_zero, add_zero] at h1; exact h1.congr fun t ↦ by dsimp [eps]; ring
  · let δ : ℝ := (2 * ((t : ℝ) + 1))⁻¹; have hδ : 0 < δ := by positivity
    have hsp (F G : Ω → ℝ) (hF : AEMeasurable F P) (hG : AEMeasurable G P) (u : ℝ) :
        P.real {ω | u < F ω} = P.real {ω | u < F ω ∧ u < G ω} + P.real {ω | u < F ω ∧ G ω ≤ u} :=
      (show {ω | u < F ω} = {ω | u < F ω ∧ u < G ω} ∪ {ω | u < F ω ∧ G ω ≤ u} by
        ext; exact ⟨fun h1 ↦ (lt_or_ge u _).imp (And.intro h1) (And.intro h1),
          fun h ↦ h.elim And.left And.left⟩) ▸
        measureReal_union₀ ((nullMeasurableSet_lt aemeasurable_const hF).inter
          (nullMeasurableSet_le hG aemeasurable_const)) (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            simp only [Set.mem_ofPred_eq] at h1 h2; linarith).aedisjoint
    filter_upwards [hpos, (hrat t).eventually (Iio_mem_nhds (by linarith : C t < C t + δ)),
      eventually_lt_of_lt_liminf (by linarith : u₀ t - δ < u₀ t) (hge0 t)] with u huX hrat_u hjl
    have h1 : P.real {ω | u < Xt t ω} / P.real {ω | u < X ω} =
        q t u + P.real {ω | u < Xt t ω ∧ X ω ≤ u} / P.real {ω | u < X ω} := by
      dsimp [q]; rw [hsp (Xt t) X (hXt t) hX u, add_div]
    have h2 : q t u + P.real {ω | u < X ω ∧ Xt t ω ≤ u} / P.real {ω | u < X ω} = 1 := by
      dsimp [q]; rw [← add_div, show {ω | u < Xt t ω ∧ u < X ω} = {ω | u < X ω ∧ u < Xt t ω} by
        ext; exact and_comm, ← hsp X (Xt t) hX (hXt t) u, div_self huX.ne']
    have : 2 * δ = ((t : ℝ) + 1)⁻¹ := by dsimp [δ]; field_simp
    exact ⟨huX, by dsimp [eps]; linarith [le_abs_self (C t - 1)],
      by dsimp [eps]; linarith [abs_nonneg (C t - 1)]⟩
variable {P : Measure Ω} [IsProbabilityMeasure P] {D : ℕ → Finset (Fin d → ℤ)}
  {t_seq : ℕ → Fin d → ℕ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
  {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)}
  {Cplus Cminus : ℕ → ℝ} (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
include h
/-- Uniform Potter-type tail-ratio bound for `Z_0` (Section 5, Lemma 1 `\label{eq:ratiobound}`). -/
theorem lem_ratioBound_Z {γ : ℝ} (hαγ : α < γ) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y : ℝ,
      P.real {ω | x < y * Z 0 ω} / P.real {ω | x < Z 0 ω} ≤
        c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) :=
  ProbabilityTheory.exists_mul_tail_div_le_of_isRegularlyVarying (h.stationary_Z.aemeasurable 0)
    h.pos_alpha hαγ h.isRegularlyVarying_rightTail_Z h.tailBalance_Z.mem_Ioc h.tailBalance_Z.tendsto
/-- Uniform tail-ratio bound for `Z_0^t` vs. `Z_0` (Lemma 1 `\label{eq:ratioboundwitht}`). -/
theorem lem_ratioBound_Zt {γ : ℝ} (hαγ : α < γ) :
    ∃ x₀ > 0, ∀ t : ℕ, ∃ c_t > 0, ∀ x ≥ x₀, ∀ y : ℝ,
      P.real {ω | x < y * Zt t 0 ω} / P.real {ω | x < Z 0 ω} ≤
        c_t * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) := by
  obtain ⟨_, _, x₀, hx₀, _⟩ := lem_ratioBound_Z h hαγ; refine ⟨x₀, hx₀, fun t ↦ ?_⟩
  let pt : ℝ := if p < 1 then p / (p + (1 - p) * (Cminus t / Cplus t)) else 1
  obtain ⟨c₁, hc₁, x₁, _, hbd₁⟩ := ProbabilityTheory.exists_mul_tail_div_le_of_isRegularlyVarying
    ((h.stationary_Zt t).aemeasurable 0) h.pos_alpha hαγ (h.isRegularlyVarying_rightTail_Zt t)
    (by dsimp [pt]; split_ifs with hp
        · have := mul_pos (sub_pos.mpr hp) (div_pos (h.pos_Cminus t) (h.pos_Cplus t))
          exact ⟨div_pos h.tailBalance_Z.pos (by linarith [h.tailBalance_Z.pos]),
            (div_le_one (by linarith [h.tailBalance_Z.pos])).mpr (by linarith)⟩
        · exact ⟨zero_lt_one, le_rfl⟩)
    ((show (1 - pt) / pt = if p < 1 then Cminus t / Cplus t * ((1 - p) / p) else 0 by
      dsimp [pt]; split_ifs with hp
      · have := mul_pos (sub_pos.mpr hp) (div_pos (h.pos_Cminus t) (h.pos_Cplus t))
        have hd : p + (1 - p) * (Cminus t / Cplus t) ≠ 0 := by linarith [h.tailBalance_Z.pos]
        rw [one_sub_div hd, add_sub_cancel_left, div_div_div_cancel_right₀ hd]; ring
      · norm_num) ▸ tendsto_left_div_right_Zt h t)
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp <| (eventually_pos_tails h t).1.and <|
    (eventually_pos_tails h t).2.and <|
      (h.tendsto_rightTail_ratio t).eventually (Iio_mem_nhds (lt_add_one (Cplus t)))
  let Xt := max (max x₀ x₁) x₂
  have hPXt : 0 < P.real {ω | Xt < Z 0 ω} := (hx₂ Xt (le_max_right _ _)).1
  refine ⟨max (c₁ * (Cplus t + 1)) (P.real {ω | Xt < Z 0 ω})⁻¹,
    (inv_pos.mpr hPXt).trans_le (le_max_right _ _), fun x _ y ↦ ?_⟩
  have hy1 : 1 ≤ |y| ^ γ + if |y| ≤ 1 then 1 else 0 := by
    split_ifs with hy; · linarith [Real.rpow_nonneg (abs_nonneg y) γ]
    rw [add_zero]; exact Real.one_le_rpow (not_le.mp hy).le (h.pos_alpha.le.trans hαγ.le)
  rcases le_or_gt Xt x with hXt_x | hx_Xt
  · obtain ⟨_, hZt_pos, hrat⟩ := hx₂ x ((le_max_right _ _).trans hXt_x)
    have h1 := ((div_mul_div_cancel₀ hZt_pos.ne').symm.trans_le (mul_le_mul
      (hbd₁ x (((le_max_right x₀ x₁).trans (le_max_left _ _)).trans hXt_x) y) hrat.le
      (div_nonneg measureReal_nonneg measureReal_nonneg)
      (mul_nonneg hc₁.le (zero_le_one.trans hy1))))
    exact h1.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hy1))
  · exact (((show P.real {ω | x < y * Zt t 0 ω} / P.real {ω | x < Z 0 ω} ≤
        (P.real {ω | Xt < Z 0 ω})⁻¹ by
      rw [← one_div]; exact div_le_div₀ zero_le_one
        ((measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq (by simp))
        hPXt (measureReal_mono (fun _ hlt ↦ hx_Xt.trans hlt) (measure_ne_top P _))).trans
      (le_mul_of_one_le_right (inv_pos.mpr hPXt).le hy1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hy1)))
/-- Symmetric exceedance discrepancy bound for `(Z_0^t, Z_0)` (Lemma 1 `\label{eq:ratiobound2}`). -/
theorem lem_ratioBound_diff {γ : ℝ} (hαγ : α < γ) :
    ∃ (K : ℕ → ℝ) (x_t : ℕ → ℝ),
      (∀ t, 0 < K t) ∧ Antitone K ∧ Tendsto K atTop (𝓝 0) ∧ (∀ t, 0 < x_t t) ∧
      ∀ t : ℕ, ∀ x ≥ x_t t, ∀ y : ℝ, |y| ≤ x / x_t t →
        P.real {ω | x < y * Zt t 0 ω ∧ y * Z 0 ω ≤ x} / P.real {ω | x < Z 0 ω} ≤
          K t * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) ∧
        P.real {ω | x < y * Z 0 ω ∧ y * Zt t 0 ω ≤ x} / P.real {ω | x < Z 0 ω} ≤
          K t * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) := by
  obtain ⟨c, hc, x₀, hx₀, hboundZ⟩ := lem_ratioBound_Z h hαγ
  obtain ⟨epsR, hposR, hlimR, hR_ev⟩ := exists_ratioBound_sdiff
    (fun t ↦ (h.stationary_Zt t).aemeasurable 0) (h.stationary_Z.aemeasurable 0)
    (eventually_pos_tails h 0).1 h.tendsto_rightTail_ratio h.tendsto_Cplus h.liminf_joint_rightTail
  obtain ⟨epsL, hposL, hlimL, hL_ev⟩ : ∃ epsL : ℕ → ℝ, (∀ t, 0 < epsL t) ∧
      Tendsto epsL atTop (𝓝 0) ∧ ∀ t : ℕ, ∀ᶠ u : ℝ in atTop, ∃ F : Set Ω,
        (F = {ω | Z 0 ω < -u} ∨ F = {ω | u < Z 0 ω}) ∧ 0 < P.real F ∧
        P.real {ω | Zt t 0 ω < -u ∧ -u ≤ Z 0 ω} / P.real F ≤ epsL t ∧
        P.real {ω | Z 0 ω < -u ∧ -u ≤ Zt t 0 ω} / P.real F ≤ epsL t := by
    by_cases hp : p < 1
    · have hneg (F : Ω → ℝ) (u : ℝ) : {ω | u < (-F) ω} = {ω | F ω < -u} := by ext; simp [lt_neg]
      obtain ⟨e, hp', hl, hev⟩ := exists_ratioBound_sdiff (Xt := fun t ↦ -Zt t 0) (X := -Z 0)
        (C := Cminus) (fun t ↦ ((h.stationary_Zt t).aemeasurable 0).neg)
        (h.stationary_Z.aemeasurable 0).neg (h.tailBalance_Z.tendsto.eventually
          (lt_mem_nhds (div_pos (sub_pos.mpr hp) h.tailBalance_Z.pos)) |>.mono fun _ hq ↦
            hneg (Z 0) _ ▸ (pos_and_pos_of_div_pos measureReal_nonneg measureReal_nonneg hq).1)
        (fun t ↦ by simpa only [hneg] using h.tendsto_leftTail_ratio_of_lt_one hp t)
        h.tendsto_Cminus
        (by simpa only [hneg, Pi.neg_apply, lt_neg] using h.liminf_joint_leftTail hp)
      exact ⟨e, hp', hl, fun t ↦ (hev t).mono fun _ ⟨hZ, h1, h2⟩ ↦ by
        simp only [Pi.neg_apply, lt_neg, neg_le] at hZ h1 h2; exact ⟨_, Or.inl rfl, hZ, h1, h2⟩⟩
    · have hp1 : p = 1 := le_antisymm h.tailBalance_Z.le_one (not_lt.mp hp)
      have htp (t : ℕ) : (0 : ℝ) < ((t : ℝ) + 1)⁻¹ := by positivity
      refine ⟨fun t ↦ ((t : ℝ) + 1)⁻¹, htp, by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), fun t ↦ ?_⟩
      filter_upwards [(eventually_pos_tails h t).1,
        (h.tendsto_leftTail_ratio_of_eq_one hp1 t).eventually (Iio_mem_nhds (htp t)),
        (by simpa [hp1] using h.tailBalance_Z.tendsto : Tendsto
          (fun u ↦ P.real {ω | Z 0 ω < -u} / P.real {ω | u < Z 0 ω}) atTop (𝓝 0)).eventually
          (Iio_mem_nhds (htp t))] with u huZ hlt1 hlt2
      have hs {p₁ p₂ : Ω → Prop}
          (h' : P.real {ω | p₁ ω} / P.real {ω | u < Z 0 ω} < ((t : ℝ) + 1)⁻¹) :
          P.real {ω | p₁ ω ∧ p₂ ω} / P.real {ω | u < Z 0 ω} ≤ ((t : ℝ) + 1)⁻¹ :=
        (div_le_div_of_nonneg_right (measureReal_mono (s₁ := {ω | p₁ ω ∧ p₂ ω}) (fun _ hω ↦ hω.1)
          (measure_ne_top P _)) measureReal_nonneg).trans h'.le
      exact ⟨_, Or.inr rfl, huZ, hs hlt1, hs hlt2⟩
  let K₀ t := c * (epsR t + epsL t); have hK₀_pos t := mul_pos hc (add_pos (hposR t) (hposL t))
  have hK₀_lim : Tendsto K₀ atTop (𝓝 0) := by simpa [K₀] using (hlimR.add hlimL).const_mul c
  choose xt₀ hxt₀ using fun t ↦ eventually_atTop.mp ((hR_ev t).and (hL_ev t))
  let xt t := max (xt₀ t) x₀; have hxt_pos t : 0 < xt t := hx₀.trans_le (le_max_right _ _)
  let K t := sSup (K₀ '' Set.Ici t)
  have hbdd t := hK₀_lim.bddAbove_range.mono (Set.image_subset_range K₀ (Set.Ici t))
  have hne t : (K₀ '' Set.Ici t).Nonempty := ⟨_, Set.mem_image_of_mem K₀ (Set.mem_Ici.mpr le_rfl)⟩
  have hK_ge t : K₀ t ≤ K t := le_csSup (hbdd t) (Set.mem_image_of_mem K₀ (Set.mem_Ici.mpr le_rfl))
  refine ⟨K, xt, fun t ↦ (hK₀_pos t).trans_le (hK_ge t),
    fun _ _ ht ↦ csSup_le_csSup (hbdd _) (hne _) (Set.image_mono (Set.Ici_subset_Ici.mpr ht)),
    Metric.tendsto_nhds.mpr fun ε hε ↦
      let ⟨T, hT⟩ := eventually_atTop.mp (hK₀_lim.eventually (Iio_mem_nhds (half_pos hε)))
      eventually_atTop.mpr ⟨T, fun t ht ↦ by
        have := csSup_le (hne t) fun _ ⟨s, hs, hsq⟩ ↦ hsq ▸ (hT s (ht.trans hs)).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hK₀_pos t).le.trans (hK_ge t))]; linarith⟩,
    hxt_pos, fun t x hx y hy ↦ ?_⟩
  have hrhs_nn : 0 ≤ |y| ^ γ + if |y| ≤ 1 then 1 else 0 := by
    have := Real.rpow_nonneg (abs_nonneg y) γ; split_ifs <;> linarith
  have hmul {E F : Set Ω} {s : ℝ} (hF : 0 < P.real F) (h0 : 0 ≤ s) (h1 : P.real E / P.real F ≤ s)
      (h2 : P.real F / P.real {ω | x < Z 0 ω} ≤ c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0))
      (hsK : c * s ≤ K t) :
      P.real E / P.real {ω | x < Z 0 ω} ≤ K t * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) :=
    ((div_mul_div_cancel₀ hF.ne').symm.trans_le (mul_le_mul h1 h2
      (div_nonneg measureReal_nonneg measureReal_nonneg) h0)).trans
      (by rw [← mul_assoc, mul_comm s c]; exact mul_le_mul_of_nonneg_right hsK hrhs_nn)
  have hu_abs (hy0 : y ≠ 0) : xt₀ t ≤ x / |y| := (le_max_left _ _).trans <|
    (le_div_iff₀ (abs_pos.mpr hy0)).mpr ((mul_comm (xt t) |y|).trans_le <|
      (mul_le_mul_of_nonneg_right hy (hxt_pos t).le).trans_eq (div_mul_cancel₀ x (hxt_pos t).ne'))
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hw := neg_pos.mpr hy_neg
    obtain ⟨F, hF_eq, hF_pos, hs1, hs2⟩ :=
      (hxt₀ t (x / (-y)) (by simpa [abs_of_neg hy_neg] using hu_abs hy_neg.ne)).2
    have hset (A B : Ω → ℝ) :
        {ω | x < y * A ω ∧ y * B ω ≤ x} = {ω | A ω < -(x / (-y)) ∧ -(x / (-y)) ≤ B ω} := by
      ext; simp only [Set.mem_ofPred_eq]; constructor <;>
        (rintro ⟨_, _⟩; refine ⟨?_, ?_⟩ <;> nlinarith [mul_div_cancel₀ x hw.ne'])
    have hleK : c * epsL t ≤ K t :=
      (show c * epsL t ≤ K₀ t by dsimp [K₀]; linarith [mul_pos hc (hposR t)]).trans (hK_ge t)
    have hbF : P.real F / P.real {ω | x < Z 0 ω} ≤ c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) :=
      hF_eq.elim (fun hF ↦ hF ▸ (show {ω | Z 0 ω < -(x / (-y))} = {ω | x < y * Z 0 ω} by
        ext; simp only [Set.mem_ofPred_eq]; constructor <;> intro <;>
          nlinarith [mul_div_cancel₀ x hw.ne']) ▸ hboundZ x ((le_max_right _ _).trans hx) y)
      fun hF ↦ hF ▸ (show {ω | x / (-y) < Z 0 ω} = {ω | x < (-y) * Z 0 ω} by
        ext; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hw]) ▸ by
          simpa [abs_neg] using hboundZ x ((le_max_right _ _).trans hx) (-y)
    rw [hset (Zt t 0) (Z 0), hset (Z 0) (Zt t 0)]
    exact ⟨hmul hF_pos (hposL t).le hs1 hbF hleK, hmul hF_pos (hposL t).le hs2 hbF hleK⟩
  · have he (A B : Ω → ℝ) : {ω | x < (0 : ℝ) * A ω ∧ (0 : ℝ) * B ω ≤ x} = ∅ := by
      ext; simp [((hxt_pos t).trans_le hx).not_gt]
    rw [he, he]; simp only [measureReal_empty, zero_div]
    exact ⟨mul_nonneg ((hK₀_pos t).le.trans (hK_ge t)) hrhs_nn,
      mul_nonneg ((hK₀_pos t).le.trans (hK_ge t)) hrhs_nn⟩
  · obtain ⟨huZ, hR1, hR2⟩ :=
      (hxt₀ t (x / y) (by simpa [abs_of_pos hy_pos] using hu_abs hy_pos.ne')).1
    have hset (A B : Ω → ℝ) :
        {ω | x < y * A ω ∧ y * B ω ≤ x} = {ω | x / y < A ω ∧ B ω ≤ x / y} := by
      ext; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hy_pos, le_div_iff₀' hy_pos]
    have hleK : c * epsR t ≤ K t :=
      (show c * epsR t ≤ K₀ t by dsimp [K₀]; linarith [mul_pos hc (hposL t)]).trans (hK_ge t)
    have hbZ := (show {ω | x / y < Z 0 ω} = {ω | x < y * Z 0 ω} by
      ext; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hy_pos]).symm ▸
      hboundZ x ((le_max_right _ _).trans hx) y
    rw [hset (Zt t 0) (Z 0), hset (Z 0) (Zt t 0)]
    exact ⟨hmul huZ (hposR t).le hR1 hbZ hleK, hmul huZ (hposR t).le hR2 hbZ hleK⟩
section ExtremalApprox
variable [NeZero d] {x_seq : ℕ → Fin d → ℝ} {a : ℕ → ℝ} (hgeom : IsBoxApproxGeometry D t_seq x_seq)
  (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
include hgeom ha
private lemma lem_extremalApprox_diffSum_of_averaging {S : ℕ → Finset (Fin d → ℤ)}
    (hS_avg : IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (S n : Set (Fin d → ℤ))))
    (hS_card : Tendsto (fun n ↦ ((S n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 1)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, (∀ t : ℕ, IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ approxDiffSum P Z Zt (S n) y t (a n * x))) ∧
      Tendsto (fun t : ℕ ↦ limsup (fun n : ℕ ↦
        approxDiffSum P Z Zt (S n) y t (a n * x)) atTop) atTop (𝓝 0) := by
  classical
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y; let _ := h.stationary_Y.isProbabilityMeasure_fieldLaw
  let g₀ (y : (Fin d → ℤ) → ℝ) := |y 0| ^ γ + 1
  let g_tail (b : ℕ) (y : (Fin d → ℤ) → ℝ) := if (b : ℝ) < |y 0| then |y 0| ^ γ else 0
  have hgt_m b : Measurable (g_tail b) := Measurable.ite
    (measurableSet_lt measurable_const (measurable_pi_apply 0).norm)
    ((measurable_pi_apply 0).norm.pow_const γ) measurable_const
  have hgt_nn b w : 0 ≤ g_tail b w := by dsimp [g_tail]; split_ifs <;> positivity
  have hgt_int b : Integrable (g_tail b) (fieldLaw P Y) :=
    (integrable_map_measure (hgt_m b).aestronglyMeasurable
      h.stationary_Y.aemeasurable_fieldMap).mpr (hYγ.mono'
        ((hgt_m b).comp_aemeasurable h.stationary_Y.aemeasurable_fieldMap).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          dsimp [g_tail]; rw [abs_of_nonneg (by split_ifs <;> positivity)]
          split_ifs; exacts [le_rfl, Real.rpow_nonneg (abs_nonneg _) _]))
  obtain ⟨c, hc, x₀Z, _, hboundZ⟩ := lem_ratioBound_Z h hαγ
  obtain ⟨x₀Zt, _, hboundZt⟩ := lem_ratioBound_Zt h hαγ; choose c_t hc_t hZt_bd using hboundZt
  obtain ⟨K, x_t, hK_pos, _, hK_lim, hxt_pos, hdiff_bd⟩ := lem_ratioBound_diff h hαγ
  have hpair_eq t v yv r : P.real {ω | r < yv * Zt t v ω ∧ yv * Z v ω ≤ r} +
      P.real {ω | r < yv * Z v ω ∧ yv * Zt t v ω ≤ r} =
      P.real {ω | r < yv * Zt t 0 ω ∧ yv * Z 0 ω ≤ r} +
        P.real {ω | r < yv * Z 0 ω ∧ yv * Zt t 0 ω ≤ r} :=
    have hm {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
        MeasurableSet {q : ℝ × ℝ | r < yv * f₁ q ∧ yv * f₂ q ≤ r} :=
      (measurableSet_Ioi.preimage ((measurable_const_mul yv).comp hf₁)).inter
        (measurableSet_Iic.preimage ((measurable_const_mul yv).comp hf₂))
    congrArg₂ (· + ·) (congrArg ENNReal.toReal ((h.identDistrib_pair t v).measure_mem_eq
        (hm measurable_snd measurable_fst)))
      (congrArg ENNReal.toReal ((h.identDistrib_pair t v).measure_mem_eq
        (hm measurable_fst measurable_snd)))
  filter_upwards [hS_avg.ae_tendsto_fieldShift_avg_condExp
      h.stationary_Y.isMeasurePreservingAddAction
      ((integrable_map_measure (((measurable_pi_apply 0).norm.pow_const γ).add
        measurable_const).aestronglyMeasurable h.stationary_Y.aemeasurable_fieldMap).mpr
        (hYγ.add (integrable_const 1))),
    ae_all_iff.mpr fun b ↦ hS_avg.ae_tendsto_fieldShift_avg_condExp
      h.stationary_Y.isMeasurePreservingAddAction (hgt_int b),
    ae_tendsto_condExp_zero_of_antitone (f := g_tail) (strictFieldInvariantSigma_le d) hgt_int
      (fun b ↦ Eventually.of_forall (hgt_nn b)) (fun b ↦ Eventually.of_forall fun _ ↦ by
        dsimp [g_tail]; split_ifs with h1 h2 h2
        exacts [le_rfl, (h2 (by push_cast at h1; linarith)).elim,
          Real.rpow_nonneg (abs_nonneg _) _, le_rfl])
      (Eventually.of_forall fun y ↦ let ⟨B, hB⟩ := exists_nat_gt |y 0|
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨B, fun b hb ↦ by
          simp [g_tail, not_lt.mpr (hB.le.trans (Nat.cast_le.mpr hb))]⟩))]
    with y hy0 hy_tail hy_ce0 x hx
  obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha; have hanx_top := ha_top.atTop_mul_const hx
  have hSa_x : Tendsto (fun n ↦ ((S n).card : ℝ) * P.real {ω | a n * x < Z 0 ω})
      atTop (𝓝 (x ^ (-α))) := by
    simpa using (hS_card.mul (ha_x x hx)).congr'
      (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono fun _ hD ↦ by field_simp [hD.ne'])
  let Δ t n := approxDiffSum P Z Zt (S n) y t (a n * x)
  let CE (f : ((Fin d → ℤ) → ℝ) → ℝ) : ℝ := (fieldLaw P Y)[f | strictFieldInvariantSigma d] y
  let U t b := 2 * K t * x ^ (-α) * CE g₀ + (c_t t + c) * x ^ (-α) * CE (g_tail b)
  have hub_step (t b : ℕ) (hb1 : 1 ≤ b) :
      IsBoundedUnder (· ≤ ·) atTop (Δ t) ∧ limsup (Δ t) atTop ≤ U t b := by
    let ub n := 2 * K t * (((S n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) *
        (((S n).card : ℝ)⁻¹ * ∑ v ∈ S n, g₀ (fieldShift d v y)) +
      (c_t t + c) * (((S n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) *
        (((S n).card : ℝ)⁻¹ * ∑ v ∈ S n, g_tail b (fieldShift d v y))
    have hub_lim : Tendsto ub atTop (𝓝 (U t b)) :=
      ((tendsto_const_nhds.mul hSa_x).mul hy0).add ((tendsto_const_nhds.mul hSa_x).mul (hy_tail b))
    have hev_le : ∀ᶠ n in atTop, Δ t n ≤ ub n := by
      filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0,
        hS_card.eventually (Ioi_mem_nhds zero_lt_one),
        hanx_top.eventually (eventually_pos_tails h t).1,
        hanx_top.eventually (eventually_ge_atTop (max (max (x_t t) x₀Z) x₀Zt)),
        (hanx_top.atTop_mul_const (inv_pos.mpr (hxt_pos t))).eventually
          (eventually_ge_atTop (b : ℝ))] with n hD_pos hS_gt hZ_pos hge_m hge_b
      have hS_pos : (0 : ℝ) < (S n).card := (div_pos_iff_of_pos_right hD_pos).mp hS_gt
      refine (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq (by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp [ub]; field_simp [hS_pos.ne'] : ∑ v ∈ S n, P.real {ω | a n * x < Z 0 ω} *
          (2 * K t * g₀ (fieldShift d v y) + (c_t t + c) * g_tail b (fieldShift d v y)) = ub n)
      rw [hpair_eq]; by_cases hsm : |y v| ≤ a n * x / x_t t
      · obtain ⟨hd1, hd2⟩ := hdiff_bd t (a n * x)
          ((le_max_left _ _).trans ((le_max_left _ _).trans hge_m)) (y v) hsm
        have h1 := ((div_le_iff₀ hZ_pos).mp hd1).trans_eq (mul_comm _ _)
        have h2 := ((div_le_iff₀ hZ_pos).mp hd2).trans_eq (mul_comm _ _)
        have hite : |y v| ^ γ + (if |y v| ≤ 1 then 1 else 0) ≤ g₀ (fieldShift d v y) := by
          dsimp [g₀]; simp only [fieldShift_apply, zero_add]; split_ifs <;> linarith
        nlinarith [mul_le_mul_of_nonneg_left hite (mul_nonneg zero_le_two (hK_pos t).le),
          mul_nonneg (add_nonneg (hc_t t).le hc.le) (hgt_nn b (fieldShift d v y))]
      · have hb_lt : (b : ℝ) < |y v| := hge_b.trans_lt (not_le.mp hsm)
        have hite0 : |y v| ^ γ + (if |y v| ≤ 1 then 1 else 0) = |y v| ^ γ := by
          simp [not_le.mpr ((Nat.one_le_cast.mpr hb1).trans_lt hb_lt)]
        have hdrop {p₁ p₂ : Ω → Prop} {C₀ : ℝ} (hbd : P.real {ω | p₁ ω} /
              P.real {ω | a n * x < Z 0 ω} ≤ C₀ * (|y v| ^ γ + if |y v| ≤ 1 then 1 else 0)) :
            P.real {ω | p₁ ω ∧ p₂ ω} ≤ P.real {ω | a n * x < Z 0 ω} * (C₀ * |y v| ^ γ) :=
          (measureReal_mono (s₁ := {ω | p₁ ω ∧ p₂ ω}) (fun _ hω ↦ hω.1) (measure_ne_top P _)).trans
            (((div_le_iff₀ hZ_pos).mp (hite0 ▸ hbd)).trans_eq (mul_comm _ _))
        have h1 := hdrop (p₂ := fun ω ↦ y v * Z 0 ω ≤ a n * x)
          (hZt_bd t (a n * x) ((le_max_right _ _).trans hge_m) (y v))
        have h2 := hdrop (p₂ := fun ω ↦ y v * Zt t 0 ω ≤ a n * x)
          (hboundZ (a n * x) ((le_max_right _ _).trans ((le_max_left _ _).trans hge_m)) (y v))
        rw [show g_tail b (fieldShift d v y) = |y v| ^ γ by
          simp [g_tail, fieldShift_apply, hb_lt]]
        dsimp [g₀]; simp only [fieldShift_apply, zero_add]
        nlinarith [mul_nonneg (mul_nonneg zero_le_two (hK_pos t).le)
          (add_nonneg (Real.rpow_nonneg (abs_nonneg (y v)) γ) zero_le_one)]
    obtain ⟨B, hB⟩ := hub_lim.isBoundedUnder_le
    exact ⟨⟨B, eventually_map.mpr
        ((eventually_map.mp hB).and hev_le |>.mono fun _ h ↦ h.2.trans h.1)⟩,
      (limsup_le_limsup hev_le (Filter.isCoboundedUnder_le_of_le atTop fun n ↦
        approxDiffSum_nonneg P Z Zt (S n) y t (a n * x)) hub_lim.isBoundedUnder_le).trans_eq
        hub_lim.limsup_eq⟩
  refine ⟨fun t ↦ (hub_step t 1 le_rfl).1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (hK_lim.const_mul 2).mul_const (x ^ (-α) * CE g₀))
    (Eventually.of_forall fun t ↦ le_limsup_of_frequently_le
      (Frequently.of_forall fun n ↦ approxDiffSum_nonneg P Z Zt (S n) y t (a n * x))
      (hub_step t 1 le_rfl).1) (Eventually.of_forall fun t ↦ ge_of_tendsto (by
        simpa [U, mul_assoc] using (tendsto_const_nhds (x := 2 * K t * (x ^ (-α) * CE g₀))).add
          ((hy_ce0.comp (tendsto_add_atTop_nat 1)).const_mul ((c_t t + c) * x ^ (-α))))
      (Eventually.of_forall fun b ↦ (hub_step t (b + 1) (Nat.succ_pos b)).2))⟩
/-- Double limit of `approxDiffSum` on `(D_n)` vanishes (Lemma 2 `\label{eq:differencebound}`). -/
theorem lem_extremalApprox_diffSum :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun t : ℕ ↦
      limsup (fun n : ℕ ↦ approxDiffSum P Z Zt (D n) y t (a n * x)) atTop) atTop (𝓝 0) :=
  (lem_extremalApprox_diffSum_of_averaging h hgeom ha hgeom.isPointwiseAveragingSetSeq
    (tendsto_const_nhds.congr' (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono
      fun _ hD ↦ (div_self hD.ne').symm))).mono fun _ hy x hx ↦ (hy x hx).2
/-- Vanishing of the double limit of `approxDiffSum` along `D_n^+` (Appendix C Lemma 14). -/
theorem lem_extremalApprox_diffSum_outerApprox :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun t : ℕ ↦ limsup (fun n : ℕ ↦
      approxDiffSum P Z Zt (outerApprox (t_seq n) (x_seq n) (D n)) y t (a n * x)) atTop)
      atTop (𝓝 0) :=
  (lem_extremalApprox_diffSum_of_averaging h hgeom ha hgeom.isPointwiseAveragingSetSeq_outerApprox
    hgeom.tendsto_card_outerApprox_div).mono fun _ hy x hx ↦ (hy x hx).2
/-- Conditional extremal approximation of `y_v Z_v` by `y_v Z_v^t` (Lemma 2). -/
theorem lem_extremalApprox1 :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun t : ℕ ↦ limsup (fun n : ℕ ↦
      |P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (D n) (a n * x)) -
        P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (D n) (a n * x))|) atTop) atTop (𝓝 0) :=
  (lem_extremalApprox_diffSum_of_averaging h hgeom ha hgeom.isPointwiseAveragingSetSeq
    (tendsto_const_nhds.congr' (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono
      fun _ hD ↦ (div_self hD.ne').symm))).mono fun y hy x hx ↦ let ⟨hbdd, hlim⟩ := hy x hx
    let hle t n := abs_measureReal_fieldMaxLe_sub_le_approxDiffSum P Z Zt (D n) y t (a n * x)
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t ↦ le_limsup_of_frequently_le
        (Frequently.of_forall fun _ ↦ abs_nonneg _) (let ⟨B, hB⟩ := hbdd t
          ⟨B, eventually_map.mpr ((eventually_map.mp hB).mono fun n hn ↦ (hle t n).trans hn)⟩))
      (Eventually.of_forall fun t ↦ limsup_le_limsup (Eventually.of_forall (hle t))
        (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ abs_nonneg _) (hbdd t))
end ExtremalApprox
end TailRatioAndApprox
end Papers.arxiv_2301_10113
