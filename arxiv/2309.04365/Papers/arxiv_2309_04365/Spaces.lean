module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Ochal, Wiktor Prządka, Mircea Sofonea,
   and Domingo A. Tarzia, "Modelling, Analysis and Numerical Simulation of a Spring-Rods System
   with Unilateral Constraints", arXiv:2309.04365 (v1), https://arxiv.org/abs/2309.04365.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Rod Geometry Constants and Pinned Hilbert Sobolev Spaces

This file formalizes the rod geometry constants, the one-sided clamped Hilbert Sobolev spaces
`V₁ = {v₁ ∈ H¹(a, -l) : v₁(a) = 0}` and `V₂ = {v₂ ∈ H¹(l, b) : v₂(b) = 0}`, the product Hilbert
space `V = V₁ × V₂`, and the Cauchy-Schwarz endpoint trace inequalities from Sections 3 and 4 of
Anna Ochal, Wiktor Prządka, Mircea Sofonea, and Domingo A. Tarzia, *Modelling, Analysis and
Numerical Simulation of a Spring-Rods System with Unilateral Constraints* (`arXiv:2309.04365v1`).

## Main declarations

* `Papers.arxiv_2309_04365.firstRodLength`, `Papers.arxiv_2309_04365.secondRodLength`,
  `Papers.arxiv_2309_04365.maxRodLength`, `Papers.arxiv_2309_04365.left_lt_zero`,
  `Papers.arxiv_2309_04365.right_pos`:
  undeformed rod lengths `L₁ = -l - a`, `L₂ = b - l`, `L = max {L₁, L₂}`, and outer-endpoint sign
  consequences `a < 0` and `0 < b`.
* `Papers.arxiv_2309_04365.leftPinnedSubmodule`, `Papers.arxiv_2309_04365.LeftPinnedH1`,
  `Papers.arxiv_2309_04365.LeftPinnedH1.gradientEquivLp`:
  the left-clamped Sobolev space `V₁ = {v₁ ∈ H¹(a, c) : v₁(a) = 0}` equipped with its homogeneous
  Dirichlet inner product `∫ x in (a, c), v₁'(x) w₁'(x) dx` and Hilbert completeness via the
  gradient linear isometry equivalence onto `L²(a, c)`.
* `Papers.arxiv_2309_04365.rightPinnedSubmodule`, `Papers.arxiv_2309_04365.RightPinnedH1`,
  `Papers.arxiv_2309_04365.RightPinnedH1.gradientEquivLp`:
  the right-clamped Sobolev space `V₂ = {v₂ ∈ H¹(c, b) : v₂(b) = 0}` equipped with its homogeneous
  Dirichlet inner product and Hilbert completeness via `RightPinnedH1.gradientEquivLp`.
* `Papers.arxiv_2309_04365.rightEndEval`, `Papers.arxiv_2309_04365.leftEndEval`,
  `Papers.arxiv_2309_04365.abs_rightEndEval_le`, `Papers.arxiv_2309_04365.abs_leftEndEval_le`,
  `Papers.arxiv_2309_04365.abs_rightEndEval_le_maxRodLength`,
  `Papers.arxiv_2309_04365.abs_leftEndEval_le_maxRodLength`:
  inner-endpoint trace evaluations and sharp Cauchy-Schwarz trace bounds (`\eqref{inj}`,
  `\eqref{injn}`).
* `Papers.arxiv_2309_04365.SpringRodsSpace`, `Papers.arxiv_2309_04365.mkPair`:
  the coupled product Hilbert space `V = V₁ × V₂` (`WithLp 2`).

## Source correspondence

* Section 3, geometric configuration (`a < -l`, `l < b`, `0 < l`, `L₁`, `L₂`):
  `Papers.arxiv_2309_04365.firstRodLength`, `Papers.arxiv_2309_04365.secondRodLength`,
  `Papers.arxiv_2309_04365.left_lt_zero`, `Papers.arxiv_2309_04365.right_pos`.
* Section 4, spaces `V₁`, `V₂`, `V`, Dirichlet inner products, Hilbert completeness, and trace
  inequalities `\label{inj}`, `\label{injn}`:
  `Papers.arxiv_2309_04365.LeftPinnedH1`, `Papers.arxiv_2309_04365.RightPinnedH1`,
  `Papers.arxiv_2309_04365.SpringRodsSpace`, `Papers.arxiv_2309_04365.abs_rightEndEval_le`,
  `Papers.arxiv_2309_04365.abs_leftEndEval_le`,
  `Papers.arxiv_2309_04365.abs_rightEndEval_le_maxRodLength`,
  `Papers.arxiv_2309_04365.abs_leftEndEval_le_maxRodLength`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_04365

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace

/-! ### Rod geometry constants -/

/-- Reference length `L₁ = -l - a` of the left rod occupying `[a, -l]`. -/
def firstRodLength (a l : ℝ) : ℝ := -l - a

theorem firstRodLength_def (a l : ℝ) : firstRodLength a l = -l - a := rfl

/-- When `a < -l`, the reference length `L₁` of the left rod is strictly positive. -/
theorem firstRodLength_pos {a l : ℝ} (ha : a < -l) : 0 < firstRodLength a l := by
  rw [firstRodLength_def]
  linarith

/-- When `0 < l` and `a < -l`, the left outer endpoint satisfies `a < 0`. -/
theorem left_lt_zero {a l : ℝ} (hl : 0 < l) (ha : a < -l) : a < 0 := by
  linarith

/-- Reference length `L₂ = b - l` of the right rod occupying `[l, b]`. -/
def secondRodLength (b l : ℝ) : ℝ := b - l

theorem secondRodLength_def (b l : ℝ) : secondRodLength b l = b - l := rfl

/-- When `l < b`, the reference length `L₂` of the right rod is strictly positive. -/
theorem secondRodLength_pos {b l : ℝ} (hb : l < b) : 0 < secondRodLength b l := by
  rw [secondRodLength_def]
  linarith

/-- When `0 < l` and `l < b`, the right outer endpoint satisfies `0 < b`. -/
theorem right_pos {b l : ℝ} (hl : 0 < l) (hb : l < b) : 0 < b := by
  linarith

/-- Maximum rod length `L = max {L₁, L₂}`. -/
def maxRodLength (a b l : ℝ) : ℝ := max (firstRodLength a l) (secondRodLength b l)

theorem maxRodLength_def (a b l : ℝ) :
    maxRodLength a b l = max (firstRodLength a l) (secondRodLength b l) := rfl

/-- The first rod length `L₁` is at most `L = max {L₁, L₂}`. -/
theorem firstRodLength_le_maxRodLength (a b l : ℝ) :
    firstRodLength a l ≤ maxRodLength a b l :=
  le_max_left _ _

/-- The second rod length `L₂` is at most `L = max {L₁, L₂}`. -/
theorem secondRodLength_le_maxRodLength (a b l : ℝ) :
    secondRodLength b l ≤ maxRodLength a b l :=
  le_max_right _ _

/-- When `a < -l`, the maximum rod length `L` is strictly positive. -/
theorem maxRodLength_pos {a b l : ℝ} (ha : a < -l) : 0 < maxRodLength a b l :=
  (firstRodLength_pos ha).trans_le (firstRodLength_le_maxRodLength a b l)

/-! ### Pinned Sobolev spaces `V₁` and `V₂` -/

section PinnedSpaces

local instance (α β : ℝ) : IsFiniteMeasure (volume.restrict
    ((⟨Ioo α β, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Submodule `{v ∈ H¹(a, c) : v(a) = 0}` cut out as the kernel of the left endpoint trace. -/
def leftPinnedSubmodule {a c : ℝ} (hac : a < c) :
    Submodule ℝ (TauCeti.W1p volume ⟨Ioo a c, isOpen_Ioo⟩ 2) :=
  LinearMap.ker ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (TauCeti.W1p.intervalTraceL hac)).toLinearMap

@[simp, grind =]
theorem mem_leftPinnedSubmodule_iff {a c : ℝ} (hac : a < c)
    (v : TauCeti.W1p volume ⟨Ioo a c, isOpen_Ioo⟩ 2) :
    v ∈ leftPinnedSubmodule hac ↔
      TauCeti.W1p.intervalRepresentativeL hac v ⟨a, left_mem_Icc.2 hac.le⟩ = 0 := by
  rw [leftPinnedSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    TauCeti.W1p.intervalTraceL_apply]

/-- Left-clamped Sobolev space `V₁ = {v₁ ∈ H¹(a, c) : v₁(a) = 0}` endowed below with its
homogeneous Dirichlet Hilbert norm `‖v₁'‖_{L²(a, c)}`. -/
def LeftPinnedH1 (a c : ℝ) (hac : a < c) : Type := ↥(leftPinnedSubmodule hac)

/-- Additive group structure on `LeftPinnedH1 a c hac`. -/
instance instAddCommGroupLeftPinnedH1 {a c : ℝ} (hac : a < c) :
    AddCommGroup (LeftPinnedH1 a c hac) :=
  Submodule.addCommGroup (leftPinnedSubmodule hac)

/-- Real vector space structure on `LeftPinnedH1 a c hac`. -/
instance instModuleLeftPinnedH1 {a c : ℝ} (hac : a < c) :
    Module ℝ (LeftPinnedH1 a c hac) :=
  Submodule.module (leftPinnedSubmodule hac)

/-- Underlying `H¹(a, c)` element of a left-clamped Sobolev function. -/
def LeftPinnedH1.toW1p {a c : ℝ} {hac : a < c} (v₁ : LeftPinnedH1 a c hac) :
    TauCeti.W1p volume ⟨Ioo a c, isOpen_Ioo⟩ 2 :=
  Subtype.val v₁

@[ext]
theorem LeftPinnedH1.ext {a c : ℝ} {hac : a < c} {u₁ v₁ : LeftPinnedH1 a c hac}
    (h : u₁.toW1p = v₁.toW1p) : u₁ = v₁ :=
  Subtype.ext h

@[simp]
theorem LeftPinnedH1.toW1p_zero {a c : ℝ} (hac : a < c) :
    (0 : LeftPinnedH1 a c hac).toW1p = 0 := rfl

@[simp]
theorem LeftPinnedH1.toW1p_add {a c : ℝ} {hac : a < c} (u₁ v₁ : LeftPinnedH1 a c hac) :
    (u₁ + v₁).toW1p = u₁.toW1p + v₁.toW1p := rfl

@[simp]
theorem LeftPinnedH1.toW1p_neg {a c : ℝ} {hac : a < c} (u₁ : LeftPinnedH1 a c hac) :
    (-u₁).toW1p = -u₁.toW1p := rfl

@[simp]
theorem LeftPinnedH1.toW1p_sub {a c : ℝ} {hac : a < c} (u₁ v₁ : LeftPinnedH1 a c hac) :
    (u₁ - v₁).toW1p = u₁.toW1p - v₁.toW1p := rfl

@[simp]
theorem LeftPinnedH1.toW1p_smul {a c : ℝ} {hac : a < c} (r : ℝ) (u₁ : LeftPinnedH1 a c hac) :
    (r • u₁).toW1p = r • u₁.toW1p := rfl

/-- Continuous representative on `[a, c]` of a left-clamped Sobolev function. -/
def LeftPinnedH1.rep {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) : C(Icc a c, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL hac v₁.toW1p

theorem LeftPinnedH1.rep_def {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.rep hac v₁ = TauCeti.W1p.intervalRepresentativeL hac v₁.toW1p := rfl

@[simp]
theorem LeftPinnedH1.rep_zero {a c : ℝ} (hac : a < c) :
    LeftPinnedH1.rep hac 0 = 0 :=
  map_zero (TauCeti.W1p.intervalRepresentativeL hac)

@[simp]
theorem LeftPinnedH1.rep_add {a c : ℝ} (hac : a < c) (u₁ v₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.rep hac (u₁ + v₁) = LeftPinnedH1.rep hac u₁ + LeftPinnedH1.rep hac v₁ :=
  map_add (TauCeti.W1p.intervalRepresentativeL hac) u₁.toW1p v₁.toW1p

@[simp]
theorem LeftPinnedH1.rep_sub {a c : ℝ} (hac : a < c) (u₁ v₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.rep hac (u₁ - v₁) = LeftPinnedH1.rep hac u₁ - LeftPinnedH1.rep hac v₁ :=
  map_sub (TauCeti.W1p.intervalRepresentativeL hac) u₁.toW1p v₁.toW1p

@[simp]
theorem LeftPinnedH1.rep_smul {a c : ℝ} (hac : a < c) (r : ℝ) (u₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.rep hac (r • u₁) = r • LeftPinnedH1.rep hac u₁ :=
  map_smul (TauCeti.W1p.intervalRepresentativeL hac) r u₁.toW1p

@[simp]
theorem leftEnd_eq_zero {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.rep hac v₁ ⟨a, left_mem_Icc.2 hac.le⟩ = 0 :=
  (mem_leftPinnedSubmodule_iff hac v₁.toW1p).mp v₁.2

/-- Right-endpoint trace evaluation `v₁(c)` of `v₁ ∈ LeftPinnedH1 a c hac`. -/
def rightEndEval {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) : ℝ :=
  LeftPinnedH1.rep hac v₁ ⟨c, right_mem_Icc.2 hac.le⟩

theorem rightEndEval_def {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    rightEndEval hac v₁ = LeftPinnedH1.rep hac v₁ ⟨c, right_mem_Icc.2 hac.le⟩ := rfl

@[simp, grind =]
theorem rightEndEval_zero {a c : ℝ} (hac : a < c) :
    rightEndEval hac 0 = 0 := by
  simp [rightEndEval_def]

@[simp, grind =]
theorem rightEndEval_add {a c : ℝ} (hac : a < c) (u₁ v₁ : LeftPinnedH1 a c hac) :
    rightEndEval hac (u₁ + v₁) = rightEndEval hac u₁ + rightEndEval hac v₁ := by
  simp [rightEndEval_def]

@[simp, grind =]
theorem rightEndEval_neg {a c : ℝ} (hac : a < c) (u₁ : LeftPinnedH1 a c hac) :
    rightEndEval hac (-u₁) = -rightEndEval hac u₁ := by
  have h : -u₁ = (-1 : ℝ) • u₁ := by simp
  rw [h, rightEndEval_def, LeftPinnedH1.rep_smul]
  simp [rightEndEval_def]

@[simp, grind =]
theorem rightEndEval_sub {a c : ℝ} (hac : a < c) (u₁ v₁ : LeftPinnedH1 a c hac) :
    rightEndEval hac (u₁ - v₁) = rightEndEval hac u₁ - rightEndEval hac v₁ := by
  simp [rightEndEval_def]

@[simp, grind =]
theorem rightEndEval_smul {a c : ℝ} (hac : a < c) (r : ℝ) (u₁ : LeftPinnedH1 a c hac) :
    rightEndEval hac (r • u₁) = r * rightEndEval hac u₁ := by
  simp [rightEndEval_def]

/-- Linear map taking `v₁ ∈ LeftPinnedH1 a c hac` to its weak gradient in `L²(a, c)`. -/
def LeftPinnedH1.gradientLinearMap {a c : ℝ} (hac : a < c) :
    LeftPinnedH1 a c hac →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo a c)) where
  toFun v₁ := TauCeti.W1p.gradient v₁.toW1p
  map_add' u₁ v₁ := TauCeti.W1p.gradient_add u₁.toW1p v₁.toW1p
  map_smul' r u₁ := by
    rw [LeftPinnedH1.toW1p_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
      TauCeti.W1p.gradientL_apply, RingHom.id_apply]

@[simp]
theorem LeftPinnedH1.gradientLinearMap_apply {a c : ℝ} (hac : a < c)
    (v₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.gradientLinearMap hac v₁ = TauCeti.W1p.gradient v₁.toW1p := rfl

/-- On `LeftPinnedH1 a c hac`, the continuous representative is the primitive of the weak gradient
from the clamped left endpoint `a`. -/
theorem LeftPinnedH1.rep_apply_eq_intervalIntegral {a c : ℝ} (hac : a < c)
    (v₁ : LeftPinnedH1 a c hac) (t : Icc a c) :
    LeftPinnedH1.rep hac v₁ t = ∫ s in a..t.val, TauCeti.W1p.gradient v₁.toW1p s := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hac v₁.toW1p
    ⟨a, left_mem_Icc.2 hac.le⟩ t
  have ha0 : TauCeti.W1p.intervalRepresentativeL hac v₁.toW1p ⟨a, left_mem_Icc.2 hac.le⟩ = 0 :=
    leftEnd_eq_zero hac v₁
  rw [ha0, sub_zero] at hftc
  exact hftc.symm

/-- A left-clamped Sobolev function is uniquely determined by its weak gradient. -/
theorem LeftPinnedH1.gradientLinearMap_injective {a c : ℝ} (hac : a < c) :
    Function.Injective (LeftPinnedH1.gradientLinearMap hac) := by
  intro u₁ v₁ hgrad
  rw [LeftPinnedH1.gradientLinearMap_apply, LeftPinnedH1.gradientLinearMap_apply] at hgrad
  apply LeftPinnedH1.ext
  apply TauCeti.W1p.intervalRepresentativeL_injective hac
  ext t
  change LeftPinnedH1.rep hac u₁ t = LeftPinnedH1.rep hac v₁ t
  rw [LeftPinnedH1.rep_apply_eq_intervalIntegral hac u₁ t,
    LeftPinnedH1.rep_apply_eq_intervalIntegral hac v₁ t, hgrad]

/-- Every `g ∈ L²(a, c)` is the weak gradient of an element of `LeftPinnedH1 a c hac`. -/
theorem LeftPinnedH1.exists_gradientLinearMap_eq {a c : ℝ} (hac : a < c)
    (g : Lp ℝ 2 (volume.restrict (Ioo a c))) :
    ∃ v₁ : LeftPinnedH1 a c hac, LeftPinnedH1.gradientLinearMap hac v₁ = g := by
  have hint : IntegrableOn g (Ioo a c) := (Lp.memLp g).integrable (by norm_num)
  have hcont : ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Icc a c) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
      (left_mem_Icc.2 hac.le)
  have hmemU : MemLp (fun t ↦ ∫ s in a..t, g s) 2 (volume.restrict (Ioo a c)) :=
    hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hwLine : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a c, isOpen_Ioo⟩
      (fun t ↦ ∫ s in a..t, g s) g 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint
  let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  have hwF : TauCeti.HasWeakFDerivOn volume ⟨Ioo a c, isOpen_Ioo⟩
      (fun t ↦ ∫ s in a..t, g s) (fun t ↦ innerSL ℝ (g t)) := by
    refine b1.hasWeakFDerivOn_of_forall hwLine.locallyIntegrableOn fun _ ↦ ?_
    simpa [b1] using hwLine
  have hD : MemLp (fun t ↦ innerSL ℝ (g t)) 2 (volume.restrict (Ioo a c)) :=
    (Lp.memLp g).of_le ((innerSL ℝ (E := ℝ)).continuous.comp_aestronglyMeasurable
      (Lp.memLp g).aestronglyMeasurable) (ae_of_all _ fun t ↦ by simp)
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmemU hD hwF
  have hg_eq : TauCeti.W1p.gradient u = g := by
    apply Lp.ext
    filter_upwards [hu_grad] with t ht
    rw [ht]
    exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq.2
      (ContinuousLinearMap.ext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply])
  let w : C(Icc a c, ℝ) := ⟨fun t ↦ ∫ s in a..t.val, g s, hcont.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hac u = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hac u w).2
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hac.le (Ioo_subset_Icc_self hmem)]
    exact ht
  have hmem : u ∈ leftPinnedSubmodule hac := by
    rw [mem_leftPinnedSubmodule_iff, hrep]
    exact intervalIntegral.integral_same
  let v₁ : LeftPinnedH1 a c hac := ⟨u, hmem⟩
  exact ⟨v₁, hg_eq⟩

/-- Homogeneous Dirichlet normed group structure on `LeftPinnedH1 a c hac`, with norm
`‖v₁‖ = ‖v₁'‖_{L²(a, c)}`. -/
instance instNormedAddCommGroupLeftPinnedH1 {a c : ℝ} (hac : a < c) :
    NormedAddCommGroup (LeftPinnedH1 a c hac) :=
  NormedAddCommGroup.induced (LeftPinnedH1 a c hac) (Lp ℝ 2 (volume.restrict (Ioo a c)))
    (LeftPinnedH1.gradientLinearMap hac) (LeftPinnedH1.gradientLinearMap_injective hac)

theorem LeftPinnedH1.norm_eq_norm_gradient {a c : ℝ} {hac : a < c} (v₁ : LeftPinnedH1 a c hac) :
    ‖v₁‖ = ‖TauCeti.W1p.gradient v₁.toW1p‖ := rfl

/-- Homogeneous Dirichlet inner product on `LeftPinnedH1 a c hac`:
`⟪u₁, v₁⟫ = ∫ x in (a, c), u₁'(x) v₁'(x) dx`. -/
instance instInnerProductSpaceLeftPinnedH1 {a c : ℝ} (hac : a < c) :
    InnerProductSpace ℝ (LeftPinnedH1 a c hac) :=
  { NormedSpace.induced ℝ (LeftPinnedH1 a c hac) (Lp ℝ 2 (volume.restrict (Ioo a c)))
      (LeftPinnedH1.gradientLinearMap hac) with
    inner u₁ v₁ := ⟪TauCeti.W1p.gradient u₁.toW1p, TauCeti.W1p.gradient v₁.toW1p⟫_ℝ
    norm_sq_eq_re_inner u₁ := by
      rw [LeftPinnedH1.norm_eq_norm_gradient]
      exact (real_inner_self_eq_norm_sq (TauCeti.W1p.gradient u₁.toW1p)).symm
    conj_inner_symm u₁ v₁ := inner_conj_symm (TauCeti.W1p.gradient u₁.toW1p)
      (TauCeti.W1p.gradient v₁.toW1p)
    add_left u₁ v₁ w₁ := by
      rw [LeftPinnedH1.toW1p_add, TauCeti.W1p.gradient_add, inner_add_left]
    smul_left u₁ v₁ r := by
      rw [LeftPinnedH1.toW1p_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
        TauCeti.W1p.gradientL_apply, inner_smul_left] }

theorem LeftPinnedH1.inner_eq_lp_inner {a c : ℝ} {hac : a < c} (u₁ v₁ : LeftPinnedH1 a c hac) :
    ⟪u₁, v₁⟫_ℝ = ⟪TauCeti.W1p.gradient u₁.toW1p, TauCeti.W1p.gradient v₁.toW1p⟫_ℝ := rfl

/-- The inner product on `LeftPinnedH1 a c hac` equals `∫ x in (a, c), u₁'(x) * v₁'(x) dx`. -/
theorem LeftPinnedH1.inner_eq_setIntegral {a c : ℝ} (hac : a < c)
    (u₁ v₁ : LeftPinnedH1 a c hac) :
    ⟪u₁, v₁⟫_ℝ = ∫ x in Ioo a c,
      TauCeti.W1p.gradient u₁.toW1p x * TauCeti.W1p.gradient v₁.toW1p x := by
  rw [LeftPinnedH1.inner_eq_lp_inner, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- The inner product on `LeftPinnedH1 a c hac` as an oriented interval integral over `a..c`. -/
theorem LeftPinnedH1.inner_eq_intervalIntegral {a c : ℝ} (hac : a < c)
    (u₁ v₁ : LeftPinnedH1 a c hac) :
    ⟪u₁, v₁⟫_ℝ = ∫ x in a..c,
      TauCeti.W1p.gradient u₁.toW1p x * TauCeti.W1p.gradient v₁.toW1p x := by
  rw [LeftPinnedH1.inner_eq_setIntegral hac, intervalIntegral.integral_of_le hac.le,
    integral_Ioc_eq_integral_Ioo]

/-- Squared Dirichlet norm on `LeftPinnedH1 a c hac` as `∫ x in (a, c), (v₁'(x))² dx`. -/
theorem LeftPinnedH1.norm_sq_eq_setIntegral {a c : ℝ} (hac : a < c)
    (v₁ : LeftPinnedH1 a c hac) :
    ‖v₁‖ ^ 2 = ∫ x in Ioo a c, (TauCeti.W1p.gradient v₁.toW1p x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, LeftPinnedH1.inner_eq_setIntegral hac]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Linear isometry equivalence between `LeftPinnedH1 a c hac` and `L²(a, c)` via weak
differentiation and integration from `a`. -/
def LeftPinnedH1.gradientEquivLp {a c : ℝ} (hac : a < c) :
    LeftPinnedH1 a c hac ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo a c)) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := LeftPinnedH1.gradientLinearMap hac
      norm_map' := fun _ ↦ rfl }
    (LeftPinnedH1.exists_gradientLinearMap_eq hac)

@[simp]
theorem LeftPinnedH1.gradientEquivLp_apply {a c : ℝ} (hac : a < c)
    (v₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.gradientEquivLp hac v₁ = TauCeti.W1p.gradient v₁.toW1p := rfl

@[simp]
theorem LeftPinnedH1.gradient_gradientEquivLp_symm {a c : ℝ} (hac : a < c)
    (g : Lp ℝ 2 (volume.restrict (Ioo a c))) :
    TauCeti.W1p.gradient ((LeftPinnedH1.gradientEquivLp hac).symm g).toW1p = g :=
  (LeftPinnedH1.gradientEquivLp hac).apply_symm_apply g

/-- `LeftPinnedH1 a c hac` is a complete real Hilbert space. -/
instance instCompleteSpaceLeftPinnedH1 {a c : ℝ} (hac : a < c) :
    CompleteSpace (LeftPinnedH1 a c hac) :=
  (LeftPinnedH1.gradientEquivLp hac).toIsometryEquiv.completeSpace

/-- Submodule `{v ∈ H¹(c, b) : v(b) = 0}` cut out as the kernel of the right endpoint trace. -/
def rightPinnedSubmodule {c b : ℝ} (hcb : c < b) :
    Submodule ℝ (TauCeti.W1p volume ⟨Ioo c b, isOpen_Ioo⟩ 2) :=
  LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (TauCeti.W1p.intervalTraceL hcb)).toLinearMap

@[simp, grind =]
theorem mem_rightPinnedSubmodule_iff {c b : ℝ} (hcb : c < b)
    (v : TauCeti.W1p volume ⟨Ioo c b, isOpen_Ioo⟩ 2) :
    v ∈ rightPinnedSubmodule hcb ↔
      TauCeti.W1p.intervalRepresentativeL hcb v ⟨b, right_mem_Icc.2 hcb.le⟩ = 0 := by
  rw [rightPinnedSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    TauCeti.W1p.intervalTraceL_apply]

/-- Right-clamped Sobolev space `V₂ = {v₂ ∈ H¹(c, b) : v₂(b) = 0}` endowed below with its
homogeneous Dirichlet Hilbert norm `‖v₂'‖_{L²(c, b)}`. -/
def RightPinnedH1 (c b : ℝ) (hcb : c < b) : Type := ↥(rightPinnedSubmodule hcb)

/-- Additive group structure on `RightPinnedH1 c b hcb`. -/
instance instAddCommGroupRightPinnedH1 {c b : ℝ} (hcb : c < b) :
    AddCommGroup (RightPinnedH1 c b hcb) :=
  Submodule.addCommGroup (rightPinnedSubmodule hcb)

/-- Real vector space structure on `RightPinnedH1 c b hcb`. -/
instance instModuleRightPinnedH1 {c b : ℝ} (hcb : c < b) :
    Module ℝ (RightPinnedH1 c b hcb) :=
  Submodule.module (rightPinnedSubmodule hcb)

/-- Underlying `H¹(c, b)` element of a right-clamped Sobolev function. -/
def RightPinnedH1.toW1p {c b : ℝ} {hcb : c < b} (v₂ : RightPinnedH1 c b hcb) :
    TauCeti.W1p volume ⟨Ioo c b, isOpen_Ioo⟩ 2 :=
  Subtype.val v₂

@[ext]
theorem RightPinnedH1.ext {c b : ℝ} {hcb : c < b} {u₂ v₂ : RightPinnedH1 c b hcb}
    (h : u₂.toW1p = v₂.toW1p) : u₂ = v₂ :=
  Subtype.ext h

@[simp]
theorem RightPinnedH1.toW1p_zero {c b : ℝ} (hcb : c < b) :
    (0 : RightPinnedH1 c b hcb).toW1p = 0 := rfl

@[simp]
theorem RightPinnedH1.toW1p_add {c b : ℝ} {hcb : c < b} (u₂ v₂ : RightPinnedH1 c b hcb) :
    (u₂ + v₂).toW1p = u₂.toW1p + v₂.toW1p := rfl

@[simp]
theorem RightPinnedH1.toW1p_neg {c b : ℝ} {hcb : c < b} (u₂ : RightPinnedH1 c b hcb) :
    (-u₂).toW1p = -u₂.toW1p := rfl

@[simp]
theorem RightPinnedH1.toW1p_sub {c b : ℝ} {hcb : c < b} (u₂ v₂ : RightPinnedH1 c b hcb) :
    (u₂ - v₂).toW1p = u₂.toW1p - v₂.toW1p := rfl

@[simp]
theorem RightPinnedH1.toW1p_smul {c b : ℝ} {hcb : c < b} (r : ℝ) (u₂ : RightPinnedH1 c b hcb) :
    (r • u₂).toW1p = r • u₂.toW1p := rfl

/-- Continuous representative on `[c, b]` of a right-clamped Sobolev function. -/
def RightPinnedH1.rep {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) : C(Icc c b, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL hcb v₂.toW1p

theorem RightPinnedH1.rep_def {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.rep hcb v₂ = TauCeti.W1p.intervalRepresentativeL hcb v₂.toW1p := rfl

@[simp]
theorem RightPinnedH1.rep_zero {c b : ℝ} (hcb : c < b) :
    RightPinnedH1.rep hcb 0 = 0 :=
  map_zero (TauCeti.W1p.intervalRepresentativeL hcb)

@[simp]
theorem RightPinnedH1.rep_add {c b : ℝ} (hcb : c < b) (u₂ v₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.rep hcb (u₂ + v₂) = RightPinnedH1.rep hcb u₂ + RightPinnedH1.rep hcb v₂ :=
  map_add (TauCeti.W1p.intervalRepresentativeL hcb) u₂.toW1p v₂.toW1p

@[simp]
theorem RightPinnedH1.rep_sub {c b : ℝ} (hcb : c < b) (u₂ v₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.rep hcb (u₂ - v₂) = RightPinnedH1.rep hcb u₂ - RightPinnedH1.rep hcb v₂ :=
  map_sub (TauCeti.W1p.intervalRepresentativeL hcb) u₂.toW1p v₂.toW1p

@[simp]
theorem RightPinnedH1.rep_smul {c b : ℝ} (hcb : c < b) (r : ℝ) (u₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.rep hcb (r • u₂) = r • RightPinnedH1.rep hcb u₂ :=
  map_smul (TauCeti.W1p.intervalRepresentativeL hcb) r u₂.toW1p

@[simp]
theorem rightEnd_eq_zero {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.rep hcb v₂ ⟨b, right_mem_Icc.2 hcb.le⟩ = 0 :=
  (mem_rightPinnedSubmodule_iff hcb v₂.toW1p).mp v₂.2

/-- Left-endpoint trace evaluation `v₂(c)` of `v₂ ∈ RightPinnedH1 c b hcb`. -/
def leftEndEval {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) : ℝ :=
  RightPinnedH1.rep hcb v₂ ⟨c, left_mem_Icc.2 hcb.le⟩

theorem leftEndEval_def {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    leftEndEval hcb v₂ = RightPinnedH1.rep hcb v₂ ⟨c, left_mem_Icc.2 hcb.le⟩ := rfl

@[simp, grind =]
theorem leftEndEval_zero {c b : ℝ} (hcb : c < b) :
    leftEndEval hcb 0 = 0 := by
  simp [leftEndEval_def]

@[simp, grind =]
theorem leftEndEval_add {c b : ℝ} (hcb : c < b) (u₂ v₂ : RightPinnedH1 c b hcb) :
    leftEndEval hcb (u₂ + v₂) = leftEndEval hcb u₂ + leftEndEval hcb v₂ := by
  simp [leftEndEval_def]

@[simp, grind =]
theorem leftEndEval_neg {c b : ℝ} (hcb : c < b) (u₂ : RightPinnedH1 c b hcb) :
    leftEndEval hcb (-u₂) = -leftEndEval hcb u₂ := by
  have h : -u₂ = (-1 : ℝ) • u₂ := by simp
  rw [h, leftEndEval_def, RightPinnedH1.rep_smul]
  simp [leftEndEval_def]

@[simp, grind =]
theorem leftEndEval_sub {c b : ℝ} (hcb : c < b) (u₂ v₂ : RightPinnedH1 c b hcb) :
    leftEndEval hcb (u₂ - v₂) = leftEndEval hcb u₂ - leftEndEval hcb v₂ := by
  simp [leftEndEval_def]

@[simp, grind =]
theorem leftEndEval_smul {c b : ℝ} (hcb : c < b) (r : ℝ) (u₂ : RightPinnedH1 c b hcb) :
    leftEndEval hcb (r • u₂) = r * leftEndEval hcb u₂ := by
  simp [leftEndEval_def]

/-- Linear map taking `v₂ ∈ RightPinnedH1 c b hcb` to its weak gradient in `L²(c, b)`. -/
def RightPinnedH1.gradientLinearMap {c b : ℝ} (hcb : c < b) :
    RightPinnedH1 c b hcb →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo c b)) where
  toFun v₂ := TauCeti.W1p.gradient v₂.toW1p
  map_add' u₂ v₂ := TauCeti.W1p.gradient_add u₂.toW1p v₂.toW1p
  map_smul' r u₂ := by
    rw [RightPinnedH1.toW1p_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
      TauCeti.W1p.gradientL_apply, RingHom.id_apply]

@[simp]
theorem RightPinnedH1.gradientLinearMap_apply {c b : ℝ} (hcb : c < b)
    (v₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.gradientLinearMap hcb v₂ = TauCeti.W1p.gradient v₂.toW1p := rfl

/-- On `RightPinnedH1 c b hcb`, the continuous representative equals `-∫ s in t..b, v₂'(s) ds`. -/
theorem RightPinnedH1.rep_apply_eq_neg_intervalIntegral {c b : ℝ} (hcb : c < b)
    (v₂ : RightPinnedH1 c b hcb) (t : Icc c b) :
    RightPinnedH1.rep hcb v₂ t = -∫ s in t.val..b, TauCeti.W1p.gradient v₂.toW1p s := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hcb v₂.toW1p
    t ⟨b, right_mem_Icc.2 hcb.le⟩
  have hb0 : TauCeti.W1p.intervalRepresentativeL hcb v₂.toW1p ⟨b, right_mem_Icc.2 hcb.le⟩ = 0 :=
    rightEnd_eq_zero hcb v₂
  rw [hb0, zero_sub] at hftc
  exact neg_eq_iff_eq_neg.mp hftc.symm

/-- A right-clamped Sobolev function is uniquely determined by its weak gradient. -/
theorem RightPinnedH1.gradientLinearMap_injective {c b : ℝ} (hcb : c < b) :
    Function.Injective (RightPinnedH1.gradientLinearMap hcb) := by
  intro u₂ v₂ hgrad
  rw [RightPinnedH1.gradientLinearMap_apply, RightPinnedH1.gradientLinearMap_apply] at hgrad
  apply RightPinnedH1.ext
  apply TauCeti.W1p.intervalRepresentativeL_injective hcb
  ext t
  change RightPinnedH1.rep hcb u₂ t = RightPinnedH1.rep hcb v₂ t
  rw [RightPinnedH1.rep_apply_eq_neg_intervalIntegral hcb u₂ t,
    RightPinnedH1.rep_apply_eq_neg_intervalIntegral hcb v₂ t, hgrad]

/-- Every `g ∈ L²(c, b)` is the weak gradient of an element of `RightPinnedH1 c b hcb`. -/
theorem RightPinnedH1.exists_gradientLinearMap_eq {c b : ℝ} (hcb : c < b)
    (g : Lp ℝ 2 (volume.restrict (Ioo c b))) :
    ∃ v₂ : RightPinnedH1 c b hcb, RightPinnedH1.gradientLinearMap hcb v₂ = g := by
  have hint : IntegrableOn g (Ioo c b) := (Lp.memLp g).integrable (by norm_num)
  have hwPrim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c b, isOpen_Ioo⟩
      (fun t ↦ ∫ s in c..t, g s) g 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint
  let Cval : ℝ := -∫ s in c..b, g s
  have hwLine : TauCeti.HasWeakLineDerivOn volume ⟨Ioo c b, isOpen_Ioo⟩
      (fun t ↦ Cval + ∫ s in c..t, g s) g 1 := by
    have hsum := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Ioo c b, isOpen_Ioo⟩) (v := (1 : ℝ)) Cval).add hwPrim
    exact hsum.congr_ae_deriv (Eventually.of_forall fun _ ↦ zero_add _)
  let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  have hwF : TauCeti.HasWeakFDerivOn volume ⟨Ioo c b, isOpen_Ioo⟩
      (fun t ↦ Cval + ∫ s in c..t, g s) (fun t ↦ innerSL ℝ (g t)) := by
    refine b1.hasWeakFDerivOn_of_forall hwLine.locallyIntegrableOn fun _ ↦ ?_
    simpa [b1] using hwLine
  have hcont : ContinuousOn (fun t ↦ Cval + ∫ s in c..t, g s) (Icc c b) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
        (left_mem_Icc.2 hcb.le))
  have hmemU : MemLp (fun t ↦ Cval + ∫ s in c..t, g s) 2 (volume.restrict (Ioo c b)) :=
    hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hD : MemLp (fun t ↦ innerSL ℝ (g t)) 2 (volume.restrict (Ioo c b)) :=
    (Lp.memLp g).of_le ((innerSL ℝ (E := ℝ)).continuous.comp_aestronglyMeasurable
      (Lp.memLp g).aestronglyMeasurable) (ae_of_all _ fun t ↦ by simp)
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmemU hD hwF
  have hg_eq : TauCeti.W1p.gradient u = g := by
    apply Lp.ext
    filter_upwards [hu_grad] with t ht
    rw [ht]
    exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_eq.2
      (ContinuousLinearMap.ext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply])
  let w : C(Icc c b, ℝ) := ⟨fun t ↦ Cval + ∫ s in c..t.val, g s, hcont.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hcb u = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hcb u w).2
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hcb.le (Ioo_subset_Icc_self hmem)]
    exact ht
  have hmem : u ∈ rightPinnedSubmodule hcb := by
    rw [mem_rightPinnedSubmodule_iff, hrep]
    change Cval + ∫ s in c..b, g s = 0
    simp [Cval]
  let v₂ : RightPinnedH1 c b hcb := ⟨u, hmem⟩
  exact ⟨v₂, hg_eq⟩

/-- Homogeneous Dirichlet normed group structure on `RightPinnedH1 c b hcb`, with norm
`‖v₂‖ = ‖v₂'‖_{L²(c, b)}`. -/
instance instNormedAddCommGroupRightPinnedH1 {c b : ℝ} (hcb : c < b) :
    NormedAddCommGroup (RightPinnedH1 c b hcb) :=
  NormedAddCommGroup.induced (RightPinnedH1 c b hcb) (Lp ℝ 2 (volume.restrict (Ioo c b)))
    (RightPinnedH1.gradientLinearMap hcb) (RightPinnedH1.gradientLinearMap_injective hcb)

theorem RightPinnedH1.norm_eq_norm_gradient {c b : ℝ} {hcb : c < b} (v₂ : RightPinnedH1 c b hcb) :
    ‖v₂‖ = ‖TauCeti.W1p.gradient v₂.toW1p‖ := rfl

/-- Homogeneous Dirichlet inner product on `RightPinnedH1 c b hcb`:
`⟪u₂, v₂⟫ = ∫ x in (c, b), u₂'(x) v₂'(x) dx`. -/
instance instInnerProductSpaceRightPinnedH1 {c b : ℝ} (hcb : c < b) :
    InnerProductSpace ℝ (RightPinnedH1 c b hcb) :=
  { NormedSpace.induced ℝ (RightPinnedH1 c b hcb) (Lp ℝ 2 (volume.restrict (Ioo c b)))
      (RightPinnedH1.gradientLinearMap hcb) with
    inner u₂ v₂ := ⟪TauCeti.W1p.gradient u₂.toW1p, TauCeti.W1p.gradient v₂.toW1p⟫_ℝ
    norm_sq_eq_re_inner u₂ := by
      rw [RightPinnedH1.norm_eq_norm_gradient]
      exact (real_inner_self_eq_norm_sq (TauCeti.W1p.gradient u₂.toW1p)).symm
    conj_inner_symm u₂ v₂ := inner_conj_symm (TauCeti.W1p.gradient u₂.toW1p)
      (TauCeti.W1p.gradient v₂.toW1p)
    add_left u₂ v₂ w₂ := by
      rw [RightPinnedH1.toW1p_add, TauCeti.W1p.gradient_add, inner_add_left]
    smul_left u₂ v₂ r := by
      rw [RightPinnedH1.toW1p_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
        TauCeti.W1p.gradientL_apply, inner_smul_left] }

theorem RightPinnedH1.inner_eq_lp_inner {c b : ℝ} {hcb : c < b} (u₂ v₂ : RightPinnedH1 c b hcb) :
    ⟪u₂, v₂⟫_ℝ = ⟪TauCeti.W1p.gradient u₂.toW1p, TauCeti.W1p.gradient v₂.toW1p⟫_ℝ := rfl

/-- The inner product on `RightPinnedH1 c b hcb` equals `∫ x in (c, b), u₂'(x) * v₂'(x) dx`. -/
theorem RightPinnedH1.inner_eq_setIntegral {c b : ℝ} (hcb : c < b)
    (u₂ v₂ : RightPinnedH1 c b hcb) :
    ⟪u₂, v₂⟫_ℝ = ∫ x in Ioo c b,
      TauCeti.W1p.gradient u₂.toW1p x * TauCeti.W1p.gradient v₂.toW1p x := by
  rw [RightPinnedH1.inner_eq_lp_inner, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_comm])

/-- The inner product on `RightPinnedH1 c b hcb` as an oriented interval integral over `c..b`. -/
theorem RightPinnedH1.inner_eq_intervalIntegral {c b : ℝ} (hcb : c < b)
    (u₂ v₂ : RightPinnedH1 c b hcb) :
    ⟪u₂, v₂⟫_ℝ = ∫ x in c..b,
      TauCeti.W1p.gradient u₂.toW1p x * TauCeti.W1p.gradient v₂.toW1p x := by
  rw [RightPinnedH1.inner_eq_setIntegral hcb, intervalIntegral.integral_of_le hcb.le,
    integral_Ioc_eq_integral_Ioo]

/-- Squared Dirichlet norm on `RightPinnedH1 c b hcb` as `∫ x in (c, b), (v₂'(x))² dx`. -/
theorem RightPinnedH1.norm_sq_eq_setIntegral {c b : ℝ} (hcb : c < b)
    (v₂ : RightPinnedH1 c b hcb) :
    ‖v₂‖ ^ 2 = ∫ x in Ioo c b, (TauCeti.W1p.gradient v₂.toW1p x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, RightPinnedH1.inner_eq_setIntegral hcb]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- Linear isometry equivalence between `RightPinnedH1 c b hcb` and `L²(c, b)` via weak
differentiation and backward integration from `b`. -/
def RightPinnedH1.gradientEquivLp {c b : ℝ} (hcb : c < b) :
    RightPinnedH1 c b hcb ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo c b)) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := RightPinnedH1.gradientLinearMap hcb
      norm_map' := fun _ ↦ rfl }
    (RightPinnedH1.exists_gradientLinearMap_eq hcb)

@[simp]
theorem RightPinnedH1.gradientEquivLp_apply {c b : ℝ} (hcb : c < b)
    (v₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.gradientEquivLp hcb v₂ = TauCeti.W1p.gradient v₂.toW1p := rfl

@[simp]
theorem RightPinnedH1.gradient_gradientEquivLp_symm {c b : ℝ} (hcb : c < b)
    (g : Lp ℝ 2 (volume.restrict (Ioo c b))) :
    TauCeti.W1p.gradient ((RightPinnedH1.gradientEquivLp hcb).symm g).toW1p = g :=
  (RightPinnedH1.gradientEquivLp hcb).apply_symm_apply g

/-- `RightPinnedH1 c b hcb` is a complete real Hilbert space. -/
instance instCompleteSpaceRightPinnedH1 {c b : ℝ} (hcb : c < b) :
    CompleteSpace (RightPinnedH1 c b hcb) :=
  (RightPinnedH1.gradientEquivLp hcb).toIsometryEquiv.completeSpace

/-! ### Endpoint FTC identities and Cauchy-Schwarz trace inequalities -/

/-- Fundamental theorem of calculus at the inner endpoint `x = c` of a left-clamped rod:
`v₁(c) = ∫ x in a..c, v₁'(x) dx`. -/
theorem rightEndEval_eq_intervalIntegral {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    rightEndEval hac v₁ = ∫ x in a..c, TauCeti.W1p.gradient v₁.toW1p x :=
  LeftPinnedH1.rep_apply_eq_intervalIntegral hac v₁ ⟨c, right_mem_Icc.2 hac.le⟩

/-- Fundamental theorem of calculus at the inner endpoint `x = c` of a right-clamped rod:
`v₂(c) = - ∫ x in c..b, v₂'(x) dx`. -/
theorem leftEndEval_eq_neg_intervalIntegral {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    leftEndEval hcb v₂ = -∫ x in c..b, TauCeti.W1p.gradient v₂.toW1p x :=
  RightPinnedH1.rep_apply_eq_neg_intervalIntegral hcb v₂ ⟨c, left_mem_Icc.2 hcb.le⟩

private theorem abs_setIntegral_le_sqrt_mul_norm_lp {α β : ℝ} (hαβ : α < β)
    (g : Lp ℝ 2 (volume.restrict (Ioo α β))) :
    |∫ x in Ioo α β, g x| ≤ Real.sqrt (β - α) * ‖g‖ := by
  have h1 := MeasureTheory.norm_integral_le_integral_norm (f := g) (μ := volume.restrict (Ioo α β))
  have h2 := Lp.integral_norm_le_mul_norm g
  simp only [Real.norm_eq_abs, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofNat] at h1 h2
  have hpow : (ENNReal.ofReal (β - α) ^ (1 - 1 / (2 : ℝ))).toReal = Real.sqrt (β - α) := by
    have hnn : 0 ≤ β - α := sub_nonneg.mpr hαβ.le
    have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hexp, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnn, ← Real.sqrt_eq_rpow]
  rw [hpow] at h2
  exact h1.trans h2

/-- General sharp Cauchy-Schwarz endpoint trace estimate on `LeftPinnedH1 a c hac`:
`|v₁(c)| ≤ √(c - a) ‖v₁‖`. -/
theorem abs_rightEndEval_le_sqrt_sub {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    |rightEndEval hac v₁| ≤ Real.sqrt (c - a) * ‖v₁‖ := by
  rw [rightEndEval_eq_intervalIntegral hac v₁, intervalIntegral.integral_of_le hac.le,
    integral_Ioc_eq_integral_Ioo, LeftPinnedH1.norm_eq_norm_gradient]
  exact abs_setIntegral_le_sqrt_mul_norm_lp hac (TauCeti.W1p.gradient v₁.toW1p)

/-- General sharp Cauchy-Schwarz endpoint trace estimate on `RightPinnedH1 c b hcb`:
`|v₂(c)| ≤ √(b - c) ‖v₂‖`. -/
theorem abs_leftEndEval_le_sqrt_sub {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    |leftEndEval hcb v₂| ≤ Real.sqrt (b - c) * ‖v₂‖ := by
  rw [leftEndEval_eq_neg_intervalIntegral hcb v₂, abs_neg, intervalIntegral.integral_of_le hcb.le,
    integral_Ioc_eq_integral_Ioo, RightPinnedH1.norm_eq_norm_gradient]
  exact abs_setIntegral_le_sqrt_mul_norm_lp hcb (TauCeti.W1p.gradient v₂.toW1p)

/-- Sharp endpoint trace inequality `|v₁(-l)| ≤ √L₁ ‖v₁‖_{V₁}` for the left rod (`\eqref{inj}`). -/
theorem abs_rightEndEval_le {a l : ℝ} (ha : a < -l) (v₁ : LeftPinnedH1 a (-l) ha) :
    |rightEndEval ha v₁| ≤ Real.sqrt (firstRodLength a l) * ‖v₁‖ :=
  abs_rightEndEval_le_sqrt_sub ha v₁

/-- Sharp endpoint trace inequality `|v₂(l)| ≤ √L₂ ‖v₂‖_{V₂}` for the right rod (`\eqref{inj}`). -/
theorem abs_leftEndEval_le {b l : ℝ} (hb : l < b) (v₂ : RightPinnedH1 l b hb) :
    |leftEndEval hb v₂| ≤ Real.sqrt (secondRodLength b l) * ‖v₂‖ :=
  abs_leftEndEval_le_sqrt_sub hb v₂

/-- Uniform endpoint trace bound `|v₁(-l)| ≤ √L ‖v₁‖_{V₁}` with `L = max {L₁, L₂}`
(`\eqref{injn}`). -/
theorem abs_rightEndEval_le_maxRodLength {a b l : ℝ} (ha : a < -l)
    (v₁ : LeftPinnedH1 a (-l) ha) :
    |rightEndEval ha v₁| ≤ Real.sqrt (maxRodLength a b l) * ‖v₁‖ :=
  (abs_rightEndEval_le ha v₁).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (firstRodLength_le_maxRodLength a b l))
      (norm_nonneg v₁)

/-- Uniform endpoint trace bound `|v₂(l)| ≤ √L ‖v₂‖_{V₂}` with `L = max {L₁, L₂}`
(`\eqref{injn}`). -/
theorem abs_leftEndEval_le_maxRodLength {a b l : ℝ} (hb : l < b)
    (v₂ : RightPinnedH1 l b hb) :
    |leftEndEval hb v₂| ≤ Real.sqrt (maxRodLength a b l) * ‖v₂‖ :=
  (abs_leftEndEval_le hb v₂).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (secondRodLength_le_maxRodLength a b l))
      (norm_nonneg v₂)

/-- Bounded linear right-endpoint trace `v₁ ↦ v₁(c)` on `LeftPinnedH1 a c hac`. -/
def rightEndEvalCLM {a c : ℝ} (hac : a < c) : LeftPinnedH1 a c hac →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := rightEndEval hac
      map_add' := rightEndEval_add hac
      map_smul' := rightEndEval_smul hac }
    (Real.sqrt (c - a))
    (fun v₁ ↦ by simpa [Real.norm_eq_abs] using abs_rightEndEval_le_sqrt_sub hac v₁)

@[simp, grind =]
theorem rightEndEvalCLM_apply {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    rightEndEvalCLM hac v₁ = rightEndEval hac v₁ := rfl

/-- Bounded linear left-endpoint trace `v₂ ↦ v₂(c)` on `RightPinnedH1 c b hcb`. -/
def leftEndEvalCLM {c b : ℝ} (hcb : c < b) : RightPinnedH1 c b hcb →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := leftEndEval hcb
      map_add' := leftEndEval_add hcb
      map_smul' := leftEndEval_smul hcb }
    (Real.sqrt (b - c))
    (fun v₂ ↦ by simpa [Real.norm_eq_abs] using abs_leftEndEval_le_sqrt_sub hcb v₂)

@[simp, grind =]
theorem leftEndEvalCLM_apply {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    leftEndEvalCLM hcb v₂ = leftEndEval hcb v₂ := rfl

/-- Poincaré-Friedrichs `L²` value bound on `LeftPinnedH1 a c hac`:
`‖v₁‖_{L²(a, c)} ≤ (c - a) ‖v₁‖`. -/
theorem LeftPinnedH1.norm_value_le {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    ‖TauCeti.W1p.value v₁.toW1p‖ ≤ (c - a) * ‖v₁‖ := by
  have hint : IntegrableOn (TauCeti.W1p.gradient v₁.toW1p) (Ioo a c) :=
    (Lp.memLp (TauCeti.W1p.gradient v₁.toW1p)).integrable (by norm_num)
  have hae : TauCeti.W1p.value v₁.toW1p =ᵐ[volume.restrict (Ioo a c)]
      fun t ↦ ∫ s in a..t, TauCeti.W1p.gradient v₁.toW1p s := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hac v₁.toW1p,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, projIcc_of_mem hac.le (Ioo_subset_Icc_self hmem), ← LeftPinnedH1.rep_def]
    exact LeftPinnedH1.rep_apply_eq_intervalIntegral hac v₁ ⟨t, Ioo_subset_Icc_self hmem⟩
  have heLp := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2) (by norm_num)
    hint (left_mem_Icc.2 hac.le)
  rw [← eLpNorm_congr_ae hae] at heLp
  rw [Lp.norm_def, LeftPinnedH1.norm_eq_norm_gradient, Lp.norm_def]
  have hfin : ENNReal.ofReal (c - a) *
      eLpNorm (TauCeti.W1p.gradient v₁.toW1p) 2 (volume.restrict (Ioo a c)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)
  calc (eLpNorm (TauCeti.W1p.value v₁.toW1p) 2 (volume.restrict (Ioo a c))).toReal
      ≤ (ENNReal.ofReal (c - a) *
          eLpNorm (TauCeti.W1p.gradient v₁.toW1p) 2 (volume.restrict (Ioo a c))).toReal :=
        ENNReal.toReal_mono hfin heLp
    _ = (c - a) * (eLpNorm (TauCeti.W1p.gradient v₁.toW1p) 2 (volume.restrict (Ioo a c))).toReal :=
        by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hac.le)]

/-- Poincaré-Friedrichs `L²` value bound on `RightPinnedH1 c b hcb`:
`‖v₂‖_{L²(c, b)} ≤ (b - c) ‖v₂‖`. -/
theorem RightPinnedH1.norm_value_le {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    ‖TauCeti.W1p.value v₂.toW1p‖ ≤ (b - c) * ‖v₂‖ := by
  have hint : IntegrableOn (TauCeti.W1p.gradient v₂.toW1p) (Ioo c b) :=
    (Lp.memLp (TauCeti.W1p.gradient v₂.toW1p)).integrable (by norm_num)
  have hae : TauCeti.W1p.value v₂.toW1p =ᵐ[volume.restrict (Ioo c b)]
      fun t ↦ ∫ s in b..t, TauCeti.W1p.gradient v₂.toW1p s := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hcb v₂.toW1p,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, projIcc_of_mem hcb.le (Ioo_subset_Icc_self hmem)]
    have hrep := RightPinnedH1.rep_apply_eq_neg_intervalIntegral hcb v₂
      ⟨t, Ioo_subset_Icc_self hmem⟩
    rw [RightPinnedH1.rep_def] at hrep
    have hsymm : ∫ s in t..b, TauCeti.W1p.gradient v₂.toW1p s =
        -∫ s in b..t, TauCeti.W1p.gradient v₂.toW1p s :=
      intervalIntegral.integral_symm b t
    rw [hrep, hsymm, neg_neg]
  have heLp := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := 2) (by norm_num)
    hint (right_mem_Icc.2 hcb.le)
  rw [← eLpNorm_congr_ae hae] at heLp
  rw [Lp.norm_def, RightPinnedH1.norm_eq_norm_gradient, Lp.norm_def]
  have hfin : ENNReal.ofReal (b - c) *
      eLpNorm (TauCeti.W1p.gradient v₂.toW1p) 2 (volume.restrict (Ioo c b)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)
  calc (eLpNorm (TauCeti.W1p.value v₂.toW1p) 2 (volume.restrict (Ioo c b))).toReal
      ≤ (ENNReal.ofReal (b - c) *
          eLpNorm (TauCeti.W1p.gradient v₂.toW1p) 2 (volume.restrict (Ioo c b))).toReal :=
        ENNReal.toReal_mono hfin heLp
    _ = (b - c) * (eLpNorm (TauCeti.W1p.gradient v₂.toW1p) 2 (volume.restrict (Ioo c b))).toReal :=
        by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hcb.le)]

/-- Continuous linear map embedding `LeftPinnedH1 a c hac` into `L²(a, c)` via the Sobolev value. -/
def LeftPinnedH1.valueCLM {a c : ℝ} (hac : a < c) :
    LeftPinnedH1 a c hac →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a c)) :=
  LinearMap.mkContinuous
    { toFun := fun v₁ ↦ TauCeti.W1p.value v₁.toW1p
      map_add' := fun u₁ v₁ ↦ by
        rw [LeftPinnedH1.toW1p_add, ← TauCeti.W1p.valueL_apply, map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
      map_smul' := fun r u₁ ↦ by
        rw [LeftPinnedH1.toW1p_smul, ← TauCeti.W1p.valueL_apply, map_smul,
          TauCeti.W1p.valueL_apply, RingHom.id_apply] }
    (c - a)
    (LeftPinnedH1.norm_value_le hac)

@[simp]
theorem LeftPinnedH1.valueCLM_apply {a c : ℝ} (hac : a < c) (v₁ : LeftPinnedH1 a c hac) :
    LeftPinnedH1.valueCLM hac v₁ = TauCeti.W1p.value v₁.toW1p := rfl

/-- Continuous linear map embedding `RightPinnedH1 c b hcb` into `L²(c, b)` via the Sobolev
value. -/
def RightPinnedH1.valueCLM {c b : ℝ} (hcb : c < b) :
    RightPinnedH1 c b hcb →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo c b)) :=
  LinearMap.mkContinuous
    { toFun := fun v₂ ↦ TauCeti.W1p.value v₂.toW1p
      map_add' := fun u₂ v₂ ↦ by
        rw [RightPinnedH1.toW1p_add, ← TauCeti.W1p.valueL_apply, map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
      map_smul' := fun r u₂ ↦ by
        rw [RightPinnedH1.toW1p_smul, ← TauCeti.W1p.valueL_apply, map_smul,
          TauCeti.W1p.valueL_apply, RingHom.id_apply] }
    (b - c)
    (RightPinnedH1.norm_value_le hcb)

@[simp]
theorem RightPinnedH1.valueCLM_apply {c b : ℝ} (hcb : c < b) (v₂ : RightPinnedH1 c b hcb) :
    RightPinnedH1.valueCLM hcb v₂ = TauCeti.W1p.value v₂.toW1p := rfl

end PinnedSpaces

/-! ### Product Hilbert space `V = V₁ × V₂` -/

/-- Product Hilbert displacement space `V = V₁ × V₂` for the coupled spring-rods system, endowed
with the Euclidean `L²` product inner product (`WithLp 2`). -/
abbrev SpringRodsSpace (a b l : ℝ) (ha : a < -l) (hb : l < b) : Type :=
  WithLp 2 (LeftPinnedH1 a (-l) ha × RightPinnedH1 l b hb)

/-- Construct a displacement pair `(u₁, u₂) ∈ V = V₁ × V₂`. -/
def mkPair {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ : LeftPinnedH1 a (-l) ha) (u₂ : RightPinnedH1 l b hb) :
    SpringRodsSpace a b l ha hb :=
  WithLp.toLp 2 (u₁, u₂)

theorem mkPair_def {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ : LeftPinnedH1 a (-l) ha) (u₂ : RightPinnedH1 l b hb) :
    mkPair u₁ u₂ = WithLp.toLp 2 (u₁, u₂) := rfl

@[simp, grind =]
theorem fst_mkPair {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ : LeftPinnedH1 a (-l) ha) (u₂ : RightPinnedH1 l b hb) :
    WithLp.fst (mkPair u₁ u₂) = u₁ := rfl

@[simp, grind =]
theorem snd_mkPair {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ : LeftPinnedH1 a (-l) ha) (u₂ : RightPinnedH1 l b hb) :
    WithLp.snd (mkPair u₁ u₂) = u₂ := rfl

theorem ofLp_mkPair_fst {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ : LeftPinnedH1 a (-l) ha) (u₂ : RightPinnedH1 l b hb) :
    (WithLp.ofLp (mkPair u₁ u₂)).1 = u₁ := rfl

theorem ofLp_mkPair_snd {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ : LeftPinnedH1 a (-l) ha) (u₂ : RightPinnedH1 l b hb) :
    (WithLp.ofLp (mkPair u₁ u₂)).2 = u₂ := rfl

@[simp]
theorem mkPair_zero {a b l : ℝ} (ha : a < -l) (hb : l < b) :
    mkPair (0 : LeftPinnedH1 a (-l) ha) (0 : RightPinnedH1 l b hb) = 0 := rfl

@[simp]
theorem mkPair_add {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ v₁ : LeftPinnedH1 a (-l) ha) (u₂ v₂ : RightPinnedH1 l b hb) :
    mkPair (u₁ + v₁) (u₂ + v₂) = mkPair u₁ u₂ + mkPair v₁ v₂ := rfl

@[simp]
theorem mkPair_sub {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (u₁ v₁ : LeftPinnedH1 a (-l) ha) (u₂ v₂ : RightPinnedH1 l b hb) :
    mkPair (u₁ - v₁) (u₂ - v₂) = mkPair u₁ u₂ - mkPair v₁ v₂ := rfl

@[simp]
theorem mkPair_smul {a b l : ℝ} {ha : a < -l} {hb : l < b}
    (r : ℝ) (u₁ : LeftPinnedH1 a (-l) ha) (u₂ : RightPinnedH1 l b hb) :
    mkPair (r • u₁) (r • u₂) = r • mkPair u₁ u₂ := rfl

/-- Canonical inner product `(u, v)_V` on `SpringRodsSpace` as the sum of the two rod strain
integrals (Section 4, lines 548–549). -/
theorem inner_springRodsSpace_eq {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u v : SpringRodsSpace a b l ha hb) :
    ⟪u, v⟫_ℝ =
      (∫ x in Ioo a (-l),
        TauCeti.W1p.gradient (WithLp.ofLp u).1.toW1p x *
          TauCeti.W1p.gradient (WithLp.ofLp v).1.toW1p x) +
      (∫ x in Ioo l b,
        TauCeti.W1p.gradient (WithLp.ofLp u).2.toW1p x *
          TauCeti.W1p.gradient (WithLp.ofLp v).2.toW1p x) := by
  rw [WithLp.prod_inner_apply, LeftPinnedH1.inner_eq_setIntegral ha,
    RightPinnedH1.inner_eq_setIntegral hb]

/-- Squared Hilbert norm `‖u‖_V² = ‖u₁‖_{V₁}² + ‖u₂‖_{V₂}²` on `SpringRodsSpace`. -/
theorem norm_springRodsSpace_sq_eq {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u : SpringRodsSpace a b l ha hb) :
    ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Cauchy-Schwarz inequality `‖u₁‖_{V₁} + ‖u₂‖_{V₂} ≤ √2 ‖u‖_V` for components in `V`. -/
theorem norm_fst_add_norm_snd_le_sqrt_two_mul_norm {a b l : ℝ} (ha : a < -l) (hb : l < b)
    (u : SpringRodsSpace a b l ha hb) :
    ‖(WithLp.ofLp u).1‖ + ‖(WithLp.ofLp u).2‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : (‖(WithLp.ofLp u).1‖ + ‖(WithLp.ofLp u).2‖) ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_springRodsSpace_sq_eq ha hb u]
    have hdiff : 0 ≤ (‖(WithLp.ofLp u).1‖ - ‖(WithLp.ofLp u).2‖) ^ 2 := sq_nonneg _
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

end Papers.arxiv_2309_04365

end
