module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Independence.InfinitePi

/-!
# Rényi Parking Point Process on an Interval

Constructs the one-dimensional Rényi sequential car-parking point process on `[a, b]` and proves
its packing invariants, joint measurability, translational invariance, mirror symmetry, conditional
splitting, expectation disintegration, and random counting measure identities.

## Main declarations

- `Papers.arxiv_2301_12115.unitClamp`, `Papers.arxiv_2301_12115.renyiSampleMeasure`,
  `Papers.arxiv_2301_12115.renyiRoot`, `Papers.arxiv_2301_12115.renyiLeftSample`,
  `Papers.arxiv_2301_12115.renyiRightSample`, `Papers.arxiv_2301_12115.renyiMirrorSample`,
  `Papers.arxiv_2301_12115.measurePreserving_renyiMirrorSample`,
  `Papers.arxiv_2301_12115.map_renyiRoot_pair`.
- `Papers.arxiv_2301_12115.carInterval`, `Papers.arxiv_2301_12115.accessibleLocus_eq_union`,
  `Papers.arxiv_2301_12115.renyiFirstPoint`, `Papers.arxiv_2301_12115.hasLaw_renyiFirstPoint`,
  `Papers.arxiv_2301_12115.renyiFinset`, `Papers.arxiv_2301_12115.renyiFinset_induct`,
  `Papers.arxiv_2301_12115.pairwiseDisjoint_carInterval_renyiFinset`,
  `Papers.arxiv_2301_12115.exists_mem_renyiFinset_not_disjoint_carInterval`,
  `Papers.arxiv_2301_12115.card_renyiFinset_le_floor`.
- `Papers.arxiv_2301_12115.measurable_sum_renyiFinset_uncurry`,
  `Papers.arxiv_2301_12115.renyiSet`, `Papers.arxiv_2301_12115.renyiPointConfig`,
  `Papers.arxiv_2301_12115.renyiCount`,
  `Papers.arxiv_2301_12115.measurable_renyiPointConfig_uncurry`,
  `Papers.arxiv_2301_12115.measurable_renyiCount_uncurry`.
- `Papers.arxiv_2301_12115.renyiFinset_add_const`,
  `Papers.arxiv_2301_12115.renyiPointConfig_add_const`,
  `Papers.arxiv_2301_12115.renyiCount_add_const`,
  `Papers.arxiv_2301_12115.renyiFinset_mirrorSample`,
  `Papers.arxiv_2301_12115.renyiConditionRoot`, `Papers.arxiv_2301_12115.renyiFinsetCond`,
  `Papers.arxiv_2301_12115.renyiFinsetCond_splitting`,
  `Papers.arxiv_2301_12115.renyiCountCond_splitting`,
  `Papers.arxiv_2301_12115.indepFun_renyiPointConfig_left_right`,
  `Papers.arxiv_2301_12115.integral_renyiFinset_eq_intervalIntegral`,
  `Papers.arxiv_2301_12115.renyiMeasure`, `Papers.arxiv_2301_12115.renyiMeasureCond`,
  `Papers.arxiv_2301_12115.support_renyiMeasure`,
  `Papers.arxiv_2301_12115.renyiMeasureCond_splitting`.

## Source correspondence

- `main.tex` (arXiv:2301.12115v1, Sections 1 and 2.1, lines 57–163):
  - Sequential unit-car packing on `[a, b]` (lines 65–71, 107–112): `carInterval`,
    `accessibleLocus_eq_union`, `renyiFirstPoint`, `renyiFinset`, `renyiSet`, `renyiPointConfig`,
    `renyiCount`, `renyiFinset_subset_Icc`, `pairwiseDisjoint_carInterval_renyiFinset`,
    `exists_mem_renyiFinset_not_disjoint_carInterval`.
  - `\label{lemma:translation}` (lines 114–121, 155–156): `renyiFinset_add_const`,
    `renyiSet_add_const`, `renyiPointConfig_add_const`, `renyiCount_add_const`,
    `renyiCount_add_right`.
  - `\label{lemma:splitting}` (lines 123–136): `renyiConditionRoot`, `renyiFinsetCond`,
    `renyiSetCond`, `renyiPointConfigCond`, `renyiCountCond`, `renyiFinsetCond_splitting`,
    `renyiSetCond_splitting`, `renyiCountCond_splitting`, `indepFun_renyiPointConfig_left_right`,
    `hasLaw_renyiPointConfig_left`, `hasLaw_renyiPointConfig_right`,
    `integral_renyiFinset_eq_intervalIntegral`.
  - Random counting measure `N(a, b)` and `\label{eqn:Nsplitting}` (Eq. (1)–(2), lines 138–162):
    `renyiMeasure`, `renyiMeasureCond`, `renyiMeasure_eq_toMeasure`, `renyiMeasure_apply`,
    `renyiMeasure_real_apply`, `support_renyiMeasure`, `renyiMeasure_Icc_eq_renyiCount`,
    `renyiMeasure_real_Icc_eq_renyiCount`, `renyiMeasureCond_splitting`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12115

open Bornology Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Canonical Binary Sample Tree and Mirror Symmetry -/

/-- Projection of `ℝ` onto the closed unit interval `[0, 1]` given by `max 0 (min 1 u)`. -/
def unitClamp (u : ℝ) : ℝ := max 0 (min 1 u)
theorem unitClamp_def (u : ℝ) : unitClamp u = max 0 (min 1 u) := (rfl)
/-- Every real number is mapped into `[0, 1]` by `unitClamp`. -/
theorem unitClamp_mem_Icc (u : ℝ) : unitClamp u ∈ Set.Icc 0 1 :=
  ⟨le_max_left 0 (min 1 u), max_le zero_le_one (min_le_left 1 u)⟩
/-- `unitClamp` fixes every point in `[0, 1]`. -/
theorem unitClamp_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) : unitClamp u = u := by
  rw [unitClamp_def, min_eq_right hu.2, max_eq_right hu.1]
@[simp, grind =] theorem unitClamp_zero : unitClamp 0 = 0 :=
  unitClamp_of_mem_Icc ⟨le_rfl, zero_le_one⟩
@[simp, grind =] theorem unitClamp_one : unitClamp 1 = 1 :=
  unitClamp_of_mem_Icc ⟨zero_le_one, le_rfl⟩
/-- `unitClamp` intertwines reflection `u ↦ 1 - u` around `1 / 2`. -/
theorem unitClamp_one_sub (u : ℝ) : unitClamp (1 - u) = 1 - unitClamp u := by
  by_cases h0 : u ≤ 0
  · rw [unitClamp_def, unitClamp_def, min_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_right zero_le_one, max_eq_left h0, sub_zero]
  · by_cases h1 : 1 ≤ u
    · rw [unitClamp_def, unitClamp_def, min_eq_right (by linarith), min_eq_left h1,
        max_eq_left (by linarith), max_eq_right zero_le_one, sub_self]
    · rw [unitClamp_of_mem_Icc ⟨by linarith, by linarith⟩,
        unitClamp_of_mem_Icc ⟨by linarith, by linarith⟩]
/-- Continuity of `unitClamp : ℝ → ℝ`. -/
@[fun_prop] theorem continuous_unitClamp : Continuous unitClamp := by unfold unitClamp; fun_prop
/-- Borel measurability of `unitClamp : ℝ → ℝ`. -/
@[fun_prop] theorem measurable_unitClamp : Measurable unitClamp := continuous_unitClamp.measurable
/-- `unitClamp` agrees almost everywhere with the identity under `uniformMeasure 0 1`. -/
theorem ae_unitClamp_eq_id : ∀ᵐ u ∂(uniformMeasure 0 1), unitClamp u = u :=
  ae_mem_Ioc_uniformMeasure.mono fun _ hu ↦ unitClamp_of_mem_Icc (Ioc_subset_Icc_self hu)

/-- Canonical sample probability measure on binary trees `List Bool → ℝ` with independent
`Uniform(0, 1]` coordinates at each node. -/
noncomputable def renyiSampleMeasure : Measure (List Bool → ℝ) :=
  Measure.infinitePi fun _ : List Bool ↦ uniformMeasure 0 1
theorem renyiSampleMeasure_def :
    renyiSampleMeasure = Measure.infinitePi fun _ : List Bool ↦ uniformMeasure 0 1 := (rfl)
/-- `renyiSampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRenyiSampleMeasure : IsProbabilityMeasure renyiSampleMeasure := by
  rw [renyiSampleMeasure_def]; infer_instance

/-- Root coordinate `ω []` of a binary sample tree `ω : List Bool → ℝ`. -/
def renyiRoot (ω : List Bool → ℝ) : ℝ := ω []
theorem renyiRoot_def (ω : List Bool → ℝ) : renyiRoot ω = ω [] := (rfl)
/-- Left subtree shift `u ↦ ω (u ++ [false])` on `List Bool → ℝ`. -/
def renyiLeftSample (ω : List Bool → ℝ) : List Bool → ℝ := fun u ↦ ω (u ++ [false])
theorem renyiLeftSample_def (ω : List Bool → ℝ) :
    renyiLeftSample ω = fun u ↦ ω (u ++ [false]) := (rfl)
@[simp, grind =] theorem renyiLeftSample_apply (ω : List Bool → ℝ) (u : List Bool) :
    renyiLeftSample ω u = ω (u ++ [false]) := (rfl)
/-- Right subtree shift `u ↦ ω (u ++ [true])` on `List Bool → ℝ`. -/
def renyiRightSample (ω : List Bool → ℝ) : List Bool → ℝ := fun u ↦ ω (u ++ [true])
theorem renyiRightSample_def (ω : List Bool → ℝ) :
    renyiRightSample ω = fun u ↦ ω (u ++ [true]) := (rfl)
@[simp, grind =] theorem renyiRightSample_apply (ω : List Bool → ℝ) (u : List Bool) :
    renyiRightSample ω u = ω (u ++ [true]) := (rfl)
/-- Mirror reflection `u ↦ 1 - ω (u.map Bool.not)` flipping left/right subtrees and reflecting
each coordinate across `1 / 2`. -/
def renyiMirrorSample (ω : List Bool → ℝ) : List Bool → ℝ := fun u ↦ 1 - ω (u.map Bool.not)
theorem renyiMirrorSample_def (ω : List Bool → ℝ) :
    renyiMirrorSample ω = fun u ↦ 1 - ω (u.map Bool.not) := (rfl)
@[simp, grind =] theorem renyiMirrorSample_apply (ω : List Bool → ℝ) (u : List Bool) :
    renyiMirrorSample ω u = 1 - ω (u.map Bool.not) := (rfl)

private lemma map_not_map_not (u : List Bool) : (u.map Bool.not).map Bool.not = u := by
  induction u with | nil => rfl | cons _ _ ih => simp [ih]

@[simp] theorem renyiMirrorSample_mirrorSample (ω : List Bool → ℝ) :
    renyiMirrorSample (renyiMirrorSample ω) = ω := by
  ext u; rw [renyiMirrorSample_apply, renyiMirrorSample_apply, map_not_map_not]; ring
@[simp] theorem renyiRoot_mirrorSample (ω : List Bool → ℝ) :
    renyiRoot (renyiMirrorSample ω) = 1 - renyiRoot ω := (rfl)
@[simp] theorem renyiLeftSample_mirrorSample (ω : List Bool → ℝ) :
    renyiLeftSample (renyiMirrorSample ω) = renyiMirrorSample (renyiRightSample ω) := by ext u; simp
@[simp] theorem renyiRightSample_mirrorSample (ω : List Bool → ℝ) :
    renyiRightSample (renyiMirrorSample ω) = renyiMirrorSample (renyiLeftSample ω) := by ext u; simp

/-- Measurability of `renyiRoot`. -/
@[fun_prop] theorem measurable_renyiRoot : Measurable renyiRoot := measurable_pi_apply []
/-- Measurability of `renyiLeftSample`. -/
@[fun_prop] theorem measurable_renyiLeftSample : Measurable renyiLeftSample :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u ++ [false])
/-- Measurability of `renyiRightSample`. -/
@[fun_prop] theorem measurable_renyiRightSample : Measurable renyiRightSample :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u ++ [true])
/-- Measurability of `renyiMirrorSample`. -/
@[fun_prop] theorem measurable_renyiMirrorSample : Measurable renyiMirrorSample :=
  measurable_pi_iff.mpr fun u ↦ measurable_const.sub (measurable_pi_apply (u.map Bool.not))

/-- Under `renyiSampleMeasure`, `renyiRoot` has law `uniformMeasure 0 1`. -/
theorem hasLaw_renyiRoot : HasLaw renyiRoot (uniformMeasure 0 1) renyiSampleMeasure :=
  ⟨measurable_renyiRoot.aemeasurable, renyiSampleMeasure_def ▸ Measure.infinitePi_map_eval _ []⟩
/-- The left subtree shift preserves `renyiSampleMeasure`. -/
theorem measurePreserving_renyiLeftSample :
    MeasurePreserving renyiLeftSample renyiSampleMeasure renyiSampleMeasure :=
  ⟨measurable_renyiLeftSample, renyiSampleMeasure_def ▸ Measure.map_infinitePi_infinitePi_of_inj
    (f := fun u : List Bool ↦ u ++ [false]) fun _ _ h ↦ List.append_inj_left' h rfl⟩
/-- The right subtree shift preserves `renyiSampleMeasure`. -/
theorem measurePreserving_renyiRightSample :
    MeasurePreserving renyiRightSample renyiSampleMeasure renyiSampleMeasure :=
  ⟨measurable_renyiRightSample, renyiSampleMeasure_def ▸ Measure.map_infinitePi_infinitePi_of_inj
    (f := fun u : List Bool ↦ u ++ [true]) fun _ _ h ↦ List.append_inj_left' h rfl⟩

private lemma map_one_sub_uniformMeasure_zero_one :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ 1 - u) = uniformMeasure 0 1 := by
  have h01 : uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; norm_num
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [h01, ← hpre, ← Measure.restrict_map (f := fun u : ℝ ↦ 1 - u) (by fun_prop) measurableSet_Ioo,
    hpre, (volume.measurePreserving_sub_left (1 : ℝ)).map_eq]

/-- The mirror reflection `renyiMirrorSample` preserves `renyiSampleMeasure`. -/
theorem measurePreserving_renyiMirrorSample :
    MeasurePreserving renyiMirrorSample renyiSampleMeasure renyiSampleMeasure := by
  refine ⟨measurable_renyiMirrorSample, ?_⟩
  have hcomp : renyiMirrorSample = (fun (ω : List Bool → ℝ) (u : List Bool) ↦ 1 - ω u) ∘
      (fun (ω : List Bool → ℝ) (u : List Bool) ↦ ω (u.map Bool.not)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), renyiSampleMeasure_def,
    Measure.map_infinitePi_infinitePi_of_inj (Function.Involutive.injective map_not_map_not),
    Measure.infinitePi_map_pi _ (f := fun _ r ↦ 1 - r) (fun _ ↦ by fun_prop)]
  simp_rw [map_one_sub_uniformMeasure_zero_one]

/-- Under `renyiSampleMeasure`, `renyiLeftSample` and `renyiRightSample` are independent. -/
theorem indepFun_renyiLeftSample_renyiRightSample :
    IndepFun renyiLeftSample renyiRightSample renyiSampleMeasure := by
  let S₁ : Set (List Bool) := {w | ∃ u, w = u ++ [false]}
  let S₂ : Set (List Bool) := {w | ∃ u, w = u ++ [true]}
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
    obtain ⟨_, hlast⟩ := List.append_inj' (h₁.symm.trans h₂) rfl; simp at hlast
  rw [renyiSampleMeasure_def]
  exact (indepFun_domRestrict_infinitePi (fun _ : List Bool ↦ uniformMeasure 0 1) hdisj).comp
    (φ := fun (x : S₁ → ℝ) u ↦ x ⟨u ++ [false], ⟨u, rfl⟩⟩)
    (ψ := fun (y : S₂ → ℝ) u ↦ y ⟨u ++ [true], ⟨u, rfl⟩⟩)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Joint pushforward law of `(renyiLeftSample, renyiRightSample)` under `renyiSampleMeasure`. -/
theorem map_renyiLeftSample_renyiRightSample :
    renyiSampleMeasure.map (fun ω ↦ (renyiLeftSample ω, renyiRightSample ω)) =
      renyiSampleMeasure.prod renyiSampleMeasure := by
  rw [indepFun_renyiLeftSample_renyiRightSample.map_prod_eq_prod_map_map
    measurable_renyiLeftSample.aemeasurable measurable_renyiRightSample.aemeasurable,
    measurePreserving_renyiLeftSample.map_eq, measurePreserving_renyiRightSample.map_eq]
/-- Independence of `renyiRoot` and `(renyiLeftSample, renyiRightSample)`. -/
theorem indepFun_renyiRoot_pair :
    IndepFun renyiRoot (fun ω ↦ (renyiLeftSample ω, renyiRightSample ω)) renyiSampleMeasure := by
  let S : Set (List Bool) := {[]}
  let T : Set (List Bool) := {w | w ≠ []}
  rw [renyiSampleMeasure_def]
  exact (indepFun_domRestrict_infinitePi (fun _ : List Bool ↦ uniformMeasure 0 1)
      (disjoint_left.mpr fun _ hwS hwT ↦ hwT hwS : Disjoint S T)).comp
    (φ := fun x : S → ℝ ↦ x ⟨[], rfl⟩)
    (ψ := fun y : T → ℝ ↦
      (fun u ↦ y ⟨u ++ [false], List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil false [])⟩,
       fun u ↦ y ⟨u ++ [true], List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil true [])⟩))
    (measurable_pi_apply _) ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
/-- Joint product law of `(renyiRoot ω, (renyiLeftSample ω, renyiRightSample ω))`. -/
theorem map_renyiRoot_pair :
    renyiSampleMeasure.map (fun ω ↦ (renyiRoot ω, (renyiLeftSample ω, renyiRightSample ω))) =
      (uniformMeasure 0 1).prod (renyiSampleMeasure.prod renyiSampleMeasure) := by
  rw [indepFun_renyiRoot_pair.map_prod_eq_prod_map_map measurable_renyiRoot.aemeasurable
    (measurable_renyiLeftSample.prodMk measurable_renyiRightSample).aemeasurable,
    hasLaw_renyiRoot.map_eq, map_renyiLeftSample_renyiRightSample]

/-! ### 2. Unit Car Intervals, Accessible Locus, `renyiFirstPoint`, and Recursive `renyiFinset` -/

/-- Half-open unit interval `[y, y + 1)` occupied by a unit-length car parked at `y : ℝ`. -/
def carInterval (y : ℝ) : Set ℝ := Set.Ico y (y + 1)
theorem carInterval_def (y : ℝ) : carInterval y = Set.Ico y (y + 1) := (rfl)
@[simp, grind =] theorem mem_carInterval {y x : ℝ} :
    x ∈ carInterval y ↔ y ≤ x ∧ x < y + 1 := Iff.rfl

/-- Disjointness of unit car intervals `[z, z + 1)` and `[y, y + 1)` via `z ≤ y - 1 ∨ y + 1 ≤ z`. -/
theorem disjoint_carInterval_iff {z y : ℝ} :
    Disjoint (carInterval z) (carInterval y) ↔ z ≤ y - 1 ∨ y + 1 ≤ z := by
  rw [disjoint_left]; refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hnot
    exact h (a := max z y) ⟨le_max_left z y, max_lt (by linarith) (by linarith [hnot.1])⟩
      ⟨le_max_right z y, max_lt (by linarith [hnot.2]) (by linarith)⟩
  · rintro (h | h) x ⟨hxz₁, hxz₂⟩ ⟨hxy₁, hxy₂⟩ <;> linarith
/-- Two unit car intervals `[z, z + 1)` and `[y, y + 1)` are disjoint iff `1 ≤ |z - y|`. -/
theorem disjoint_carInterval_iff_one_le_abs_sub {z y : ℝ} :
    Disjoint (carInterval z) (carInterval y) ↔ 1 ≤ |z - y| := by
  rw [disjoint_carInterval_iff, le_abs]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))⟩
/-- Accessible locus in `[a, b - 1]` after parking the first car at `y ∈ [a, b - 1]`. -/
theorem accessibleLocus_eq_union {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    {z ∈ Set.Icc a (b - 1) | Disjoint (carInterval z) (carInterval y)} =
      Set.Icc a (y - 1) ∪ Set.Icc (y + 1) (b - 1) := by
  rcases hy with ⟨hay, hyb⟩; ext z; simp only [mem_Icc, mem_union, disjoint_carInterval_iff]
  exact ⟨fun ⟨⟨haz, hzb⟩, h⟩ ↦ h.elim (fun hzy ↦ Or.inl ⟨haz, hzy⟩) (fun hyz ↦ Or.inr ⟨hyz, hzb⟩),
    fun h ↦ h.elim (fun ⟨haz, hzy⟩ ↦ ⟨⟨haz, by linarith⟩, Or.inl hzy⟩)
      (fun ⟨hyz, hzb⟩ ↦ ⟨⟨by linarith, hzb⟩, Or.inr hyz⟩)⟩

/-- Position `Y₁ ∈ [a, b - 1]` of the first parked car on `[a, b]`. -/
def renyiFirstPoint (a b : ℝ) (ω : List Bool → ℝ) : ℝ :=
  a + (b - 1 - a) * unitClamp (renyiRoot ω)
theorem renyiFirstPoint_def (a b : ℝ) (ω : List Bool → ℝ) :
    renyiFirstPoint a b ω = a + (b - 1 - a) * unitClamp (renyiRoot ω) := (rfl)
/-- Joint measurability of `(a, b, ω) ↦ renyiFirstPoint a b ω`. -/
@[fun_prop] theorem measurable_renyiFirstPoint_uncurry :
    Measurable fun p : ℝ × ℝ × (List Bool → ℝ) ↦ renyiFirstPoint p.1 p.2.1 p.2.2 := by
  simp only [renyiFirstPoint_def]
  exact measurable_fst.add
    (((measurable_fst.comp measurable_snd).sub measurable_const |>.sub measurable_fst).mul
      (measurable_unitClamp.comp (measurable_renyiRoot.comp (measurable_snd.comp measurable_snd))))
/-- Measurability of `renyiFirstPoint a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop] theorem measurable_renyiFirstPoint (a b : ℝ) : Measurable (renyiFirstPoint a b) :=
  measurable_renyiFirstPoint_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
/-- When `1 ≤ b - a`, `renyiFirstPoint a b ω` lies in `[a, b - 1]`. -/
theorem renyiFirstPoint_mem_Icc {a b : ℝ} (hab : 1 ≤ b - a) (ω : List Bool → ℝ) :
    renyiFirstPoint a b ω ∈ Set.Icc a (b - 1) := by
  rcases unitClamp_mem_Icc (renyiRoot ω) with ⟨hu₀, hu₁⟩
  have hlen : 0 ≤ b - 1 - a := by linarith
  rw [renyiFirstPoint_def]; exact ⟨by nlinarith, by nlinarith⟩
/-- Shift equivariance of `renyiFirstPoint` under simultaneous translation of `a` and `b`. -/
theorem renyiFirstPoint_add_const (a b t : ℝ) (ω : List Bool → ℝ) :
    renyiFirstPoint (a + t) (b + t) ω = t + renyiFirstPoint a b ω := by
  simp only [renyiFirstPoint_def]; ring
/-- Mirror reflection equivariance of `renyiFirstPoint`. -/
theorem renyiFirstPoint_mirrorSample (a b : ℝ) (ω : List Bool → ℝ) :
    renyiFirstPoint a b (renyiMirrorSample ω) = a + b - 1 - renyiFirstPoint a b ω := by
  rw [renyiFirstPoint_def, renyiRoot_mirrorSample, unitClamp_one_sub, renyiFirstPoint_def]; ring

/-- For `a + 1 < b`, `renyiFirstPoint a b` has law `uniformMeasure a (b - 1)`. -/
theorem hasLaw_renyiFirstPoint {a b : ℝ} (hab : a + 1 < b) :
    HasLaw (renyiFirstPoint a b) (uniformMeasure a (b - 1)) renyiSampleMeasure := by
  refine ⟨(measurable_renyiFirstPoint a b).aemeasurable, ?_⟩
  have hcomp : renyiFirstPoint a b = (fun u : ℝ ↦ a + (b - 1 - a) * unitClamp u) ∘ renyiRoot := rfl
  have hae : (fun u : ℝ ↦ a + (b - 1 - a) * unitClamp u)
      =ᵐ[uniformMeasure 0 1] (fun u : ℝ ↦ a + (b - 1 - a) * u) :=
    ae_unitClamp_eq_id.mono fun u hu ↦ by dsimp only; rw [hu]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_renyiRoot, hasLaw_renyiRoot.map_eq,
    Measure.map_congr hae, map_uniformMeasure_affine (by linarith)]
/-- Joint law of `(renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω))`. -/
theorem map_renyiFirstPoint_pair {a b : ℝ} (hab : a + 1 < b) :
    renyiSampleMeasure.map
        (fun ω ↦ (renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω))) =
      (uniformMeasure a (b - 1)).prod (renyiSampleMeasure.prod renyiSampleMeasure) := by
  have hind : IndepFun (renyiFirstPoint a b)
      (fun ω ↦ (renyiLeftSample ω, renyiRightSample ω)) renyiSampleMeasure :=
    indepFun_renyiRoot_pair.comp (φ := fun u : ℝ ↦ a + (b - 1 - a) * unitClamp u) (ψ := id)
      (by fun_prop) measurable_id
  rw [hind.map_prod_eq_prod_map_map (measurable_renyiFirstPoint a b).aemeasurable
    (measurable_renyiLeftSample.prodMk measurable_renyiRightSample).aemeasurable,
    (hasLaw_renyiFirstPoint hab).map_eq, map_renyiLeftSample_renyiRightSample]

private lemma floor_lt_floor_of_add_one_le {x z : ℝ} (hx : 0 ≤ x) (hxz : x + 1 ≤ z) :
    Nat.floor x < Nat.floor z := by
  rw [← Nat.add_one_le_iff]; exact Nat.le_floor <| by push_cast; linarith [Nat.floor_le hx]

/-- Finite set `α(a, b)(ω)` of left endpoints of parked unit cars in `[a, b]` generated recursively
along the binary sample tree `ω : List Bool → ℝ`. -/
noncomputable def renyiFinset (a b : ℝ) (ω : List Bool → ℝ) : Finset ℝ :=
  if h : 1 ≤ b - a then
    let y := renyiFirstPoint a b ω
    insert y (renyiFinset a y (renyiLeftSample ω) ∪ renyiFinset (y + 1) b (renyiRightSample ω))
  else ∅
termination_by Nat.floor (b - a)
decreasing_by
  · have hy := renyiFirstPoint_mem_Icc h ω
    exact floor_lt_floor_of_add_one_le (by linarith [hy.1]) (by linarith [hy.2])
  · have hy := renyiFirstPoint_mem_Icc h ω
    exact floor_lt_floor_of_add_one_le (by linarith [hy.2]) (by linarith [hy.1])

theorem renyiFinset_def (a b : ℝ) (ω : List Bool → ℝ) :
    renyiFinset a b ω = if 1 ≤ b - a then
      insert (renyiFirstPoint a b ω) (renyiFinset a (renyiFirstPoint a b ω) (renyiLeftSample ω) ∪
        renyiFinset (renyiFirstPoint a b ω + 1) b (renyiRightSample ω)) else ∅ := by
  rw [renyiFinset]; split_ifs <;> rfl
/-- An interval `[a, b]` of length `< 1` accommodates no unit cars. -/
@[simp] theorem renyiFinset_of_lt {a b : ℝ} (h : b - a < 1) (ω : List Bool → ℝ) :
    renyiFinset a b ω = ∅ := by rw [renyiFinset_def, ite_eq_right (not_le.mpr h)]
/-- Recursive unfolding of `renyiFinset a b ω` when `1 ≤ b - a`. -/
theorem renyiFinset_of_le {a b : ℝ} (h : 1 ≤ b - a) (ω : List Bool → ℝ) :
    renyiFinset a b ω = insert (renyiFirstPoint a b ω)
      (renyiFinset a (renyiFirstPoint a b ω) (renyiLeftSample ω) ∪
        renyiFinset (renyiFirstPoint a b ω + 1) b (renyiRightSample ω)) := by
  rw [renyiFinset_def, ite_eq_left h]

/-- Structural induction principle following the recursive decomposition of `renyiFinset`. -/
theorem renyiFinset_induct {P : ℝ → ℝ → (List Bool → ℝ) → Prop} (a b : ℝ) (ω : List Bool → ℝ)
    (h_lt : ∀ a b ω, b - a < 1 → P a b ω)
    (h_le : ∀ a b ω, 1 ≤ b - a → P a (renyiFirstPoint a b ω) (renyiLeftSample ω) →
      P (renyiFirstPoint a b ω + 1) b (renyiRightSample ω) → P a b ω) : P a b ω := by
  generalize hn : Nat.floor (b - a) = n
  induction n using Nat.strong_induction_on generalizing a b ω with
  | ind n ih =>
    by_cases h : 1 ≤ b - a
    · subst hn; have hy := renyiFirstPoint_mem_Icc h ω
      exact h_le a b ω h
        (ih _ (floor_lt_floor_of_add_one_le (by linarith [hy.1]) (by linarith [hy.2]))
          a (renyiFirstPoint a b ω) (renyiLeftSample ω) rfl)
        (ih _ (floor_lt_floor_of_add_one_le (by linarith [hy.2]) (by linarith [hy.1]))
          (renyiFirstPoint a b ω + 1) b (renyiRightSample ω) rfl)
    · exact h_lt a b ω (lt_of_not_ge h)

/-- On an interval `[a, a + 1]` of unit length, the unique parked car sits at `a`. -/
@[simp] theorem renyiFinset_self_add_one (a : ℝ) (ω : List Bool → ℝ) :
    renyiFinset a (a + 1) ω = {a} := by
  have hy : renyiFirstPoint a (a + 1) ω = a := by simp [renyiFirstPoint_def]
  rw [renyiFinset_of_le (by linarith), hy, renyiFinset_of_lt (by linarith),
    renyiFinset_of_lt (by linarith)]; simp

/-- Every parked left endpoint in `renyiFinset a b ω` belongs to `[a, b - 1]`. -/
theorem renyiFinset_subset_Icc (a b : ℝ) (ω : List Bool → ℝ) :
    (renyiFinset a b ω : Set ℝ) ⊆ Set.Icc a (b - 1) := by
  refine renyiFinset_induct (P := fun a b ω ↦ (renyiFinset a b ω : Set ℝ) ⊆ Set.Icc a (b - 1))
    a b ω (fun a b ω h ↦ by simp [h]) fun a b ω h ihL ihR ↦ ?_
  have hy := renyiFirstPoint_mem_Icc h ω
  rw [renyiFinset_of_le h, Finset.coe_insert, Finset.coe_union]
  rintro x (rfl | hx | hx)
  · exact hy
  · exact ⟨(ihL hx).1, by linarith [(ihL hx).2, hy.2]⟩
  · exact ⟨by linarith [(ihR hx).1, hy.1], (ihR hx).2⟩

/-- Every point of `renyiFinset a y ω₁` is strictly less than `y`. -/
theorem lt_of_mem_renyiFinset_left {a y x : ℝ} {ω₁ : List Bool → ℝ}
    (hx : x ∈ renyiFinset a y ω₁) : x < y := by linarith [(renyiFinset_subset_Icc a y ω₁ hx).2]
/-- Every point of `renyiFinset (y + 1) b ω₂` is strictly greater than `y`. -/
theorem lt_of_mem_renyiFinset_right {y b z : ℝ} {ω₂ : List Bool → ℝ}
    (hz : z ∈ renyiFinset (y + 1) b ω₂) : y < z := by
  linarith [(renyiFinset_subset_Icc (y + 1) b ω₂ hz).1]
/-- `y` never belongs to the left sub-configuration `renyiFinset a y ω₁`. -/
theorem notMem_renyiFinset_left (a y : ℝ) (ω₁ : List Bool → ℝ) : y ∉ renyiFinset a y ω₁ :=
  fun hy ↦ (lt_of_mem_renyiFinset_left hy).false
/-- `y` never belongs to the right sub-configuration `renyiFinset (y + 1) b ω₂`. -/
theorem notMem_renyiFinset_right (y b : ℝ) (ω₂ : List Bool → ℝ) : y ∉ renyiFinset (y + 1) b ω₂ :=
  fun hy ↦ (lt_of_mem_renyiFinset_right hy).false
/-- Disjointness of `renyiFinset a y ω₁` and `renyiFinset (y + 1) b ω₂`. -/
theorem disjoint_renyiFinset_left_right (a b y : ℝ) (ω₁ ω₂ : List Bool → ℝ) :
    Disjoint (renyiFinset a y ω₁) (renyiFinset (y + 1) b ω₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    ((lt_of_mem_renyiFinset_left hx₁).trans (lt_of_mem_renyiFinset_right hx₂)).false

private lemma notMem_union_renyiFinset_left_right (a b y : ℝ) (ω₁ ω₂ : List Bool → ℝ) :
    y ∉ renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂ :=
  Finset.mem_union.not.mpr <| not_or.mpr ⟨notMem_renyiFinset_left a y ω₁,
    notMem_renyiFinset_right y b ω₂⟩
/-- Sum decomposition over `insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂)`. -/
theorem sum_insert_union_renyiFinset {M : Type*} [AddCommMonoid M] (h : ℝ → M) (a b y : ℝ)
    (ω₁ ω₂ : List Bool → ℝ) :
    (∑ x ∈ insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂), h x) =
      h y + (∑ x ∈ renyiFinset a y ω₁, h x) + ∑ x ∈ renyiFinset (y + 1) b ω₂, h x := by
  rw [Finset.sum_insert (notMem_union_renyiFinset_left_right a b y ω₁ ω₂),
    Finset.sum_union (disjoint_renyiFinset_left_right a b y ω₁ ω₂), add_assoc]
/-- Cardinality decomposition of `insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂)`. -/
theorem card_insert_union_renyiFinset (a b y : ℝ) (ω₁ ω₂ : List Bool → ℝ) :
    (insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂)).card =
      (renyiFinset a y ω₁).card + (renyiFinset (y + 1) b ω₂).card + 1 := by
  rw [Finset.card_insert_of_notMem (notMem_union_renyiFinset_left_right a b y ω₁ ω₂),
    Finset.card_union_of_disjoint (disjoint_renyiFinset_left_right a b y ω₁ ω₂)]
/-- Pairwise disjointness of car intervals `[x, x + 1)` across `renyiFinset a b ω`. -/
theorem pairwiseDisjoint_carInterval_renyiFinset (a b : ℝ) (ω : List Bool → ℝ) :
    (renyiFinset a b ω : Set ℝ).PairwiseDisjoint carInterval := by
  refine renyiFinset_induct
    (P := fun a b ω ↦ (renyiFinset a b ω : Set ℝ).PairwiseDisjoint carInterval)
    a b ω (fun a b ω h ↦ by simp [h]) fun a b ω h ihL ihR ↦ ?_
  rw [renyiFinset_of_le h, Finset.coe_insert, Finset.coe_union]
  rintro x₁ (rfl | hx₁ | hx₁) x₂ (rfl | hx₂ | hx₂) hne
  · exact (hne rfl).elim
  · exact disjoint_carInterval_iff.mpr (Or.inr (by linarith [(renyiFinset_subset_Icc a _ _ hx₂).2]))
  · exact disjoint_carInterval_iff.mpr (Or.inl (by linarith [(renyiFinset_subset_Icc _ b _ hx₂).1]))
  · exact disjoint_carInterval_iff.mpr (Or.inl (by linarith [(renyiFinset_subset_Icc a _ _ hx₁).2]))
  · exact ihL hx₁ hx₂ hne
  · exact disjoint_carInterval_iff.mpr (Or.inl (by
      linarith [(renyiFinset_subset_Icc a _ _ hx₁).2, (renyiFinset_subset_Icc _ b _ hx₂).1]))
  · exact disjoint_carInterval_iff.mpr (Or.inr (by linarith [(renyiFinset_subset_Icc _ b _ hx₁).1]))
  · exact disjoint_carInterval_iff.mpr (Or.inr (by
      linarith [(renyiFinset_subset_Icc _ b _ hx₁).1, (renyiFinset_subset_Icc a _ _ hx₂).2]))
  · exact ihR hx₁ hx₂ hne

/-- Distinct left endpoints in `renyiFinset a b ω` are separated by distance at least `1`. -/
theorem one_le_abs_sub_of_mem_renyiFinset {a b x z : ℝ} {ω : List Bool → ℝ}
    (hx : x ∈ renyiFinset a b ω) (hz : z ∈ renyiFinset a b ω) (hxz : x ≠ z) : 1 ≤ |x - z| :=
  disjoint_carInterval_iff_one_le_abs_sub.mp
    (pairwiseDisjoint_carInterval_renyiFinset a b ω hx hz hxz)

/-- Pathwise saturation of `renyiFinset a b ω` against every candidate car at `z ∈ [a, b - 1]`. -/
theorem exists_mem_renyiFinset_not_disjoint_carInterval {a b z : ℝ} (ω : List Bool → ℝ)
    (hz : z ∈ Set.Icc a (b - 1)) :
    ∃ x ∈ renyiFinset a b ω, ¬ Disjoint (carInterval z) (carInterval x) := by
  revert hz
  refine renyiFinset_induct
    (P := fun a b ω ↦ z ∈ Set.Icc a (b - 1) →
      ∃ x ∈ renyiFinset a b ω, ¬ Disjoint (carInterval z) (carInterval x))
    a b ω (fun a b _ h hz ↦ by linarith [hz.1, hz.2])
    fun a b ω h ihL ihR hz ↦ ?_
  rw [renyiFinset_of_le h]
  by_cases hzy : Disjoint (carInterval z) (carInterval (renyiFirstPoint a b ω))
  · rcases (accessibleLocus_eq_union (renyiFirstPoint_mem_Icc h ω)).subset ⟨hz, hzy⟩ with hzL | hzR
    · obtain ⟨x, hx, hzx⟩ := ihL hzL
      exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_union_left _ hx), hzx⟩
    · obtain ⟨x, hx, hzx⟩ := ihR hzR
      exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_union_right _ hx), hzx⟩
  · exact ⟨renyiFirstPoint a b ω, Finset.mem_insert_self _ _, hzy⟩

/-- The total number of parked cars in `[a, b]` never exceeds `⌊b - a⌋₊`. -/
theorem card_renyiFinset_le_floor (a b : ℝ) (ω : List Bool → ℝ) :
    (renyiFinset a b ω).card ≤ Nat.floor (b - a) := by
  refine renyiFinset_induct (P := fun a b ω ↦ (renyiFinset a b ω).card ≤ Nat.floor (b - a))
    a b ω (fun a b ω h ↦ by simp [h]) fun a b ω h ihL ihR ↦ ?_
  have hy := renyiFirstPoint_mem_Icc h ω
  have hfloor_sum : Nat.floor (renyiFirstPoint a b ω - a) +
      Nat.floor (b - (renyiFirstPoint a b ω + 1)) + 1 ≤ Nat.floor (b - a) := Nat.le_floor <| by
    push_cast; linarith [Nat.floor_le (by linarith [hy.1] : 0 ≤ renyiFirstPoint a b ω - a),
      Nat.floor_le (by linarith [hy.2] : 0 ≤ b - (renyiFirstPoint a b ω + 1))]
  rw [renyiFinset_of_le h, card_insert_union_renyiFinset]
  exact (Nat.add_le_add_right (Nat.add_le_add ihL ihR) 1).trans hfloor_sum

/-! ### 3. Measurability of Additive Observables and `renyiPointConfig` -/

section AdditiveMeasurability
variable {M : Type*} [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]

private noncomputable def truncatedRenyiSum (h : ℝ → M) (n : ℕ)
    (p : ℝ × ℝ × (List Bool → ℝ)) : M :=
  if p.2.1 - p.1 < (n : ℝ) then ∑ x ∈ renyiFinset p.1 p.2.1 p.2.2, h x else 0

private lemma measurable_truncatedRenyiSum {h : ℝ → M} (hh : Measurable h) (n : ℕ) :
    Measurable (truncatedRenyiSum h n) := by
  induction n with
  | zero =>
    have heq : truncatedRenyiSum h 0 = fun _ ↦ (0 : M) := funext fun p ↦ by
      dsimp only [truncatedRenyiSum]; split_ifs with hp
      · rw [renyiFinset_of_lt (by norm_num at hp; linarith), Finset.sum_empty]
      · rfl
    rw [heq]; exact measurable_const
  | succ n ih =>
    have hlen : Measurable fun p : ℝ × ℝ × (List Bool → ℝ) ↦ p.2.1 - p.1 :=
      (measurable_fst.comp measurable_snd).sub measurable_fst
    have hset := (measurableSet_lt hlen (measurable_const (a := ((n + 1 : ℕ) : ℝ)))).inter
      (measurableSet_le (measurable_const (a := (1 : ℝ))) hlen)
    have heq : truncatedRenyiSum h (n + 1) = fun p : ℝ × ℝ × (List Bool → ℝ) ↦
        if p.2.1 - p.1 < ((n + 1 : ℕ) : ℝ) ∧ 1 ≤ p.2.1 - p.1 then
          h (renyiFirstPoint p.1 p.2.1 p.2.2) +
            truncatedRenyiSum h n (p.1, renyiFirstPoint p.1 p.2.1 p.2.2, renyiLeftSample p.2.2) +
            truncatedRenyiSum h n
              (renyiFirstPoint p.1 p.2.1 p.2.2 + 1, p.2.1, renyiRightSample p.2.2)
        else 0 := funext fun p ↦ by
      dsimp only [truncatedRenyiSum]
      by_cases hlt : p.2.1 - p.1 < ((n + 1 : ℕ) : ℝ)
      · by_cases hle : 1 ≤ p.2.1 - p.1
        · have hy := renyiFirstPoint_mem_Icc hle p.2.2
          rw [ite_eq_left hlt, ite_eq_left ⟨hlt, hle⟩,
            ite_eq_left (by push_cast at hlt; linarith [hy.2]),
            ite_eq_left (by push_cast at hlt; linarith [hy.1]),
            renyiFinset_of_le hle, sum_insert_union_renyiFinset]
        · rw [ite_eq_left hlt, ite_eq_right (fun hc ↦ hle hc.2),
            renyiFinset_of_lt (lt_of_not_ge hle), Finset.sum_empty]
      · rw [ite_eq_right hlt, ite_eq_right (fun hc ↦ hlt hc.1)]
    rw [heq]; exact Measurable.ite hset (((hh.comp measurable_renyiFirstPoint_uncurry).add
      (ih.comp (measurable_fst.prodMk (measurable_renyiFirstPoint_uncurry.prodMk
        (measurable_renyiLeftSample.comp (measurable_snd.comp measurable_snd)))))).add
      (ih.comp ((measurable_renyiFirstPoint_uncurry.add measurable_const).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_renyiRightSample.comp (measurable_snd.comp measurable_snd))))))
      measurable_const
/-- Joint measurability of `(a, b, ω) ↦ ∑ x ∈ renyiFinset a b ω, h x`. -/
theorem measurable_sum_renyiFinset_uncurry {h : ℝ → M} (hh : Measurable h) :
    Measurable fun p : ℝ × ℝ × (List Bool → ℝ) ↦ ∑ x ∈ renyiFinset p.1 p.2.1 p.2.2, h x := by
  intro E hE
  have hpre : (fun p : ℝ × ℝ × (List Bool → ℝ) ↦ ∑ x ∈ renyiFinset p.1 p.2.1 p.2.2, h x) ⁻¹' E =
      ⋃ n : ℕ, {p : ℝ × ℝ × (List Bool → ℝ) | p.2.1 - p.1 < (n : ℝ)} ∩
        truncatedRenyiSum h n ⁻¹' E := by
    ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, truncatedRenyiSum]
    exact ⟨fun hp ↦ let ⟨n, hn⟩ := exists_nat_gt (p.2.1 - p.1); ⟨n, hn, by rwa [ite_eq_left hn]⟩,
      fun ⟨n, hn, hp⟩ ↦ by rwa [ite_eq_left hn] at hp⟩
  rw [hpre]; exact MeasurableSet.iUnion fun n ↦
    (measurableSet_lt ((measurable_fst.comp measurable_snd).sub measurable_fst)
      measurable_const).inter (measurable_truncatedRenyiSum hh n hE)
/-- Measurability of `ω ↦ ∑ x ∈ renyiFinset a b ω, h x` for fixed endpoints `a, b : ℝ`. -/
theorem measurable_sum_renyiFinset {h : ℝ → M} (hh : Measurable h) (a b : ℝ) :
    Measurable fun ω : List Bool → ℝ ↦ ∑ x ∈ renyiFinset a b ω, h x :=
  (measurable_sum_renyiFinset_uncurry hh).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
/-- Joint measurability of `(y, ω₁, ω₂) ↦ ∑ x ∈ insert y (renyiFinset a y ω₁ ∪ ...), h x`. -/
theorem measurable_sum_insert_union_renyiFinset {h : ℝ → M} (hh : Measurable h) (a b : ℝ) :
    Measurable fun p : ℝ × (List Bool → ℝ) × (List Bool → ℝ) ↦
      ∑ x ∈ insert p.1 (renyiFinset a p.1 p.2.1 ∪ renyiFinset (p.1 + 1) b p.2.2), h x := by
  simp_rw [sum_insert_union_renyiFinset]
  exact ((hh.comp measurable_fst).add ((measurable_sum_renyiFinset_uncurry hh).comp
      (measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))).add
    ((measurable_sum_renyiFinset_uncurry hh).comp ((measurable_fst.add measurable_const).prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd))))

end AdditiveMeasurability

/-- Underlying random subset `α(a, b)(ω) ⊆ ℝ` of parked car left endpoints on `[a, b]`. -/
noncomputable def renyiSet (a b : ℝ) (ω : List Bool → ℝ) : Set ℝ := (renyiFinset a b ω : Set ℝ)
theorem renyiSet_def (a b : ℝ) (ω : List Bool → ℝ) :
    renyiSet a b ω = (renyiFinset a b ω : Set ℝ) := (rfl)
@[simp, grind =] theorem mem_renyiSet {a b x : ℝ} {ω : List Bool → ℝ} :
    x ∈ renyiSet a b ω ↔ x ∈ renyiFinset a b ω := Finset.mem_coe
/-- Canonical locally finite point configuration on `ℝ` associated with `renyiFinset a b ω`. -/
noncomputable def renyiPointConfig (a b : ℝ) (ω : List Bool → ℝ) : PointConfig ℝ :=
  PointConfig.ofFinset (renyiFinset a b ω)
theorem renyiPointConfig_def (a b : ℝ) (ω : List Bool → ℝ) :
    renyiPointConfig a b ω = PointConfig.ofFinset (renyiFinset a b ω) := (rfl)
@[simp, grind =] theorem pts_renyiPointConfig (a b : ℝ) (ω : List Bool → ℝ) :
    (renyiPointConfig a b ω).pts = renyiSet a b ω := by
  rw [renyiPointConfig_def, PointConfig.pts_ofFinset, renyiSet_def]
/-- Random total car count `K(a, b)(ω) = (renyiFinset a b ω).card` on `[a, b]`. -/
noncomputable def renyiCount (a b : ℝ) (ω : List Bool → ℝ) : ℕ := (renyiFinset a b ω).card
theorem renyiCount_def (a b : ℝ) (ω : List Bool → ℝ) :
    renyiCount a b ω = (renyiFinset a b ω).card := (rfl)
@[simp] theorem renyiCount_of_lt {a b : ℝ} (h : b - a < 1) (ω : List Bool → ℝ) :
    renyiCount a b ω = 0 := by rw [renyiCount_def, renyiFinset_of_lt h, Finset.card_empty]
@[simp] theorem renyiCount_self_add_one (a : ℝ) (ω : List Bool → ℝ) :
    renyiCount a (a + 1) ω = 1 := by
  rw [renyiCount_def, renyiFinset_self_add_one, Finset.card_singleton]
/-- Upper bound `renyiCount a b ω ≤ ⌊b - a⌋₊`. -/
theorem renyiCount_le_floor (a b : ℝ) (ω : List Bool → ℝ) :
    renyiCount a b ω ≤ Nat.floor (b - a) := card_renyiFinset_le_floor a b ω

private lemma ncard_coe_finset_inter_eq_sum (s : Finset ℝ) (Λ : Set ℝ) :
    ((s : Set ℝ) ∩ Λ).ncard = ∑ x ∈ s, Λ.indicator (1 : ℝ → ℕ) x := by
  classical
  rw [show (s : Set ℝ) ∩ Λ = ↑(s.filter (· ∈ Λ)) by ext x; simp, ncard_coe_finset,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ Λ <;> simp [hx]

/-- Joint measurability of `(a, b, ω) ↦ renyiPointConfig a b ω`. -/
@[fun_prop] theorem measurable_renyiPointConfig_uncurry :
    Measurable fun p : ℝ × ℝ × (List Bool → ℝ) ↦ renyiPointConfig p.1 p.2.1 p.2.2 := by
  rw [measurable_pointConfig_iff]; intro Λ _ hΛm
  have heq : (fun p : ℝ × ℝ × (List Bool → ℝ) ↦ ((renyiPointConfig p.1 p.2.1 p.2.2).pts ∩ Λ).ncard)
      = fun p ↦ ∑ x ∈ renyiFinset p.1 p.2.1 p.2.2, Λ.indicator (1 : ℝ → ℕ) x :=
    funext fun p ↦ by rw [pts_renyiPointConfig, renyiSet_def, ncard_coe_finset_inter_eq_sum]
  rw [heq]; exact measurable_sum_renyiFinset_uncurry (measurable_const.indicator hΛm)
/-- Measurability of `renyiPointConfig a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop] theorem measurable_renyiPointConfig (a b : ℝ) : Measurable (renyiPointConfig a b) :=
  measurable_renyiPointConfig_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
/-- Joint measurability of `(a, b, ω) ↦ renyiCount a b ω`. -/
@[fun_prop] theorem measurable_renyiCount_uncurry :
    Measurable fun p : ℝ × ℝ × (List Bool → ℝ) ↦ renyiCount p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × (List Bool → ℝ) ↦ renyiCount p.1 p.2.1 p.2.2) =
      fun p ↦ ∑ _x ∈ renyiFinset p.1 p.2.1 p.2.2, (1 : ℕ) :=
    funext fun p ↦ by rw [renyiCount_def, Finset.card_eq_sum_ones]
  rw [heq]; exact measurable_sum_renyiFinset_uncurry measurable_const
/-- Measurability of `renyiCount a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop] theorem measurable_renyiCount (a b : ℝ) : Measurable (renyiCount a b) :=
  measurable_renyiCount_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-! ### 4. Translation Invariance, Mirror Symmetry, Splitting, Disintegration, and `N(a, b)` -/

/-- Translational invariance of `renyiFinset`: shifting `[a, b]` by `t` shifts all cars by `t`. -/
theorem renyiFinset_add_const (a b t : ℝ) (ω : List Bool → ℝ) :
    renyiFinset (a + t) (b + t) ω =
      (renyiFinset a b ω).map ⟨fun y ↦ t + y, add_right_injective t⟩ := by
  refine renyiFinset_induct (P := fun a b ω ↦ renyiFinset (a + t) (b + t) ω =
    (renyiFinset a b ω).map ⟨fun y ↦ t + y, add_right_injective t⟩) a b ω
    (fun a b ω h ↦ ?_) fun a b ω h ihL ihR ↦ ?_
  · rw [renyiFinset_of_lt (by linarith), renyiFinset_of_lt h, Finset.map_empty]
  · set y := renyiFirstPoint a b ω
    rw [renyiFinset_of_le (by linarith), renyiFinset_of_le h, renyiFirstPoint_add_const,
      show t + y = y + t from add_comm t y, show (y + t) + 1 = (y + 1) + t by ring,
      ihL, ihR, Finset.map_insert, Finset.map_union]
    congr 1; exact add_comm y t

/-- Translational invariance `α(a + t, b + t) = t + α(a, b)` of `renyiSet`. -/
theorem renyiSet_add_const (a b t : ℝ) (ω : List Bool → ℝ) :
    renyiSet (a + t) (b + t) ω = (fun y ↦ t + y) '' renyiSet a b ω := by
  rw [renyiSet_def, renyiSet_def, renyiFinset_add_const, Finset.coe_map]; rfl
/-- Translational equivariance of `renyiPointConfig` with `PointConfig.shift (-t)`. -/
theorem renyiPointConfig_add_const (a b t : ℝ) (ω : List Bool → ℝ) :
    renyiPointConfig (a + t) (b + t) ω = (renyiPointConfig a b ω).shift (-t) := by
  ext x; rw [pts_renyiPointConfig, PointConfig.mem_pts_shift, pts_renyiPointConfig,
    renyiSet_add_const, mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx, add_comm] using hy, fun hx ↦ ⟨x + -t, hx, by ring⟩⟩
/-- Translational invariance of the car count `K(a + t, b + t) = K(a, b)`. -/
theorem renyiCount_add_const (a b t : ℝ) (ω : List Bool → ℝ) :
    renyiCount (a + t) (b + t) ω = renyiCount a b ω := by
  rw [renyiCount_def, renyiCount_def, renyiFinset_add_const, Finset.card_map]
/-- Reduction of `K(a, a + x)` to `K(0, x)` for all `a, x : ℝ`. -/
theorem renyiCount_add_right (a x : ℝ) (ω : List Bool → ℝ) :
    renyiCount a (a + x) ω = renyiCount 0 x ω := by
  simpa [add_comm] using renyiCount_add_const 0 x a ω

/-- Mirror symmetry of `renyiFinset` under `renyiMirrorSample` via `y ↦ a + b - 1 - y`. -/
theorem renyiFinset_mirrorSample (a b : ℝ) (ω : List Bool → ℝ) :
    renyiFinset a b (renyiMirrorSample ω) =
      (renyiFinset a b ω).map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩ := by
  refine renyiFinset_induct (P := fun a b ω ↦ renyiFinset a b (renyiMirrorSample ω) =
    (renyiFinset a b ω).map ⟨fun y ↦ a + b - 1 - y, sub_right_injective⟩) a b ω
    (fun a b ω h ↦ by simp [h]) fun a b ω h ihL ihR ↦ ?_
  set y := renyiFirstPoint a b ω
  have hL := renyiFinset_add_const (y + 1) b (a - y - 1) (renyiMirrorSample (renyiRightSample ω))
  rw [show (y + 1) + (a - y - 1) = a by ring, show b + (a - y - 1) = a + b - 1 - y by ring,
    ihR, Finset.map_map] at hL
  have hR := renyiFinset_add_const a y (b - y) (renyiMirrorSample (renyiLeftSample ω))
  rw [show a + (b - y) = a + b - 1 - y + 1 by ring, show y + (b - y) = b by ring,
    ihL, Finset.map_map] at hR
  rw [renyiFinset_of_le h, renyiFinset_of_le h, renyiFirstPoint_mirrorSample,
    renyiLeftSample_mirrorSample, renyiRightSample_mirrorSample, hL, hR, Finset.union_comm,
    Finset.map_insert, Finset.map_union]
  congr 2 <;> (congr 1; ext z; simp only [Embedding.trans_apply, Embedding.coeFn_mk]; ring)

/-- Root-conditioned sample tree replacing `ω []` by the coordinate realizing `Y₁ = y`. -/
noncomputable def renyiConditionRoot (a b y : ℝ) (ω : List Bool → ℝ) : List Bool → ℝ :=
  Function.update ω [] (if b - 1 = a then 0 else (y - a) / (b - 1 - a))
theorem renyiConditionRoot_def (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiConditionRoot a b y ω =
      Function.update ω [] (if b - 1 = a then 0 else (y - a) / (b - 1 - a)) := (rfl)
@[simp] theorem renyiRoot_conditionRoot (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiRoot (renyiConditionRoot a b y ω) = if b - 1 = a then 0 else (y - a) / (b - 1 - a) := by
  simp [renyiRoot_def, renyiConditionRoot_def]
@[simp] theorem renyiLeftSample_conditionRoot (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiLeftSample (renyiConditionRoot a b y ω) = renyiLeftSample ω := by
  ext u; simp [renyiConditionRoot_def]
@[simp] theorem renyiRightSample_conditionRoot (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiRightSample (renyiConditionRoot a b y ω) = renyiRightSample ω := by
  ext u; simp [renyiConditionRoot_def]
/-- Conditional finite configuration `α(a, b ∣ Y₁ = y)(ω)` fixing the first car at `y`. -/
noncomputable def renyiFinsetCond (a b y : ℝ) (ω : List Bool → ℝ) : Finset ℝ :=
  renyiFinset a b (renyiConditionRoot a b y ω)
theorem renyiFinsetCond_def (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiFinsetCond a b y ω = renyiFinset a b (renyiConditionRoot a b y ω) := (rfl)
/-- Conditional parked-car subset `α(a, b ∣ Y₁ = y)(ω) ⊆ ℝ`. -/
noncomputable def renyiSetCond (a b y : ℝ) (ω : List Bool → ℝ) : Set ℝ :=
  (renyiFinsetCond a b y ω : Set ℝ)
theorem renyiSetCond_def (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiSetCond a b y ω = (renyiFinsetCond a b y ω : Set ℝ) := (rfl)
/-- Conditional locally finite configuration on `ℝ` given `Y₁ = y`. -/
noncomputable def renyiPointConfigCond (a b y : ℝ) (ω : List Bool → ℝ) : PointConfig ℝ :=
  PointConfig.ofFinset (renyiFinsetCond a b y ω)
theorem renyiPointConfigCond_def (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiPointConfigCond a b y ω = PointConfig.ofFinset (renyiFinsetCond a b y ω) := (rfl)
/-- Conditional car count `K(a, b ∣ Y₁ = y)(ω)` given `Y₁ = y`. -/
noncomputable def renyiCountCond (a b y : ℝ) (ω : List Bool → ℝ) : ℕ :=
  (renyiFinsetCond a b y ω).card
theorem renyiCountCond_def (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiCountCond a b y ω = (renyiFinsetCond a b y ω).card := (rfl)

/-- Conditioning the root at `y ∈ [a, b - 1]` places `renyiFirstPoint` at `y`. -/
theorem renyiFirstPoint_conditionRoot {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    (ω : List Bool → ℝ) : renyiFirstPoint a b (renyiConditionRoot a b y ω) = y := by
  rcases hy with ⟨hay, hyb⟩; rw [renyiFirstPoint_def, renyiRoot_conditionRoot]
  by_cases hba : b - 1 = a
  · rw [ite_eq_left hba, unitClamp_zero, mul_zero, add_zero]; linarith
  · have hpos : 0 < b - 1 - a := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr hba))
    rw [ite_eq_right hba, unitClamp_of_mem_Icc ⟨div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith)⟩, mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
/-- Splitting identity for `renyiFinsetCond a b y ω` when `y ∈ [a, b - 1]`. -/
theorem renyiFinsetCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : List Bool → ℝ) :
    renyiFinsetCond a b y ω = insert y
      (renyiFinset a y (renyiLeftSample ω) ∪ renyiFinset (y + 1) b (renyiRightSample ω)) := by
  rw [renyiFinsetCond_def, renyiFinset_of_le (by linarith [hy.1, hy.2]),
    renyiFirstPoint_conditionRoot hy, renyiLeftSample_conditionRoot, renyiRightSample_conditionRoot]
/-- Set-level splitting `α(a, b ∣ Y₁ = y) = {y} ∪ α(a, y) ∪ α(y + 1, b)` for `y ∈ [a, b - 1]`. -/
theorem renyiSetCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : List Bool → ℝ) :
    renyiSetCond a b y ω =
      {y} ∪ renyiSet a y (renyiLeftSample ω) ∪ renyiSet (y + 1) b (renyiRightSample ω) := by
  rw [renyiSetCond_def, renyiFinsetCond_splitting hy, Finset.coe_insert, Finset.coe_union,
    ← singleton_union, ← union_assoc, renyiSet_def, renyiSet_def]
/-- Count splitting `K(a, b ∣ Y₁ = y) = K(a, y) + K(y + 1, b) + 1` for `y ∈ [a, b - 1]`. -/
theorem renyiCountCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : List Bool → ℝ) :
    renyiCountCond a b y ω =
      renyiCount a y (renyiLeftSample ω) + renyiCount (y + 1) b (renyiRightSample ω) + 1 := by
  rw [renyiCountCond_def, renyiFinsetCond_splitting hy, card_insert_union_renyiFinset,
    renyiCount_def, renyiCount_def]
/-- Independence of the left and right split point configurations on `[a, y]` and `[y + 1, b]`. -/
theorem indepFun_renyiPointConfig_left_right (a b y : ℝ) :
    IndepFun (fun ω ↦ renyiPointConfig a y (renyiLeftSample ω))
      (fun ω ↦ renyiPointConfig (y + 1) b (renyiRightSample ω)) renyiSampleMeasure :=
  indepFun_renyiLeftSample_renyiRightSample.comp
    (measurable_renyiPointConfig a y) (measurable_renyiPointConfig (y + 1) b)
/-- Law of the left split configuration `ω ↦ renyiPointConfig a y (renyiLeftSample ω)`. -/
theorem hasLaw_renyiPointConfig_left (a y : ℝ) :
    HasLaw (fun ω ↦ renyiPointConfig a y (renyiLeftSample ω))
      (renyiSampleMeasure.map (renyiPointConfig a y)) renyiSampleMeasure :=
  ⟨((measurable_renyiPointConfig a y).comp measurable_renyiLeftSample).aemeasurable, by
    change Measure.map (renyiPointConfig a y ∘ renyiLeftSample) renyiSampleMeasure = _
    rw [← Measure.map_map (measurable_renyiPointConfig a y) measurable_renyiLeftSample,
      measurePreserving_renyiLeftSample.map_eq]⟩
/-- Law of the right split configuration `ω ↦ renyiPointConfig (y + 1) b (renyiRightSample ω)`. -/
theorem hasLaw_renyiPointConfig_right (y b : ℝ) :
    HasLaw (fun ω ↦ renyiPointConfig (y + 1) b (renyiRightSample ω))
      (renyiSampleMeasure.map (renyiPointConfig (y + 1) b)) renyiSampleMeasure :=
  ⟨((measurable_renyiPointConfig (y + 1) b).comp measurable_renyiRightSample).aemeasurable, by
    change Measure.map (renyiPointConfig (y + 1) b ∘ renyiRightSample) renyiSampleMeasure = _
    rw [← Measure.map_map (measurable_renyiPointConfig (y + 1) b) measurable_renyiRightSample,
      measurePreserving_renyiRightSample.map_eq]⟩

section Disintegration
variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def splitObs (Φ : Finset ℝ → E) (a b : ℝ)
    (p : ℝ × (List Bool → ℝ) × (List Bool → ℝ)) : E :=
  Φ (insert p.1 (renyiFinset a p.1 p.2.1 ∪ renyiFinset (p.1 + 1) b p.2.2))

/-- Bochner integrability of `ω ↦ Φ (renyiFinset a b ω)` when `1 ≤ b - a`. -/
theorem integrable_renyiFinset {Φ : Finset ℝ → E} {a b C : ℝ} (hab : 1 ≤ b - a)
    (hΦ_meas : StronglyMeasurable fun p : ℝ × (List Bool → ℝ) × (List Bool → ℝ) ↦
      Φ (insert p.1 (renyiFinset a p.1 p.2.1 ∪ renyiFinset (p.1 + 1) b p.2.2)))
    (hΦ_bdd : ∀ y ∈ Set.Icc a (b - 1), ∀ ω₁ ω₂ : List Bool → ℝ,
      ‖Φ (insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂))‖ ≤ C) :
    Integrable (fun ω ↦ Φ (renyiFinset a b ω)) renyiSampleMeasure := by
  have heq : (fun ω ↦ Φ (renyiFinset a b ω)) = splitObs Φ a b ∘
      fun ω ↦ (renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω)) :=
    funext fun ω ↦ by simp [splitObs, Function.comp_apply, renyiFinset_of_le hab]
  rw [heq]; exact Integrable.of_bound
    (hΦ_meas.comp_measurable ((measurable_renyiFirstPoint a b).prodMk
      (measurable_renyiLeftSample.prodMk measurable_renyiRightSample))).aestronglyMeasurable C
    (.of_forall fun ω ↦ hΦ_bdd _ (renyiFirstPoint_mem_Icc hab ω) _ _)
/-- Bochner integrability of `ω ↦ Φ (renyiFinsetCond a b y ω)` for `y ∈ [a, b - 1]`. -/
theorem integrable_renyiFinsetCond {Φ : Finset ℝ → E} {a b y C : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    (hΦ_meas : StronglyMeasurable fun p : ℝ × (List Bool → ℝ) × (List Bool → ℝ) ↦
      Φ (insert p.1 (renyiFinset a p.1 p.2.1 ∪ renyiFinset (p.1 + 1) b p.2.2)))
    (hΦ_bdd : ∀ ω₁ ω₂ : List Bool → ℝ,
      ‖Φ (insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂))‖ ≤ C) :
    Integrable (fun ω ↦ Φ (renyiFinsetCond a b y ω)) renyiSampleMeasure := by
  have heq : (fun ω ↦ Φ (renyiFinsetCond a b y ω)) =
      splitObs Φ a b ∘ fun ω ↦ (y, (renyiLeftSample ω, renyiRightSample ω)) :=
    funext fun ω ↦ by simp [splitObs, Function.comp_apply, renyiFinsetCond_splitting hy]
  rw [heq]; exact Integrable.of_bound
    (hΦ_meas.comp_measurable (measurable_const.prodMk
      (measurable_renyiLeftSample.prodMk measurable_renyiRightSample))).aestronglyMeasurable C
    (.of_forall fun ω ↦ hΦ_bdd _ _)

private lemma integrable_splitObs {Φ : Finset ℝ → E} {a b C : ℝ} (hab : a + 1 < b)
    (hΦ_meas : StronglyMeasurable (splitObs Φ a b))
    (hΦ_bdd : ∀ y ∈ Set.Icc a (b - 1), ∀ ω₁ ω₂, ‖splitObs Φ a b (y, ω₁, ω₂)‖ ≤ C) :
    Integrable (splitObs Φ a b)
      ((uniformMeasure a (b - 1)).prod (renyiSampleMeasure.prod renyiSampleMeasure)) := by
  have := isProbabilityMeasure_uniformMeasure (by linarith : a < b - 1)
  exact Integrable.of_bound hΦ_meas.aestronglyMeasurable C
    (((Measure.quasiMeasurePreserving_fst (μ := uniformMeasure a (b - 1))
      (ν := renyiSampleMeasure.prod renyiSampleMeasure)).ae ae_mem_Ioc_uniformMeasure).mono
      fun p hp ↦ hΦ_bdd p.1 (Ioc_subset_Icc_self hp) p.2.1 p.2.2)

variable [NormedSpace ℝ E]

private lemma ae_integral_splitObs_eq_renyiFinsetCond {Φ : Finset ℝ → E} {a b : ℝ}
    (hΦ_meas : StronglyMeasurable (splitObs Φ a b)) :
    (fun y : ℝ ↦ ∫ q, splitObs Φ a b (y, q) ∂(renyiSampleMeasure.prod renyiSampleMeasure))
      =ᵐ[uniformMeasure a (b - 1)]
      fun y : ℝ ↦ ∫ ω, Φ (renyiFinsetCond a b y ω) ∂renyiSampleMeasure := by
  filter_upwards [ae_mem_Ioc_uniformMeasure] with y hy
  have hmeas_y : StronglyMeasurable fun q ↦ splitObs Φ a b (y, q) :=
    hΦ_meas.comp_measurable (measurable_const.prodMk measurable_id)
  rw [← map_renyiLeftSample_renyiRightSample,
    integral_map (measurable_renyiLeftSample.prodMk measurable_renyiRightSample).aemeasurable
      hmeas_y.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only [splitObs]; rw [renyiFinsetCond_splitting (Ioc_subset_Icc_self hy)])
/-- Interval integrability on `a..(b - 1)` of `y ↦ ∫ ω, Φ (renyiFinsetCond a b y ω)`. -/
theorem intervalIntegrable_integral_renyiFinsetCond {Φ : Finset ℝ → E} {a b C : ℝ}
    (hab : a + 1 < b)
    (hΦ_meas : StronglyMeasurable fun p : ℝ × (List Bool → ℝ) × (List Bool → ℝ) ↦
      Φ (insert p.1 (renyiFinset a p.1 p.2.1 ∪ renyiFinset (p.1 + 1) b p.2.2)))
    (hΦ_bdd : ∀ y ∈ Set.Icc a (b - 1), ∀ ω₁ ω₂ : List Bool → ℝ,
      ‖Φ (insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂))‖ ≤ C) :
    IntervalIntegrable (fun y ↦ ∫ ω, Φ (renyiFinsetCond a b y ω) ∂renyiSampleMeasure)
      volume a (b - 1) := by
  have hint := (integrable_splitObs hab hΦ_meas hΦ_bdd).integral_prod_left.congr
    (ae_integral_splitObs_eq_renyiFinsetCond hΦ_meas)
  rw [uniformMeasure_eq_smul, integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne')] at hint
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hint
/-- Disintegration of `∫ ω, Φ (renyiFinset a b ω)` with respect to `Y₁ ∈ [a, b - 1]`. -/
theorem integral_renyiFinset_eq_intervalIntegral {Φ : Finset ℝ → E} {a b C : ℝ}
    (hab : a + 1 < b)
    (hΦ_meas : StronglyMeasurable fun p : ℝ × (List Bool → ℝ) × (List Bool → ℝ) ↦
      Φ (insert p.1 (renyiFinset a p.1 p.2.1 ∪ renyiFinset (p.1 + 1) b p.2.2)))
    (hΦ_bdd : ∀ y ∈ Set.Icc a (b - 1), ∀ ω₁ ω₂ : List Bool → ℝ,
      ‖Φ (insert y (renyiFinset a y ω₁ ∪ renyiFinset (y + 1) b ω₂))‖ ≤ C) :
    ∫ ω, Φ (renyiFinset a b ω) ∂renyiSampleMeasure =
      (1 / (b - 1 - a)) • ∫ y in a..(b - 1),
        ∫ ω, Φ (renyiFinsetCond a b y ω) ∂renyiSampleMeasure := by
  have hp : Measurable fun ω ↦ (renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω)) :=
    (measurable_renyiFirstPoint a b).prodMk
      (measurable_renyiLeftSample.prodMk measurable_renyiRightSample)
  have heq : (fun ω ↦ Φ (renyiFinset a b ω)) =
      fun ω ↦ splitObs Φ a b (renyiFirstPoint a b ω, (renyiLeftSample ω, renyiRightSample ω)) :=
    funext fun ω ↦ by simp [splitObs, renyiFinset_of_le (by linarith : 1 ≤ b - a)]
  have hmap := map_renyiFirstPoint_pair hab
  rw [heq, ← integral_map hp.aemeasurable (hmap ▸ hΦ_meas.aestronglyMeasurable), hmap,
    integral_prod _ (integrable_splitObs hab hΦ_meas hΦ_bdd),
    integral_congr_ae (ae_integral_splitObs_eq_renyiFinsetCond hΦ_meas),
    integral_uniformMeasure (by linarith : a ≤ b - 1), one_div]

end Disintegration

/-- Random counting measure `N(a, b)(ω) = ∑_{y ∈ α(a, b)(ω)} δ_y` on `[a, b]`. -/
noncomputable def renyiMeasure (a b : ℝ) (ω : List Bool → ℝ) : Measure ℝ :=
  ∑ y ∈ renyiFinset a b ω, Measure.dirac y
theorem renyiMeasure_def (a b : ℝ) (ω : List Bool → ℝ) :
    renyiMeasure a b ω = ∑ y ∈ renyiFinset a b ω, Measure.dirac y := (rfl)
/-- Conditional counting measure `N(a, b ∣ Y₁ = y)(ω)` given `Y₁ = y`. -/
noncomputable def renyiMeasureCond (a b y : ℝ) (ω : List Bool → ℝ) : Measure ℝ :=
  renyiMeasure a b (renyiConditionRoot a b y ω)
theorem renyiMeasureCond_def (a b y : ℝ) (ω : List Bool → ℝ) :
    renyiMeasureCond a b y ω = renyiMeasure a b (renyiConditionRoot a b y ω) := (rfl)

private lemma finset_sum_dirac_apply (s : Finset ℝ) (M : Set ℝ) :
    (∑ y ∈ s, Measure.dirac y) M = (((s : Set ℝ) ∩ M).ncard : ℝ≥0∞) := by
  have hsum : (∑ y ∈ s, Measure.dirac y) M = ∑ y ∈ s, Measure.dirac y M := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert y s hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, add_apply, ih]
  rw [hsum, ncard_coe_finset_inter_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.dirac_apply]; by_cases hy : y ∈ M <;> simp [hy]
/-- Identification of `renyiMeasure a b ω` with `(renyiPointConfig a b ω).toMeasure`. -/
theorem renyiMeasure_eq_toMeasure (a b : ℝ) (ω : List Bool → ℝ) :
    renyiMeasure a b ω = (renyiPointConfig a b ω).toMeasure := by
  ext A hA; rw [renyiMeasure_def, finset_sum_dirac_apply, PointConfig.toMeasure_apply _ hA,
    pts_renyiPointConfig, renyiSet_def,
    ← ((renyiFinset a b ω).finite_toSet.inter_of_left A).cast_ncard_eq, ENat.toENNReal_coe]
/-- Joint Giry measurability of `(a, b, ω) ↦ renyiMeasure a b ω`. -/
@[fun_prop] theorem measurable_renyiMeasure_uncurry :
    Measurable fun p : ℝ × ℝ × (List Bool → ℝ) ↦ renyiMeasure p.1 p.2.1 p.2.2 := by
  simp_rw [renyiMeasure_eq_toMeasure]
  exact PointConfig.measurable_toMeasure.comp measurable_renyiPointConfig_uncurry
/-- Giry measurability of `renyiMeasure a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop] theorem measurable_renyiMeasure (a b : ℝ) : Measurable (renyiMeasure a b) :=
  measurable_renyiMeasure_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
/-- Evaluation of `renyiMeasure a b ω` on any subset `M ⊆ ℝ` equals `|α(a, b)(ω) ∩ M|` in `ℝ≥0∞`. -/
@[simp, grind =] theorem renyiMeasure_apply (a b : ℝ) (ω : List Bool → ℝ) (M : Set ℝ) :
    renyiMeasure a b ω M = ((renyiSet a b ω ∩ M).ncard : ℝ≥0∞) := by
  rw [renyiMeasure_def, renyiSet_def, finset_sum_dirac_apply]
/-- Real-valued evaluation `(renyiMeasure a b ω).real M = |α(a, b)(ω) ∩ M|` for any `M ⊆ ℝ`. -/
@[simp, grind =] theorem renyiMeasure_real_apply (a b : ℝ) (ω : List Bool → ℝ) (M : Set ℝ) :
    (renyiMeasure a b ω).real M = ((renyiSet a b ω ∩ M).ncard : ℝ) := by
  rw [measureReal_def, renyiMeasure_apply, ENNReal.toReal_natCast]
/-- Topological support of `renyiMeasure a b ω` equals `renyiSet a b ω`. -/
@[simp, grind =] theorem support_renyiMeasure (a b : ℝ) (ω : List Bool → ℝ) :
    (renyiMeasure a b ω).support = renyiSet a b ω := by
  rw [renyiMeasure_def, renyiSet_def]
  induction renyiFinset a b ω using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Measure.support_add, Measure.support_dirac, closure_singleton, ih,
      Finset.coe_insert, singleton_union]
/-- Evaluating `renyiMeasure a b ω` on `[a, b]` recovers `K(a, b)(ω)` in `ℝ≥0∞`. -/
theorem renyiMeasure_Icc_eq_renyiCount (a b : ℝ) (ω : List Bool → ℝ) :
    renyiMeasure a b ω (Set.Icc a b) = (renyiCount a b ω : ℝ≥0∞) := by
  have hsub : renyiSet a b ω ⊆ Icc a b :=
    (renyiFinset_subset_Icc a b ω).trans fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  rw [renyiMeasure_apply, inter_eq_left.mpr hsub, renyiSet_def, ncard_coe_finset, renyiCount_def]
/-- Real-valued evaluation `(renyiMeasure a b ω).real [a, b] = K(a, b)(ω)`. -/
theorem renyiMeasure_real_Icc_eq_renyiCount (a b : ℝ) (ω : List Bool → ℝ) :
    (renyiMeasure a b ω).real (Set.Icc a b) = (renyiCount a b ω : ℝ) := by
  rw [measureReal_def, renyiMeasure_Icc_eq_renyiCount, ENNReal.toReal_natCast]
/-- Splitting identity `N(a, b ∣ Y₁ = y) = δ_y + N(a, y) + N(y + 1, b)` for `y ∈ [a, b - 1]`. -/
theorem renyiMeasureCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    (ω : List Bool → ℝ) :
    renyiMeasureCond a b y ω =
      Measure.dirac y + renyiMeasure a y (renyiLeftSample ω) +
        renyiMeasure (y + 1) b (renyiRightSample ω) := by
  rw [renyiMeasureCond_def, renyiMeasure_def, ← renyiFinsetCond_def, renyiFinsetCond_splitting hy,
    Finset.sum_insert (notMem_union_renyiFinset_left_right a b y _ _),
    Finset.sum_union (disjoint_renyiFinset_left_right a b y _ _),
    ← renyiMeasure_def, ← renyiMeasure_def, add_assoc]

end Papers.arxiv_2301_12115
