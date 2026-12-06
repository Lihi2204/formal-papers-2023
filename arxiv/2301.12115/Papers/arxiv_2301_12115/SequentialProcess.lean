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

public import Papers.arxiv_2301_12115.SequentialGap
public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sequential Rényi Parking Process on an Interval

Constructs the sequential uniform-over-available-subset Rényi car-parking point process on `[a, b]`
over the canonical i.i.d. sample space `(ℕ → ℝ, renyiSampleMeasure)` with `Uniform(0, 1]`
coordinates, proves its packing invariants, fuel independence, zero-total-length determinism,
Lemma 1 (translational invariance), joint measurability `(a, b, ω) ↦ renyiPointConfig a b ω`, and
`PointConfig` functional measurability (`pointConfigCount`, `pointConfigSum`).

## Main declarations

- `Papers.arxiv_2301_12115.renyiSampleMeasure`, `Papers.arxiv_2301_12115.renyiRoot`,
  `Papers.arxiv_2301_12115.renyiTail`, `Papers.arxiv_2301_12115.renyiMirrorSample`,
  `Papers.arxiv_2301_12115.measurePreserving_renyiMirrorSample`,
  `Papers.arxiv_2301_12115.map_renyiRoot_tail`.
- `Papers.arxiv_2301_12115.renyiRun`, `Papers.arxiv_2301_12115.renyiFinset`,
  `Papers.arxiv_2301_12115.renyiFirstPoint`, `Papers.arxiv_2301_12115.hasLaw_renyiFirstPoint`,
  `Papers.arxiv_2301_12115.renyiFinset_subset_Icc`,
  `Papers.arxiv_2301_12115.pairwiseDisjoint_carInterval_renyiFinset`,
  `Papers.arxiv_2301_12115.exists_mem_renyiFinset_not_disjoint_carInterval`,
  `Papers.arxiv_2301_12115.card_renyiFinset_le_floor`,
  `Papers.arxiv_2301_12115.renyiRun_of_zero_totalLength`.
- `Papers.arxiv_2301_12115.renyiSet`, `Papers.arxiv_2301_12115.renyiPointConfig`,
  `Papers.arxiv_2301_12115.renyiCount`, `Papers.arxiv_2301_12115.renyiFinset_add_const`,
  `Papers.arxiv_2301_12115.renyiPointConfig_add_const`,
  `Papers.arxiv_2301_12115.renyiCount_add_const`, `Papers.arxiv_2301_12115.renyiCount_add_right`.
- `Papers.arxiv_2301_12115.measurable_sum_renyiFinset_uncurry`,
  `Papers.arxiv_2301_12115.measurable_renyiPointConfig_uncurry`,
  `Papers.arxiv_2301_12115.measurable_renyiCount_uncurry`,
  `Papers.arxiv_2301_12115.pointConfigCount`, `Papers.arxiv_2301_12115.pointConfigSum`,
  `Papers.arxiv_2301_12115.measurable_pointConfigSum`.
-/

public section

namespace Papers.arxiv_2301_12115

open Bornology Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Canonical Sequential Sample Space `ℕ → ℝ` and Mirror Symmetry -/

/-- Canonical sample probability measure on sequences `ℕ → ℝ` with independent `Uniform(0, 1]`
coordinates at each step. -/
noncomputable def renyiSampleMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
theorem renyiSampleMeasure_def :
    renyiSampleMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1 := (rfl)

/-- `renyiSampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRenyiSampleMeasure : IsProbabilityMeasure renyiSampleMeasure := by
  rw [renyiSampleMeasure_def]; infer_instance

/-- Initial step coordinate `ω 0` of a sequential sample `ω : ℕ → ℝ`. -/
def renyiRoot (ω : ℕ → ℝ) : ℝ := ω 0
theorem renyiRoot_def (ω : ℕ → ℝ) : renyiRoot ω = ω 0 := (rfl)

/-- Tail shift `n ↦ ω (n + 1)` on `ℕ → ℝ`. -/
def renyiTail (ω : ℕ → ℝ) : ℕ → ℝ := fun n ↦ ω (n + 1)
theorem renyiTail_def (ω : ℕ → ℝ) : renyiTail ω = fun n ↦ ω (n + 1) := (rfl)
@[simp, grind =] theorem renyiTail_apply (ω : ℕ → ℝ) (n : ℕ) : renyiTail ω n = ω (n + 1) := (rfl)

/-- Mirror reflection `n ↦ 1 - ω n` reflecting each uniform coordinate across `1 / 2`. -/
def renyiMirrorSample (ω : ℕ → ℝ) : ℕ → ℝ := fun n ↦ 1 - ω n
theorem renyiMirrorSample_def (ω : ℕ → ℝ) : renyiMirrorSample ω = fun n ↦ 1 - ω n := (rfl)
@[simp, grind =] theorem renyiMirrorSample_apply (ω : ℕ → ℝ) (n : ℕ) :
    renyiMirrorSample ω n = 1 - ω n := (rfl)

@[simp] theorem renyiMirrorSample_mirrorSample (ω : ℕ → ℝ) :
    renyiMirrorSample (renyiMirrorSample ω) = ω := by
  ext n; rw [renyiMirrorSample_apply, renyiMirrorSample_apply]; ring
@[simp] theorem renyiRoot_mirrorSample (ω : ℕ → ℝ) :
    renyiRoot (renyiMirrorSample ω) = 1 - renyiRoot ω := (rfl)
@[simp] theorem renyiTail_mirrorSample (ω : ℕ → ℝ) :
    renyiTail (renyiMirrorSample ω) = renyiMirrorSample (renyiTail ω) := by ext n; simp

/-- Measurability of `renyiRoot`. -/
@[fun_prop] theorem measurable_renyiRoot : Measurable renyiRoot := measurable_pi_apply 0
/-- Measurability of `renyiTail`. -/
@[fun_prop] theorem measurable_renyiTail : Measurable renyiTail :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
/-- Measurability of `renyiMirrorSample`. -/
@[fun_prop] theorem measurable_renyiMirrorSample : Measurable renyiMirrorSample :=
  measurable_pi_iff.mpr fun n ↦ measurable_const.sub (measurable_pi_apply n)

/-- Under `renyiSampleMeasure`, `renyiRoot` has law `uniformMeasure 0 1`. -/
theorem hasLaw_renyiRoot : HasLaw renyiRoot (uniformMeasure 0 1) renyiSampleMeasure :=
  ⟨measurable_renyiRoot.aemeasurable, renyiSampleMeasure_def ▸ Measure.infinitePi_map_eval _ 0⟩

/-- The tail shift preserves `renyiSampleMeasure`. -/
theorem measurePreserving_renyiTail :
    MeasurePreserving renyiTail renyiSampleMeasure renyiSampleMeasure :=
  ⟨measurable_renyiTail, renyiSampleMeasure_def ▸ Measure.map_infinitePi_infinitePi_of_inj
    (f := fun n : ℕ ↦ n + 1) Nat.succ_injective⟩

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
  have hmir : renyiMirrorSample = fun ω n ↦ 1 - ω n :=
    funext fun ω ↦ funext (renyiMirrorSample_apply ω)
  rw [renyiSampleMeasure_def, hmir,
    Measure.infinitePi_map_pi _ (f := fun _ r ↦ 1 - r) (fun _ ↦ by fun_prop)]
  simp_rw [map_one_sub_uniformMeasure_zero_one]

/-- Independence of `renyiRoot` and `renyiTail` under `renyiSampleMeasure`. -/
theorem indepFun_renyiRoot_tail : IndepFun renyiRoot renyiTail renyiSampleMeasure := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {n | n ≠ 0}
  rw [renyiSampleMeasure_def]
  exact (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
      (disjoint_left.mpr fun _ hnS hnT ↦ hnT hnS : Disjoint S T)).comp
    (φ := fun x : S → ℝ ↦ x ⟨0, rfl⟩)
    (ψ := fun y : T → ℝ ↦ fun n ↦ y ⟨n + 1, Nat.succ_ne_zero n⟩)
    (measurable_pi_apply _) (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Joint product law of `(renyiRoot ω, renyiTail ω)`. -/
theorem map_renyiRoot_tail :
    renyiSampleMeasure.map (fun ω ↦ (renyiRoot ω, renyiTail ω)) =
      (uniformMeasure 0 1).prod renyiSampleMeasure := by
  rw [indepFun_renyiRoot_tail.map_prod_eq_prod_map_map measurable_renyiRoot.aemeasurable
    measurable_renyiTail.aemeasurable, hasLaw_renyiRoot.map_eq, measurePreserving_renyiTail.map_eq]

/-! ### 2. Sequential Parking Process `renyiRun`, Packing Invariants, and Fuel Saturation -/

/-- Bounded-step sequential Rényi parking simulation on `[a, b]` starting from configuration `S`,
drawing each next car uniformly over `availableLocus a b S` using `ω 0` and recursing on
`renyiTail ω`. -/
noncomputable def renyiRun (a b : ℝ) : ℕ → Finset ℝ → (ℕ → ℝ) → Finset ℝ
  | 0, S, _ => S
  | fuel + 1, S, ω =>
    match nextPoint a b S (ω 0) with
    | none => S
    | some y => renyiRun a b fuel (insert y S) (renyiTail ω)

theorem renyiRun_zero (a b : ℝ) (S : Finset ℝ) (ω : ℕ → ℝ) : renyiRun a b 0 S ω = S := by rfl
theorem renyiRun_succ (a b : ℝ) (fuel : ℕ) (S : Finset ℝ) (ω : ℕ → ℝ) :
    renyiRun a b (fuel + 1) S ω =
      match nextPoint a b S (ω 0) with
      | none => S
      | some y => renyiRun a b fuel (insert y S) (renyiTail ω) := by rfl

/-- Finite configuration `α(a, b)(ω) ⊂ [a, b - 1]` of unit-length cars generated by sequentially
parking uniformly over the remaining available subset of `[a, b]` until saturation. -/
noncomputable def renyiFinset (a b : ℝ) (ω : ℕ → ℝ) : Finset ℝ :=
  renyiRun a b (Nat.floor (b - a) + 1) ∅ ω

theorem renyiFinset_def (a b : ℝ) (ω : ℕ → ℝ) :
    renyiFinset a b ω = renyiRun a b (Nat.floor (b - a) + 1) ∅ ω := (rfl)

/-- First parked car position `Y₁(a, b)(ω)` (returning `0` when `b - a < 1`). -/
noncomputable def renyiFirstPoint (a b : ℝ) (ω : ℕ → ℝ) : ℝ :=
  (nextPoint a b ∅ (ω 0)).getD 0

theorem renyiFirstPoint_def (a b : ℝ) (ω : ℕ → ℝ) :
    renyiFirstPoint a b ω = (nextPoint a b ∅ (ω 0)).getD 0 := (rfl)

@[fun_prop] theorem measurable_renyiFirstPoint (a b : ℝ) : Measurable (renyiFirstPoint a b) := by
  by_cases h : 1 ≤ b - a
  · have heq : renyiFirstPoint a b = fun ω ↦ a + (b - 1 - a) * unitClamp (ω 0) := by
      ext ω; rw [renyiFirstPoint_def, nextPoint_empty h, Option.getD_some]
    rw [heq]; fun_prop
  · have heq : renyiFirstPoint a b = fun _ ↦ 0 := by
      ext ω
      rw [renyiFirstPoint_def, nextPoint_eq_on_gapIntervals, gapIntervals_of_lt (not_le.mp h)]
      simp [firstLeOpt_def]
    rw [heq]; fun_prop

/-- Under `renyiSampleMeasure`, `Y₁(a, b)` is distributed uniformly on `[a, b - 1]` when
`a + 1 < b`. -/
theorem hasLaw_renyiFirstPoint {a b : ℝ} (hab : a + 1 < b) :
    HasLaw (renyiFirstPoint a b) (uniformMeasure a (b - 1)) renyiSampleMeasure := by
  refine ⟨(measurable_renyiFirstPoint a b).aemeasurable, ?_⟩
  have hle : 1 ≤ b - a := by linarith
  have heq : renyiFirstPoint a b =
      (fun u : ℝ ↦ a + (b - 1 - a) * unitClamp u) ∘ renyiRoot := by
    ext ω; rw [Function.comp_apply, renyiFirstPoint_def, nextPoint_empty hle,
      Option.getD_some, renyiRoot_def]
  have hmeas : Measurable (fun u : ℝ ↦ a + (b - 1 - a) * unitClamp u) := by fun_prop
  rw [heq, ← Measure.map_map hmeas measurable_renyiRoot, hasLaw_renyiRoot.map_eq]
  have hae : (fun u ↦ a + (b - 1 - a) * unitClamp u) =ᵐ[uniformMeasure 0 1]
      fun u ↦ a + (b - 1 - a) * u :=
    ae_unitClamp_eq_id.mono fun u hu ↦ by simp [hu]
  rw [Measure.map_congr hae, map_uniformMeasure_affine (by linarith : a < b - 1)]

theorem isValidCarSet_renyiRun {a b : ℝ} :
    ∀ (fuel : ℕ) {S : Finset ℝ} (ω : ℕ → ℝ),
      IsValidCarSet a b S → IsValidCarSet a b (renyiRun a b fuel S ω)
  | 0, _, _, hS => hS
  | fuel + 1, S, ω, hS => by
    rw [renyiRun_succ]
    cases hy : nextPoint a b S (ω 0) with
    | none => exact hS
    | some y =>
      exact isValidCarSet_renyiRun fuel (renyiTail ω)
        (isValidCarSet_insert hS (nextPoint_mem_availableLocus hS hy))

theorem subset_renyiRun {a b : ℝ} :
    ∀ (fuel : ℕ) (S : Finset ℝ) (ω : ℕ → ℝ), S ⊆ renyiRun a b fuel S ω
  | 0, _, _ => Finset.Subset.rfl
  | fuel + 1, S, ω => by
    rw [renyiRun_succ]
    cases nextPoint a b S (ω 0) with
    | none => exact Finset.Subset.rfl
    | some y =>
      exact (Finset.subset_insert y S).trans (subset_renyiRun fuel (insert y S) (renyiTail ω))

theorem renyiRun_of_availableLocus_empty {a b : ℝ} :
    ∀ (fuel : ℕ) {S : Finset ℝ} (ω : ℕ → ℝ),
      IsValidCarSet a b S → availableLocus a b S = ∅ → renyiRun a b fuel S ω = S
  | 0, _, _, _, _ => rfl
  | fuel + 1, S, ω, hS, hempty => by
    rw [renyiRun_succ, (nextPoint_eq_none_iff hS (ω 0)).mpr hempty]

theorem availableLocus_renyiRun_eq_empty {a b : ℝ} :
    ∀ (fuel : ℕ) {S : Finset ℝ} (ω : ℕ → ℝ),
      IsValidCarSet a b S → Nat.floor (b - a) + 1 ≤ S.card + fuel →
      availableLocus a b (renyiRun a b fuel S ω) = ∅
  | 0, S, _, hS, hfuel => by
    exfalso; have := card_le_floor_of_isValidCarSet hS; omega
  | fuel + 1, S, ω, hS, hfuel => by
    rw [renyiRun_succ]
    cases hy : nextPoint a b S (ω 0) with
    | none => exact (nextPoint_eq_none_iff hS (ω 0)).mp hy
    | some y =>
      have hy_avail := nextPoint_mem_availableLocus hS hy
      have hy_notMem : y ∉ S := fun hyS ↦ by
        have hdisj := (mem_availableLocus.mp hy_avail).2 y hyS
        rcases disjoint_carInterval_iff.mp hdisj with h1 | h2 <;> linarith
      have hcard : (insert y S).card = S.card + 1 := Finset.card_insert_of_notMem hy_notMem
      exact availableLocus_renyiRun_eq_empty fuel (renyiTail ω)
        (isValidCarSet_insert hS hy_avail) (by omega)

theorem renyiRun_fuel_indep {a b : ℝ} :
    ∀ (fuel₁ fuel₂ : ℕ) {S : Finset ℝ} (ω : ℕ → ℝ),
      IsValidCarSet a b S →
      Nat.floor (b - a) + 1 ≤ S.card + fuel₁ →
      Nat.floor (b - a) + 1 ≤ S.card + fuel₂ →
      renyiRun a b fuel₁ S ω = renyiRun a b fuel₂ S ω
  | 0, _, S, _, hS, h1, _ => by
    exfalso; have := card_le_floor_of_isValidCarSet hS; omega
  | _, 0, S, _, hS, _, h2 => by
    exfalso; have := card_le_floor_of_isValidCarSet hS; omega
  | fuel₁ + 1, fuel₂ + 1, S, ω, hS, h1, h2 => by
    rw [renyiRun_succ, renyiRun_succ]
    cases hy : nextPoint a b S (ω 0) with
    | none => rfl
    | some y =>
      have hy_avail := nextPoint_mem_availableLocus hS hy
      have hy_notMem : y ∉ S := fun hyS ↦ by
        have hdisj := (mem_availableLocus.mp hy_avail).2 y hyS
        rcases disjoint_carInterval_iff.mp hdisj with h1 | h2 <;> linarith
      have hcard : (insert y S).card = S.card + 1 := Finset.card_insert_of_notMem hy_notMem
      exact renyiRun_fuel_indep fuel₁ fuel₂ (renyiTail ω)
        (isValidCarSet_insert hS hy_avail) (by omega) (by omega)

/-- Validity of the generated configuration `renyiFinset a b ω`. -/
theorem isValidCarSet_renyiFinset (a b : ℝ) (ω : ℕ → ℝ) :
    IsValidCarSet a b (renyiFinset a b ω) :=
  isValidCarSet_renyiRun _ ω (isValidCarSet_empty a b)

/-- Every parked car in `renyiFinset a b ω` lies in `[a, b - 1]`. -/
theorem renyiFinset_subset_Icc (a b : ℝ) (ω : ℕ → ℝ) :
    (renyiFinset a b ω : Set ℝ) ⊆ Set.Icc a (b - 1) :=
  ((isValidCarSet_def a b _).mp (isValidCarSet_renyiFinset a b ω)).1

/-- Unit car intervals `[y, y + 1)` for `y ∈ renyiFinset a b ω` are pairwise disjoint. -/
theorem pairwiseDisjoint_carInterval_renyiFinset (a b : ℝ) (ω : ℕ → ℝ) :
    (renyiFinset a b ω : Set ℝ).PairwiseDisjoint carInterval :=
  ((isValidCarSet_def a b _).mp (isValidCarSet_renyiFinset a b ω)).2

/-- At termination, no available location remains in `[a, b - 1]`. -/
theorem availableLocus_renyiFinset_eq_empty (a b : ℝ) (ω : ℕ → ℝ) :
    availableLocus a b (renyiFinset a b ω) = ∅ :=
  availableLocus_renyiRun_eq_empty _ ω (isValidCarSet_empty a b) (by simp)

/-- Maximality (saturation) of `renyiFinset a b ω`: every `z ∈ [a, b - 1]` overlaps at least
one parked car interval `[y, y + 1)` for `y ∈ renyiFinset a b ω`. -/
theorem exists_mem_renyiFinset_not_disjoint_carInterval {a b z : ℝ} (hz : z ∈ Set.Icc a (b - 1))
    (ω : ℕ → ℝ) : ∃ y ∈ renyiFinset a b ω, ¬ Disjoint (carInterval z) (carInterval y) := by
  by_contra! hdisj
  have hz_avail : z ∈ availableLocus a b (renyiFinset a b ω) :=
    mem_availableLocus.mpr ⟨hz, hdisj⟩
  rw [availableLocus_renyiFinset_eq_empty] at hz_avail
  exact hz_avail

/-- Upper bound `renyiFinset a b ω |>.card ≤ ⌊b - a⌋₊`. -/
theorem card_renyiFinset_le_floor (a b : ℝ) (ω : ℕ → ℝ) :
    (renyiFinset a b ω).card ≤ Nat.floor (b - a) :=
  card_le_floor_of_isValidCarSet (isValidCarSet_renyiFinset a b ω)

@[simp]
theorem renyiFinset_of_lt {a b : ℝ} (h : b - a < 1) (ω : ℕ → ℝ) : renyiFinset a b ω = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  have := renyiFinset_subset_Icc a b ω hy
  linarith [this.1, this.2]

@[simp]
theorem renyiFinset_self_add_one (a : ℝ) (ω : ℕ → ℝ) : renyiFinset a (a + 1) ω = {a} := by
  have hsub : (renyiFinset a (a + 1) ω : Set ℝ) ⊆ {a} := fun y hy ↦ by
    have hy' := renyiFinset_subset_Icc a (a + 1) ω hy
    simp only [Set.mem_Icc, add_sub_cancel_right] at hy'
    exact le_antisymm hy'.2 hy'.1
  obtain ⟨y, hy, _⟩ := exists_mem_renyiFinset_not_disjoint_carInterval
    ⟨le_rfl, show a ≤ a + 1 - 1 by linarith⟩ ω
  have hya : y = a := hsub hy
  subst hya
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hsub hz))
  · rw [Finset.mem_singleton] at hz; subst hz; exact hy

private lemma pairwise_symm_or {α : Type*} {r : α → α → Prop} {l : List α}
    (hl : l.Pairwise r) : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → r a b ∨ r b a := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hl.1 b hb')
    · exact Or.inr (hl.1 a ha')
    · exact ih hl.2 a ha' b hb' hne

private lemma availableLocus_zero_totalLength_subset {a b : ℝ} {S S' : Finset ℝ}
    (hS : IsValidCarSet a b S) (hL0 : totalLength (gapIntervals a b S) = 0)
    (hSS' : S ⊆ S') (hsub : (S' : Set ℝ) ⊆ (S : Set ℝ) ∪ availableLocus a b S) :
    availableLocus a b S' = availableLocus a b S \ (S' : Set ℝ) := by
  have hpair := gapIntervals_pairwise_add_two_le hS
  have heq_end : ∀ p ∈ gapIntervals a b S, p.1 = p.2 := by
    suffices ∀ (I : List (ℝ × ℝ)), (∀ p ∈ I, p.1 ≤ p.2) → totalLength I = 0 →
        ∀ p ∈ I, p.1 = p.2 from
      this (gapIntervals a b S) (fun _ hp ↦ mem_gapIntervals_le hp) hL0
    intro I hle hI0 p hp
    induction I with
    | nil => simp at hp
    | cons q rest ih =>
      simp only [totalLength_cons] at hI0
      have hq0 : max 0 (q.2 - q.1) = 0 :=
        le_antisymm (by linarith [totalLength_nonneg rest]) (le_max_left 0 _)
      have hrest0 : totalLength rest = 0 :=
        le_antisymm (by linarith [le_max_left 0 (q.2 - q.1)]) (totalLength_nonneg rest)
      rcases List.mem_cons.mp hp with rfl | hmem
      · have := hle p List.mem_cons_self
        have : p.2 - p.1 ≤ 0 := by linarith [le_max_right (0 : ℝ) (p.2 - p.1)]
        linarith
      · exact ih (fun r hr ↦ hle r (List.mem_cons_of_mem _ hr)) hrest0 hmem
  have hsep_avail : ∀ z₁ ∈ availableLocus a b S, ∀ z₂ ∈ availableLocus a b S, z₁ ≠ z₂ →
      Disjoint (carInterval z₁) (carInterval z₂) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [mem_availableLocus_iff_exists_mem_gapIntervals hS] at hz₁ hz₂
    rcases hz₁ with ⟨p₁, hp₁, hz₁_mem⟩
    rcases hz₂ with ⟨p₂, hp₂, hz₂_mem⟩
    have hp₁_eq : z₁ = p₁.1 := by linarith [heq_end p₁ hp₁, hz₁_mem.1, hz₁_mem.2]
    have hp₂_eq : z₂ = p₂.1 := by linarith [heq_end p₂ hp₂, hz₂_mem.1, hz₂_mem.2]
    have hpne : p₁ ≠ p₂ := fun heq ↦ hne (by rw [hp₁_eq, hp₂_eq, heq])
    rcases pairwise_symm_or hpair p₁ hp₁ p₂ hp₂ hpne with h12 | h21
    · exact disjoint_carInterval_iff.mpr (Or.inl (by linarith [heq_end p₁ hp₁]))
    · exact disjoint_carInterval_iff.mpr (Or.inr (by linarith [heq_end p₂ hp₂]))
  ext z
  simp only [mem_availableLocus, Set.mem_sdiff, Finset.mem_coe]
  refine ⟨fun ⟨hz_Icc, hdisj⟩ ↦ ⟨⟨hz_Icc, fun x hxS ↦ hdisj x (hSS' hxS)⟩, fun hzS' ↦ ?_⟩,
    fun ⟨⟨hz_Icc, hdisjS⟩, hz_nmem⟩ ↦ ⟨hz_Icc, fun x hxS' ↦ ?_⟩⟩
  · have hdisj' := hdisj z hzS'
    rcases disjoint_carInterval_iff.mp hdisj' with h1 | h2 <;> linarith
  · have hx_or : x ∈ (S : Set ℝ) ∪ availableLocus a b S := hsub hxS'
    rcases hx_or with hxS | hx_avail
    · exact hdisjS x hxS
    · exact hsep_avail z (mem_availableLocus.mpr ⟨hz_Icc, hdisjS⟩) x hx_avail
        (fun heq ↦ hz_nmem (heq ▸ hxS'))

/-- When `availableLocus a b S` has zero Lebesgue measure (`totalLength = 0`), the sequential
process deterministically adds all remaining isolated points `availableLocus a b S` regardless of
`ω`. -/
theorem renyiRun_of_zero_totalLength {a b : ℝ} :
    ∀ (fuel : ℕ) {S : Finset ℝ} (ω : ℕ → ℝ),
      IsValidCarSet a b S → totalLength (gapIntervals a b S) = 0 →
      Nat.floor (b - a) + 1 ≤ S.card + fuel →
      (renyiRun a b fuel S ω : Set ℝ) = (S : Set ℝ) ∪ availableLocus a b S
  | 0, S, _, hS, _, hfuel => by
    exfalso; have := card_le_floor_of_isValidCarSet hS; omega
  | fuel + 1, S, ω, hS, hL0, hfuel => by
    have hrun_sub : ∀ (k : ℕ) {S' : Finset ℝ} (ω' : ℕ → ℝ),
        IsValidCarSet a b S' → S ⊆ S' → (S' : Set ℝ) ⊆ (S : Set ℝ) ∪ availableLocus a b S →
        (renyiRun a b k S' ω' : Set ℝ) ⊆ (S : Set ℝ) ∪ availableLocus a b S := by
      intro k
      induction k with
      | zero => intro S' _ _ _ hsub; exact hsub
      | succ k ih =>
        intro S' ω' hS' hSS' hsub'
        rw [renyiRun_succ]
        cases hy : nextPoint a b S' (ω' 0) with
        | none => exact hsub'
        | some y =>
          have hy_avail' := nextPoint_mem_availableLocus hS' hy
          rw [availableLocus_zero_totalLength_subset hS hL0 hSS' hsub'] at hy_avail'
          have hsub_ins :
              ((insert y S' : Finset ℝ) : Set ℝ) ⊆ (S : Set ℝ) ∪ availableLocus a b S := by
            rw [Finset.coe_insert]
            exact Set.insert_subset (Or.inr hy_avail'.1) hsub'
          exact ih (renyiTail ω') (isValidCarSet_insert hS' (by
            rw [availableLocus_zero_totalLength_subset hS hL0 hSS' hsub']; exact hy_avail'))
            (hSS'.trans (Finset.subset_insert y S')) hsub_ins
    apply Set.Subset.antisymm
    · exact hrun_sub (fuel + 1) ω hS Finset.Subset.rfl Set.subset_union_left
    · refine Set.union_subset (Finset.coe_subset.mpr (subset_renyiRun (fuel + 1) S ω)) ?_
      intro z hz_avail
      by_contra hz_nmem
      have hfin_avail := availableLocus_renyiRun_eq_empty (fuel + 1) ω hS hfuel
      have hmem_fin : z ∈ availableLocus a b (renyiRun a b (fuel + 1) S ω) := by
        rw [availableLocus_zero_totalLength_subset hS hL0 (subset_renyiRun (fuel + 1) S ω)
          (hrun_sub (fuel + 1) ω hS Finset.Subset.rfl Set.subset_union_left)]
        exact ⟨hz_avail, hz_nmem⟩
      rw [hfin_avail] at hmem_fin
      exact hmem_fin

/-! ### 3. Lemma 1 (Translational Invariance) and Derived Point-Process Carriers -/

theorem renyiRun_add_const (a b t : ℝ) :
    ∀ (fuel : ℕ) (S : Finset ℝ) (ω : ℕ → ℝ),
      renyiRun (a + t) (b + t) fuel (S.map ⟨fun y ↦ t + y, add_right_injective t⟩) ω =
        (renyiRun a b fuel S ω).map ⟨fun y ↦ t + y, add_right_injective t⟩
  | 0, _, _ => rfl
  | fuel + 1, S, ω => by
    rw [renyiRun_succ, renyiRun_succ, nextPoint_add_const]
    cases hy : nextPoint a b S (ω 0) with
    | none => rfl
    | some y =>
      simp only [Option.map_some]
      have hins :
          insert (t + y) (S.map ⟨fun z ↦ t + z, add_right_injective t⟩) =
            (insert y S).map ⟨fun z ↦ t + z, add_right_injective t⟩ := by
        rw [Finset.map_insert]; rfl
      rw [hins, renyiRun_add_const a b t fuel (insert y S) (renyiTail ω)]

/-- **Lemma 1 (Translational Invariance, Section 2.1 lines 114–116)**:
`α(a + t, b + t) = t + α(a, b)` for all `t : ℝ`. -/
theorem renyiFinset_add_const (a b t : ℝ) (ω : ℕ → ℝ) :
    renyiFinset (a + t) (b + t) ω =
      (renyiFinset a b ω).map ⟨fun y ↦ t + y, add_right_injective t⟩ := by
  rw [renyiFinset_def, renyiFinset_def, show (b + t) - (a + t) = b - a by ring]
  simpa using renyiRun_add_const a b t (Nat.floor (b - a) + 1) ∅ ω

/-- Underlying `Set ℝ` of the Rényi parking configuration `α(a, b)(ω)`. -/
noncomputable def renyiSet (a b : ℝ) (ω : ℕ → ℝ) : Set ℝ := (renyiFinset a b ω : Set ℝ)
theorem renyiSet_def (a b : ℝ) (ω : ℕ → ℝ) : renyiSet a b ω = (renyiFinset a b ω : Set ℝ) := (rfl)

/-- Translational invariance of `renyiSet`: `α(a + t, b + t) = (t + ·) '' α(a, b)`. -/
theorem renyiSet_add_const (a b t : ℝ) (ω : ℕ → ℝ) :
    renyiSet (a + t) (b + t) ω = (fun y ↦ t + y) '' renyiSet a b ω := by
  rw [renyiSet_def, renyiSet_def, renyiFinset_add_const, Finset.coe_map]
  rfl

/-- Canonical `PointConfig ℝ` carrier for the Rényi parking point process `α(a, b)(ω)`. -/
noncomputable def renyiPointConfig (a b : ℝ) (ω : ℕ → ℝ) : PointConfig ℝ :=
  PointConfig.ofFinset (renyiFinset a b ω)

theorem renyiPointConfig_def (a b : ℝ) (ω : ℕ → ℝ) :
    renyiPointConfig a b ω = PointConfig.ofFinset (renyiFinset a b ω) := (rfl)

@[simp, grind =]
theorem pts_renyiPointConfig (a b : ℝ) (ω : ℕ → ℝ) :
    (renyiPointConfig a b ω).pts = (renyiFinset a b ω : Set ℝ) := by
  rw [renyiPointConfig_def, PointConfig.pts_ofFinset]

@[simp]
theorem renyiPointConfig_of_lt {a b : ℝ} (h : b - a < 1) (ω : ℕ → ℝ) :
    renyiPointConfig a b ω = PointConfig.empty := by
  rw [renyiPointConfig_def, renyiFinset_of_lt h, PointConfig.ofFinset_empty]

@[simp]
theorem renyiPointConfig_self_add_one (a : ℝ) (ω : ℕ → ℝ) :
    renyiPointConfig a (a + 1) ω = PointConfig.singleton a := by
  rw [renyiPointConfig_def, renyiFinset_self_add_one, PointConfig.ofFinset_singleton]

/-- Translational equivariance of `renyiPointConfig`:
`renyiPointConfig (a + t) (b + t) ω = (renyiPointConfig a b ω).shift (-t)`. -/
theorem renyiPointConfig_add_const (a b t : ℝ) (ω : ℕ → ℝ) :
    renyiPointConfig (a + t) (b + t) ω = (renyiPointConfig a b ω).shift (-t) := by
  ext x
  rw [pts_renyiPointConfig, PointConfig.mem_pts_shift, pts_renyiPointConfig,
    Finset.mem_coe, Finset.mem_coe, renyiFinset_add_const, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [add_assoc] using hy
  · intro hx; exact ⟨x + -t, hx, by simp⟩

/-- Random car count `K(a, b)(ω) = |α(a, b)(ω)|` on `[a, b]`. -/
noncomputable def renyiCount (a b : ℝ) (ω : ℕ → ℝ) : ℕ := (renyiFinset a b ω).card
theorem renyiCount_def (a b : ℝ) (ω : ℕ → ℝ) : renyiCount a b ω = (renyiFinset a b ω).card := (rfl)

@[simp]
theorem renyiCount_of_lt {a b : ℝ} (h : b - a < 1) (ω : ℕ → ℝ) : renyiCount a b ω = 0 := by
  rw [renyiCount_def, renyiFinset_of_lt h, Finset.card_empty]

@[simp]
theorem renyiCount_self_add_one (a : ℝ) (ω : ℕ → ℝ) : renyiCount a (a + 1) ω = 1 := by
  rw [renyiCount_def, renyiFinset_self_add_one, Finset.card_singleton]

theorem renyiCount_le_floor (a b : ℝ) (ω : ℕ → ℝ) : renyiCount a b ω ≤ Nat.floor (b - a) :=
  card_renyiFinset_le_floor a b ω

theorem renyiCount_add_const (a b t : ℝ) (ω : ℕ → ℝ) :
    renyiCount (a + t) (b + t) ω = renyiCount a b ω := by
  rw [renyiCount_def, renyiCount_def, renyiFinset_add_const, Finset.card_map]

theorem renyiCount_add_right (a x : ℝ) (ω : ℕ → ℝ) :
    renyiCount a (a + x) ω = renyiCount 0 x ω := by
  simpa [add_comm] using renyiCount_add_const 0 x a ω

/-! ### 4. Joint Measurability and PointConfig Functional Measurability -/

private noncomputable def patchChain {α β ι : Type*} (C : ι → Set α) (g : ι → α → β)
    (fallback : α → β) : List ι → α → β
  | [], x => fallback x
  | i :: rest, x =>
    @ite _ (x ∈ C i) (Classical.propDecidable _) (g i x) (patchChain C g fallback rest x)

private lemma measurable_patchChain {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (C : ι → Set α) (g : ι → α → β) (fallback : α → β)
    (hC : ∀ i, MeasurableSet (C i)) (hg : ∀ i, Measurable (g i)) (hf : Measurable fallback) :
    ∀ xs : List ι, Measurable (patchChain C g fallback xs)
  | [] => hf
  | i :: rest => Measurable.ite (hC i) (hg i) (measurable_patchChain C g fallback hC hg hf rest)

private lemma measurable_of_finite_cover {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (xs : List ι) (C : ι → Set α) (g : ι → α → β)
    (hC : ∀ i, MeasurableSet (C i)) (hg : ∀ i, Measurable (g i))
    (hcov : ∀ x, ∃ i ∈ xs, x ∈ C i) (heq : ∀ i, ∀ x ∈ C i, f x = g i x) :
    Measurable f := by
  cases xs with
  | nil =>
    by_cases hne : Nonempty α
    · rcases hcov hne.some with ⟨_, hi, _⟩; simp at hi
    · rw [not_nonempty_iff] at hne
      intro s _
      rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]
      exact MeasurableSet.empty
  | cons i₀ rest =>
    have hpt : f = patchChain C g (g i₀) (i₀ :: rest) := by
      ext x
      suffices ∀ (ys : List ι), (∃ i ∈ ys, x ∈ C i) → f x = patchChain C g (g i₀) ys x from
        this (i₀ :: rest) (hcov x)
      intro ys hys
      induction ys with
      | nil => rcases hys with ⟨_, hi, _⟩; simp at hi
      | cons j js ih =>
        simp only [patchChain]
        split_ifs with hx
        · exact heq j x hx
        · refine ih ?_
          rcases hys with ⟨k, hk, hxk⟩
          rcases List.mem_cons.mp hk with rfl | hkj
          · exact absurd hxk hx
          · exact ⟨k, hkj, hxk⟩
    rw [hpt]
    exact measurable_patchChain C g (g i₀) hC hg (hg i₀) (i₀ :: rest)

private noncomputable def optFinset {m : ℕ} (v : Fin m → Bool × ℝ) : Finset ℝ :=
  (Finset.univ.filter fun i ↦ (v i).1).image fun i ↦ (v i).2

private lemma mem_optFinset {m : ℕ} {v : Fin m → Bool × ℝ} {x : ℝ} :
    x ∈ optFinset v ↔ ∃ i : Fin m, (v i).1 = true ∧ (v i).2 = x := by
  simp [optFinset]

private structure OrderCell (m : ℕ) where
  act : Finset (Fin m)
  perm : Equiv.Perm (Fin act.card)
  keep : Fin act.card → Bool
  deriving DecidableEq

private noncomputable def orderCellFintype (m : ℕ) : List (OrderCell m) :=
  (Finset.univ : Finset (Finset (Fin m))).toList.flatMap fun A ↦
    (Finset.univ : Finset (Equiv.Perm (Fin A.card))).toList.flatMap fun σ ↦
      (Finset.univ : Finset (Fin A.card → Bool)).toList.map fun keep ↦
        ⟨A, σ, keep⟩

private noncomputable def orderCellIdx {m : ℕ} (c : OrderCell m) (j : Fin c.act.card) : Fin m :=
  (c.act.equivFin.symm (c.perm j)).1

private def orderCellSet {m : ℕ} (c : OrderCell m) : Set (Fin m → Bool × ℝ) :=
  {v | (∀ i, (v i).1 = decide (i ∈ c.act)) ∧
    (∀ j : Fin c.act.card, ∀ hj : j.1 + 1 < c.act.card,
      (v (orderCellIdx c j)).2 ≤ (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2) ∧
    (∀ h0 : 0 < c.act.card, c.keep ⟨0, h0⟩ = true) ∧
    (∀ j : Fin c.act.card, ∀ hj : j.1 + 1 < c.act.card,
      c.keep ⟨j.1 + 1, hj⟩ =
        decide ((v (orderCellIdx c j)).2 < (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2))}

private lemma measurableSet_orderCellSet {m : ℕ} (c : OrderCell m) :
    MeasurableSet (orderCellSet c) := by
  have heq : orderCellSet c =
      {v : Fin m → Bool × ℝ | ∀ i, (v i).1 = decide (i ∈ c.act)} ∩
      ({v : Fin m → Bool × ℝ | ∀ j : Fin c.act.card, ∀ hj : j.1 + 1 < c.act.card,
        (v (orderCellIdx c j)).2 ≤ (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2} ∩
      ({v : Fin m → Bool × ℝ | ∀ h0 : 0 < c.act.card, c.keep ⟨0, h0⟩ = true} ∩
      {v : Fin m → Bool × ℝ | ∀ j : Fin c.act.card, ∀ hj : j.1 + 1 < c.act.card,
        c.keep ⟨j.1 + 1, hj⟩ =
          decide ((v (orderCellIdx c j)).2 < (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2)})) := by
    ext v; rfl
  rw [heq]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      (measurable_fst.comp (measurable_pi_apply i)) measurable_const
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    exact measurableSet_le (measurable_snd.comp (measurable_pi_apply _))
      (measurable_snd.comp (measurable_pi_apply _))
  · simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun h0 ↦ MeasurableSet.const _
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    have hlt : MeasurableSet {v : Fin m → Bool × ℝ |
        (v (orderCellIdx c j)).2 < (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2} :=
      measurableSet_lt (measurable_snd.comp (measurable_pi_apply _))
        (measurable_snd.comp (measurable_pi_apply _))
    by_cases hb : c.keep ⟨j.1 + 1, hj⟩ = true
    · have heq' : {v : Fin m → Bool × ℝ | c.keep ⟨j.1 + 1, hj⟩ =
          decide ((v (orderCellIdx c j)).2 < (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2)} =
          {v : Fin m → Bool × ℝ |
            (v (orderCellIdx c j)).2 < (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2} := by
        ext v; simp [hb]
      rw [heq']; exact hlt
    · have hb' : c.keep ⟨j.1 + 1, hj⟩ = false := Bool.eq_false_iff.mpr hb
      have heq' : {v : Fin m → Bool × ℝ | c.keep ⟨j.1 + 1, hj⟩ =
          decide ((v (orderCellIdx c j)).2 < (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2)} =
          {v : Fin m → Bool × ℝ |
            (v (orderCellIdx c j)).2 < (v (orderCellIdx c ⟨j.1 + 1, hj⟩)).2}ᶜ := by
        ext v; simp [hb']
      rw [heq']; exact hlt.compl

private noncomputable def orderCellIdxs {m : ℕ} (c : OrderCell m) : List (Fin m) :=
  ((List.finRange c.act.card).filter (fun j ↦ c.keep j)).map (orderCellIdx c)

private lemma exists_mem_orderCellFintype {m : ℕ} (v : Fin m → Bool × ℝ) :
    ∃ c ∈ orderCellFintype m, v ∈ orderCellSet c := by
  classical
  let A : Finset (Fin m) := Finset.univ.filter fun i ↦ (v i).1 = true
  let e : Fin A.card ≃ A := A.equivFin.symm
  let w0 : Fin A.card → ℝ := fun j ↦ (v (e j).1).2
  let σ : Equiv.Perm (Fin A.card) := Tuple.sort w0
  let w : Fin A.card → ℝ := w0 ∘ σ
  have hw_mono : Monotone w := Tuple.monotone_sort w0
  let keep : Fin A.card → Bool := fun j ↦
    if h0 : j.1 = 0 then true
    else decide (w ⟨j.1 - 1, by omega⟩ < w j)
  refine ⟨⟨A, σ, keep⟩, ?_, ?_⟩
  · simp only [orderCellFintype, List.mem_flatMap, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    exact ⟨A, ⟨σ, ⟨keep, rfl⟩⟩⟩
  · refine ⟨fun i ↦ ?_, fun j hj ↦ ?_, fun h0 ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hi : (v i).1 = true
      · simp [A, hi]
      · simp [A, hi]
    · exact hw_mono (Fin.mk_le_mk.mpr (Nat.le_succ j.1))
    · simp [keep]
    · simp only [keep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      rfl

private lemma pairwise_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact Fin.mk_lt_mk.mpr hij

private lemma sort_optFinset_eq_of_mem_orderCellSet {m : ℕ} {c : OrderCell m}
    {v : Fin m → Bool × ℝ} (hv : v ∈ orderCellSet c) :
    (optFinset v).sort (· ≤ ·) = (orderCellIdxs c).map (fun i ↦ (v i).2) := by
  rcases hv with ⟨hact, hmono, hk0, hksucc⟩
  let w : Fin c.act.card → ℝ := fun j ↦ (v (orderCellIdx c j)).2
  have hw_mono : ∀ ⦃j₁ j₂ : Fin c.act.card⦄, j₁ ≤ j₂ → w j₁ ≤ w j₂ := by
    intro j₁ j₂ hle
    have hdiff : ∀ d : ℕ, ∀ j : Fin c.act.card, ∀ hj : j.1 + d < c.act.card,
        w j ≤ w ⟨j.1 + d, hj⟩ := by
      intro d
      induction d with
      | zero => intro j hj; exact le_rfl
      | succ d ih =>
        intro j hj
        have hj' : j.1 + d < c.act.card := by omega
        exact (ih j hj').trans (hmono ⟨j.1 + d, hj'⟩ hj)
    rcases Nat.le.dest (Fin.mk_le_mk.mp hle) with ⟨d, hd⟩
    have := hdiff d j₁ (hd ▸ j₂.isLt)
    convert this using 2; exact Fin.ext hd.symm
  have hlt_kept : ∀ ⦃j₁ j₂ : Fin c.act.card⦄, j₁ < j₂ → c.keep j₂ = true → w j₁ < w j₂ := by
    intro j₁ j₂ hlt hk2
    have hpos : 0 < j₂.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hjprev : (j₂.1 - 1) + 1 < c.act.card := by omega
    have hkeq := hksucc ⟨j₂.1 - 1, by omega⟩ hjprev
    have hj2_eq : (⟨(j₂.1 - 1) + 1, hjprev⟩ : Fin c.act.card) = j₂ :=
      Fin.ext (Nat.sub_add_cancel hpos)
    rw [hj2_eq, hk2] at hkeq
    have hlt' : w ⟨j₂.1 - 1, by omega⟩ < w j₂ := of_decide_eq_true hkeq.symm
    have hle' : j₁ ≤ ⟨j₂.1 - 1, by omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_pred_of_lt (Fin.mk_lt_mk.mp hlt))
    exact lt_of_le_of_lt (hw_mono hle') hlt'
  have hpair_lt : ((orderCellIdxs c).map (fun i ↦ (v i).2)).Pairwise (· < ·) := by
    simp only [orderCellIdxs, List.map_map, Function.comp_def]
    refine List.pairwise_map.mpr ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hlt_orig :=
      (List.pairwise_iff_getElem.mp ((pairwise_finRange c.act.card).filter _)) i j hi hj hij
    have hmem_j := (List.mem_filter.mp (List.getElem_mem hj)).2
    exact hlt_kept hlt_orig hmem_j
  have hnodup : ((orderCellIdxs c).map (fun i ↦ (v i).2)).Nodup :=
    hpair_lt.imp ne_of_lt
  have hpair_le : ((orderCellIdxs c).map (fun i ↦ (v i).2)).Pairwise (· ≤ ·) :=
    hpair_lt.imp le_of_lt
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) hpair_le ?_
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun z ↦ ?_
  rw [Finset.mem_sort, mem_optFinset]
  simp only [orderCellIdxs, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi1, rfl⟩
    have hiA : i ∈ c.act := by
      have := hact i; rw [hi1] at this; exact of_decide_eq_true this.symm
    let j0 : Fin c.act.card := c.perm.symm (c.act.equivFin ⟨i, hiA⟩)
    have hj0_idx : orderCellIdx c j0 = i := by simp [orderCellIdx, j0]
    have hex_kept : ∀ n : ℕ, ∀ hn : n < c.act.card,
        ∃ j : Fin c.act.card, c.keep j = true ∧ w j = w ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro hn; exact ⟨⟨0, hn⟩, hk0 hn, rfl⟩
      | succ n ih =>
        intro hn
        by_cases hlt : w ⟨n, by omega⟩ < w ⟨n + 1, hn⟩
        · have hk : c.keep ⟨n + 1, hn⟩ = true := by
            rw [hksucc ⟨n, by omega⟩ hn]; exact decide_eq_true hlt
          exact ⟨⟨n + 1, hn⟩, hk, rfl⟩
        · have heq : w ⟨n, by omega⟩ = w ⟨n + 1, hn⟩ :=
            le_antisymm (hmono ⟨n, by omega⟩ hn) (not_lt.mp hlt)
          obtain ⟨j, hj, hweq⟩ := ih (by omega)
          exact ⟨j, hj, hweq.trans heq⟩
    obtain ⟨j, hj_keep, hj_w⟩ := hex_kept j0.1 j0.isLt
    refine ⟨orderCellIdx c j, ⟨j, hj_keep, rfl⟩, ?_⟩
    simpa [w, hj0_idx] using hj_w
  · rintro ⟨i, ⟨j, _, rfl⟩, rfl⟩
    refine ⟨orderCellIdx c j, ?_, rfl⟩
    rw [hact]
    exact decide_eq_true (c.act.equivFin.symm (c.perm j)).2

private noncomputable def gapAuxMeas {α : Type*} (b prev : α → ℝ) :
    List (α → ℝ) → List (α → ℝ × ℝ)
  | [] => [fun x ↦ (prev x + 1, b x - 1)]
  | g :: gs => (fun x ↦ (prev x + 1, g x - 1)) :: gapAuxMeas b g gs

private lemma gapAuxMeas_eval {α : Type*} (b prev : α → ℝ) (fs : List (α → ℝ)) (x : α) :
    (gapAuxMeas b prev fs).map (· x) = gapAux (b x) (prev x) (fs.map (· x)) := by
  induction fs generalizing prev with
  | nil => rw [gapAuxMeas, List.map_singleton, List.map_nil, gapAux_nil]
  | cons g gs ih => simp only [gapAuxMeas, List.map_cons, gapAux_cons, ih]

private lemma measurable_totalLength_gap {α : Type*} [MeasurableSpace α]
    (fs : List (α → ℝ × ℝ)) (hf : ∀ g ∈ fs, Measurable g) :
    Measurable fun x ↦ totalLength (fs.map (· x)) := by
  induction fs with
  | nil => simp [totalLength_nil]
  | cons g gs ih =>
    simp_rw [List.map_cons, totalLength_cons]
    have hg := hf g List.mem_cons_self
    have hgs := ih fun h hh ↦ hf h (List.mem_cons_of_mem _ hh)
    exact Measurable.add
      ((measurable_const (a := (0 : ℝ))).max
        ((measurable_snd.comp hg).sub (measurable_fst.comp hg)))
      hgs

private lemma measurable_sampleAtLength_gap {α : Type*} [MeasurableSpace α]
    (fs : List (α → ℝ × ℝ)) (hf : ∀ g ∈ fs, Measurable g) {t : α → ℝ} (ht : Measurable t) :
    Measurable fun x ↦ sampleAtLength (fs.map (· x)) (t x) := by
  induction fs generalizing t with
  | nil => simp [sampleAtLength_nil]
  | cons g gs ih =>
    have hg := hf g List.mem_cons_self
    cases gs with
    | nil =>
      simp_rw [List.map_cons, List.map_nil, sampleAtLength_singleton]
      exact Measurable.add (measurable_fst.comp hg)
        (((measurable_const (a := (0 : ℝ))).max
          ((measurable_snd.comp hg).sub (measurable_fst.comp hg))).min
          ((measurable_const (a := (0 : ℝ))).max ht))
    | cons h hs =>
      simp_rw [List.map_cons, sampleAtLength_cons_cons]
      have hlen : Measurable fun x ↦ max 0 ((g x).2 - (g x).1) :=
        (measurable_const (a := (0 : ℝ))).max
          ((measurable_snd.comp hg).sub (measurable_fst.comp hg))
      have hset : MeasurableSet {x : α | t x ≤ max 0 ((g x).2 - (g x).1) ∧
          0 < max 0 ((g x).2 - (g x).1)} :=
        (measurableSet_le ht hlen).inter (measurableSet_lt measurable_const hlen)
      refine Measurable.ite hset
        (Measurable.add (measurable_fst.comp hg) ((measurable_const (a := (0 : ℝ))).max ht)) ?_
      exact ih (fun k hk ↦ hf k (List.mem_cons_of_mem _ hk)) (ht.sub hlen)

private lemma measurable_firstLeOpt_isSome {α : Type*} [MeasurableSpace α]
    (fs : List (α → ℝ × ℝ)) (hf : ∀ g ∈ fs, Measurable g) :
    Measurable fun x ↦ (firstLeOpt (fs.map (· x))).isSome := by
  induction fs with
  | nil => simp [firstLeOpt_def]
  | cons g gs ih =>
    simp_rw [List.map_cons, firstLeOpt_cons]
    have hg := hf g List.mem_cons_self
    have hset : MeasurableSet {x : α | (g x).1 ≤ (g x).2} :=
      measurableSet_le (measurable_fst.comp hg) (measurable_snd.comp hg)
    have heq : (fun x ↦ (if (g x).1 ≤ (g x).2 then some (g x).1 else
        firstLeOpt (gs.map (· x))).isSome) =
        fun x ↦ if (g x).1 ≤ (g x).2 then true else (firstLeOpt (gs.map (· x))).isSome := by
      ext x; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite hset measurable_const (ih fun k hk ↦ hf k (List.mem_cons_of_mem _ hk))

private lemma measurable_firstLeOpt_getD {α : Type*} [MeasurableSpace α]
    (fs : List (α → ℝ × ℝ)) (hf : ∀ g ∈ fs, Measurable g) :
    Measurable fun x ↦ (firstLeOpt (fs.map (· x))).getD 0 := by
  induction fs with
  | nil => simp [firstLeOpt_def]
  | cons g gs ih =>
    simp_rw [List.map_cons, firstLeOpt_cons]
    have hg := hf g List.mem_cons_self
    have hset : MeasurableSet {x : α | (g x).1 ≤ (g x).2} :=
      measurableSet_le (measurable_fst.comp hg) (measurable_snd.comp hg)
    have heq : (fun x ↦ (if (g x).1 ≤ (g x).2 then some (g x).1 else
        firstLeOpt (gs.map (· x))).getD 0) =
        fun x ↦ if (g x).1 ≤ (g x).2 then (g x).1 else (firstLeOpt (gs.map (· x))).getD 0 := by
      ext x; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite hset (measurable_fst.comp hg)
      (ih fun k hk ↦ hf k (List.mem_cons_of_mem _ hk))

private lemma measurable_gapAuxMeas {α : Type*} [MeasurableSpace α] {b prev : α → ℝ}
    (hb : Measurable b) (hp : Measurable prev) (fs : List (α → ℝ))
    (hfs : ∀ g ∈ fs, Measurable g) :
    ∀ g ∈ gapAuxMeas b prev fs, Measurable g := by
  induction fs generalizing prev with
  | nil =>
    intro g hg; simp only [gapAuxMeas, List.mem_singleton] at hg; subst hg
    exact (hp.add measurable_const).prodMk (hb.sub measurable_const)
  | cons k ks ih =>
    intro g hg
    simp only [gapAuxMeas, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · exact (hp.add measurable_const).prodMk
        ((hfs k List.mem_cons_self).sub measurable_const)
    · exact ih (hfs k List.mem_cons_self) (fun q hq ↦ hfs q (List.mem_cons_of_mem _ hq)) _ hmem

private noncomputable def nextPointOpt (a b : ℝ) {m : ℕ} (v : Fin m → Bool × ℝ) (u : ℝ) :
    Bool × ℝ :=
  match nextPoint a b (optFinset v) u with
  | none => (false, 0)
  | some y => (true, y)

private lemma measurable_nextPointOpt (m : ℕ) :
    Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦
      nextPointOpt p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine measurable_of_finite_cover (orderCellFintype m)
    (fun c ↦ {p : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ | p.2.2.1 ∈ orderCellSet c})
    (fun c p ↦
      if 1 ≤ p.2.1 - p.1 then
        let I := (gapAuxMeas (fun q : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦ q.2.1)
          (fun q ↦ q.1 - 1) ((orderCellIdxs c).map fun i q ↦ (q.2.2.1 i).2)).map (· p)
        let L := totalLength I
        if 0 < L then (true, sampleAtLength I (unitClamp p.2.2.2 * L))
        else ((firstLeOpt I).isSome, (firstLeOpt I).getD 0)
      else (false, 0))
    (fun c ↦ (measurableSet_orderCellSet c).preimage
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (fun c ↦ ?_)
    (fun p ↦ by
      obtain ⟨c, hc, hvc⟩ := exists_mem_orderCellFintype p.2.2.1
      exact ⟨c, hc, hvc⟩)
    (fun c p hpc ↦ ?_)
  · let fs := gapAuxMeas (fun q : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦ q.2.1)
      (fun q ↦ q.1 - 1) ((orderCellIdxs c).map fun i q ↦ (q.2.2.1 i).2)
    have hfs : ∀ g ∈ fs, Measurable g := measurable_gapAuxMeas
      (measurable_fst.comp measurable_snd) (measurable_fst.sub measurable_const) _
      fun k hk ↦ by
        rcases List.mem_map.mp hk with ⟨i, _, rfl⟩
        exact measurable_snd.comp ((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hL : Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦ totalLength (fs.map (· p)) :=
      measurable_totalLength_gap fs hfs
    have hS : Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦
        sampleAtLength (fs.map (· p)) (unitClamp p.2.2.2 * totalLength (fs.map (· p))) :=
      measurable_sampleAtLength_gap fs hfs
        ((measurable_unitClamp.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul
          hL)
    have hF1 : Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦
        (firstLeOpt (fs.map (· p))).isSome := measurable_firstLeOpt_isSome fs hfs
    have hF2 : Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦
        (firstLeOpt (fs.map (· p))).getD 0 := measurable_firstLeOpt_getD fs hfs
    refine Measurable.ite
      (measurableSet_le measurable_const ((measurable_fst.comp measurable_snd).sub measurable_fst))
      (Measurable.ite (measurableSet_lt measurable_const hL)
        (measurable_const.prodMk hS) (hF1.prodMk hF2))
      measurable_const
  · simp only [nextPointOpt, nextPoint_def]
    have hI : (gapAuxMeas (fun q : ℝ × ℝ × (Fin m → Bool × ℝ) × ℝ ↦ q.2.1)
          (fun q ↦ q.1 - 1) ((orderCellIdxs c).map fun i q ↦ (q.2.2.1 i).2)).map (· p) =
          gapAux p.2.1 (p.1 - 1) ((optFinset p.2.2.1).sort (· ≤ ·)) := by
      rw [gapAuxMeas_eval, sort_optFinset_eq_of_mem_orderCellSet hpc, List.map_map]
      rfl
    simp_rw [hI]
    split_ifs with hab hL
    · rfl
    · cases firstLeOpt (gapAux p.2.1 (p.1 - 1) ((optFinset p.2.2.1).sort (· ≤ ·))) <;> rfl
    · rfl

private noncomputable def renyiRunVec (a b : ℝ) :
    ∀ (fuel m : ℕ), (Fin m → Bool × ℝ) → (ℕ → ℝ) → Fin (m + fuel) → Bool × ℝ
  | 0, _, v, _ => fun i ↦ v (i.cast (Nat.add_zero _))
  | fuel + 1, m, v, ω =>
    fun i ↦ renyiRunVec a b fuel (m + 1)
      (Fin.snoc v (nextPointOpt a b v (ω 0))) (renyiTail ω) (i.cast (by omega))

private lemma measurable_renyiRunVec :
    ∀ (fuel m : ℕ),
      Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × (ℕ → ℝ) ↦
        renyiRunVec p.1 p.2.1 fuel m p.2.2.1 p.2.2.2
  | 0, m => by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (measurable_pi_apply (i.cast (Nat.add_zero m))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  | fuel + 1, m => by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have ih := measurable_renyiRunVec fuel (m + 1)
    have hstep : Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × (ℕ → ℝ) ↦
        nextPointOpt p.1 p.2.1 p.2.2.1 (p.2.2.2 0) :=
      (measurable_nextPointOpt m).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            ((measurable_pi_apply 0).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    have hsnoc : Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × (ℕ → ℝ) ↦
        (Fin.snoc p.2.2.1 (nextPointOpt p.1 p.2.1 p.2.2.1 (p.2.2.2 0)) :
          Fin (m + 1) → Bool × ℝ) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      refine j.lastCases (motive := fun j : Fin (m + 1) ↦
          Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × (ℕ → ℝ) ↦
            (Fin.snoc p.2.2.1 (nextPointOpt p.1 p.2.1 p.2.2.1 (p.2.2.2 0)) :
              Fin (m + 1) → Bool × ℝ) j) ?_ (fun k ↦ ?_)
      · simpa only [Fin.snoc_last] using hstep
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply k).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have htail : Measurable fun p : ℝ × ℝ × (Fin m → Bool × ℝ) × (ℕ → ℝ) ↦
        renyiTail p.2.2.2 :=
      measurable_renyiTail.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hcomp := ih.comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (hsnoc.prodMk htail)))
    exact (measurable_pi_apply (i.cast (by omega))).comp hcomp

private def DistinctActive {m : ℕ} (v : Fin m → Bool × ℝ) : Prop :=
  ∀ i j : Fin m, (v i).1 = true → (v j).1 = true → (v i).2 = (v j).2 → i = j

private lemma optFinset_snoc_false {m : ℕ} (v : Fin m → Bool × ℝ) (r : ℝ) :
    optFinset (Fin.snoc v (false, r)) = optFinset v := by
  ext x; simp only [mem_optFinset]
  constructor
  · rintro ⟨i, hi1, hi2⟩
    refine Fin.lastCases (fun h ↦ by simp at h) (fun j h1 h2 ↦ ⟨j, by simpa using h1,
      by simpa using h2⟩) i hi1 hi2
  · rintro ⟨j, hj1, hj2⟩
    exact ⟨Fin.castSucc j, by simpa using hj1, by simpa using hj2⟩

private lemma optFinset_snoc_true {m : ℕ} (v : Fin m → Bool × ℝ) (y : ℝ) :
    optFinset (Fin.snoc v (true, y)) = insert y (optFinset v) := by
  ext x; simp only [mem_optFinset, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi1, hi2⟩
    refine Fin.lastCases (fun _ h2 ↦ Or.inl (by simpa using h2.symm))
      (fun j h1 h2 ↦ Or.inr ⟨j, by simpa using h1, by simpa using h2⟩) i hi1 hi2
  · rintro (rfl | ⟨j, hj1, hj2⟩)
    · exact ⟨Fin.last m, by simp, by simp⟩
    · exact ⟨Fin.castSucc j, by simpa using hj1, by simpa using hj2⟩

private lemma distinctActive_snoc_nextPointOpt {a b : ℝ} {m : ℕ} {v : Fin m → Bool × ℝ}
    (hv : DistinctActive v) (hvalid : IsValidCarSet a b (optFinset v)) (u : ℝ) :
    DistinctActive (Fin.snoc v (nextPointOpt a b v u)) := by
  simp only [nextPointOpt]
  cases hy : nextPoint a b (optFinset v) u with
  | none =>
    intro i j hi hj heq
    refine Fin.lastCases (fun hfalse ↦ by simp at hfalse) (fun i' hi' ↦ ?_) i hi heq
    refine Fin.lastCases (fun hfalse _ ↦ by simp at hfalse) (fun j' hj' heq' ↦ ?_) j hj
    simp only [Fin.snoc_castSucc] at hi' hj' heq'
    exact congrArg Fin.castSucc (hv i' j' hi' hj' heq')
  | some y =>
    have hy_avail := nextPoint_mem_availableLocus hvalid hy
    have hy_notMem : y ∉ optFinset v := fun hmem ↦ by
      have hdisj := (mem_availableLocus.mp hy_avail).2 y hmem
      rcases disjoint_carInterval_iff.mp hdisj with h1 | h2 <;> linarith
    intro i j hi hj heq
    refine Fin.lastCases (fun _ ↦ ?_) (fun i' hi' ↦ ?_) i hi heq
    · refine Fin.lastCases (fun _ _ ↦ rfl) (fun j' hj' heq' ↦ ?_) j hj
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hj' heq'
      exact absurd (mem_optFinset.mpr ⟨j', hj', heq'.symm⟩) hy_notMem
    · refine Fin.lastCases (fun _ heq' ↦ ?_) (fun j' hj' heq' ↦ ?_) j hj
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hi' heq'
        exact absurd (mem_optFinset.mpr ⟨i', hi', heq'⟩) hy_notMem
      · simp only [Fin.snoc_castSucc] at hi' hj' heq'
        exact congrArg Fin.castSucc (hv i' j' hi' hj' heq')

private lemma optFinset_renyiRunVec_and_distinct {a b : ℝ} :
    ∀ (fuel m : ℕ) (v : Fin m → Bool × ℝ) (ω : ℕ → ℝ),
      DistinctActive v → IsValidCarSet a b (optFinset v) →
      optFinset (renyiRunVec a b fuel m v ω) = renyiRun a b fuel (optFinset v) ω ∧
        DistinctActive (renyiRunVec a b fuel m v ω)
  | 0, m, v, _, hv, _ => by
    refine ⟨?_, ?_⟩
    · ext x; simp only [mem_optFinset, renyiRunVec, renyiRun_zero]
      exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i.cast (Nat.add_zero m), h1, h2⟩,
        fun ⟨i, h1, h2⟩ ↦ ⟨i.cast (Nat.add_zero m).symm, h1, h2⟩⟩
    · intro i j hi hj heq
      have hinj := hv (i.cast (Nat.add_zero m)) (j.cast (Nat.add_zero m)) hi hj heq
      exact Fin.ext (Fin.mk.inj hinj)
  | fuel + 1, m, v, ω, hv, hvalid => by
    have hsnoc_dist := distinctActive_snoc_nextPointOpt hv hvalid (ω 0)
    have hsnoc_set : optFinset (Fin.snoc v (nextPointOpt a b v (ω 0))) =
        match nextPoint a b (optFinset v) (ω 0) with
        | none => optFinset v
        | some y => insert y (optFinset v) := by
      simp only [nextPointOpt]
      cases nextPoint a b (optFinset v) (ω 0) with
      | none => exact optFinset_snoc_false v 0
      | some y => exact optFinset_snoc_true v y
    have hsnoc_valid : IsValidCarSet a b (optFinset (Fin.snoc v (nextPointOpt a b v (ω 0)))) := by
      rw [hsnoc_set]
      cases hy : nextPoint a b (optFinset v) (ω 0) with
      | none => exact hvalid
      | some y => exact isValidCarSet_insert hvalid (nextPoint_mem_availableLocus hvalid hy)
    have ih := optFinset_renyiRunVec_and_distinct fuel (m + 1)
      (Fin.snoc v (nextPointOpt a b v (ω 0))) (renyiTail ω) hsnoc_dist hsnoc_valid
    have hopt_cast : optFinset (renyiRunVec a b (fuel + 1) m v ω) =
        optFinset (renyiRunVec a b fuel (m + 1)
          (Fin.snoc v (nextPointOpt a b v (ω 0))) (renyiTail ω)) := by
      ext x; simp only [mem_optFinset, renyiRunVec]
      exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨i.cast (by omega), h1, h2⟩,
        fun ⟨i, h1, h2⟩ ↦ ⟨i.cast (by omega), h1, h2⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hopt_cast, ih.1, hsnoc_set, renyiRun_succ]
      cases hy : nextPoint a b (optFinset v) (ω 0)
      · exact renyiRun_of_availableLocus_empty fuel (renyiTail ω) hvalid
          ((nextPoint_eq_none_iff hvalid (ω 0)).mp hy)
      · rfl
    · intro i j hi hj heq
      have hinj := ih.2 (i.cast (by omega)) (j.cast (by omega)) hi hj heq
      exact Fin.ext (Fin.mk.inj hinj)

private lemma sum_optFinset_eq_of_distinctActive {E : Type*} [AddCommMonoid E]
    {k : ℕ} {v : Fin k → Bool × ℝ} (hv : DistinctActive v) (f : ℝ → E) :
    ∑ y ∈ optFinset v, f y = ∑ i : Fin k, if (v i).1 then f (v i).2 else 0 := by
  rw [optFinset, Finset.sum_image (fun i hi j hj heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hv i j hi hj heq), Finset.sum_filter]

private lemma measurable_apply_nat_index {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {k : α → ℕ} (hk : Measurable k) {g : ℕ → α → β} (hg : ∀ n, Measurable (g n)) :
    Measurable fun x ↦ g (k x) x := by
  intro s hs
  have hpre : (fun x ↦ g (k x) x) ⁻¹' s = ⋃ n : ℕ, k ⁻¹' {n} ∩ g n ⁻¹' s := by
    ext x; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hk (measurableSet_singleton n)).inter (hg n hs)

/-- Joint measurability of `(a, b, ω) ↦ ∑ y ∈ renyiFinset a b ω, f y` for any measurable
`f : ℝ → E`. -/
theorem measurable_sum_renyiFinset_uncurry {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : ℝ → E} (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ ∑ y ∈ renyiFinset p.1 p.2.1 p.2.2, f y := by
  let k : ℝ × ℝ × (ℕ → ℝ) → ℕ := fun p ↦ Nat.floor (p.2.1 - p.1) + 1
  have hk : Measurable k :=
    (Nat.measurable_floor.comp ((measurable_fst.comp measurable_snd).sub measurable_fst)).add
      measurable_const
  refine measurable_apply_nat_index hk (g := fun n p ↦
      ∑ y ∈ renyiRun p.1 p.2.1 n ∅ p.2.2, f y) fun n ↦ ?_
  have hv0 : DistinctActive (Fin.elim0 : Fin 0 → Bool × ℝ) := fun i ↦ Fin.elim0 i
  have hvalid0 : ∀ a b : ℝ, IsValidCarSet a b (optFinset (Fin.elim0 : Fin 0 → Bool × ℝ)) :=
    fun a b ↦ by
      have : optFinset (Fin.elim0 : Fin 0 → Bool × ℝ) = ∅ := by
        ext x; simp [mem_optFinset]
      rw [this]; exact isValidCarSet_empty a b
  have heq : (fun p : ℝ × ℝ × (ℕ → ℝ) ↦ ∑ y ∈ renyiRun p.1 p.2.1 n ∅ p.2.2, f y) =
      fun p ↦ ∑ i : Fin (0 + n),
        if (renyiRunVec p.1 p.2.1 n 0 Fin.elim0 p.2.2 i).1
        then f (renyiRunVec p.1 p.2.1 n 0 Fin.elim0 p.2.2 i).2 else 0 := by
    ext p
    have hrun := optFinset_renyiRunVec_and_distinct n 0 Fin.elim0 p.2.2 hv0 (hvalid0 p.1 p.2.1)
    have hopt0 : optFinset (Fin.elim0 : Fin 0 → Bool × ℝ) = ∅ := by
      ext x; simp [mem_optFinset]
    rw [← sum_optFinset_eq_of_distinctActive hrun.2 f, hrun.1, hopt0]
  rw [heq]
  have hvec : Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦
      renyiRunVec p.1 p.2.1 n 0 Fin.elim0 p.2.2 :=
    (measurable_renyiRunVec n 0).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_snd))))
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hi := (measurable_pi_apply i).comp hvec
  exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp hi) measurable_const)
    (hf.comp (measurable_snd.comp hi)) measurable_const

theorem measurable_renyiRun_pointConfig_fixed (a b : ℝ) (fuel : ℕ) {S : Finset ℝ}
    (hS : IsValidCarSet a b S) :
    Measurable fun ω : ℕ → ℝ ↦ PointConfig.ofFinset (renyiRun a b fuel S ω) := by
  classical
  let m := S.card
  let v : Fin m → Bool × ℝ := fun i ↦ (true, (S.equivFin.symm i).1)
  have hv : DistinctActive v := fun i j _ _ heq ↦ by
    exact S.equivFin.symm.injective (Subtype.ext heq)
  have hopt : optFinset v = S := by
    ext x
    simp only [mem_optFinset, true_and, v]
    constructor
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
    · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  rw [measurable_pointConfig_iff]
  intro Λ _ hΛm
  have heq : (fun ω : ℕ → ℝ ↦ ((PointConfig.ofFinset (renyiRun a b fuel S ω)).pts ∩ Λ).ncard) =
      fun ω ↦ ∑ i : Fin (m + fuel),
        if (renyiRunVec a b fuel m v ω i).1 then
          if (renyiRunVec a b fuel m v ω i).2 ∈ Λ then 1 else 0
        else 0 := by
    ext ω
    have hrun := optFinset_renyiRunVec_and_distinct fuel m v ω hv (hopt ▸ hS)
    rw [hopt] at hrun
    have hfin : ((optFinset (renyiRunVec a b fuel m v ω) : Set ℝ) ∩ Λ) =
        ((optFinset (renyiRunVec a b fuel m v ω)).filter (· ∈ Λ) : Finset ℝ) := by
      ext y; simp
    rw [PointConfig.pts_ofFinset, ← hrun.1, hfin, Set.ncard_coe_finset,
      Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hsum : (∑ y ∈ optFinset (renyiRunVec a b fuel m v ω) with y ∈ Λ, 1) =
        ∑ y ∈ optFinset (renyiRunVec a b fuel m v ω), if y ∈ Λ then 1 else 0 := by
      simp
    rw [hsum, sum_optFinset_eq_of_distinctActive hrun.2 (fun y ↦ if y ∈ Λ then (1 : ℕ) else 0),
      ← Finset.sum_filter]
  rw [heq]
  have hvec : Measurable fun ω : ℕ → ℝ ↦ renyiRunVec a b fuel m v ω :=
    (measurable_renyiRunVec fuel m).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hi := (measurable_pi_apply i).comp hvec
  exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp hi) measurable_const)
    (Measurable.ite (hΛm.preimage (measurable_snd.comp hi)) measurable_const measurable_const)
    measurable_const

theorem measurable_renyiRun_pointConfig_insert (a b : ℝ) (fuel : ℕ) {S : Finset ℝ}
    {g : ℝ → ℝ} (hg : Measurable g) (hins : ∀ u, IsValidCarSet a b (insert (g u) S)) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦
      PointConfig.ofFinset (renyiRun a b fuel (insert (g p.1) S) p.2) := by
  classical
  let m := S.card
  let v₀ : Fin m → Bool × ℝ := fun i ↦ (true, (S.equivFin.symm i).1)
  let v : ℝ → Fin (m + 1) → Bool × ℝ := fun x ↦ Fin.snoc v₀ (decide (x ∉ S), x)
  have hv0 : DistinctActive v₀ := fun i j _ _ heq ↦ S.equivFin.symm.injective (Subtype.ext heq)
  have hv : ∀ x, DistinctActive (v x) := by
    intro x i j hi hj heq
    refine Fin.lastCases (fun hi' ↦ ?_) (fun i' hi' ↦ ?_) i hi heq
    · refine Fin.lastCases (fun _ _ ↦ rfl) (fun j' _ heq' ↦ ?_) j hj
      simp only [v, Fin.snoc_last, Fin.snoc_castSucc, v₀] at hi' heq'
      have heq'' : x = (S.equivFin.symm j').1 := heq'
      have hxS : x ∈ S := heq'' ▸ (S.equivFin.symm j').2
      simp [hxS] at hi'
    · refine Fin.lastCases (fun hj' heq' ↦ ?_) (fun j' hj' heq' ↦ ?_) j hj
      · simp only [v, Fin.snoc_last, Fin.snoc_castSucc, v₀] at hj' heq'
        have heq'' : (S.equivFin.symm i').1 = x := heq'
        have hxS : x ∈ S := heq'' ▸ (S.equivFin.symm i').2
        simp [hxS] at hj'
      · simp only [v, Fin.snoc_castSucc] at hi' hj' heq'
        exact congrArg Fin.castSucc (hv0 i' j' hi' hj' heq')
  have hopt : ∀ x, optFinset (v x) = insert x S := by
    intro x
    ext z
    simp only [mem_optFinset, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi1, hi2⟩
      refine Fin.lastCases (fun _ h2 ↦ Or.inl (by simpa [v] using h2.symm))
        (fun j _ h2 ↦ Or.inr (by
          have h2' : (v₀ j).2 = z := by simpa [v] using h2
          rw [← h2']; exact (S.equivFin.symm j).2)) i hi1 hi2
    · rintro (rfl | hzS)
      · by_cases hz : z ∈ S
        · exact ⟨Fin.castSucc (S.equivFin ⟨z, hz⟩), by simp [v, v₀], by simp [v, v₀]⟩
        · exact ⟨Fin.last m, by simp [v, hz], by simp [v]⟩
      · exact ⟨Fin.castSucc (S.equivFin ⟨z, hzS⟩), by simp [v, v₀], by simp [v, v₀]⟩
  have hmeas_v : Measurable fun x : ℝ ↦ v (g x) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    refine j.lastCases (motive := fun j ↦ Measurable fun x : ℝ ↦ v (g x) j) ?_ (fun k ↦ ?_)
    · simp only [v, Fin.snoc_last]
      have hset : MeasurableSet {x : ℝ | g x ∈ S} :=
        (Finset.finite_toSet S).measurableSet.preimage hg
      have hdec : (fun x : ℝ ↦ decide (g x ∉ S)) =
          fun x ↦ if g x ∈ S then false else true := by
        ext x; by_cases hx : g x ∈ S <;> simp [hx]
      have hdec_meas : Measurable (fun x : ℝ ↦ decide (g x ∉ S)) := by
        rw [hdec]; exact Measurable.ite hset measurable_const measurable_const
      exact hdec_meas.prodMk hg
    · simp only [v, Fin.snoc_castSucc]; exact measurable_const
  rw [measurable_pointConfig_iff]
  intro Λ _ hΛm
  have heq : (fun p : ℝ × (ℕ → ℝ) ↦
      ((PointConfig.ofFinset (renyiRun a b fuel (insert (g p.1) S) p.2)).pts ∩ Λ).ncard) =
      fun p ↦ ∑ i : Fin ((m + 1) + fuel),
        if (renyiRunVec a b fuel (m + 1) (v (g p.1)) p.2 i).1 then
          if (renyiRunVec a b fuel (m + 1) (v (g p.1)) p.2 i).2 ∈ Λ then 1 else 0
        else 0 := by
    ext p
    have hrun := optFinset_renyiRunVec_and_distinct fuel (m + 1) (v (g p.1)) p.2
      (hv (g p.1)) (hopt (g p.1) ▸ hins p.1)
    rw [hopt (g p.1)] at hrun
    have hfin : ((optFinset (renyiRunVec a b fuel (m + 1) (v (g p.1)) p.2) : Set ℝ) ∩ Λ) =
        ((optFinset (renyiRunVec a b fuel (m + 1) (v (g p.1)) p.2)).filter (· ∈ Λ) : Finset ℝ) := by
      ext y; simp
    rw [PointConfig.pts_ofFinset, ← hrun.1, hfin, Set.ncard_coe_finset,
      Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hsum : (∑ y ∈ optFinset (renyiRunVec a b fuel (m + 1) (v (g p.1)) p.2) with y ∈ Λ, 1) =
        ∑ y ∈ optFinset (renyiRunVec a b fuel (m + 1) (v (g p.1)) p.2),
          if y ∈ Λ then 1 else 0 := by
      simp
    rw [hsum, sum_optFinset_eq_of_distinctActive hrun.2 (fun y ↦ if y ∈ Λ then (1 : ℕ) else 0),
      ← Finset.sum_filter]
  rw [heq]
  have hvec : Measurable fun p : ℝ × (ℕ → ℝ) ↦
      renyiRunVec a b fuel (m + 1) (v (g p.1)) p.2 :=
    (measurable_renyiRunVec fuel (m + 1)).comp
      (measurable_const.prodMk (measurable_const.prodMk
        ((hmeas_v.comp measurable_fst).prodMk measurable_snd)))
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hi := (measurable_pi_apply i).comp hvec
  exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp hi) measurable_const)
    (Measurable.ite (hΛm.preimage (measurable_snd.comp hi)) measurable_const measurable_const)
    measurable_const

theorem measurable_renyiRun_pointConfig_map_reflect (a b : ℝ) (fuel : ℕ) {S : Finset ℝ}
    (hS : IsValidCarSet a b S) :
    Measurable fun ω : ℕ → ℝ ↦
      PointConfig.ofFinset
        ((renyiRun a b fuel S ω).map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩) := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ hΛb hΛm
  let r : ℝ → ℝ := fun y ↦ a + b - 1 - y
  have hr_meas : Measurable r := measurable_const.sub measurable_id
  let Λ' : Set ℝ := r ⁻¹' Λ
  have hΛ'b : IsBounded Λ' := by
    rw [Metric.isBounded_iff] at hΛb ⊢
    rcases hΛb with ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    have hdist : dist x y = dist (r x) (r y) := by
      simp only [Real.dist_eq, r]
      rw [show (a + b - 1 - x) - (a + b - 1 - y) = -(x - y) by ring, abs_neg]
    rw [hdist]
    exact hC hx hy
  have hΛ'm : MeasurableSet Λ' := hΛm.preimage hr_meas
  have hmain := (measurable_ncard_inter_of_isBounded hΛ'b hΛ'm).comp
    (measurable_renyiRun_pointConfig_fixed a b fuel hS)
  have heq : (fun ω : ℕ → ℝ ↦
      ((PointConfig.ofFinset
        ((renyiRun a b fuel S ω).map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩)).pts ∩
          Λ).ncard) =
      fun ω ↦ ((PointConfig.ofFinset (renyiRun a b fuel S ω)).pts ∩ Λ').ncard := by
    ext ω
    simp only [PointConfig.pts_ofFinset]
    have himg : ((renyiRun a b fuel S ω).map
          ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩ : Set ℝ) ∩ Λ =
        r '' ((renyiRun a b fuel S ω : Set ℝ) ∩ Λ') := by
      ext z
      simp only [Finset.coe_map, Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Λ',
        Set.mem_preimage]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩; exact ⟨y, ⟨hy, hz⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hy'⟩
    rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ by dsimp [r] at h; linarith)]
  rw [heq]
  exact hmain

/-- Joint measurability of `(a, b, ω) ↦ renyiPointConfig a b ω`. -/
@[fun_prop]
theorem measurable_renyiPointConfig_uncurry :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiPointConfig p.1 p.2.1 p.2.2 := by
  classical
  rw [measurable_pointConfig_iff]
  intro Λ _ hΛm
  have heq : (fun p : ℝ × ℝ × (ℕ → ℝ) ↦ ((renyiPointConfig p.1 p.2.1 p.2.2).pts ∩ Λ).ncard) =
      fun p ↦ Nat.floor (∑ y ∈ renyiFinset p.1 p.2.1 p.2.2,
        if y ∈ Λ then (1 : ℝ) else 0) := by
    ext p
    have hfin : ((renyiFinset p.1 p.2.1 p.2.2 : Set ℝ) ∩ Λ) =
        ((renyiFinset p.1 p.2.1 p.2.2).filter (· ∈ Λ) : Finset ℝ) := by
      ext y; simp
    rw [pts_renyiPointConfig, hfin, Set.ncard_coe_finset]
    have hsum : (∑ y ∈ renyiFinset p.1 p.2.1 p.2.2, if y ∈ Λ then (1 : ℝ) else 0) =
        ((renyiFinset p.1 p.2.1 p.2.2).filter (· ∈ Λ)).card := by
      simp
    rw [hsum, Nat.floor_natCast]
  rw [heq]
  exact Nat.measurable_floor.comp
    (measurable_sum_renyiFinset_uncurry (Measurable.ite hΛm measurable_const measurable_const))

/-- Measurability of `renyiPointConfig a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop]
theorem measurable_renyiPointConfig (a b : ℝ) : Measurable (renyiPointConfig a b) :=
  measurable_renyiPointConfig_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Joint measurability of `(a, b, ω) ↦ renyiCount a b ω`. -/
@[fun_prop]
theorem measurable_renyiCount_uncurry :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiCount p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiCount p.1 p.2.1 p.2.2) =
      fun p ↦ Nat.floor (∑ _y ∈ renyiFinset p.1 p.2.1 p.2.2, (1 : ℝ)) := by
    ext p; simp [renyiCount_def]
  rw [heq]
  exact Nat.measurable_floor.comp (measurable_sum_renyiFinset_uncurry measurable_const)

/-- Measurability of `renyiCount a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop]
theorem measurable_renyiCount (a b : ℝ) : Measurable (renyiCount a b) :=
  measurable_renyiCount_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem pointConfig_window_ofFinset (S : Finset ℝ) (Λ : Set ℝ) [DecidablePred (· ∈ Λ)] :
    (PointConfig.ofFinset S).window Λ = PointConfig.ofFinset (S.filter (· ∈ Λ)) := by
  ext z; simp [PointConfig.pts_window, PointConfig.pts_ofFinset]

/-- Counting functional on `PointConfig ℝ` over `[a, b]`. -/
noncomputable def pointConfigCount (a b : ℝ) (ξ : PointConfig ℝ) : ℕ :=
  windowCount (Set.Icc a b) ξ

theorem pointConfigCount_def (a b : ℝ) (ξ : PointConfig ℝ) :
    pointConfigCount a b ξ = windowCount (Set.Icc a b) ξ := (rfl)

@[fun_prop]
theorem measurable_pointConfigCount (a b : ℝ) : Measurable (pointConfigCount a b) :=
  measurable_windowCount_of_isBounded (Metric.isBounded_Icc a b) measurableSet_Icc

theorem pointConfigCount_ofFinset_subset {a b : ℝ} {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a (b - 1)) :
    pointConfigCount a b (PointConfig.ofFinset S) = S.card := by
  rw [pointConfigCount_def, windowCount_def]
  dsimp only
  rw [PointConfig.pts_ofFinset]
  have hinter : (S : Set ℝ) ∩ Set.Icc a b = (S : Set ℝ) := by
    refine Set.inter_eq_left.mpr (hS.trans (Set.Icc_subset_Icc_right (by linarith)))
  rw [hinter, Set.ncard_coe_finset]

/-- Real-valued finite-window sum `∑ y ∈ ξ.windowFinset [a, b], f y` on `PointConfig ℝ`. -/
noncomputable def pointConfigSum (a b : ℝ) (f : ℝ → ℝ) (ξ : PointConfig ℝ) : ℝ :=
  ∑ y ∈ ξ.windowFinset (Metric.isBounded_Icc a b), f y

theorem pointConfigSum_def (a b : ℝ) (f : ℝ → ℝ) (ξ : PointConfig ℝ) :
    pointConfigSum a b f ξ = ∑ y ∈ ξ.windowFinset (Metric.isBounded_Icc a b), f y := (rfl)

theorem pointConfigSum_ofFinset_subset {a b : ℝ} (f : ℝ → ℝ) {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a (b - 1)) :
    pointConfigSum a b f (PointConfig.ofFinset S) = ∑ y ∈ S, f y := by
  rw [pointConfigSum_def]
  have heq : (PointConfig.ofFinset S).windowFinset (Metric.isBounded_Icc a b) = S := by
    apply Finset.coe_injective
    rw [PointConfig.coe_windowFinset, PointConfig.pts_ofFinset]
    exact Set.inter_eq_left.mpr (hS.trans (Set.Icc_subset_Icc_right (by linarith)))
  rw [heq]

/-- Measurability of `pointConfigSum a b f` on `PointConfig ℝ` for any measurable `f : ℝ → ℝ`. -/
theorem measurable_pointConfigSum (a b : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (pointConfigSum a b f) := by
  let fp : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (f x) 0)
  let fn : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max ((-f) x) 0)
  have hfp : Measurable fp := (hf.max measurable_const).ennreal_ofReal
  have hfn : Measurable fn := (hf.neg.max measurable_const).ennreal_ofReal
  have htoMeas : Measurable fun ξ : PointConfig ℝ ↦ (ξ.window (Set.Icc a b)).toMeasure :=
    PointConfig.measurable_toMeasure.comp (measurable_window_of_measurableSet measurableSet_Icc)
  have heq : pointConfigSum a b f = fun ξ : PointConfig ℝ ↦
      (∫⁻ x, fp x ∂(ξ.window (Set.Icc a b)).toMeasure).toReal -
        (∫⁻ x, fn x ∂(ξ.window (Set.Icc a b)).toMeasure).toReal := by
    ext ξ
    let S := ξ.windowFinset (Metric.isBounded_Icc a b)
    have hpts : (ξ.window (Set.Icc a b)).pts = (S : Set ℝ) := by
      rw [PointConfig.pts_window, PointConfig.coe_windowFinset]
    have hlint : ∀ {g : ℝ → ℝ}, Measurable g → (∀ x, 0 ≤ g x) →
        (∫⁻ x, ENNReal.ofReal (g x) ∂(ξ.window (Set.Icc a b)).toMeasure).toReal =
          ∑ x ∈ S, g x := by
      intro g hg hg0
      rw [PointConfig.lintegral_toMeasure _ hg.ennreal_ofReal]
      have htsum : (∑' x : (ξ.window (Set.Icc a b)).pts, ENNReal.ofReal (g x.1)) =
          ∑ x ∈ S, ENNReal.ofReal (g x) := by
        have hcoe : (∑' x : (ξ.window (Set.Icc a b)).pts, ENNReal.ofReal (g x.1)) =
            ∑' x : (S : Set ℝ), ENNReal.ofReal (g x.1) := by
          let e : (ξ.window (Set.Icc a b)).pts ≃ (S : Set ℝ) :=
            ⟨fun x ↦ ⟨x.1, hpts ▸ x.2⟩, fun x ↦ ⟨x.1, hpts.symm ▸ x.2⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          exact e.tsum_eq fun x : (S : Set ℝ) ↦ ENNReal.ofReal (g x.1)
        rw [hcoe, tsum_fintype]
        convert Finset.sum_coe_sort S fun x ↦ ENNReal.ofReal (g x)
      rw [htsum, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (hg0 x)
    rw [hlint (hf.max measurable_const) (fun x ↦ le_max_right _ _),
      hlint (hf.neg.max measurable_const) (fun x ↦ le_max_right _ _),
      ← Finset.sum_sub_distrib, pointConfigSum_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change f x = max (f x) 0 - max (-f x) 0
    rcases le_total (f x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
  rw [heq]
  exact ((Measure.measurable_lintegral hfp).comp htoMeas).ennreal_toReal.sub
    ((Measure.measurable_lintegral hfn).comp htoMeas).ennreal_toReal

end Papers.arxiv_2301_12115
