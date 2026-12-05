module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2307_15822.LatticesAndLP

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Infinite-Configuration Energy, Density, and Periodic Configurations

Formalizes the infinite-configuration energy framework of Section 1 of Hardin and Tenpas,
*Universally Optimal Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), including finite
and multiset pairwise energies, combinatorial point-deletion and point-duplication bounds, closed
cubes `[0, L]^d`, locally finite infinite configurations, density, lower and average `f`-energy,
infinite-configuration optimality and universal optimality (both unrestricted and relative to a
family `S`), `N`-point `Λ`-periodic configurations, and the formula expressing the average
`f`-energy of a periodic configuration in terms of its `F_{f, Λ}`-periodic energy, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.summable_ne_zero_of_isRapidDecay`: summability of `f (‖v‖ ^ 2)` over
  nonzero vectors of a full lattice under `IsRapidDecay`.
* `Papers.arxiv_2307_15822.configEnergy`, `Papers.arxiv_2307_15822.multisetEnergy`,
  `Papers.arxiv_2307_15822.minEnergyOn`, `Papers.arxiv_2307_15822.minEnergyOn_mono_points`,
  `Papers.arxiv_2307_15822.sum_configEnergy_snoc`,
  `Papers.arxiv_2307_15822.minEnergyOn_add_points_duplication`: finite-configuration and multiset
  `f`-energies, minimal `N`-point `f`-energy on `X ⊆ ℝ^d`, and point-deletion/duplication bounds.
* `Papers.arxiv_2307_15822.cube`, `Papers.arxiv_2307_15822.volume_cube_toReal`: closed cubes
  `[0, L]^d ⊆ ℝ^d` and basic measure/scaling identities.
* `Papers.arxiv_2307_15822.InfiniteConfig`, `Papers.arxiv_2307_15822.HasDensity`,
  `Papers.arxiv_2307_15822.lowerEnergy`, `Papers.arxiv_2307_15822.HasAverageEnergy`,
  `Papers.arxiv_2307_15822.IsInfiniteOptimal`,
  `Papers.arxiv_2307_15822.IsInfiniteOptimalAmong`,
  `Papers.arxiv_2307_15822.IsInfiniteUniversallyOptimal`,
  `Papers.arxiv_2307_15822.IsInfiniteUniversallyOptimalAmong`: locally finite infinite
  configurations in `ℝ^d`, density, lower and average `f`-energy, and optimality notions.
* `Papers.arxiv_2307_15822.periodicConfig`, `Papers.arxiv_2307_15822.latticeConfig`,
  `Papers.arxiv_2307_15822.periodicConfig_eq_latticeConfig_of_isCosetReps`: `N`-point
  `Λ`-periodic configurations and full lattices as infinite configurations.
* `Papers.arxiv_2307_15822.periodicConfig_hasDensity`,
  `Papers.arxiv_2307_15822.periodictoaverage`,
  `Papers.arxiv_2307_15822.IsLatticeUniversallyOptimal.isInfiniteUniversallyOptimalAmong`:
  density and average `f`-energy of `N`-point `Λ`-periodic configurations and equivalence with
  periodic optimality among `N`-point `Λ`-periodic configurations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 1 (lines 291–317): `InfiniteConfig`, `HasDensity`, `lowerEnergy`, `HasAverageEnergy`,
  `IsInfiniteOptimal`, `IsInfiniteOptimalAmong`, `IsInfiniteUniversallyOptimal`,
  `IsInfiniteUniversallyOptimalAmong`, `periodicConfig`, `latticeConfig`.
* Section 1 (`\label{periodictoaverage}`, lines 318–327): `periodicConfig_hasDensity`,
  `periodictoaverage`, `isOptimalConfig_iff_isInfiniteOptimalAmong_periodic`,
  `isLatticeUniversallyOptimal_iff_isInfiniteUniversallyOptimalAmong_periodic`,
  `IsLatticeUniversallyOptimal.isInfiniteUniversallyOptimalAmong`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Filter MeasureTheory Module Submodule
open scoped Pointwise Topology

/-! ### 1. Finite Energy, Minimal Energy on a Set, and Infinite Configurations -/

section FiniteAndInfiniteConfigs

/-- Summability of `v ↦ f (‖v‖ ^ 2)` over nonzero lattice vectors under `IsRapidDecay`. -/
theorem summable_ne_zero_of_isRapidDecay {d : ℕ} {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Summable fun v : {v : Λ // (v : EuclideanSpace ℝ (Fin d)) ≠ 0} ↦
      f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
  have h0 := (summable_periodizePotential_of_isRapidDecay hf Λ 0).comp_injective
    (Subtype.coe_injective (α := Λ) (p := fun v : Λ ↦ (v : EuclideanSpace ℝ (Fin d)) ≠ 0))
  exact h0.congr fun v ↦ by simp

/-- Pairwise `f`-energy of a finite indexed configuration `ω : Fin n → ℝ^d`. -/
def configEnergy {d n : ℕ} (f : ℝ → ℝ) (ω : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f (‖ω i - ω j‖ ^ 2)

/-- Definitional unfolding of `configEnergy`. -/
theorem configEnergy_def {d n : ℕ} (f : ℝ → ℝ) (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    configEnergy f ω = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f (‖ω i - ω j‖ ^ 2) := rfl

/-- Agreement between `configEnergy f` and `periodicEnergy (fun x ↦ f (‖x‖ ^ 2))`. -/
theorem configEnergy_eq_periodicEnergy {d n : ℕ} (f : ℝ → ℝ)
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    configEnergy f ω = periodicEnergy (fun x ↦ f (‖x‖ ^ 2)) ω := rfl

/-- Nonnegativity of `configEnergy` when `f ≥ 0` on `[0, ∞)`. -/
theorem configEnergy_nonneg {d n : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r)
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ configEnergy f ω :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ (sq_nonneg _)

/-- Pairwise `f`-energy of a finite multiset `m` of points in `ℝ^d`. -/
def multisetEnergy {d : ℕ} (f : ℝ → ℝ) (m : Multiset (EuclideanSpace ℝ (Fin d))) : ℝ := by
  classical
  exact (m.map fun x ↦ ((m.erase x).map fun y ↦ f (‖x - y‖ ^ 2)).sum).sum

/-- Definitional unfolding of `multisetEnergy`. -/
theorem multisetEnergy_def {d : ℕ} (f : ℝ → ℝ) (m : Multiset (EuclideanSpace ℝ (Fin d))) :
    multisetEnergy f m =
      by classical exact (m.map fun x ↦ ((m.erase x).map fun y ↦ f (‖x - y‖ ^ 2)).sum).sum := rfl

/-- `multisetEnergy` agrees with the double sum over any finite set `s` mapped into `ℝ^d`. -/
theorem multisetEnergy_map_finset {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ℝ → ℝ) (ω : ι → EuclideanSpace ℝ (Fin d)) :
    multisetEnergy f (s.val.map ω) = ∑ i ∈ s, ∑ j ∈ s.erase i, f (‖ω i - ω j‖ ^ 2) := by
  classical
  rw [multisetEnergy_def, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hins : s.val = i ::ₘ (s.erase i).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase i s), Finset.insert_erase hi]
  rw [hins, Multiset.map_cons, Multiset.erase_cons_head, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum]

/-- `multisetEnergy` agrees with `configEnergy` on `Finset.univ.val.map ω`. -/
theorem multisetEnergy_map_univ {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (ω : ι → EuclideanSpace ℝ (Fin d)) :
    multisetEnergy f (Finset.univ.val.map ω) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, f (‖ω i - ω j‖ ^ 2) :=
  multisetEnergy_map_finset Finset.univ f ω

/-- Nonnegativity of `multisetEnergy` when `f ≥ 0` on `[0, ∞)`. -/
theorem multisetEnergy_nonneg {d : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r)
    (m : Multiset (EuclideanSpace ℝ (Fin d))) : 0 ≤ multisetEnergy f m := by
  classical
  rw [multisetEnergy_def]
  refine Multiset.sum_nonneg fun s hs ↦ ?_
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hs
  refine Multiset.sum_nonneg fun t ht ↦ ?_
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp ht
  exact hf _ (sq_nonneg _)

/-- Minimal `N`-point `f`-energy among configurations contained in `X`. -/
def minEnergyOn {d : ℕ} (f : ℝ → ℝ) (N : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {E | ∃ ω : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ω i ∈ X) ∧ E = configEnergy f ω}

/-- Definitional unfolding of `minEnergyOn`. -/
theorem minEnergyOn_def {d : ℕ} (f : ℝ → ℝ) (N : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    minEnergyOn f N X =
      sInf {E | ∃ ω : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ω i ∈ X) ∧ E = configEnergy f ω} :=
  rfl

/-- Nonnegativity of `minEnergyOn` when `f ≥ 0` on `[0, ∞)`. -/
theorem minEnergyOn_nonneg {d : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r) (N : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ minEnergyOn f N X := by
  by_cases hne : ({E | ∃ ω : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i, ω i ∈ X) ∧ E = configEnergy f ω}).Nonempty
  · exact le_csInf hne fun _ ⟨ω, _, hE⟩ ↦ hE ▸ configEnergy_nonneg hf ω
  · rw [minEnergyOn_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Upper bound on `minEnergyOn` from any admissible `N`-point configuration in `X`. -/
theorem minEnergyOn_le_configEnergy {d N : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r)
    {X : Set (EuclideanSpace ℝ (Fin d))} {ω : Fin N → EuclideanSpace ℝ (Fin d)}
    (hω : ∀ i, ω i ∈ X) : minEnergyOn f N X ≤ configEnergy f ω :=
  csInf_le ⟨0, fun _ ⟨_, _, hE⟩ ↦ hE ▸ configEnergy_nonneg hf _⟩ ⟨ω, hω, rfl⟩

/-- Existence of an `N`-point configuration in `X` within `ε > 0` of `minEnergyOn f N X`. -/
theorem exists_config_near_minEnergyOn {d N : ℕ} {f : ℝ → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : N = 0 ∨ X.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ω i ∈ X) ∧
      configEnergy f ω < minEnergyOn f N X + ε := by
  have hne : ({E | ∃ ω : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i, ω i ∈ X) ∧ E = configEnergy f ω}).Nonempty := by
    rcases hX with rfl | ⟨x₀, hx₀⟩
    · exact ⟨configEnergy f Fin.elim0, Fin.elim0, fun i ↦ i.elim0, rfl⟩
    · exact ⟨configEnergy f (fun _ ↦ x₀), fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩
  obtain ⟨_, ⟨ω, hω, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (minEnergyOn f N X) hε)
  exact ⟨ω, hω, hlt⟩

@[simp]
theorem minEnergyOn_zero {d : ℕ} (f : ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    minEnergyOn f 0 X = 0 := by
  have heq : {E | ∃ ω : Fin 0 → EuclideanSpace ℝ (Fin d),
      (∀ i, ω i ∈ X) ∧ E = configEnergy f ω} = {0} := by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨ω, _, hE⟩ ↦ hE.trans (by simp [configEnergy]),
      fun hE ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hE.trans (by simp [configEnergy])⟩⟩
  rw [minEnergyOn_def, heq, csInf_singleton]

/-- Minimal `1`-point energy on any nonempty set vanishes. -/
theorem minEnergyOn_one {d : ℕ} (f : ℝ → ℝ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X.Nonempty) : minEnergyOn f 1 X = 0 := by
  obtain ⟨x₀, hx₀⟩ := hX
  have heq : {E | ∃ ω : Fin 1 → EuclideanSpace ℝ (Fin d),
      (∀ i, ω i ∈ X) ∧ E = configEnergy f ω} = {0} := by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hE⟩ ↦ hE.trans ?_, fun hE ↦ ⟨fun _ ↦ x₀, fun _ ↦ hx₀, hE.trans ?_⟩⟩ <;>
      simp [configEnergy]
  rw [minEnergyOn_def, heq, csInf_singleton]

/-- Set antitonicity of `minEnergyOn`: enlarging `X` to `Y` decreases minimal energy. -/
theorem minEnergyOn_antitone_set {d : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r) (N : ℕ)
    {X Y : Set (EuclideanSpace ℝ (Fin d))} (hX : N = 0 ∨ X.Nonempty) (hXY : X ⊆ Y) :
    minEnergyOn f N Y ≤ minEnergyOn f N X := by
  rcases hX with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine csInf_le_csInf ⟨0, fun _ ⟨_, _, hE⟩ ↦ hE ▸ configEnergy_nonneg hf _⟩
      ⟨configEnergy f (fun _ ↦ x₀), ⟨fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩⟩ ?_
    rintro _ ⟨ω, hω, rfl⟩
    exact ⟨ω, fun i ↦ hXY (hω i), rfl⟩

/-- Translation invariance of `minEnergyOn`. -/
@[simp]
theorem minEnergyOn_translate {d : ℕ} (f : ℝ → ℝ) (N : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    minEnergyOn f N (v +ᵥ X) = minEnergyOn f N X := by
  rw [minEnergyOn_def, minEnergyOn_def]
  congr 1; ext E; constructor
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨fun i ↦ ω i - v, fun i ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hy_eq⟩ := hω i
      dsimp only at hy_eq ⊢; rw [← hy_eq, vadd_eq_add, add_sub_cancel_left]; exact hy
    · simp only [configEnergy_def, sub_sub_sub_cancel_right]
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨fun i ↦ v + ω i, fun i ↦ ⟨ω i, hω i, rfl⟩, ?_⟩
    simp only [configEnergy_def, add_sub_add_left_eq_sub]

/-- Locally finite infinite point configuration in `ℝ^d`, represented by its multiplicity
function `pts : EuclideanSpace ℝ (Fin d) → ℕ`. -/
@[ext]
structure InfiniteConfig (d : ℕ) where
  /-- Multiplicity of each point in `ℝ^d`. -/
  pts : EuclideanSpace ℝ (Fin d) → ℕ
  /-- Local finiteness in open balls centered at `0`. -/
  finite_in_ball : ∀ r > 0, ({x | pts x ≠ 0} ∩ Metric.ball 0 r).Finite

namespace InfiniteConfig

/-- Local finiteness in `Metric.ball 0 r` for all `r : ℝ`. -/
theorem finite_in_ball_all {d : ℕ} (C : InfiniteConfig d) (r : ℝ) :
    ({x | C.pts x ≠ 0} ∩ Metric.ball 0 r).Finite := by
  by_cases hr : 0 < r
  · exact C.finite_in_ball r hr
  · simp [Metric.ball_eq_empty.mpr (not_lt.mp hr)]

/-- Restriction of `C` to `Metric.ball 0 r` as a finite multiset with multiplicities. -/
def restrictBall {d : ℕ} (C : InfiniteConfig d) (r : ℝ) :
    Multiset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact ∑ x ∈ (C.finite_in_ball_all r).toFinset, Multiset.replicate (C.pts x) x

/-- Multiplicity of `y` in `C.restrictBall r`. -/
@[simp]
theorem count_restrictBall {d : ℕ} (C : InfiniteConfig d) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    by classical exact (C.restrictBall r).count y =
      if y ∈ Metric.ball 0 r then C.pts y else 0 := by
  classical
  rw [restrictBall, Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  by_cases hy : y ∈ Metric.ball 0 r
  · simp only [hy, ↓reduceIte]
    by_cases h0 : C.pts y = 0
    · rw [h0, Finset.sum_eq_zero]
      intro x _; split_ifs with hxy
      · subst hxy; exact h0
      · rfl
    · rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy; simp [hxy]
      · intro hy'; exact absurd (by simp [Set.Finite.mem_toFinset, h0, hy]) hy'
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Set.Finite.mem_toFinset] at hx
    split_ifs with hxy
    · exact absurd (hxy ▸ hx.2) hy
    · rfl

/-- Membership in `C.restrictBall r`. -/
@[simp]
theorem mem_restrictBall {d : ℕ} (C : InfiniteConfig d) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ C.restrictBall r ↔ y ∈ Metric.ball 0 r ∧ C.pts y ≠ 0 := by
  classical
  rw [← Multiset.count_pos, count_restrictBall]
  by_cases hy : y ∈ Metric.ball 0 r <;> simp [hy, Nat.pos_iff_ne_zero]

/-- Cardinality of `C.restrictBall r`. -/
def cardInBall {d : ℕ} (C : InfiniteConfig d) (r : ℝ) : ℕ :=
  (C.restrictBall r).card

/-- Definitional unfolding of `InfiniteConfig.cardInBall`. -/
theorem cardInBall_def {d : ℕ} (C : InfiniteConfig d) (r : ℝ) :
    C.cardInBall r = (C.restrictBall r).card := rfl

end InfiniteConfig

/-- The `f`-energy of `C.restrictBall r` bounds `minEnergyOn f (C.cardInBall r) (Metric.ball 0 r)`
from above. -/
theorem minEnergyOn_le_multisetEnergy_restrictBall {d : ℕ} {f : ℝ → ℝ} (hf : ∀ s ≥ 0, 0 ≤ f s)
    (C : InfiniteConfig d) (r : ℝ) :
    minEnergyOn f (C.cardInBall r) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ≤
      multisetEnergy f (C.restrictBall r) := by
  classical
  obtain ⟨l, hl⟩ := Quotient.exists_rep (C.restrictBall r)
  have hlen : l.length = C.cardInBall r := by
    rw [InfiniteConfig.cardInBall_def, ← hl]; rfl
  let e : Fin (C.cardInBall r) ≃ Fin l.length := finCongr hlen.symm
  let ω : Fin (C.cardInBall r) → EuclideanSpace ℝ (Fin d) := fun i ↦ l.get (e i)
  have hmem : ∀ i, ω i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := fun i ↦ by
    have hin : l.get (e i) ∈ C.restrictBall r := by rw [← hl]; exact List.get_mem l (e i)
    exact ((InfiniteConfig.mem_restrictBall C r _).mp hin).1
  refine (minEnergyOn_le_configEnergy hf hmem).trans_eq ?_
  have hmap : Finset.univ.val.map ω = C.restrictBall r := by
    rw [← hl]
    have h1 : (Finset.univ : Finset (Fin (C.cardInBall r))).val =
        (Finset.univ : Finset (Fin l.length)).val.map e.symm := by
      ext i; simp [Multiset.count_univ]
    rw [h1, Multiset.map_map]
    have hcomp : ω ∘ e.symm = l.get := by ext j; simp [ω]
    rw [hcomp]
    change Multiset.map l.get (Multiset.ofList (List.finRange l.length)) = Multiset.ofList l
    rw [Multiset.map_coe, List.map_get_finRange]
  rw [← hmap, multisetEnergy_map_univ, configEnergy_def]

/-- An infinite configuration `C` has density `ρ` if `|C_r| / Vol(B(0, r)) → ρ` as `r → ∞`. -/
def HasDensity {d : ℕ} (C : InfiniteConfig d) (ρ : ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ (C.cardInBall r : ℝ) /
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) atTop (nhds ρ)

@[simp]
theorem hasDensity_iff {d : ℕ} (C : InfiniteConfig d) (ρ : ℝ) :
    HasDensity C ρ ↔ Tendsto (fun r : ℝ ↦ (C.cardInBall r : ℝ) /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) atTop (nhds ρ) := Iff.rfl

/-- Lower `f`-energy of `C`, valued in `EReal` so diverging averages map to `⊤`. -/
def lowerEnergy {d : ℕ} (f : ℝ → ℝ) (C : InfiniteConfig d) : EReal :=
  Filter.liminf (fun r : ℝ ↦ ((multisetEnergy f (C.restrictBall r) /
    (C.cardInBall r : ℝ) : ℝ) : EReal)) atTop

/-- Definitional unfolding of `lowerEnergy`. -/
theorem lowerEnergy_def {d : ℕ} (f : ℝ → ℝ) (C : InfiniteConfig d) :
    lowerEnergy f C = Filter.liminf (fun r : ℝ ↦ ((multisetEnergy f (C.restrictBall r) /
      (C.cardInBall r : ℝ) : ℝ) : EReal)) atTop := rfl

/-- Average `f`-energy of `C` equals `E`. -/
def HasAverageEnergy {d : ℕ} (f : ℝ → ℝ) (C : InfiniteConfig d) (E : ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ multisetEnergy f (C.restrictBall r) / (C.cardInBall r : ℝ)) atTop (nhds E)

@[simp]
theorem hasAverageEnergy_iff {d : ℕ} (f : ℝ → ℝ) (C : InfiniteConfig d) (E : ℝ) :
    HasAverageEnergy f C E ↔
      Tendsto (fun r : ℝ ↦ multisetEnergy f (C.restrictBall r) / (C.cardInBall r : ℝ))
        atTop (nhds E) := Iff.rfl

/-- When the average energy limit `E` exists, `lowerEnergy f C` equals `(E : EReal)`. -/
theorem HasAverageEnergy.lowerEnergy_eq {d : ℕ} {f : ℝ → ℝ} {C : InfiniteConfig d} {E : ℝ}
    (h : HasAverageEnergy f C E) : lowerEnergy f C = (E : EReal) :=
  (EReal.tendsto_coe.mpr h).liminf_eq

/-- Infinite-configuration `f`-optimality of `C'` at density `ρ`. -/
def IsInfiniteOptimal {d : ℕ} (f : ℝ → ℝ) (ρ : ℝ) (C' : InfiniteConfig d) : Prop :=
  ∃ E : ℝ, HasDensity C' ρ ∧ HasAverageEnergy f C' E ∧
    ∀ C : InfiniteConfig d, HasDensity C ρ → (E : EReal) ≤ lowerEnergy f C

@[simp]
theorem isInfiniteOptimal_iff {d : ℕ} (f : ℝ → ℝ) (ρ : ℝ) (C' : InfiniteConfig d) :
    IsInfiniteOptimal f ρ C' ↔
      ∃ E : ℝ, HasDensity C' ρ ∧ HasAverageEnergy f C' E ∧
        ∀ C : InfiniteConfig d, HasDensity C ρ → (E : EReal) ≤ lowerEnergy f C := Iff.rfl

/-- Infinite-configuration `f`-optimality of `C'` at density `ρ` among configurations in `S`. -/
def IsInfiniteOptimalAmong {d : ℕ} (f : ℝ → ℝ) (ρ : ℝ) (S : Set (InfiniteConfig d))
    (C' : InfiniteConfig d) : Prop :=
  C' ∈ S ∧ ∃ E : ℝ, HasDensity C' ρ ∧ HasAverageEnergy f C' E ∧
    ∀ C ∈ S, HasDensity C ρ → (E : EReal) ≤ lowerEnergy f C

@[simp]
theorem isInfiniteOptimalAmong_iff {d : ℕ} (f : ℝ → ℝ) (ρ : ℝ) (S : Set (InfiniteConfig d))
    (C' : InfiniteConfig d) :
    IsInfiniteOptimalAmong f ρ S C' ↔
      C' ∈ S ∧ ∃ E : ℝ, HasDensity C' ρ ∧ HasAverageEnergy f C' E ∧
        ∀ C ∈ S, HasDensity C ρ → (E : EReal) ≤ lowerEnergy f C := Iff.rfl

theorem isInfiniteOptimalAmong_univ_iff {d : ℕ} (f : ℝ → ℝ) (ρ : ℝ) (C' : InfiniteConfig d) :
    IsInfiniteOptimalAmong f ρ Set.univ C' ↔ IsInfiniteOptimal f ρ C' := by
  simp [IsInfiniteOptimalAmong, IsInfiniteOptimal]

/-- Infinite-configuration universal optimality of `C'` at density `ρ` (`f_a`-optimal for all
Gaussian profiles `r ↦ exp (-a * r)` with `a > 0`). -/
def IsInfiniteUniversallyOptimal {d : ℕ} (ρ : ℝ) (C' : InfiniteConfig d) : Prop :=
  ∀ a > 0, IsInfiniteOptimal (fun r ↦ Real.exp (-a * r)) ρ C'

@[simp]
theorem isInfiniteUniversallyOptimal_iff {d : ℕ} (ρ : ℝ) (C' : InfiniteConfig d) :
    IsInfiniteUniversallyOptimal ρ C' ↔
      ∀ a > 0, IsInfiniteOptimal (fun r ↦ Real.exp (-a * r)) ρ C' := Iff.rfl

/-- Infinite-configuration universal optimality of `C'` at density `ρ` among configurations in a
subset `S : Set (InfiniteConfig d)`. -/
def IsInfiniteUniversallyOptimalAmong {d : ℕ} (ρ : ℝ) (S : Set (InfiniteConfig d))
    (C' : InfiniteConfig d) : Prop :=
  ∀ a > 0, IsInfiniteOptimalAmong (fun r ↦ Real.exp (-a * r)) ρ S C'

@[simp]
theorem isInfiniteUniversallyOptimalAmong_iff {d : ℕ} (ρ : ℝ) (S : Set (InfiniteConfig d))
    (C' : InfiniteConfig d) :
    IsInfiniteUniversallyOptimalAmong ρ S C' ↔
      ∀ a > 0, IsInfiniteOptimalAmong (fun r ↦ Real.exp (-a * r)) ρ S C' := Iff.rfl

theorem isInfiniteUniversallyOptimalAmong_univ_iff {d : ℕ} (ρ : ℝ) (C' : InfiniteConfig d) :
    IsInfiniteUniversallyOptimalAmong ρ Set.univ C' ↔ IsInfiniteUniversallyOptimal ρ C' := by
  simp [IsInfiniteUniversallyOptimalAmong, IsInfiniteUniversallyOptimal]

/-- The `N`-point `Λ`-periodic configuration generated by `ω : Fin N → ℝ^d`. -/
def periodicConfig {d N : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] (ω : Fin N → EuclideanSpace ℝ (Fin d)) : InfiniteConfig d where
  pts y := Nat.card {i : Fin N // y - ω i ∈ Λ}
  finite_in_ball r _ := by
    have hfin (i : Fin N) :
        ((fun v ↦ ω i + v) '' (Metric.ball (-ω i) r ∩
          (Λ : Set (EuclideanSpace ℝ (Fin d))))).Finite :=
      (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
        Metric.isBounded_ball Λ.toAddSubgroup.isClosed_of_discreteTopology).image _
    refine (Set.finite_iUnion hfin).subset fun y ⟨hne, hyb⟩ ↦ ?_
    obtain ⟨i, hi⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).1
    refine Set.mem_iUnion.mpr ⟨i, y - ω i, ⟨?_, hi⟩, add_sub_cancel (ω i) y⟩
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] using hyb

/-- Point multiplicity formula for `periodicConfig Λ ω`. -/
@[simp]
theorem periodicConfig_pts {d N : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] (ω : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    (periodicConfig Λ ω).pts y = Nat.card {i : Fin N // y - ω i ∈ Λ} := rfl

/-- The lattice `Λ` viewed as a `1`-point `Λ`-periodic configuration. -/
def latticeConfig {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] : InfiniteConfig d :=
  periodicConfig Λ (fun _ : Fin 1 ↦ 0)

/-- Definitional unfolding of `latticeConfig`. -/
theorem latticeConfig_def {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] :
    latticeConfig Λ = periodicConfig Λ (fun _ : Fin 1 ↦ 0) := rfl

/-- Point multiplicity formula for `latticeConfig Λ`. -/
@[simp]
theorem latticeConfig_pts {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] (y : EuclideanSpace ℝ (Fin d)) :
    (latticeConfig Λ).pts y = by classical exact if y ∈ Λ then 1 else 0 := by
  classical
  rw [latticeConfig_def, periodicConfig_pts]
  by_cases hy : y ∈ Λ
  · simp only [hy, ↓reduceIte]
    have : Unique {i : Fin 1 // y - (0 : EuclideanSpace ℝ (Fin d)) ∈ Λ} :=
      ⟨⟨⟨0, by simpa using hy⟩⟩, fun ⟨i, _⟩ ↦ Subtype.ext (Fin.eq_zero i)⟩
    exact Nat.card_unique
  · simp only [hy, ↓reduceIte]
    have : IsEmpty {i : Fin 1 // y - (0 : EuclideanSpace ℝ (Fin d)) ∈ Λ} :=
      ⟨fun ⟨_, h⟩ ↦ hy (by simpa using h)⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)

/-- If `Φ ≤ Λ` and `ω` is a system of coset representatives for `Λ ⧸ Φ`, then the `Φ`-periodic
configuration generated by `ω` coincides with `latticeConfig Λ`. -/
theorem periodicConfig_eq_latticeConfig_of_isCosetReps {d κ : ℕ}
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology Φ] [DiscreteTopology Λ]
    (hΦΛ : Φ ≤ Λ) {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ Λ ω) :
    periodicConfig Φ ω = latticeConfig Λ := by
  classical
  ext y
  rw [periodicConfig_pts, latticeConfig_pts]
  by_cases hy : y ∈ Λ
  · simp only [hy, ↓reduceIte]
    obtain ⟨i₀, hi₀, huniq⟩ := hω.2 y hy
    have : Unique {i : Fin κ // y - ω i ∈ Φ} :=
      ⟨⟨⟨i₀, hi₀⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (huniq i hi)⟩
    exact Nat.card_unique
  · simp only [hy, ↓reduceIte]
    have : IsEmpty {i : Fin κ // y - ω i ∈ Φ} := ⟨fun ⟨i, hi⟩ ↦ hy ?_⟩
    · exact Nat.card_eq_zero.mpr (Or.inl this)
    · rw [show y = (y - ω i) + ω i by abel]
      exact add_mem (hΦΛ hi) (hω.1 i)

end FiniteAndInfiniteConfigs

/-! ### 2. Density and Average Energy of Periodic Configurations -/

section PeriodicAverage

private lemma ballSub_finite {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    {v : Λ | x + (v : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 r}.Finite := by
  have hfin : (Metric.ball (-x) r ∩ (Λ : Set (EuclideanSpace ℝ (Fin d)))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_ball Λ.toAddSubgroup.isClosed_of_discreteTopology
  refine (hfin.preimage Subtype.coe_injective.injOn).subset fun v hv ↦ ⟨?_, v.2⟩
  simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] using hv

private def ballFinset {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Finset Λ :=
  (ballSub_finite Λ x r).toFinset

private lemma mem_ballFinset {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Λ) :
    v ∈ ballFinset Λ x r ↔ x + (v : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball 0 r := by
  simp [ballFinset]

private lemma pairwiseDisjoint_prodMk {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    Set.PairwiseDisjoint (s : Set α) (fun i ↦ (f i).image (Prod.mk i)) := by
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
  obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
  exact hij (Prod.mk.inj heq).1.symm

private lemma periodicConfig_restrictBall_eq {d N : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    by
      classical
      exact (periodicConfig Λ ω).restrictBall r =
        (Finset.univ.biUnion fun i : Fin N ↦
          (ballFinset Λ (ω i) r).image (Prod.mk i)).val.map
          (fun p : Fin N × Λ ↦ ω p.1 + (p.2 : EuclideanSpace ℝ (Fin d))) := by
  classical
  ext y
  rw [InfiniteConfig.count_restrictBall, periodicConfig_pts]
  let S : Finset (Fin N × Λ) :=
    Finset.univ.biUnion fun i : Fin N ↦ (ballFinset Λ (ω i) r).image (Prod.mk i)
  have hcount : (S.val.map fun p : Fin N × Λ ↦ ω p.1 + (p.2 : EuclideanSpace ℝ (Fin d))).count y =
      ∑ p ∈ S, if ω p.1 + (p.2 : EuclideanSpace ℝ (Fin d)) = y then 1 else 0 := by
    rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [eq_comm]
  rw [hcount, Finset.sum_biUnion (pairwiseDisjoint_prodMk _ _)]
  have himg (i : Fin N) : ∑ p ∈ (ballFinset Λ (ω i) r).image (Prod.mk i),
      (if ω p.1 + (p.2 : EuclideanSpace ℝ (Fin d)) = y then (1 : ℕ) else 0) =
      ∑ v ∈ ballFinset Λ (ω i) r,
        if ω i + (v : EuclideanSpace ℝ (Fin d)) = y then 1 else 0 :=
    Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  simp_rw [himg]
  by_cases hy : y ∈ Metric.ball 0 r
  · simp only [hy, ↓reduceIte, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : y - ω i ∈ Λ
    · simp only [hmem, ↓reduceIte]
      have hv : (⟨y - ω i, hmem⟩ : Λ) ∈ ballFinset Λ (ω i) r := by
        rw [mem_ballFinset]; simpa [add_sub_cancel] using hy
      rw [Finset.sum_eq_single ⟨y - ω i, hmem⟩]
      · simp
      · intro v _ hvne
        have hne : ω i + (v : EuclideanSpace ℝ (Fin d)) ≠ y := fun heq ↦
          hvne (Subtype.ext (show (v : EuclideanSpace ℝ (Fin d)) = y - ω i by rw [← heq]; abel))
        simp [hne]
      · intro h'; exact absurd hv h'
    · simp only [hmem, ↓reduceIte]
      exact (Finset.sum_eq_zero fun v _ ↦ by
        simp [show ω i + (v : EuclideanSpace ℝ (Fin d)) ≠ y from fun heq ↦
          hmem (by rw [← heq, add_sub_cancel_left]; exact v.2)]).symm
  · simp only [hy, ↓reduceIte]
    exact (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v hv ↦ by
      rw [mem_ballFinset] at hv
      simp [show ω i + (v : EuclideanSpace ℝ (Fin d)) ≠ y from fun heq ↦ hy (heq ▸ hv)]).symm

private lemma periodicConfig_cardInBall_eq {d N : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (periodicConfig Λ ω).cardInBall r = ∑ i : Fin N, (ballFinset Λ (ω i) r).card := by
  classical
  rw [InfiniteConfig.cardInBall_def, periodicConfig_restrictBall_eq, Multiset.card_map,
    Finset.card_val, Finset.card_biUnion (pairwiseDisjoint_prodMk _ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
    (Prod.mk.inj h).2

/-- Strict positivity of the volume of the unit ball in `ℝ^d` (`d ≥ 1`). -/
theorem volume_unitBall_toReal_pos {d : ℕ} (_hd : 1 ≤ d) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
  ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    Metric.isBounded_ball.measure_lt_top.ne

/-- Scaling formula `(volume (Metric.ball 0 r)).toReal = r ^ d * (volume (Metric.ball 0 1)).toReal`
for `d ≥ 1` and `r ≥ 0`. -/
theorem volume_ball_toReal_eq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]

private lemma ballFinset_card_bounds {d : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ M > 0, ∀ r > M,
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r - M))).toReal ≤
        ((ballFinset Λ x r).card : ℝ) * ZLattice.covolume Λ ∧
      ((ballFinset Λ x r).card : ℝ) * ZLattice.covolume Λ ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + M))).toReal := by
  let b := Module.Free.chooseBasis ℤ Λ
  let b' := b.ofZLatticeBasis ℝ Λ
  let D := ZSpan.fundamentalDomain b'
  have hspan : Submodule.span ℤ (Set.range b') = Λ := b.ofZLatticeBasis_span ℝ
  have hD_bdd : Bornology.IsBounded D := ZSpan.fundamentalDomain_isBounded b'
  obtain ⟨M, hMpos, hM⟩ := hD_bdd.subset_closedBall_lt 0 0
  have hD_meas : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet b'
  have hcov : volume D = ENNReal.ofReal (ZLattice.covolume Λ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain b volume), measureReal_def,
      ENNReal.ofReal_toReal hD_bdd.measure_lt_top.ne]
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  have hdisj : Pairwise (fun u v : Λ ↦
      Disjoint ((x + (u : EuclideanSpace ℝ (Fin d))) +ᵥ D)
        ((x + (v : EuclideanSpace ℝ (Fin d))) +ᵥ D)) := by
    intro u v huv; rw [Set.disjoint_left]; rintro z ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, heq⟩
    have huv_mem : (u : EuclideanSpace ℝ (Fin d)) - v ∈ Submodule.span ℤ (Set.range b') :=
      (SetLike.ext_iff.mp hspan _).mpr (sub_mem u.2 v.2)
    have hmem : (⟨(u : EuclideanSpace ℝ (Fin d)) - v, huv_mem⟩ :
        Submodule.span ℤ (Set.range b')) +ᵥ d₁ = d₂ := by
      change ((u : EuclideanSpace ℝ (Fin d)) - v) + d₁ = d₂
      have heq' : (x + (v : EuclideanSpace ℝ (Fin d))) + d₂ =
          (x + (u : EuclideanSpace ℝ (Fin d))) + d₁ := heq
      calc (u : EuclideanSpace ℝ (Fin d)) - v + d₁
          = (x + (u : EuclideanSpace ℝ (Fin d))) + d₁ - (x + (v : EuclideanSpace ℝ (Fin d))) := by
              abel
        _ = (x + (v : EuclideanSpace ℝ (Fin d))) + d₂ - (x + (v : EuclideanSpace ℝ (Fin d))) := by
              rw [← heq']
        _ = d₂ := by abel
    have h0 : (0 : Submodule.span ℤ (Set.range b')) +ᵥ d₁ ∈ D := by rw [zero_vadd]; exact hd₁
    have huv0 := (ZSpan.exist_unique_vadd_mem_fundamentalDomain b' d₁).unique (hmem.symm ▸ hd₂) h0
    exact huv (Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val huv0)))
  have hsum_vol (r : ℝ) :
      ∑ v ∈ ballFinset Λ x r, volume ((x + (v : EuclideanSpace ℝ (Fin d))) +ᵥ D) =
        ((ballFinset Λ x r).card : ENNReal) * ENNReal.ofReal (ZLattice.covolume Λ) := by
    have h1 : ∀ v ∈ ballFinset Λ x r, volume ((x + (v : EuclideanSpace ℝ (Fin d))) +ᵥ D) =
        ENNReal.ofReal (ZLattice.covolume Λ) := fun v _ ↦ by rw [measure_vadd, hcov]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  refine ⟨M, hMpos, fun r _ ↦ ⟨?_, ?_⟩⟩
  · have hsub : Metric.ball 0 (r - M) ⊆
        ⋃ v ∈ ballFinset Λ x r, (x + (v : EuclideanSpace ℝ (Fin d))) +ᵥ D := by
      intro y hy
      obtain ⟨w, hw, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b' (y - x)
      let v : Λ := ⟨-(w : EuclideanSpace ℝ (Fin d)), neg_mem ((SetLike.ext_iff.mp hspan _).mp w.2)⟩
      have hpt : ‖w +ᵥ (y - x)‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hw
      have hy_eq : (x + (v : EuclideanSpace ℝ (Fin d))) +ᵥ (w +ᵥ (y - x)) = y := by
        change (x + -(w : EuclideanSpace ℝ (Fin d))) +
          ((w : EuclideanSpace ℝ (Fin d)) + (y - x)) = y
        abel
      have hv_mem : v ∈ ballFinset Λ x r := by
        rw [mem_ballFinset, Metric.mem_ball, dist_zero_right]
        have hxv : x + (v : EuclideanSpace ℝ (Fin d)) = y - (w +ᵥ (y - x)) := by
          change x + -(w : EuclideanSpace ℝ (Fin d)) =
            y - ((w : EuclideanSpace ℝ (Fin d)) + (y - x)); abel
        rw [hxv]; simp only [Metric.mem_ball, dist_zero_right] at hy
        exact (norm_sub_le y _).trans_lt (by linarith)
      exact Set.mem_iUnion₂.mpr ⟨v, hv_mem, w +ᵥ (y - x), hw, hy_eq⟩
    have hvol := (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq (hsum_vol r))
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hvol
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcov_pos.le] using hreal
  · have hsub : (⋃ v ∈ ballFinset Λ x r, (x + (v : EuclideanSpace ℝ (Fin d))) +ᵥ D) ⊆
        Metric.ball 0 (r + M) := by
      intro z hz
      obtain ⟨v, hv, pt, hpt_mem, rfl⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hz
      rw [mem_ballFinset] at hv
      have hpt : ‖pt‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hpt_mem
      simp only [vadd_eq_add, Metric.mem_ball, dist_zero_right] at hv ⊢
      exact (norm_add_le (x + (v : EuclideanSpace ℝ (Fin d))) pt).trans_lt (by linarith)
    have hbi := measure_biUnion_finset (μ := volume) (s := ballFinset Λ x r)
      (fun u _ v _ huv ↦ hdisj huv) (fun _ _ ↦ hD_meas.const_vadd _)
    have hvol : ((ballFinset Λ x r).card : ENNReal) * ENNReal.ofReal (ZLattice.covolume Λ) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r + M)) := by
      rw [← hsum_vol r, ← hbi]; exact measure_mono hsub
    have hreal := ENNReal.toReal_mono Metric.isBounded_ball.measure_lt_top.ne hvol
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcov_pos.le] using hreal

private lemma tendsto_card_ballFinset_div_vol {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r : ℝ ↦ ((ballFinset Λ x r).card : ℝ) /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal)
      atTop (nhds ((ZLattice.covolume Λ)⁻¹)) := by
  obtain ⟨M, hMpos, hbounds⟩ := ballFinset_card_bounds Λ x
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  have hvpos := volume_unitBall_toReal_pos hd
  have hlim (c : ℝ) : Tendsto (fun r : ℝ ↦ (1 + c / r) ^ d * (ZLattice.covolume Λ)⁻¹)
      atTop (nhds ((ZLattice.covolume Λ)⁻¹)) := by
    have ht : Tendsto (fun r : ℝ ↦ (1 + c / r) ^ d) atTop (nhds ((1 + 0) ^ d)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow d
    simpa using ht.mul_const (ZLattice.covolume Λ)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-M)) (hlim M) ?_ ?_
  · filter_upwards [eventually_gt_atTop M] with r hr
    have hr0 : 0 < r := hMpos.trans hr
    have hl := (hbounds r hr).1
    rw [volume_ball_toReal_eq hd (sub_nonneg.mpr hr.le)] at hl
    rw [volume_ball_toReal_eq hd hr0.le]
    have h1 : (1 + -M / r) ^ d * (ZLattice.covolume Λ)⁻¹ =
        (r - M) ^ d / (ZLattice.covolume Λ * r ^ d) := by
      have : 1 + -M / r = (r - M) / r := by field_simp; ring
      rw [this, div_pow]; field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ r ^ d)]
  · filter_upwards [eventually_gt_atTop M] with r hr
    have hr0 : 0 < r := hMpos.trans hr
    have hu := (hbounds r hr).2
    rw [volume_ball_toReal_eq hd (by linarith)] at hu
    rw [volume_ball_toReal_eq hd hr0.le]
    have h1 : (1 + M / r) ^ d * (ZLattice.covolume Λ)⁻¹ =
        (r + M) ^ d / (ZLattice.covolume Λ * r ^ d) := by
      have : 1 + M / r = (r + M) / r := by field_simp
      rw [this, div_pow]; field_simp
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ r ^ d)]

/-- An `N`-point `Λ`-periodic configuration in `ℝ^d` (`d ≥ 1`) has density `N / covolume Λ`. -/
theorem periodicConfig_hasDensity {d N : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) :
    HasDensity (periodicConfig Λ ω) ((N : ℝ) / ZLattice.covolume Λ) := by
  rw [hasDensity_iff]
  have hsum : (fun r : ℝ ↦ ((periodicConfig Λ ω).cardInBall r : ℝ) /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal) =
      fun r : ℝ ↦ ∑ i : Fin N, ((ballFinset Λ (ω i) r).card : ℝ) /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := by
    ext r; rw [periodicConfig_cardInBall_eq, Nat.cast_sum, Finset.sum_div]
  rw [hsum]
  simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_card_ballFinset_div_vol hd Λ (ω i)

/-- A full lattice `Λ` in `ℝ^d` (`d ≥ 1`) has density `(covolume Λ)⁻¹`. -/
theorem latticeConfig_hasDensity {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    HasDensity (latticeConfig Λ) (ZLattice.covolume Λ volume)⁻¹ := by
  simpa [latticeConfig_def] using periodicConfig_hasDensity hd Λ (fun _ : Fin 1 ↦ 0)

private lemma tendsto_ballFinset_ratio {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    Tendsto (fun r : ℝ ↦ ((ballFinset Λ (ω i) (r - s)).card : ℝ) /
      ((periodicConfig Λ ω).cardInBall r : ℝ)) atTop (nhds ((N : ℝ)⁻¹)) := by
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnum : Tendsto (fun r : ℝ ↦ ((ballFinset Λ (ω i) (r - s)).card : ℝ) /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal)
      atTop (nhds ((ZLattice.covolume Λ)⁻¹)) := by
    have h1 := ((tendsto_card_ballFinset_div_vol hd Λ (ω i)).comp
      (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).mul
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).pow d :
        Tendsto (fun r : ℝ ↦ (1 - s / r) ^ d) atTop (nhds ((1 - 0) ^ d)))
    simp only [sub_zero, one_pow, mul_one] at h1
    refine Tendsto.congr' ?_ h1
    filter_upwards [eventually_gt_atTop (max s 1)] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one ((le_max_right s 1).trans_lt hr)
    have hrs : 0 < r - s := sub_pos.mpr ((le_max_left s 1).trans_lt hr)
    have hvne := (volume_unitBall_toReal_pos hd).ne'
    change ((ballFinset Λ (ω i) (r - s)).card : ℝ) /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r - s))).toReal * (1 - s / r) ^ d = _
    rw [volume_ball_toReal_eq hd hrs.le, volume_ball_toReal_eq hd hr0.le,
      show 1 - s / r = (r - s) / r by field_simp, div_pow]
    field_simp
  have hdiv := hnum.div (periodicConfig_hasDensity hd Λ ω) (div_ne_zero hNpos.ne' hcov_pos.ne')
  have hlim_eq : (ZLattice.covolume Λ volume)⁻¹ / ((N : ℝ) / ZLattice.covolume Λ volume) =
      (N : ℝ)⁻¹ := by field_simp
  rw [hlim_eq] at hdiv
  refine Tendsto.congr' ?_ hdiv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr0
  have hvol_ne : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≠ 0 := by
    rw [volume_ball_toReal_eq hd hr0.le]
    exact mul_ne_zero (pow_ne_zero d hr0.ne') (volume_unitBall_toReal_pos hd).ne'
  exact div_div_div_cancel_right₀ hvol_ne _ _

private lemma periodicConfig_energy_eq {d N : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] (ω : Fin N → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) (r : ℝ) :
    by
      classical
      exact multisetEnergy f ((periodicConfig Λ ω).restrictBall r) =
        ∑ i : Fin N, ∑ u ∈ ballFinset Λ (ω i) r,
          ((∑ j ∈ Finset.univ.erase i, ∑ v ∈ ballFinset Λ (ω j) r,
            f (‖ω i - ω j + ((u : EuclideanSpace ℝ (Fin d)) - v)‖ ^ 2)) +
          ∑ v ∈ (ballFinset Λ (ω i) r).erase u,
            f (‖(u : EuclideanSpace ℝ (Fin d)) - v‖ ^ 2)) := by
  classical
  let S : Finset (Fin N × Λ) :=
    Finset.univ.biUnion fun i : Fin N ↦ (ballFinset Λ (ω i) r).image (Prod.mk i)
  have hdisj := pairwiseDisjoint_prodMk (Finset.univ : Finset (Fin N))
    (fun i ↦ ballFinset Λ (ω i) r)
  rw [periodicConfig_restrictBall_eq, multisetEnergy_map_finset]
  change ∑ p ∈ S, ∑ q ∈ S.erase p,
    f (‖(ω p.1 + (p.2 : EuclideanSpace ℝ (Fin d))) -
      (ω q.1 + (q.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) = _
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hpu : (i, u) ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  have hadd := Finset.add_sum_erase S (fun q ↦
    f (‖(ω i + (u : EuclideanSpace ℝ (Fin d))) -
      (ω q.1 + (q.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2)) hpu
  have hdiag := Finset.add_sum_erase (ballFinset Λ (ω i) r)
    (fun v ↦ f (‖(u : EuclideanSpace ℝ (Fin d)) - v‖ ^ 2)) hu
  have hsplit : ∑ q ∈ S, f (‖(ω i + (u : EuclideanSpace ℝ (Fin d))) -
      (ω q.1 + (q.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) =
      (∑ j ∈ Finset.univ.erase i, ∑ v ∈ ballFinset Λ (ω j) r,
        f (‖ω i - ω j + ((u : EuclideanSpace ℝ (Fin d)) - v)‖ ^ 2)) +
      ∑ v ∈ ballFinset Λ (ω i) r, f (‖(u : EuclideanSpace ℝ (Fin d)) - v‖ ^ 2) := by
    rw [Finset.sum_biUnion hdisj, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      exact Finset.sum_congr rfl fun v _ ↦ by
        congr 2; rw [show (ω i + (u : EuclideanSpace ℝ (Fin d))) - (ω j + v) =
          ω i - ω j + ((u : EuclideanSpace ℝ (Fin d)) - v) by abel]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
      exact Finset.sum_congr rfl fun v _ ↦ by
        congr 2; rw [show (ω i + (u : EuclideanSpace ℝ (Fin d))) - (ω i + v) =
          (u : EuclideanSpace ℝ (Fin d)) - v by abel]
  dsimp only at hadd ⊢
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    at hadd hdiag
  linarith

/-- For `d ≥ 1`, `N ≥ 1`, a full lattice `Λ` in `ℝ^d`, configuration `ω : Fin N → ℝ^d`, and a
`d`-rapid-decay profile `f`, the `N`-point `Λ`-periodic configuration `periodicConfig Λ ω` has
average `f`-energy given by `(1 / N)` times `periodicEnergy (periodizePotential f Λ) ω` plus
`N * ∑'_{0 ≠ v ∈ Λ} f (‖v‖ ^ 2)`. -/
theorem periodictoaverage {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} (hf : IsRapidDecay d f) :
    HasAverageEnergy f (periodicConfig Λ ω)
      ((1 / (N : ℝ)) *
        (periodicEnergy (periodizePotential f Λ) ω +
          (N : ℝ) * ∑' v : {v : Λ // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
            f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2))) := by
  classical
  have hf_nn := hf.1
  have hsum_add (i j : Fin N) := summable_periodizePotential_of_isRapidDecay hf Λ (ω i - ω j)
  have hsum_nz := summable_ne_zero_of_isRapidDecay hf Λ
  let A (i : Fin N) : ℝ :=
    ∑ j ∈ Finset.univ.erase i, ∑' v : Λ, f (‖ω i - ω j + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)
  let B : ℝ := ∑' v : {v : Λ // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
    f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)
  let Etarget : ℝ := (1 / (N : ℝ)) * (∑ i : Fin N, A i + (N : ℝ) * B)
  have hEtarget_eq : (1 / (N : ℝ)) * ∑ i : Fin N, (A i + B) = Etarget := by
    simp only [Etarget, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsub_inj (u : Λ) : Function.Injective (fun v : Λ ↦ u - v) := fun a b h ↦ by
    have := congrArg (fun t ↦ u - t) h; simpa using this
  have hupper_le (r : ℝ) :
      multisetEnergy f ((periodicConfig Λ ω).restrictBall r) ≤
        ∑ i : Fin N, ((ballFinset Λ (ω i) r).card : ℝ) * (A i + B) := by
    rw [periodicConfig_energy_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ ↦ add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
    · have himg : ∑ v ∈ ballFinset Λ (ω j) r,
          f (‖ω i - ω j + ((u : EuclideanSpace ℝ (Fin d)) - v)‖ ^ 2) =
          ∑ w ∈ (ballFinset Λ (ω j) r).image (fun v : Λ ↦ u - v),
            f (‖ω i - ω j + (w : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hsub_inj u h]; rfl
      rw [himg]; exact (hsum_add i j).sum_le_tsum _ fun _ _ ↦ hf_nn _ (sq_nonneg _)
    · let g : ∀ v ∈ (ballFinset Λ (ω i) r).erase u,
          {w : Λ // (w : EuclideanSpace ℝ (Fin d)) ≠ 0} := fun v hv ↦
        ⟨u - v, fun h ↦ (Finset.mem_erase.mp hv).1
          (Subtype.ext (sub_eq_zero.mp (show (u : EuclideanSpace ℝ (Fin d)) - v = 0 from h)).symm)⟩
      have hsum_eq : ∑ v ∈ (ballFinset Λ (ω i) r).erase u,
          f (‖(u : EuclideanSpace ℝ (Fin d)) - v‖ ^ 2) =
          ∑ w ∈ ((ballFinset Λ (ω i) r).erase u).attach.image (fun p ↦ g p.1 p.2),
            f (‖(w : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_attach]; rfl
        · rintro ⟨a, _⟩ _ ⟨b, _⟩ _ hab
          exact Subtype.ext (hsub_inj u (Subtype.ext (congrArg (fun t ↦ t.1.1) hab)))
      rw [hsum_eq]; exact hsum_nz.sum_le_tsum _ fun _ _ ↦ hf_nn _ (sq_nonneg _)
  change HasAverageEnergy f (periodicConfig Λ ω) Etarget
  rw [hasAverageEnergy_iff, Metric.tendsto_atTop]
  intro ε hε
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hupper_lim : Tendsto (fun r : ℝ ↦ ∑ i : Fin N, ((ballFinset Λ (ω i) r).card : ℝ) /
      ((periodicConfig Λ ω).cardInBall r : ℝ) * (A i + B)) atTop (nhds Etarget) := by
    have h1 := tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_ballFinset_ratio hd hN Λ ω i 0).mul_const (A i + B)
    simp only [sub_zero] at h1; convert h1 using 1
    congr 1; rw [← hEtarget_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hupper_lim (ε / 2) (half_pos hε)
  let δ : ℝ := ε / (4 * ((N : ℝ) + 1))
  have hδpos : 0 < δ := by positivity
  have hS_add (i j : Fin N) : ∃ S : Finset Λ,
      (∑' v : Λ, f (‖ω i - ω j + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) - δ ≤
        ∑ v ∈ S, f (‖ω i - ω j + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
    obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp (hsum_add i j).hasSum δ hδpos
    have hle := hS S le_rfl; rw [Real.dist_eq, abs_lt] at hle; exact ⟨S, by linarith⟩
  choose S_add hS_add_spec using hS_add
  obtain ⟨S_nz, hS_nz_spec⟩ : ∃ S : Finset {v : Λ // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
      B - δ ≤ ∑ v ∈ S, f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
    obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hsum_nz.hasSum δ hδpos
    have hle := hS S le_rfl; rw [Real.dist_eq, abs_lt] at hle; exact ⟨S, by linarith⟩
  let R₀ : ℝ := 1 + (∑ i : Fin N, ∑ j : Fin N, ∑ v ∈ S_add i j,
      ‖(v : EuclideanSpace ℝ (Fin d))‖) + ∑ v ∈ S_nz, ‖(v : EuclideanSpace ℝ (Fin d))‖
  have hF_sub_add (i j : Fin N) : S_add i j ⊆ ballFinset Λ 0 R₀ := by
    intro v hv; rw [mem_ballFinset, zero_add, Metric.mem_ball, dist_zero_right]
    have h1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤
        ∑ w ∈ S_add i j, ‖(w : EuclideanSpace ℝ (Fin d))‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hv
    have h2 : ∑ w ∈ S_add i j, ‖(w : EuclideanSpace ℝ (Fin d))‖ ≤
        ∑ j' : Fin N, ∑ w ∈ S_add i j', ‖(w : EuclideanSpace ℝ (Fin d))‖ :=
      Finset.single_le_sum (f := fun j' ↦ ∑ w ∈ S_add i j', ‖(w : EuclideanSpace ℝ (Fin d))‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j' : Fin N, ∑ w ∈ S_add i j', ‖(w : EuclideanSpace ℝ (Fin d))‖ ≤
        ∑ i' : Fin N, ∑ j' : Fin N, ∑ w ∈ S_add i' j', ‖(w : EuclideanSpace ℝ (Fin d))‖ :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin N, ∑ w ∈ S_add i' j',
        ‖(w : EuclideanSpace ℝ (Fin d))‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
    linarith [Finset.sum_nonneg (s := S_nz) fun x _ ↦
      norm_nonneg (x : EuclideanSpace ℝ (Fin d))]
  have hF_sub_nz : S_nz.image Subtype.val ⊆ (ballFinset Λ 0 R₀).erase 0 := by
    intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_erase, mem_ballFinset, zero_add, Metric.mem_ball, dist_zero_right]
    refine ⟨fun h0 ↦ w.2 (congrArg Subtype.val h0), ?_⟩
    have h1 : ‖(w : EuclideanSpace ℝ (Fin d))‖ ≤ ∑ x ∈ S_nz, ‖(x : EuclideanSpace ℝ (Fin d))‖ :=
      Finset.single_le_sum (f := fun x : {v : Λ // (v : EuclideanSpace ℝ (Fin d)) ≠ 0} ↦
        ‖(x : EuclideanSpace ℝ (Fin d))‖) (fun _ _ ↦ norm_nonneg _) hw
    have h2 : 0 ≤ ∑ i' : Fin N, ∑ j' : Fin N, ∑ x ∈ S_add i' j',
        ‖(x : EuclideanSpace ℝ (Fin d))‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        norm_nonneg _
    linarith
  let F := ballFinset Λ 0 R₀
  let Mω : ℝ := ∑ k : Fin N, ‖ω k‖
  let s : ℝ := Mω + R₀
  let A_t (i : Fin N) : ℝ :=
    ∑ j ∈ Finset.univ.erase i, ∑ v ∈ F, f (‖ω i - ω j + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)
  let B_t : ℝ := ∑ v ∈ F.erase 0, f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)
  have hlower_le (r : ℝ) :
      ∑ i : Fin N, ((ballFinset Λ (ω i) (r - s)).card : ℝ) * (A_t i + B_t) ≤
        multisetEnergy f ((periodicConfig Λ ω).restrictBall r) := by
    have hs_nn : 0 ≤ s := by
      have hM : 0 ≤ Mω := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h1 : 0 ≤ ∑ i' : Fin N, ∑ j' : Fin N, ∑ x ∈ S_add i' j',
          ‖(x : EuclideanSpace ℝ (Fin d))‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          norm_nonneg _
      linarith [Finset.sum_nonneg (s := S_nz) fun x _ ↦
        norm_nonneg (x : EuclideanSpace ℝ (Fin d))]
    rw [periodicConfig_energy_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub_ball : ballFinset Λ (ω i) (r - s) ⊆ ballFinset Λ (ω i) r := fun u hu ↦ by
      rw [mem_ballFinset, Metric.mem_ball, dist_zero_right] at hu ⊢; linarith
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_ball fun u _ _ ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ hf_nn _ (sq_nonneg _)))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu ↦ add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
    · have himg_sub : F.image (fun w : Λ ↦ u - w) ⊆ ballFinset Λ (ω j) r := by
        intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        rw [mem_ballFinset, Metric.mem_ball, dist_zero_right] at hu ⊢
        rw [mem_ballFinset, zero_add, Metric.mem_ball, dist_zero_right] at hw
        have hM_sum : ‖ω j‖ + ‖ω i‖ ≤ Mω := by
          have := Finset.add_sum_erase Finset.univ (fun k ↦ ‖ω k‖) (Finset.mem_univ i)
          linarith [Finset.single_le_sum (f := fun k ↦ ‖ω k‖) (fun _ _ ↦ norm_nonneg _) hj]
        have hrew : ω j + ((u - w : Λ) : EuclideanSpace ℝ (Fin d)) =
            (ω i + (u : EuclideanSpace ℝ (Fin d))) + (ω j - ω i) -
              (w : EuclideanSpace ℝ (Fin d)) := by
          change ω j + ((u : EuclideanSpace ℝ (Fin d)) - w) = _; abel
        rw [hrew]
        linarith [norm_sub_le ((ω i + (u : EuclideanSpace ℝ (Fin d))) + (ω j - ω i))
          (w : EuclideanSpace ℝ (Fin d)),
          norm_add_le (ω i + (u : EuclideanSpace ℝ (Fin d))) (ω j - ω i),
          norm_sub_le (ω j) (ω i)]
      calc ∑ w ∈ F, f (‖ω i - ω j + (w : EuclideanSpace ℝ (Fin d))‖ ^ 2)
          = ∑ v ∈ F.image (fun w : Λ ↦ u - w),
              f (‖ω i - ω j + ((u : EuclideanSpace ℝ (Fin d)) - v)‖ ^ 2) := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ hsub_inj u h]
            refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 2
            change ‖ω i - ω j + (w : EuclideanSpace ℝ (Fin d))‖ =
              ‖ω i - ω j + ((u : EuclideanSpace ℝ (Fin d)) - ((u : EuclideanSpace ℝ (Fin d)) - w))‖
            rw [sub_sub_cancel]
        _ ≤ ∑ v ∈ ballFinset Λ (ω j) r,
              f (‖ω i - ω j + ((u : EuclideanSpace ℝ (Fin d)) - v)‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ hf_nn _ (sq_nonneg _)
    · have himg_sub : (F.erase 0).image (fun w : Λ ↦ u - w) ⊆ (ballFinset Λ (ω i) r).erase u := by
        intro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hw0, hwF⟩ := Finset.mem_erase.mp hw
        rw [Finset.mem_erase, mem_ballFinset, Metric.mem_ball, dist_zero_right]
        rw [mem_ballFinset, Metric.mem_ball, dist_zero_right] at hu
        rw [mem_ballFinset, zero_add, Metric.mem_ball, dist_zero_right] at hwF
        refine ⟨fun heq ↦ hw0 (Subtype.ext (sub_eq_self.mp (congrArg Subtype.val heq))), ?_⟩
        have hM : 0 ≤ Mω := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hrew : ω i + ((u - w : Λ) : EuclideanSpace ℝ (Fin d)) =
            (ω i + (u : EuclideanSpace ℝ (Fin d))) - (w : EuclideanSpace ℝ (Fin d)) := by
          change ω i + ((u : EuclideanSpace ℝ (Fin d)) - w) = _; abel
        rw [hrew]
        linarith [norm_sub_le (ω i + (u : EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d))]
      calc ∑ w ∈ F.erase 0, f (‖(w : EuclideanSpace ℝ (Fin d))‖ ^ 2)
          = ∑ v ∈ (F.erase 0).image (fun w : Λ ↦ u - w),
              f (‖(u : EuclideanSpace ℝ (Fin d)) - v‖ ^ 2) := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ hsub_inj u h]
            refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 2
            change ‖(w : EuclideanSpace ℝ (Fin d))‖ =
              ‖(u : EuclideanSpace ℝ (Fin d)) - ((u : EuclideanSpace ℝ (Fin d)) - w)‖
            rw [sub_sub_cancel]
        _ ≤ ∑ v ∈ (ballFinset Λ (ω i) r).erase u, f (‖(u : EuclideanSpace ℝ (Fin d)) - v‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ hf_nn _ (sq_nonneg _)
  let E_t : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, (A_t i + B_t)
  have hBt_ge : B - δ ≤ B_t := by
    refine hS_nz_spec.trans ?_
    have himg : ∑ v ∈ S_nz, f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
        ∑ v ∈ S_nz.image Subtype.val, f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub_nz fun _ _ _ ↦ hf_nn _ (sq_nonneg _)
  have hAt_ge (i : Fin N) : A i - (N : ℝ) * δ ≤ A_t i := by
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have h1 : ∑ j ∈ Finset.univ.erase i,
        ((∑' v : Λ, f (‖ω i - ω j + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) - δ) ≤ A_t i :=
      Finset.sum_le_sum fun j _ ↦ (hS_add_spec i j).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (hF_sub_add i j) fun _ _ _ ↦ hf_nn _ (sq_nonneg _))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1; nlinarith
  have hE_t_diff : Etarget - ε / 2 ≤ E_t := by
    rw [← hEtarget_eq]
    have hsum_le : ∑ i : Fin N, ((A i + B) - ((N : ℝ) + 1) * δ) ≤ ∑ i : Fin N, (A_t i + B_t) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [hAt_ge i, hBt_ge]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (N : ℝ))
    have hδ_eq : (1 / (N : ℝ)) * ((N : ℝ) * (((N : ℝ) + 1) * δ)) = ε / 4 := by
      simp only [δ]; field_simp
    linarith
  have hlower_lim : Tendsto (fun r : ℝ ↦ ∑ i : Fin N, ((ballFinset Λ (ω i) (r - s)).card : ℝ) /
      ((periodicConfig Λ ω).cardInBall r : ℝ) * (A_t i + B_t)) atTop (nhds E_t) := by
    have h1 := tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_ballFinset_ratio hd hN Λ ω i s).mul_const (A_t i + B_t)
    convert h1 using 1
    congr 1; simp only [E_t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hlower_lim (ε / 2) (half_pos hε)
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.mp <|
    ((periodicConfig_hasDensity hd Λ ω).eventually
      (Ioi_mem_nhds (by positivity : 0 < (N : ℝ) / ZLattice.covolume Λ))).and
      (eventually_gt_atTop (0 : ℝ))
  refine ⟨max R₁ (max R₂ R₃), fun r hr ↦ ?_⟩
  have hU1 := hR₁ r ((le_max_left _ _).trans hr)
  have hL1 := hR₂ r (((le_max_left _ _).trans (le_max_right _ _)).trans hr)
  have ⟨hd_pos, hr0⟩ := hR₃ r (((le_max_right _ _).trans (le_max_right _ _)).trans hr)
  have hvol_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := by
    rw [volume_ball_toReal_eq hd hr0.le]
    exact mul_pos (pow_pos hr0 d) (volume_unitBall_toReal_pos hd)
  have hc_pos : (0 : ℝ) < ((periodicConfig Λ ω).cardInBall r : ℝ) := by
    by_contra hle; push Not at hle; linarith [div_nonpos_of_nonpos_of_nonneg hle hvol_pos.le]
  rw [Real.dist_eq, abs_lt] at hU1 hL1 ⊢
  have hU2 : multisetEnergy f ((periodicConfig Λ ω).restrictBall r) /
      ((periodicConfig Λ ω).cardInBall r : ℝ) ≤
      ∑ i : Fin N, ((ballFinset Λ (ω i) r).card : ℝ) /
        ((periodicConfig Λ ω).cardInBall r : ℝ) * (A i + B) := by
    rw [div_le_iff₀ hc_pos, Finset.sum_mul]
    exact (hupper_le r).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by field_simp)
  have hL2 : ∑ i : Fin N, ((ballFinset Λ (ω i) (r - s)).card : ℝ) /
        ((periodicConfig Λ ω).cardInBall r : ℝ) * (A_t i + B_t) ≤
      multisetEnergy f ((periodicConfig Λ ω).restrictBall r) /
        ((periodicConfig Λ ω).cardInBall r : ℝ) := by
    rw [le_div_iff₀ hc_pos, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun _ _ ↦ by field_simp).trans_le (hlower_le r)
  exact ⟨by linarith, by linarith⟩

/-- A full lattice `Λ` in `ℝ^d` (`d ≥ 1`) has average `f`-energy `∑'_{0 ≠ v ∈ Λ} f (‖v‖ ^ 2)`. -/
theorem latticeConfig_hasAverageEnergy {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {f : ℝ → ℝ} (hf : IsRapidDecay d f) :
    HasAverageEnergy f (latticeConfig Λ)
      (∑' v : {v : Λ // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
        f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by
  simpa [latticeConfig_def, periodicEnergy_def] using
    periodictoaverage hd le_rfl Λ (fun _ : Fin 1 ↦ 0) hf

/-- Equivalence between `F_{f, Λ}`-optimality of `ω` and infinite-configuration `f`-optimality of
`periodicConfig Λ ω` among all `N`-point `Λ`-periodic configurations. -/
theorem isOptimalConfig_iff_isInfiniteOptimalAmong_periodic {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) {f : ℝ → ℝ} (hf : IsRapidDecay d f) :
    IsOptimalConfig (periodizePotential f Λ) ω ↔
      IsInfiniteOptimalAmong f ((N : ℝ) / ZLattice.covolume Λ)
        {C | ∃ ω' : Fin N → EuclideanSpace ℝ (Fin d), C = periodicConfig Λ ω'}
        (periodicConfig Λ ω) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let B : ℝ := ∑' v : {v : Λ // (v : EuclideanSpace ℝ (Fin d)) ≠ 0},
    f (‖(v : EuclideanSpace ℝ (Fin d))‖ ^ 2)
  constructor
  · intro hopt
    refine ⟨⟨ω, rfl⟩, (1 / (N : ℝ)) * (periodicEnergy (periodizePotential f Λ) ω + (N : ℝ) * B),
      periodicConfig_hasDensity hd Λ ω, periodictoaverage hd hN Λ ω hf, ?_⟩
    rintro _ ⟨ω', rfl⟩ _
    rw [(periodictoaverage hd hN Λ ω' hf).lowerEnergy_eq, EReal.coe_le_coe_iff]
    have hle : periodicEnergy (periodizePotential f Λ) ω + (N : ℝ) * B ≤
        periodicEnergy (periodizePotential f Λ) ω' + (N : ℝ) * B := by linarith [hopt ω']
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · rintro ⟨_, E, _, hE_avg, hE_le⟩ ω'
    have hE_eq : E = (1 / (N : ℝ)) * (periodicEnergy (periodizePotential f Λ) ω + (N : ℝ) * B) :=
      tendsto_nhds_unique hE_avg (periodictoaverage hd hN Λ ω hf)
    have hle := hE_le (periodicConfig Λ ω') ⟨ω', rfl⟩ (periodicConfig_hasDensity hd Λ ω')
    rw [hE_eq, (periodictoaverage hd hN Λ ω' hf).lowerEnergy_eq, EReal.coe_le_coe_iff] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hNpos.le
    rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul,
      ← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul] at hmul
    linarith

/-- Equivalence between `Λ`-universal optimality of `ω` and infinite-configuration universal
optimality of `periodicConfig Λ ω` among all `N`-point `Λ`-periodic configurations. -/
theorem isLatticeUniversallyOptimal_iff_isInfiniteUniversallyOptimalAmong_periodic {d N : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLatticeUniversallyOptimal Λ ω ↔
      IsInfiniteUniversallyOptimalAmong ((N : ℝ) / ZLattice.covolume Λ)
        {C | ∃ ω' : Fin N → EuclideanSpace ℝ (Fin d), C = periodicConfig Λ ω'}
        (periodicConfig Λ ω) := by
  rw [isLatticeUniversallyOptimal_iff, isInfiniteUniversallyOptimalAmong_iff]
  exact forall₂_congr fun a ha ↦ by
    rw [funext (gaussianPeriodicPotential_def a Λ)]
    exact isOptimalConfig_iff_isInfiniteOptimalAmong_periodic hd hN Λ ω (isRapidDecay_exp d ha)

/-- If `ω` is `Λ`-universally optimal (`N ≥ 1`, `d ≥ 1`), then `periodicConfig Λ ω` is universally
optimal among all `N`-point `Λ`-periodic configurations. -/
theorem IsLatticeUniversallyOptimal.isInfiniteUniversallyOptimalAmong {d N : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {ω : Fin N → EuclideanSpace ℝ (Fin d)} (h : IsLatticeUniversallyOptimal Λ ω) :
    IsInfiniteUniversallyOptimalAmong ((N : ℝ) / ZLattice.covolume Λ)
      {C | ∃ ω' : Fin N → EuclideanSpace ℝ (Fin d), C = periodicConfig Λ ω'}
      (periodicConfig Λ ω) :=
  (isLatticeUniversallyOptimal_iff_isInfiniteUniversallyOptimalAmong_periodic hd hN Λ ω).mp h

end PeriodicAverage

/-! ### 5. Combinatorial Point-Deletion and Point-Duplication Bounds -/

section CombinatorialBounds

/-- Rewrites a sum over `Finset.univ.erase i` as a full sum with an `if`-guard at `i`. -/
theorem sum_erase_eq_sum_ite {α : Type*} [DecidableEq α] [Fintype α] (i : α) (g : α → ℝ) :
    ∑ j ∈ Finset.univ.erase i, g j = ∑ j : α, if j = i then 0 else g j := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else g j) (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

/-- Point deletion: for any nonnegative potential `f` and `N₁ ≤ N₂`, restricting an `N₂`-point
configuration to its first `N₁` points yields `minEnergyOn f N₁ X ≤ minEnergyOn f N₂ X`. -/
theorem minEnergyOn_mono_points {d : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (X : Set (EuclideanSpace ℝ (Fin d))) :
    minEnergyOn f N₁ X ≤ minEnergyOn f N₂ X := by
  by_cases hX : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    refine le_csInf ⟨configEnergy f (fun _ ↦ x₀), ⟨fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩⟩ ?_
    rintro _ ⟨ω, hω, rfl⟩
    refine (minEnergyOn_le_configEnergy hf fun i ↦ hω (Fin.castLE hN i)).trans ?_
    rw [configEnergy_def, configEnergy_def]
    simp_rw [sum_erase_eq_sum_ite]
    let e : Fin N₁ ↪ Fin N₂ := Fin.castLEEmb hN
    have hnn (i j : Fin N₂) : 0 ≤ if j = i then (0 : ℝ) else f (‖ω i - ω j‖ ^ 2) := by
      split_ifs with h
      · exact le_rfl
      · exact hf _ (sq_nonneg _)
    calc ∑ i : Fin N₁, ∑ j : Fin N₁, (if j = i then 0 else f (‖ω (e i) - ω (e j)‖ ^ 2))
        = ∑ i ∈ Finset.univ.map e, ∑ j ∈ Finset.univ.map e,
            (if j = i then 0 else f (‖ω i - ω j‖ ^ 2)) := by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [e.injective.eq_iff]
      _ ≤ ∑ i : Fin N₂, ∑ j : Fin N₂, (if j = i then 0 else f (‖ω i - ω j‖ ^ 2)) :=
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ hnn i j).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j)
  · rw [Set.not_nonempty_iff_eq_empty] at hX; subst hX
    have hempty : ∀ m ≠ 0, minEnergyOn f m (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := fun m hm ↦ by
      have hs : {E | ∃ ω : Fin m → EuclideanSpace ℝ (Fin d),
          (∀ i, ω i ∈ (∅ : Set _)) ∧ E = configEnergy f ω} = ∅ := by
        ext E; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ω, hω, _⟩; exact hω ⟨0, Nat.pos_of_ne_zero hm⟩
      rw [minEnergyOn_def, hs, Real.sInf_empty]
    by_cases h₂ : N₂ = 0
    · subst h₂; have h₁ : N₁ = 0 := Nat.le_zero.mp hN; subst h₁; rfl
    · rw [hempty N₂ h₂]
      by_cases h₁ : N₁ = 0
      · subst h₁; simp
      · rw [hempty N₁ h₁]

private lemma configEnergy_snoc {d N : ℕ} (f : ℝ → ℝ)
    (ω : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    configEnergy f (Fin.snoc ω y) = configEnergy f ω + 2 * ∑ i : Fin N, f (‖ω i - y‖ ^ 2) := by
  let ω' : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc ω y
  change configEnergy f ω' = _
  rw [configEnergy_def, configEnergy_def]; simp_rw [sum_erase_eq_sum_ite]
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc]
  simp only [ω', Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_inj, Fin.castSucc_ne_last,
    (Fin.castSucc_ne_last _).symm, ↓reduceIte, add_zero, Finset.sum_add_distrib, norm_sub_rev]
  ring

/-- Point-duplication sum identity: averaging `configEnergy f (Fin.snoc ω (ω i₀))` over all
`i₀ : Fin N` equals `((N : ℝ) + 2) * configEnergy f ω + 2 * (N : ℝ) * f 0`. -/
theorem sum_configEnergy_snoc {d N : ℕ} (f : ℝ → ℝ) (ω : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∑ i₀ : Fin N, configEnergy f (Fin.snoc ω (ω i₀)) =
      ((N : ℝ) + 2) * configEnergy f ω + 2 * (N : ℝ) * f 0 := by
  simp_rw [configEnergy_snoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hsplit (i₀ : Fin N) : ∑ i : Fin N, f (‖ω i - ω i₀‖ ^ 2) =
      f 0 + ∑ i ∈ Finset.univ.erase i₀, f (‖ω i₀ - ω i‖ ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact congrArg (f 0 + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev])
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← configEnergy_def]; ring

/-- Single-step point-duplication bound for `minEnergyOn`. -/
theorem minEnergyOn_succ_le {d N : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r) (hN : 1 ≤ N)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) :
    minEnergyOn f (N + 1) X ≤ (((N : ℝ) + 2) / (N : ℝ)) * minEnergyOn f N X + 2 * f 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ω, hω, hlt⟩ := exists_config_near_minEnergyOn (f := f) (Or.inr hX)
    (show 0 < ε * ((N : ℝ) / ((N : ℝ) + 2)) by positivity)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_le_of_sum_le hne (show
    ∑ i₀ ∈ Finset.univ, configEnergy f (Fin.snoc ω (ω i₀)) ≤
      ∑ _i₀ : Fin N, ((((N : ℝ) + 2) / (N : ℝ)) * configEnergy f ω + 2 * f 0) by
    rw [sum_configEnergy_snoc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp))
  have hmin : minEnergyOn f (N + 1) X ≤ configEnergy f (Fin.snoc ω (ω i₀)) :=
    minEnergyOn_le_configEnergy hf
      (Fin.lastCases (by simpa using hω i₀) fun i ↦ by simpa using hω i)
  have hmul : (((N : ℝ) + 2) / (N : ℝ)) * configEnergy f ω <
      (((N : ℝ) + 2) / (N : ℝ)) * (minEnergyOn f N X + ε * ((N : ℝ) / ((N : ℝ) + 2))) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have hcancel : (((N : ℝ) + 2) / (N : ℝ)) * (ε * ((N : ℝ) / ((N : ℝ) + 2))) = ε := by field_simp
  linarith

/-- Iterated point-duplication bound: adding `K` points to an `N`-point configuration (`N ≥ 1`)
in a nonempty set `X` satisfies an explicit quadratic-factor bound involving only `f 0`. -/
theorem minEnergyOn_add_points_duplication {d N : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r)
    (hN : 1 ≤ N) (K : ℕ) {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) :
    minEnergyOn f (N + K) X ≤
      ((N + K : ℝ) * (N + K + 1)) / ((N : ℝ) * (N + 1)) * minEnergyOn f N X +
        2 * (K : ℝ) * ((N + K : ℝ) / (N + 1)) * f 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrec : ∀ k : ℕ, minEnergyOn f (N + k) X / (((N + k : ℕ) : ℝ) * (((N + k : ℕ) : ℝ) + 1)) ≤
      minEnergyOn f N X / ((N : ℝ) * ((N : ℝ) + 1)) +
        2 * f 0 * (1 / ((N : ℝ) + 1) - 1 / (((N + k : ℕ) : ℝ) + 1)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      set m : ℝ := ((N + k : ℕ) : ℝ)
      have hm_pos : 0 < m := by positivity
      have hcast : ((N + k + 1 : ℕ) : ℝ) = m + 1 := by simp only [m]; push_cast; ring
      have hdiv := div_le_div_of_nonneg_right (minEnergyOn_succ_le hf (by omega : 1 ≤ N + k) hX)
        (by positivity : 0 ≤ (m + 1) * (m + 2))
      have hrhs : ((m + 2) / m * minEnergyOn f (N + k) X + 2 * f 0) / ((m + 1) * (m + 2)) =
          minEnergyOn f (N + k) X / (m * (m + 1)) + 2 * f 0 * (1 / (m + 1) - 1 / (m + 2)) := by
        field_simp; ring
      have h1 : minEnergyOn f (N + k + 1) X / ((m + 1) * (m + 2)) ≤
          minEnergyOn f (N + k) X / (m * (m + 1)) + 2 * f 0 * (1 / (m + 1) - 1 / (m + 2)) :=
        hdiv.trans_eq (by change ((m + 2) / m * _ + _) / _ = _; exact hrhs)
      rw [← Nat.add_assoc, hcast, show (m + 1) + 1 = m + 2 by ring]; linarith
  have hmul := mul_le_mul_of_nonneg_left (hrec K)
    (by positivity : 0 ≤ ((N + K : ℕ) : ℝ) * (((N + K : ℕ) : ℝ) + 1))
  have hlhs : ((N + K : ℕ) : ℝ) * (((N + K : ℕ) : ℝ) + 1) *
      (minEnergyOn f (N + K) X / (((N + K : ℕ) : ℝ) * (((N + K : ℕ) : ℝ) + 1))) =
      minEnergyOn f (N + K) X := by field_simp
  have hrhs : ((N + K : ℕ) : ℝ) * (((N + K : ℕ) : ℝ) + 1) *
      (minEnergyOn f N X / ((N : ℝ) * ((N : ℝ) + 1)) +
        2 * f 0 * (1 / ((N : ℝ) + 1) - 1 / (((N + K : ℕ) : ℝ) + 1))) =
      ((N + K : ℝ) * (N + K + 1)) / ((N : ℝ) * (N + 1)) * minEnergyOn f N X +
        2 * (K : ℝ) * ((N + K : ℝ) / (N + 1)) * f 0 := by push_cast; field_simp; ring
  linarith

/-- Simplified ratio form of the iterated point-duplication bound for `1 ≤ N ≤ M`. -/
theorem minEnergyOn_duplication_ratio {d N M : ℕ} {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r)
    (hN : 1 ≤ N) (hNM : N ≤ M) {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) :
    minEnergyOn f M X ≤ ((M : ℝ) / (N : ℝ)) ^ 2 * minEnergyOn f N X +
      2 * ((M : ℝ) - (N : ℝ)) * ((M : ℝ) / (N : ℝ)) * f 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMge : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
  have hdup := minEnergyOn_add_points_duplication hf hN (M - N) hX
  rw [Nat.add_sub_cancel' hNM, Nat.cast_sub hNM,
    show (N : ℝ) + ((M : ℝ) - (N : ℝ)) = (M : ℝ) by ring] at hdup
  have h1 : ((M : ℝ) * ((M : ℝ) + 1)) / ((N : ℝ) * ((N : ℝ) + 1)) ≤ ((M : ℝ) / (N : ℝ)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) * (N : ℝ) by positivity) (sub_nonneg.mpr hMge)]
  have h2 : (M : ℝ) / ((N : ℝ) + 1) ≤ (M : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg M) hNpos (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h1 (minEnergyOn_nonneg hf N X)
  have h4 : 2 * ((M : ℝ) - (N : ℝ)) * ((M : ℝ) / ((N : ℝ) + 1)) * f 0 ≤
      2 * ((M : ℝ) - (N : ℝ)) * ((M : ℝ) / (N : ℝ)) * f 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) (hf 0 le_rfl)
  linarith

end CombinatorialBounds

/-! ### 6. Closed Cubes `[0, L]^d` and Box Volume Identities -/

section CubeGeometry

/-- The closed cube `[0, L]^d ⊆ ℝ^d`. -/
def cube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc 0 L}

/-- Definitional unfolding of `cube`. -/
theorem cube_def (d : ℕ) (L : ℝ) :
    cube d L = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc 0 L} := rfl

/-- `0` lies in `cube d L` whenever `0 ≤ L`. -/
theorem zero_mem_cube (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ cube d L := fun _ ↦ ⟨le_rfl, hL⟩

/-- `cube d L` is convex. -/
theorem convex_cube (d : ℕ) (L : ℝ) : Convex ℝ (cube d L) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc 0 L (hx i) (hy i) ha hb hab

/-- `cube d L` is closed. -/
theorem isClosed_cube (d : ℕ) (L : ℝ) : IsClosed (cube d L) := by
  rw [show cube d L = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc 0 L by
    ext x; simp [cube_def]]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `cube d L` is bounded. -/
theorem isBounded_cube (d : ℕ) (L : ℝ) : Bornology.IsBounded (cube d L) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨√(d : ℝ) * max L 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (√(d : ℝ) * max L 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, x i ^ 2 ≤ ∑ _i : Fin d, (max L 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [(hx i).1, (hx i).2, le_max_left L 0, le_max_right L 0]
      _ = (d : ℝ) * (max L 0) ^ 2 := by simp
  have hnn : 0 ≤ √(d : ℝ) * max L 0 := by positivity
  nlinarith [norm_nonneg x]

/-- Lebesgue measure of a coordinatewise product box in `ℝ^d`. -/
theorem volume_box_eq {d : ℕ} (s : Fin d → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ s i} = ∏ i : Fin d, volume (s i) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ s i}
  have hmeas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' s i by ext x; simp [S]]
    exact MeasurableSet.iInter fun i ↦ (hs i).preimage (PiLp.continuous_apply 2 _ i).measurable
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' S = Set.univ.pi s := by ext x; simp [S]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet, hpre,
    volume_pi, Measure.pi_pi]

/-- Volume of `cube d L` for `0 ≤ L`. -/
theorem volume_cube_toReal (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (volume (cube d L)).toReal = L ^ d := by
  have hvol : volume (cube d L) = ENNReal.ofReal L ^ d := by
    rw [cube_def, volume_box_eq _ fun _ ↦ measurableSet_Icc]; simp [Real.volume_Icc]
  rw [hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

/-- Scaling behavior of `(volume S).toReal` under nonnegative scalar dilation `t • S`. -/
theorem volume_smul_toReal {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (S : Set (EuclideanSpace ℝ (Fin d))) :
    (volume (t • S)).toReal = t ^ d * (volume S).toReal := by
  rw [Measure.addHaar_smul volume t S, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg ht d), ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht d)]

/-- Positive scalar dilation of `cube d L` equals `cube d (t * L)`. -/
theorem cube_smul_eq (d : ℕ) {t L : ℝ} (ht : 0 < t) : t • cube d L = cube d (t * L) := by
  ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', cube_def, cube_def]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [inv_pos.mpr ht, mul_inv_cancel₀ ht.ne'],
      by have := mul_le_mul_of_nonneg_left h2 ht.le; rwa [← mul_assoc, mul_inv_cancel₀ ht.ne',
        one_mul] at this⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mul_nonneg (inv_nonneg.mpr ht.le) h1,
      by have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)
         rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at this⟩⟩

end CubeGeometry

section LatticeScalingAndCosets

/-- Multiplication by a nonzero real scalar `c` gives an equivalence `Φ ≃ c • Φ` of lattice
elements. -/
def smulLatticeEquiv {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : Φ ≃ ↥(c • Φ) where
  toFun u := ⟨c • (u : EuclideanSpace ℝ (Fin d)), Submodule.smul_mem_pointwise_smul _ _ _ u.2⟩
  invFun v := ⟨c⁻¹ • (v : EuclideanSpace ℝ (Fin d)), by
    obtain ⟨u, hu, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp v.2
    rwa [← heq, inv_smul_smul₀ hc]⟩
  left_inv u := Subtype.ext (inv_smul_smul₀ hc _)
  right_inv v := Subtype.ext (smul_inv_smul₀ hc _)

@[simp]
theorem smulLatticeEquiv_apply_coe {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (u : Φ) :
    ((smulLatticeEquiv hc Φ u : ↥(c • Φ)) : EuclideanSpace ℝ (Fin d)) =
      c • (u : EuclideanSpace ℝ (Fin d)) := rfl

/-- Any natural-number multiple `(m : ℝ) • Φ` of a `ℤ`-submodule `Φ` is a sublattice of `Φ`. -/
theorem natCast_smul_le {d : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    (m : ℝ) • Φ ≤ Φ := fun _ hy ↦ by
  obtain ⟨_, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx m

/-- Any `IsCosetReps Φ Λ ω` system of a full-rank sublattice `Φ ≤ Λ` has cardinality
`κ = covolume Φ / covolume Λ ≥ 1`. -/
theorem card_eq_covolume_div_of_isCosetReps {d κ : ℕ}
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology Φ] [IsZLattice ℝ Φ] [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΦΛ : Φ ≤ Λ) {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ Λ ω) :
    1 ≤ κ ∧ (κ : ℝ) = ZLattice.covolume Φ volume / ZLattice.covolume Λ volume := by
  obtain ⟨_, hbij⟩ := (isCosetReps_iff_bijective_quotient hΦΛ ω).mp hω
  have hcard : κ = Nat.card (↥Λ ⧸ Φ.submoduleOf Λ) := by
    rw [← Nat.card_fin κ]; exact Nat.card_congr (Equiv.ofBijective _ hbij)
  have hrel : Φ.toAddSubgroup.relIndex Λ.toAddSubgroup = Nat.card (↥Λ ⧸ Φ.submoduleOf Λ) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]; rfl
  have hκ_eq : (κ : ℝ) = ZLattice.covolume Φ volume / ZLattice.covolume Λ volume := by
    rw [hcard, ← hrel, ← ZLattice.covolume_div_covolume_eq_relIndex' Φ Λ hΦΛ]
  exact ⟨Nat.cast_pos.mp (hκ_eq ▸ div_pos (ZLattice.covolume_pos Φ volume)
    (ZLattice.covolume_pos Λ volume)), hκ_eq⟩

/-- Every full-rank sublattice `Φ ≤ Λ` admits a finite system of coset representatives. -/
theorem exists_isCosetReps_of_le {d : ℕ}
    {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology Φ] [IsZLattice ℝ Φ] [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΦΛ : Φ ≤ Λ) :
    ∃ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin d)), IsCosetReps Φ Λ ω := by
  have hpos : 0 < Φ.toAddSubgroup.relIndex Λ.toAddSubgroup := by
    exact_mod_cast (ZLattice.covolume_div_covolume_eq_relIndex' Φ Λ hΦΛ ▸
      div_pos (ZLattice.covolume_pos Φ volume) (ZLattice.covolume_pos Λ volume))
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at hpos
  have : Finite (↥Λ ⧸ Φ.submoduleOf Λ) := (Nat.card_pos_iff.mp hpos).2
  let e' : Fin (Nat.card (↥Λ ⧸ Φ.submoduleOf Λ)) ≃ (↥Λ ⧸ Φ.submoduleOf Λ) :=
    (Finite.equivFinOfCardEq rfl).symm
  let ω : Fin (Nat.card (↥Λ ⧸ Φ.submoduleOf Λ)) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (Quotient.out (e' i) : Λ).1
  refine ⟨_, ω, (isCosetReps_iff_bijective_quotient hΦΛ ω).mpr
    ⟨fun i ↦ (Quotient.out (e' i)).2, ?_⟩⟩
  rw [show (fun i ↦ Submodule.Quotient.mk (p := Φ.submoduleOf Λ)
    ⟨ω i, (Quotient.out (e' i)).2⟩) = e' by ext i; exact Quotient.out_eq (e' i)]
  exact e'.bijective

/-- Scaling identity for the Gaussian lattice-periodic potential under nonzero dilation `c • Φ`. -/
theorem gaussianPeriodicPotential_scale {d : ℕ} {a c : ℝ} (hc : c ≠ 0)
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) :
    gaussianPeriodicPotential (a * c ^ 2) Φ (c⁻¹ • z) =
      gaussianPeriodicPotential a (c • Φ) z := by
  rw [gaussianPeriodicPotential_def, gaussianPeriodicPotential_def, periodizePotential_def,
    periodizePotential_def, ← (smulLatticeEquiv hc Φ).tsum_eq]
  refine tsum_congr fun u ↦ ?_
  rw [show c⁻¹ • z + (u : EuclideanSpace ℝ (Fin d)) =
      c⁻¹ • (z + c • (u : EuclideanSpace ℝ (Fin d))) by rw [smul_add, inv_smul_smul₀ hc],
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  congr 1
  change -(a * c ^ 2) * ((c ^ 2)⁻¹ * ‖z + c • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
    -a * ‖z + c • (u : EuclideanSpace ℝ (Fin d))‖ ^ 2
  field_simp [pow_ne_zero 2 hc]

end LatticeScalingAndCosets

end

end Papers.arxiv_2307_15822
