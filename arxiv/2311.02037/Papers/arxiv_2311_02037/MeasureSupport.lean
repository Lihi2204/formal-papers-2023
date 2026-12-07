module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pierre-David
   Letourneau, Dalton Jones, M. Harper Langston, "An Efficient Framework for Global Non-Convex
   Polynomial Optimization with Algebraic Constraints", arXiv:2311.02037,
   https://arxiv.org/abs/2311.02037. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.MvPolynomial

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Measure Support Containment on Zero Loci and Algebraic Subcubes

Monotone level-set convergence and support containment on polynomial zero loci and algebraic
subsets of `[-1, 1]^D`.

## Main declarations

* `zeroLocus`: the zero set `{x : Fin D → ℝ | g x = 0}`.
* `invSqLevelSet` and `invSqLevelSetOne`: the inverse-square level sets
  `{x | 1 / (n + 1) ≤ (g x) ^ 2}` and `{x | 1 / n ≤ (g x) ^ 2}`.
* `tendsto_measure_invSqLevelSet_inter` and `tendsto_measure_invSqLevelSetOne_inter`: monotone
  convergence of `μ (A_n ∩ S)` to `μ S` for any subset `S ⊆ (zeroLocus g)ᶜ`.
* `measure_compl_zeroLocus_eq_zero_of_lintegral_sq_eq_zero`,
  `measure_compl_zeroLocus_eq_zero_of_integral_sq_eq_zero`, and
  `support_subset_zeroLocus_of_integral_sq_eq_zero`: vanishing of `∫ g ^ 2 dμ` implies
  `μ (zeroLocus g)ᶜ = 0` and `μ.support ⊆ zeroLocus g`.
* `unitHypercube`, `algebraicSubcube`, and
  `measure_algebraicSubcube_eq_one_of_integral_sq_eq_zero`: polynomial specializations for
  finite and probability measures concentrated on `[-1, 1]^D`.

## Source correspondence

Formalizes `arXiv:2311.02037v2` (`main.tex`), Appendix A:
* Lemma 4 (`\label{lemma:set_convergence}`, Eq. `(eqn:An)`): `invSqLevelSet`,
  `invSqLevelSetOne`, `iUnion_invSqLevelSetOne_inter`, `liminf_invSqLevelSet_inter`,
  `limsup_invSqLevelSet_inter`, `tendsto_measure_invSqLevelSet_inter`, and
  `tendsto_measure_invSqLevelSetOne_inter`.
* Proposition 5:
  `measure_compl_zeroLocus_eq_zero_of_lintegral_sq_eq_zero`,
  `measure_compl_zeroLocus_eq_zero_of_integral_sq_eq_zero`,
  `support_subset_zeroLocus_of_integral_sq_eq_zero`, and
  `measure_algebraicSubcube_eq_one_of_integral_sq_eq_zero`.
* Eq. (19): `algebraicSubcube`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_02037

open Filter MeasureTheory Set
open scoped Topology ENNReal

section LevelSets

variable {D : ℕ}

/-- The zero locus `{x : Fin D → ℝ | g x = 0}` of a real-valued function `g` on `Fin D → ℝ`. -/
def zeroLocus (g : (Fin D → ℝ) → ℝ) : Set (Fin D → ℝ) :=
  {x | g x = 0}

/-- Definitional unfolding of `zeroLocus`. -/
theorem zeroLocus_def (g : (Fin D → ℝ) → ℝ) : zeroLocus g = {x | g x = 0} := by rfl

/-- Membership characterization for `zeroLocus`. -/
@[simp, grind =]
theorem mem_zeroLocus_iff (g : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    x ∈ zeroLocus g ↔ g x = 0 := Iff.rfl

/-- Membership characterization for the complement `(zeroLocus g)ᶜ`. -/
theorem mem_compl_zeroLocus_iff (g : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    x ∈ (zeroLocus g)ᶜ ↔ g x ≠ 0 := Iff.rfl

/-- The zero locus of a continuous function is closed. -/
theorem isClosed_zeroLocus {g : (Fin D → ℝ) → ℝ} (hg : Continuous g) :
    IsClosed (zeroLocus g) := by
  have hpre : zeroLocus g = g ⁻¹' {0} := by ext x; simp
  rw [hpre]
  exact isClosed_singleton.preimage hg

/-- The zero locus of a measurable function is measurable. -/
theorem measurableSet_zeroLocus {g : (Fin D → ℝ) → ℝ} (hg : Measurable g) :
    MeasurableSet (zeroLocus g) := by
  have hpre : zeroLocus g = g ⁻¹' {0} := by ext x; simp
  rw [hpre]
  exact hg (measurableSet_singleton 0)

/-- The complement of the zero locus of a measurable function is measurable. -/
theorem measurableSet_compl_zeroLocus {g : (Fin D → ℝ) → ℝ} (hg : Measurable g) :
    MeasurableSet (zeroLocus g)ᶜ :=
  (measurableSet_zeroLocus hg).compl

/-- The 0-indexed inverse-square level set `{x : Fin D → ℝ | 1 / (n + 1) ≤ (g x) ^ 2}`,
avoiding `n = 0` division by zero. -/
def invSqLevelSet (g : (Fin D → ℝ) → ℝ) (n : ℕ) : Set (Fin D → ℝ) :=
  {x | 1 / ((n : ℝ) + 1) ≤ (g x) ^ 2}

/-- Definitional unfolding of `invSqLevelSet`. -/
theorem invSqLevelSet_def (g : (Fin D → ℝ) → ℝ) (n : ℕ) :
    invSqLevelSet g n = {x | 1 / ((n : ℝ) + 1) ≤ (g x) ^ 2} := by rfl

/-- Membership characterization for `invSqLevelSet` in `simp`-normal form. -/
@[simp, grind =]
theorem mem_invSqLevelSet_iff (g : (Fin D → ℝ) → ℝ) (n : ℕ) (x : Fin D → ℝ) :
    x ∈ invSqLevelSet g n ↔ ((n : ℝ) + 1)⁻¹ ≤ (g x) ^ 2 := by
  simp only [invSqLevelSet, mem_ofPred_eq, one_div]

/-- Division form of `mem_invSqLevelSet_iff`. -/
theorem mem_invSqLevelSet_iff_one_div (g : (Fin D → ℝ) → ℝ) (n : ℕ) (x : Fin D → ℝ) :
    x ∈ invSqLevelSet g n ↔ 1 / ((n : ℝ) + 1) ≤ (g x) ^ 2 := Iff.rfl

/-- Every `invSqLevelSet g n` of a continuous function `g` is closed. -/
theorem isClosed_invSqLevelSet {g : (Fin D → ℝ) → ℝ} (hg : Continuous g) (n : ℕ) :
    IsClosed (invSqLevelSet g n) := by
  have hpre : invSqLevelSet g n = (fun x ↦ g x ^ 2) ⁻¹' Ici (1 / ((n : ℝ) + 1)) := by
    ext x; simp
  rw [hpre]
  exact isClosed_Ici.preimage (hg.pow 2)

/-- Every `invSqLevelSet g n` of a measurable function `g` is measurable. -/
theorem measurableSet_invSqLevelSet {g : (Fin D → ℝ) → ℝ} (hg : Measurable g) (n : ℕ) :
    MeasurableSet (invSqLevelSet g n) := by
  have hpre : invSqLevelSet g n = (fun x ↦ g x ^ 2) ⁻¹' Ici (1 / ((n : ℝ) + 1)) := by
    ext x; simp
  rw [hpre]
  exact (hg.pow_const 2) measurableSet_Ici

/-- Every `invSqLevelSet g n` lies in `(zeroLocus g)ᶜ`. -/
theorem invSqLevelSet_subset_compl_zeroLocus (g : (Fin D → ℝ) → ℝ) (n : ℕ) :
    invSqLevelSet g n ⊆ (zeroLocus g)ᶜ := by
  intro x hx hgx
  rw [mem_invSqLevelSet_iff_one_div, hgx, sq, mul_zero] at hx
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact not_lt_of_ge hx hpos

/-- The 1-indexed inverse-square level set `{x : Fin D → ℝ | 1 / n ≤ (g x) ^ 2}` (at `n = 0`
totalized division `1 / 0 = 0` gives `invSqLevelSetOne g 0 = Set.univ`). -/
def invSqLevelSetOne (g : (Fin D → ℝ) → ℝ) (n : ℕ) : Set (Fin D → ℝ) :=
  {x | 1 / (n : ℝ) ≤ (g x) ^ 2}

/-- Definitional unfolding of `invSqLevelSetOne`. -/
theorem invSqLevelSetOne_def (g : (Fin D → ℝ) → ℝ) (n : ℕ) :
    invSqLevelSetOne g n = {x | 1 / (n : ℝ) ≤ (g x) ^ 2} := by rfl

/-- Membership characterization for `invSqLevelSetOne` in `simp`-normal form. -/
@[simp, grind =]
theorem mem_invSqLevelSetOne_iff (g : (Fin D → ℝ) → ℝ) (n : ℕ) (x : Fin D → ℝ) :
    x ∈ invSqLevelSetOne g n ↔ (n : ℝ)⁻¹ ≤ (g x) ^ 2 := by
  simp only [invSqLevelSetOne, mem_ofPred_eq, one_div]

/-- Division form of `mem_invSqLevelSetOne_iff`. -/
theorem mem_invSqLevelSetOne_iff_one_div (g : (Fin D → ℝ) → ℝ) (n : ℕ) (x : Fin D → ℝ) :
    x ∈ invSqLevelSetOne g n ↔ 1 / (n : ℝ) ≤ (g x) ^ 2 := Iff.rfl

/-- At `n = 0`, Lean's totalized `1 / 0 = 0` makes `invSqLevelSetOne g 0 = Set.univ`. -/
@[simp]
theorem invSqLevelSetOne_zero (g : (Fin D → ℝ) → ℝ) :
    invSqLevelSetOne g 0 = Set.univ := by
  ext x
  simp [sq_nonneg]

/-- Shifting `invSqLevelSetOne` by `1` recovers the 0-indexed `invSqLevelSet`. -/
@[simp]
theorem invSqLevelSetOne_succ (g : (Fin D → ℝ) → ℝ) (n : ℕ) :
    invSqLevelSetOne g (n + 1) = invSqLevelSet g n := by
  ext x
  simp [Nat.cast_add, Nat.cast_one]

/-- Every `invSqLevelSetOne g n` of a continuous function `g` is closed. -/
theorem isClosed_invSqLevelSetOne {g : (Fin D → ℝ) → ℝ} (hg : Continuous g) (n : ℕ) :
    IsClosed (invSqLevelSetOne g n) := by
  cases n with
  | zero =>
    rw [invSqLevelSetOne_zero]
    exact isClosed_univ
  | succ n =>
    rw [invSqLevelSetOne_succ]
    exact isClosed_invSqLevelSet hg n

/-- Every `invSqLevelSetOne g n` of a measurable function `g` is measurable. -/
theorem measurableSet_invSqLevelSetOne {g : (Fin D → ℝ) → ℝ} (hg : Measurable g) (n : ℕ) :
    MeasurableSet (invSqLevelSetOne g n) := by
  cases n with
  | zero =>
    rw [invSqLevelSetOne_zero]
    exact MeasurableSet.univ
  | succ n =>
    rw [invSqLevelSetOne_succ]
    exact measurableSet_invSqLevelSet hg n

/-- For `1 ≤ n`, `invSqLevelSetOne g n` is contained in `(zeroLocus g)ᶜ`. -/
theorem invSqLevelSetOne_subset_compl_zeroLocus (g : (Fin D → ℝ) → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    invSqLevelSetOne g n ⊆ (zeroLocus g)ᶜ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [invSqLevelSetOne_succ]
  exact invSqLevelSet_subset_compl_zeroLocus g k

end LevelSets

section SetConvergence

variable {D : ℕ}

/-- `invSqLevelSet g` is monotone increasing in `n`. -/
theorem invSqLevelSet_mono (g : (Fin D → ℝ) → ℝ) : Monotone (invSqLevelSet g) := by
  intro m n hmn x hx
  rw [mem_invSqLevelSet_iff_one_div] at hx ⊢
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    gcongr
  exact le_trans hle hx

/-- Intersecting `invSqLevelSet g` with any set `S` preserves monotonicity in `n`. -/
theorem invSqLevelSet_inter_mono (g : (Fin D → ℝ) → ℝ) (S : Set (Fin D → ℝ)) :
    Monotone (fun n ↦ invSqLevelSet g n ∩ S) :=
  fun _ _ hmn ↦ inter_subset_inter_left S (invSqLevelSet_mono g hmn)

/-- For `1 ≤ m ≤ n`, `invSqLevelSetOne g m ⊆ invSqLevelSetOne g n`. -/
theorem invSqLevelSetOne_monoOn (g : (Fin D → ℝ) → ℝ) :
    MonotoneOn (invSqLevelSetOne g) (Set.Ici 1) := by
  intro m hm n hn hmn x hx
  rw [mem_invSqLevelSetOne_iff_one_div] at hx ⊢
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm
  have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / (m : ℝ) := by
    gcongr
  exact le_trans hle hx

/-- Intersecting `invSqLevelSetOne g` with `S` is monotone on `{n | 1 ≤ n}`. -/
theorem invSqLevelSetOne_inter_monoOn (g : (Fin D → ℝ) → ℝ) (S : Set (Fin D → ℝ)) :
    MonotoneOn (fun n ↦ invSqLevelSetOne g n ∩ S) (Set.Ici 1) :=
  fun _ hm _ hn hmn ↦ inter_subset_inter_left S (invSqLevelSetOne_monoOn g hm hn hmn)

/-- For any `S ⊆ (zeroLocus g)ᶜ`, the increasing union `⋃ n, (invSqLevelSet g n ∩ S)`
equals `S`. -/
theorem iUnion_invSqLevelSet_inter (g : (Fin D → ℝ) → ℝ) {S : Set (Fin D → ℝ)}
    (hS : S ⊆ (zeroLocus g)ᶜ) :
    (⋃ n, invSqLevelSet g n ∩ S) = S := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨n, _, hxS⟩
    exact hxS
  · intro hxS
    have hgx : g x ≠ 0 := hS hxS
    have hsq_pos : 0 < g x ^ 2 := sq_pos_of_ne_zero hgx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hsq_pos
    exact mem_iUnion.mpr ⟨n, le_of_lt hn, hxS⟩

/-- 1-indexed union version of `iUnion_invSqLevelSet_inter`: `⋃ n ≥ 1, invSqLevelSetOne g n ∩ S = S`
for any `S ⊆ (zeroLocus g)ᶜ`. -/
theorem iUnion_invSqLevelSetOne_inter (g : (Fin D → ℝ) → ℝ) {S : Set (Fin D → ℝ)}
    (hS : S ⊆ (zeroLocus g)ᶜ) :
    (⋃ n ≥ 1, invSqLevelSetOne g n ∩ S) = S := by
  have h_eq : (⋃ n ≥ 1, invSqLevelSetOne g n ∩ S) = ⋃ k, invSqLevelSet g k ∩ S := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨n, hn, hxn⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨k, by rwa [invSqLevelSetOne_succ] at hxn⟩
    · rintro ⟨k, hxk⟩
      exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), by rwa [invSqLevelSetOne_succ]⟩
  rw [h_eq]
  exact iUnion_invSqLevelSet_inter g hS

/-- Set-theoretic `liminf` convergence of `invSqLevelSet g n ∩ S` to `S`. -/
theorem liminf_invSqLevelSet_inter (g : (Fin D → ℝ) → ℝ) {S : Set (Fin D → ℝ)}
    (hS : S ⊆ (zeroLocus g)ᶜ) :
    liminf (fun n ↦ invSqLevelSet g n ∩ S) atTop = S := by
  ext x
  rw [mem_liminf_iff_eventually_mem]
  constructor
  · intro hx
    rcases hx.exists with ⟨_, _, hxS⟩
    exact hxS
  · intro hxS
    have hsq_pos : 0 < g x ^ 2 := sq_pos_of_ne_zero (hS hxS)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hsq_pos
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    exact ⟨invSqLevelSet_mono g hn (le_of_lt hN), hxS⟩

/-- Set-theoretic `limsup` convergence of `invSqLevelSet g n ∩ S` to `S`. -/
theorem limsup_invSqLevelSet_inter (g : (Fin D → ℝ) → ℝ) {S : Set (Fin D → ℝ)}
    (hS : S ⊆ (zeroLocus g)ᶜ) :
    limsup (fun n ↦ invSqLevelSet g n ∩ S) atTop = S := by
  ext x
  rw [mem_limsup_iff_frequently_mem]
  constructor
  · intro hx
    rcases hx.exists with ⟨_, _, hxS⟩
    exact hxS
  · intro hxS
    have hsq_pos : 0 < g x ^ 2 := sq_pos_of_ne_zero (hS hxS)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hsq_pos
    refine frequently_atTop.mpr fun m ↦ ⟨max m N, le_max_left m N, ?_⟩
    exact ⟨invSqLevelSet_mono g (le_max_right m N) (le_of_lt hN), hxS⟩

/-- For any `S ⊆ (zeroLocus g)ᶜ`, `μ (invSqLevelSet g n ∩ S)` converges to `μ S` as `n → ∞`,
by monotone continuity from below of the measure `μ`. -/
theorem tendsto_measure_invSqLevelSet_inter (g : (Fin D → ℝ) → ℝ) (μ : Measure (Fin D → ℝ))
    {S : Set (Fin D → ℝ)} (hS : S ⊆ (zeroLocus g)ᶜ) :
    Tendsto (fun n ↦ μ (invSqLevelSet g n ∩ S)) atTop (𝓝 (μ S)) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ) (invSqLevelSet_inter_mono g S)
  rwa [iUnion_invSqLevelSet_inter g hS] at h

/-- 1-indexed version of `tendsto_measure_invSqLevelSet_inter`. -/
theorem tendsto_measure_invSqLevelSetOne_inter (g : (Fin D → ℝ) → ℝ) (μ : Measure (Fin D → ℝ))
    {S : Set (Fin D → ℝ)} (hS : S ⊆ (zeroLocus g)ᶜ) :
    Tendsto (fun n ↦ μ (invSqLevelSetOne g n ∩ S)) atTop (𝓝 (μ S)) := by
  have h_shift :
      Tendsto (fun n ↦ μ (invSqLevelSetOne g (n + 1) ∩ S)) atTop (𝓝 (μ S)) := by
    simp only [invSqLevelSetOne_succ]
    exact tendsto_measure_invSqLevelSet_inter g μ hS
  exact (tendsto_add_atTop_iff_nat 1).mp h_shift

/-- Real-valued measure convergence version of `tendsto_measure_invSqLevelSet_inter` for
finite measures. -/
theorem tendsto_measure_toReal_invSqLevelSet_inter (g : (Fin D → ℝ) → ℝ)
    (μ : Measure (Fin D → ℝ)) [IsFiniteMeasure μ] {S : Set (Fin D → ℝ)}
    (hS : S ⊆ (zeroLocus g)ᶜ) :
    Tendsto (fun n ↦ (μ (invSqLevelSet g n ∩ S)).toReal) atTop (𝓝 (μ S).toReal) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ S)).comp
    (tendsto_measure_invSqLevelSet_inter g μ hS)

/-- Real-valued measure convergence version of `tendsto_measure_invSqLevelSetOne_inter` for
finite measures. -/
theorem tendsto_measure_toReal_invSqLevelSetOne_inter (g : (Fin D → ℝ) → ℝ)
    (μ : Measure (Fin D → ℝ)) [IsFiniteMeasure μ] {S : Set (Fin D → ℝ)}
    (hS : S ⊆ (zeroLocus g)ᶜ) :
    Tendsto (fun n ↦ (μ (invSqLevelSetOne g n ∩ S)).toReal) atTop (𝓝 (μ S).toReal) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ S)).comp
    (tendsto_measure_invSqLevelSetOne_inter g μ hS)

end SetConvergence

section SupportContainment

variable {D : ℕ}

/-- Lower bound on the Lebesgue integral of `g ^ 2` via `invSqLevelSet g n ∩ S`:
`ENNReal.ofReal (1 / (n + 1)) * μ (invSqLevelSet g n ∩ S) ≤ ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ`. -/
theorem inv_succ_mul_measure_invSqLevelSet_inter_le_lintegral_sq
    {g : (Fin D → ℝ) → ℝ} {μ : Measure (Fin D → ℝ)} (hg : Measurable g)
    {S : Set (Fin D → ℝ)} (hS : MeasurableSet S) (n : ℕ) :
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (invSqLevelSet g n ∩ S) ≤
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  have hmeas : MeasurableSet (invSqLevelSet g n ∩ S) :=
    (measurableSet_invSqLevelSet hg n).inter hS
  calc
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (invSqLevelSet g n ∩ S)
        = ∫⁻ _ in invSqLevelSet g n ∩ S, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∂μ := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ x in invSqLevelSet g n ∩ S, ENNReal.ofReal (g x ^ 2) ∂μ := by
          refine setLIntegral_mono' hmeas fun x hx ↦ ?_
          exact ENNReal.ofReal_le_ofReal hx.1
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ :=
          setLIntegral_le_lintegral _ _

/-- Bochner-integral level-set lower bound:
`1 / (n + 1) * (μ (invSqLevelSet g n ∩ S)).toReal ≤ ∫ x, g x ^ 2 ∂μ`. -/
theorem inv_succ_mul_measureReal_invSqLevelSet_inter_le_integral_sq
    {g : (Fin D → ℝ) → ℝ} {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hg : Measurable g) (hint : Integrable (fun x ↦ g x ^ 2) μ)
    {S : Set (Fin D → ℝ)} (hS : MeasurableSet S) (n : ℕ) :
    1 / ((n : ℝ) + 1) * (μ (invSqLevelSet g n ∩ S)).toReal ≤ ∫ x, g x ^ 2 ∂μ := by
  have hmeas : MeasurableSet (invSqLevelSet g n ∩ S) :=
    (measurableSet_invSqLevelSet hg n).inter hS
  have hconst_int : IntegrableOn (fun _ : Fin D → ℝ ↦ 1 / ((n : ℝ) + 1))
      (invSqLevelSet g n ∩ S) μ :=
    integrableOn_const (hs := measure_ne_top μ _)
  calc
    1 / ((n : ℝ) + 1) * (μ (invSqLevelSet g n ∩ S)).toReal
        = ∫ _ in invSqLevelSet g n ∩ S, (1 / ((n : ℝ) + 1) : ℝ) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    _ ≤ ∫ x in invSqLevelSet g n ∩ S, g x ^ 2 ∂μ := by
          refine setIntegral_mono_on hconst_int hint.integrableOn hmeas fun x hx ↦ ?_
          exact hx.1
    _ ≤ ∫ x, g x ^ 2 ∂μ := by
          refine setIntegral_le_integral hint
            (Filter.Eventually.of_forall fun x ↦ sq_nonneg (g x))

/-- Measurable-subset zero-locus nullity via the Lebesgue integral: if `∫⁻ g ^ 2 dμ = 0` for a
finite measure `μ` and measurable `g`, then every measurable subset `S ⊆ (zeroLocus g)ᶜ` has
`μ S = 0`. -/
theorem measure_eq_zero_of_subset_compl_zeroLocus_of_lintegral_sq_eq_zero
    {g : (Fin D → ℝ) → ℝ} {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hg : Measurable g) {S : Set (Fin D → ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ (zeroLocus g)ᶜ) (hzero : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) = 0) :
    μ S = 0 := by
  by_contra hμS_ne
  have hμS_toReal_pos : 0 < (μ S).toReal :=
    ENNReal.toReal_pos hμS_ne (measure_ne_top μ S)
  have htend := tendsto_measure_toReal_invSqLevelSet_inter g μ hS_sub
  have hhalf : (μ S).toReal / 2 < (μ S).toReal := half_lt_self hμS_toReal_pos
  obtain ⟨N, hN⟩ :=
    ((tendsto_order.1 htend).1 ((μ S).toReal / 2) hhalf).exists
  have hAN_pos_real : 0 < (μ (invSqLevelSet g N ∩ S)).toReal :=
    lt_trans (half_pos hμS_toReal_pos) hN
  have hAN_ne_zero : μ (invSqLevelSet g N ∩ S) ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hAN_pos_real
    exact lt_irrefl 0 hAN_pos_real
  have hconst_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
    rw [ENNReal.ofReal_pos]
    positivity
  have hprod_pos :
      0 < ENNReal.ofReal (1 / ((N : ℝ) + 1)) * μ (invSqLevelSet g N ∩ S) :=
    ENNReal.mul_pos hconst_pos.ne' hAN_ne_zero
  have hle := inv_succ_mul_measure_invSqLevelSet_inter_le_lintegral_sq (μ := μ) hg hS_meas N
  rw [hzero] at hle
  exact not_lt_of_ge hle hprod_pos

/-- Lebesgue-integral zero-locus nullity: if `g` is measurable, `μ` is finite, and
`∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = 0`, then `μ (zeroLocus g)ᶜ = 0`. -/
theorem measure_compl_zeroLocus_eq_zero_of_lintegral_sq_eq_zero
    {g : (Fin D → ℝ) → ℝ} {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hg : Measurable g) (hzero : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) = 0) :
    μ (zeroLocus g)ᶜ = 0 :=
  measure_eq_zero_of_subset_compl_zeroLocus_of_lintegral_sq_eq_zero hg
    (measurableSet_compl_zeroLocus hg) Subset.rfl hzero

/-- Bochner-integral zero-locus nullity: if `g` is measurable, `μ` is finite,
`Integrable (fun x ↦ g x ^ 2) μ`, and `∫ x, g x ^ 2 ∂μ = 0`, then `μ (zeroLocus g)ᶜ = 0`. -/
theorem measure_compl_zeroLocus_eq_zero_of_integral_sq_eq_zero
    {g : (Fin D → ℝ) → ℝ} {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hg : Measurable g) (hint : Integrable (fun x ↦ g x ^ 2) μ)
    (hzero : ∫ x, g x ^ 2 ∂μ = 0) :
    μ (zeroLocus g)ᶜ = 0 := by
  have hlin : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg (g x)), hzero, ENNReal.ofReal_zero]
  exact measure_compl_zeroLocus_eq_zero_of_lintegral_sq_eq_zero hg hlin

/-- Subset Bochner-integral zero-locus nullity: for any subset `S ⊆ (zeroLocus g)ᶜ`,
`μ S = 0`. -/
theorem measure_eq_zero_of_subset_compl_zeroLocus_of_integral_sq_eq_zero
    {g : (Fin D → ℝ) → ℝ} {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hg : Measurable g) (hint : Integrable (fun x ↦ g x ^ 2) μ)
    {S : Set (Fin D → ℝ)} (hS_sub : S ⊆ (zeroLocus g)ᶜ)
    (hzero : ∫ x, g x ^ 2 ∂μ = 0) :
    μ S = 0 :=
  measure_mono_null hS_sub
    (measure_compl_zeroLocus_eq_zero_of_integral_sq_eq_zero hg hint hzero)

/-- Topological support containment in the zero locus: if `g : (Fin D → ℝ) → ℝ` is continuous,
`μ` is a finite measure on `Fin D → ℝ`, `Integrable (fun x ↦ g x ^ 2) μ`, and
`∫ x, g x ^ 2 ∂μ = 0`, then `μ.support ⊆ zeroLocus g`. -/
theorem support_subset_zeroLocus_of_integral_sq_eq_zero
    {g : (Fin D → ℝ) → ℝ} {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hg : Continuous g) (hint : Integrable (fun x ↦ g x ^ 2) μ)
    (hzero : ∫ x, g x ^ 2 ∂μ = 0) :
    μ.support ⊆ zeroLocus g := by
  have hcompl : μ (zeroLocus g)ᶜ = 0 :=
    measure_compl_zeroLocus_eq_zero_of_integral_sq_eq_zero hg.measurable hint hzero
  exact Measure.support_subset_of_isClosed (isClosed_zeroLocus hg) (mem_ae_iff.mpr hcompl)

end SupportContainment

section PolynomialHypercube

/-- The closed unit hypercube `[-1, 1]^D` in `Fin D → ℝ`. -/
def unitHypercube (D : ℕ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `unitHypercube`. -/
theorem unitHypercube_def (D : ℕ) :
    unitHypercube D = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Membership characterization for `unitHypercube` in `simp`-normal form. -/
@[simp, grind =]
theorem mem_unitHypercube_iff (D : ℕ) (x : Fin D → ℝ) :
    x ∈ unitHypercube D ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  simp only [unitHypercube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- Interval membership characterization for `unitHypercube`. -/
theorem mem_unitHypercube_iff_Icc (D : ℕ) (x : Fin D → ℝ) :
    x ∈ unitHypercube D ↔ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [unitHypercube, Set.mem_pi, Set.mem_univ, true_implies]

/-- `unitHypercube D` is compact. -/
theorem isCompact_unitHypercube (D : ℕ) : IsCompact (unitHypercube D) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `unitHypercube D` is closed. -/
theorem isClosed_unitHypercube (D : ℕ) : IsClosed (unitHypercube D) :=
  (isCompact_unitHypercube D).isClosed

/-- `unitHypercube D` is measurable. -/
theorem measurableSet_unitHypercube (D : ℕ) : MeasurableSet (unitHypercube D) :=
  (isClosed_unitHypercube D).measurableSet

/-- The algebraic subcube `{x ∈ [-1, 1]^D | ∀ j, g_j(x) = 0}` defined by a finite family of
multivariate polynomials `g : Fin J → MvPolynomial (Fin D) ℝ`. -/
def algebraicSubcube {D J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ) : Set (Fin D → ℝ) :=
  {x ∈ unitHypercube D | ∀ j, MvPolynomial.eval x (g j) = 0}

/-- Definitional unfolding of `algebraicSubcube`. -/
theorem algebraicSubcube_def {D J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ) :
    algebraicSubcube g = {x ∈ unitHypercube D | ∀ j, MvPolynomial.eval x (g j) = 0} := by rfl

/-- Membership characterization for `algebraicSubcube` in `simp`-normal form. -/
@[simp, grind =]
theorem mem_algebraicSubcube_iff {D J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ)
    (x : Fin D → ℝ) :
    x ∈ algebraicSubcube g ↔
      (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ ∀ j, MvPolynomial.eval x (g j) = 0 := by
  simp [algebraicSubcube]

/-- Membership characterization for `algebraicSubcube` relative to `unitHypercube`. -/
theorem mem_algebraicSubcube_iff_unitHypercube {D J : ℕ}
    (g : Fin J → MvPolynomial (Fin D) ℝ) (x : Fin D → ℝ) :
    x ∈ algebraicSubcube g ↔ x ∈ unitHypercube D ∧ ∀ j, MvPolynomial.eval x (g j) = 0 :=
  Iff.rfl

/-- `algebraicSubcube g` equals the intersection of `unitHypercube D` with the zero loci of
each constraint polynomial `g j`. -/
theorem algebraicSubcube_eq_inter_zeroLocus {D J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ) :
    algebraicSubcube g =
      unitHypercube D ∩ ⋂ j : Fin J, zeroLocus (fun x ↦ MvPolynomial.eval x (g j)) := by
  ext x
  simp

/-- `algebraicSubcube g` is closed in `Fin D → ℝ`. -/
theorem isClosed_algebraicSubcube {D J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ) :
    IsClosed (algebraicSubcube g) := by
  rw [algebraicSubcube_eq_inter_zeroLocus]
  refine (isClosed_unitHypercube D).inter (isClosed_iInter fun j ↦ ?_)
  exact isClosed_zeroLocus (MvPolynomial.continuous_eval (g j))

/-- `algebraicSubcube g` is compact in `Fin D → ℝ`. -/
theorem isCompact_algebraicSubcube {D J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ) :
    IsCompact (algebraicSubcube g) :=
  (isCompact_unitHypercube D).of_isClosed_subset (isClosed_algebraicSubcube g)
    fun _ hx ↦ hx.1

/-- `algebraicSubcube g` is measurable in `Fin D → ℝ`. -/
theorem measurableSet_algebraicSubcube {D J : ℕ} (g : Fin J → MvPolynomial (Fin D) ℝ) :
    MeasurableSet (algebraicSubcube g) :=
  (isClosed_algebraicSubcube g).measurableSet

/-- Any continuous function `f : (Fin D → ℝ) → ℝ` is `μ`-integrable when `μ` is finite and
concentrated on `unitHypercube D` (`μ (unitHypercube D)ᶜ = 0`). -/
theorem integrable_of_continuous_of_unitHypercube {D : ℕ} {μ : Measure (Fin D → ℝ)}
    [IsFiniteMeasure μ] (hμ : μ (unitHypercube D)ᶜ = 0)
    {f : (Fin D → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have hintOn : IntegrableOn f (unitHypercube D) μ :=
    hf.continuousOn.integrableOn_compact (isCompact_unitHypercube D)
  have hae : (Set.univ : Set (Fin D → ℝ)) =ᵐ[μ] unitHypercube D := (ae_eq_univ.2 hμ).symm
  exact integrableOn_univ.mp (hintOn.congr_set_ae hae)

/-- The square `(MvPolynomial.eval x p) ^ 2` of any multivariate polynomial `p` is integrable
with respect to any finite measure concentrated on `[-1, 1]^D`. -/
theorem integrable_sq_mvPolynomial_of_unitHypercube {D : ℕ} {μ : Measure (Fin D → ℝ)}
    [IsFiniteMeasure μ] (hμ : μ (Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (p : MvPolynomial (Fin D) ℝ) :
    Integrable (fun x ↦ MvPolynomial.eval x p ^ 2) μ := by
  rw [← unitHypercube_def] at hμ
  exact integrable_of_continuous_of_unitHypercube hμ
    ((MvPolynomial.continuous_eval p).pow 2)

/-- Single-polynomial null-complement zero-locus containment on `[-1, 1]^D`:
if `∫ x, (MvPolynomial.eval x p) ^ 2 ∂μ = 0` for a finite measure concentrated on `[-1, 1]^D`,
then `μ (zeroLocus (fun x ↦ MvPolynomial.eval x p))ᶜ = 0`. -/
theorem measure_compl_zeroLocus_mvPolynomial_eq_zero {D : ℕ} {μ : Measure (Fin D → ℝ)}
    [IsFiniteMeasure μ] (hμ : μ (Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (p : MvPolynomial (Fin D) ℝ) (hint : ∫ x, MvPolynomial.eval x p ^ 2 ∂μ = 0) :
    μ (zeroLocus (fun x ↦ MvPolynomial.eval x p))ᶜ = 0 :=
  measure_compl_zeroLocus_eq_zero_of_integral_sq_eq_zero
    (MvPolynomial.continuous_eval p).measurable
    (integrable_sq_mvPolynomial_of_unitHypercube hμ p) hint

/-- Support containment for a single multivariate polynomial on a finite measure concentrated on
`[-1, 1]^D`. -/
theorem support_subset_zeroLocus_mvPolynomial {D : ℕ} {μ : Measure (Fin D → ℝ)}
    [IsFiniteMeasure μ] (hμ : μ (Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (p : MvPolynomial (Fin D) ℝ) (hint : ∫ x, MvPolynomial.eval x p ^ 2 ∂μ = 0) :
    μ.support ⊆ zeroLocus (fun x ↦ MvPolynomial.eval x p) :=
  support_subset_zeroLocus_of_integral_sq_eq_zero
    (MvPolynomial.continuous_eval p)
    (integrable_sq_mvPolynomial_of_unitHypercube hμ p) hint

/-- Null complement of `algebraicSubcube g` for any finite measure concentrated on
`[-1, 1]^D` satisfying `∫ x, (MvPolynomial.eval x (g j)) ^ 2 ∂μ = 0` for all `j`. -/
theorem measure_compl_algebraicSubcube_eq_zero_of_integral_sq_eq_zero {D J : ℕ}
    {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ (unitHypercube D)ᶜ = 0) (g : Fin J → MvPolynomial (Fin D) ℝ)
    (hint : ∀ j, ∫ x, MvPolynomial.eval x (g j) ^ 2 ∂μ = 0) :
    μ (algebraicSubcube g)ᶜ = 0 := by
  have h_compl :
      (algebraicSubcube g)ᶜ =
        (unitHypercube D)ᶜ ∪ ⋃ j : Fin J, (zeroLocus (fun x ↦ MvPolynomial.eval x (g j)))ᶜ := by
    rw [algebraicSubcube_eq_inter_zeroLocus, compl_inter, compl_iInter]
  rw [h_compl]
  refine measure_union_null hμ (measure_iUnion_null fun j ↦ ?_)
  exact measure_compl_zeroLocus_mvPolynomial_eq_zero
    (by rwa [← unitHypercube_def]) (g j) (hint j)

/-- Support containment in `algebraicSubcube g` for any finite measure concentrated on
`[-1, 1]^D` satisfying `∫ x, (MvPolynomial.eval x (g j)) ^ 2 ∂μ = 0` for all `j`. -/
theorem support_subset_algebraicSubcube_of_integral_sq_eq_zero {D J : ℕ}
    {μ : Measure (Fin D → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ (unitHypercube D)ᶜ = 0) (g : Fin J → MvPolynomial (Fin D) ℝ)
    (hint : ∀ j, ∫ x, MvPolynomial.eval x (g j) ^ 2 ∂μ = 0) :
    μ.support ⊆ algebraicSubcube g := by
  have hcompl := measure_compl_algebraicSubcube_eq_zero_of_integral_sq_eq_zero hμ g hint
  exact Measure.support_subset_of_isClosed (isClosed_algebraicSubcube g)
    (mem_ae_iff.mpr hcompl)

/-- Hypercube algebraic-subcube concentration: if `μ` is a probability measure concentrated on
`unitHypercube D` (`[-1, 1]^D`) and `∫ x, (MvPolynomial.eval x (g j)) ^ 2 ∂μ = 0` for all
`j : Fin J`, then `μ (algebraicSubcube g) = 1` and `μ.support ⊆ algebraicSubcube g`. -/
theorem measure_algebraicSubcube_eq_one_of_integral_sq_eq_zero {D J : ℕ}
    {μ : Measure (Fin D → ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ (unitHypercube D)ᶜ = 0) (g : Fin J → MvPolynomial (Fin D) ℝ)
    (hint : ∀ j, ∫ x, MvPolynomial.eval x (g j) ^ 2 ∂μ = 0) :
    μ (algebraicSubcube g) = 1 ∧ μ.support ⊆ algebraicSubcube g := by
  have hcompl := measure_compl_algebraicSubcube_eq_zero_of_integral_sq_eq_zero hμ g hint
  have hmeas : μ (algebraicSubcube g) = 1 := by
    have hcomp_eq :
        μ (algebraicSubcube g)ᶜ = μ Set.univ - μ (algebraicSubcube g) :=
      measure_compl (measurableSet_algebraicSubcube g) (measure_ne_top μ _)
    have hle : μ (algebraicSubcube g) ≤ 1 :=
      (measure_mono (subset_univ (algebraicSubcube g))).trans_eq measure_univ
    rw [hcompl, measure_univ, eq_comm, tsub_eq_zero_iff_le] at hcomp_eq
    exact le_antisymm hle hcomp_eq
  exact ⟨hmeas, support_subset_algebraicSubcube_of_integral_sq_eq_zero hμ g hint⟩

/-- Explicit `Set.pi` hypercube form of
`measure_algebraicSubcube_eq_one_of_integral_sq_eq_zero`. -/
theorem measure_pi_Icc_algebraic_eq_one_of_integral_sq_eq_zero {D J : ℕ}
    {μ : Measure (Fin D → ℝ)} [IsProbabilityMeasure μ]
    (hμ : μ (Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (g : Fin J → MvPolynomial (Fin D) ℝ)
    (hint : ∀ j, ∫ x, MvPolynomial.eval x (g j) ^ 2 ∂μ = 0) :
    μ {x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 |
        ∀ j, MvPolynomial.eval x (g j) = 0} = 1 ∧
      μ.support ⊆ {x ∈ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 |
        ∀ j, MvPolynomial.eval x (g j) = 0} := by
  rw [← unitHypercube_def] at hμ ⊢
  rw [← algebraicSubcube_def]
  exact measure_algebraicSubcube_eq_one_of_integral_sq_eq_zero hμ g hint

end PolynomialHypercube

end Papers.arxiv_2311_02037
