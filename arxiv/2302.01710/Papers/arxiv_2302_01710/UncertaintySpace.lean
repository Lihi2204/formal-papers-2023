module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Mondal, Akshay Kumar Ojha, Sabyasachi
   Pani, "Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty
   Distributions", arXiv:2302.01710, https://arxiv.org/abs/2302.01710. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.OuterMeasure.OfFunction
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uncertain Measures, Uncertainty Distributions, and Sharp Characterization

This module formalizes under standard Lean axioms Liu's uncertain measure axioms, the
self-dualization operator, a concrete non-additive uncertain measure witness, uncertainty
distributions, the sharp necessary and sufficient characterization of uncertainty distributions,
and the counterexample showing that right-continuity at level `1` is required.

## Main declarations

* `Papers.arxiv_2302_01710.IsUncertainMeasure`: Normality, duality, nonnegativity, and countable
  subadditivity axioms for an uncertain measure on a measurable space.
* `Papers.arxiv_2302_01710.selfDualize`,
  `Papers.arxiv_2302_01710.isUncertainMeasure_selfDualize`: Self-dualization operator turning a
  normalized monotone countably subadditive set function into an uncertain measure.
* `Papers.arxiv_2302_01710.exists_nonadditive_uncertainMeasure`: Explicit witness on `Fin 3` of a
  non-additive uncertain measure.
* `Papers.arxiv_2302_01710.uncertaintyDist`, `Papers.arxiv_2302_01710.IsUncertaintyDist`,
  `Papers.arxiv_2302_01710.isUncertaintyDist_iff`,
  `Papers.arxiv_2302_01710.isUncertaintyDist_of_continuous`: Uncertainty distributions and their
  sharp necessary and sufficient characterization.
* `Papers.arxiv_2302_01710.jumpToOneUD`,
  `Papers.arxiv_2302_01710.not_isUncertaintyDist_jumpToOneUD`: Counterexample to the unrefined
  sufficiency clause when a monotone function jumps discontinuously to `1` strictly to the right of
  a point while remaining `< 1` at that point.

## Source correspondence

* `\label{def.1}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `IsUncertainMeasure` and its derived monotonicity and subadditivity properties.
* `\label{def.2}`, `\label{def.3}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `uncertaintyDist` and `IsUncertaintyDist`.
* `\label{thm.1}` (`Reduction_of_Type-2_Uncertainty.tex`, `arXiv:2302.01710v1`):
  `isUncertaintyDist_iff`, `isUncertaintyDist_of_continuous`, and `jumpToOneUD`.

## Formalization Notes

In `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v1`), a function
`Φ : ℝ → [0, 1]` is stated to be an uncertainty distribution if and only if it is monotonically
increasing except where `Φ(x) = 0` and `Φ(x) = 1`. Because `{γ | x₀ < ξ γ}` is the countable union
of `{γ | x₀ + 1 / (n + 1) < ξ γ}` over `n : ℕ`, countable subadditivity and duality force
`Φ(x₀) = 1` whenever `Φ(x) = 1` for all `x > x₀` (`uncertaintyDist_eq_one_of_forall_gt_eq_one`).
The piecewise linear-jump function `jumpToOneUD` satisfies all hypotheses of the literal statement
yet is not the uncertainty distribution of any measurable uncertain variable
(`not_isUncertaintyDist_jumpToOneUD`). Adding `(∀ x₀, (∀ x > x₀, Φ x = 1) → Φ x₀ = 1)` yields the
exact characterization (`isUncertaintyDist_iff`), which holds automatically for continuous
distributions (`isUncertaintyDist_of_continuous`).
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2302_01710

/-! ### 1. Uncertain Measure and Uncertainty Space -/

/-- Liu's axioms for an uncertain measure `M : Set Γ → ℝ` on a measurable space `Γ`:
nonnegativity on measurable events, normalization `M univ = 1`, self-duality `M A + M Aᶜ = 1` on
measurable events, and countable subadditivity on measurable sequences formulated in `ℝ≥0∞`. -/
class IsUncertainMeasure {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ) : Prop where
  /-- Every measurable event has nonnegative uncertain measure. -/
  nonneg : ∀ A, MeasurableSet A → 0 ≤ M A
  /-- The whole sample space has uncertain measure `1`. -/
  univ_eq_one : M Set.univ = 1
  /-- Complementary measurable events have uncertain measures summing to `1`. -/
  add_compl : ∀ A, MeasurableSet A → M A + M Aᶜ = 1
  /-- Countable subadditivity on sequences of measurable events. -/
  ofReal_iUnion_le_tsum : ∀ A : ℕ → Set Γ, (∀ i, MeasurableSet (A i)) →
    ENNReal.ofReal (M (⋃ i, A i)) ≤ ∑' i, ENNReal.ofReal (M (A i))

@[simp, grind =]
theorem isUncertainMeasure_iff {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ} :
    IsUncertainMeasure M ↔
      (∀ A, MeasurableSet A → 0 ≤ M A) ∧ M Set.univ = 1 ∧
      (∀ A, MeasurableSet A → M A + M Aᶜ = 1) ∧
      (∀ A : ℕ → Set Γ, (∀ i, MeasurableSet (A i)) →
        ENNReal.ofReal (M (⋃ i, A i)) ≤ ∑' i, ENNReal.ofReal (M (A i))) :=
  ⟨fun h ↦ ⟨h.nonneg, h.univ_eq_one, h.add_compl, h.ofReal_iUnion_le_tsum⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

section UncertainMeasureAPI

variable {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M]

/-- The empty event has uncertain measure `0`. -/
theorem IsUncertainMeasure.empty_eq_zero : M ∅ = 0 := by
  have h := IsUncertainMeasure.add_compl (M := M) ∅ MeasurableSet.empty
  rw [Set.compl_empty, IsUncertainMeasure.univ_eq_one (M := M)] at h; linarith

/-- Every measurable event has uncertain measure at most `1`. -/
theorem IsUncertainMeasure.le_one {A : Set Γ} (hA : MeasurableSet A) : M A ≤ 1 := by
  linarith [IsUncertainMeasure.add_compl (M := M) A hA,
    IsUncertainMeasure.nonneg (M := M) Aᶜ hA.compl]

/-- Every measurable event has uncertain measure in `[0, 1]`. -/
theorem IsUncertainMeasure.mem_Icc {A : Set Γ} (hA : MeasurableSet A) :
    M A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨IsUncertainMeasure.nonneg A hA, IsUncertainMeasure.le_one hA⟩

/-- The uncertain measure of the complement of a measurable event `A` equals `1 - M A`. -/
theorem IsUncertainMeasure.compl_eq_one_sub {A : Set Γ} (hA : MeasurableSet A) :
    M Aᶜ = 1 - M A := by
  linarith [IsUncertainMeasure.add_compl (M := M) A hA]

/-- Real-valued countable subadditivity of an uncertain measure under summability of the series. -/
theorem IsUncertainMeasure.iUnion_le_tsum {A : ℕ → Set Γ} (hA : ∀ i, MeasurableSet (A i))
    (hsum : Summable (fun i ↦ M (A i))) : M (⋃ i, A i) ≤ ∑' i, M (A i) := by
  have hle := IsUncertainMeasure.ofReal_iUnion_le_tsum (M := M) A hA
  have hnn : ∀ i, 0 ≤ M (A i) := fun i ↦ IsUncertainMeasure.nonneg (A i) (hA i)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hnn)).mp hle

/-- Binary subadditivity of an uncertain measure on measurable events. -/
theorem IsUncertainMeasure.union_le {A B : Set Γ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    M (A ∪ B) ≤ M A + M B := by
  let seq : ℕ → Set Γ := fun n ↦ match n with | 0 => A | 1 => B | _ + 2 => ∅
  have hmeas : ∀ n, MeasurableSet (seq n) := fun n ↦ by
    rcases n with _ | _ | _
    · exact hA
    · exact hB
    · exact MeasurableSet.empty
  have hunion : (⋃ n, seq n) = A ∪ B := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨fun ⟨n, hx⟩ ↦ ?_, fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
    rcases n with _ | _ | n <;> [exact Or.inl hx; exact Or.inr hx; cases hx]
  have hsupp : ∀ n ∉ ({0, 1} : Finset ℕ), M (seq n) = 0 := by
    intro n hn; rcases n with _ | _ | _
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · exact IsUncertainMeasure.empty_eq_zero (M := M)
  have hsum : Summable (fun n ↦ M (seq n)) := summable_of_ne_finset_zero hsupp
  have htsum : (∑' n, M (seq n)) = M A + M B := by
    rw [tsum_eq_sum hsupp, Finset.sum_pair zero_ne_one]
  rw [← hunion, ← htsum]
  exact IsUncertainMeasure.iUnion_le_tsum hmeas hsum

/-- Finite-union subadditivity of an uncertain measure over any `Finset`. -/
theorem IsUncertainMeasure.biUnion_finset_le {ι : Type*} (s : Finset ι) {A : ι → Set Γ}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) : M (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, M (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsUncertainMeasure.empty_eq_zero (M := M)).le
  | insert a s ha ih =>
    have hs_meas : ∀ i ∈ s, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (IsUncertainMeasure.union_le (hA a (Finset.mem_insert_self a s))
      (Finset.measurableSet_biUnion s hs_meas)).trans (add_le_add_right (ih hs_meas) _)

/-- Monotonicity of an uncertain measure on measurable events, derived from `Aᶜ ∪ B = Set.univ`,
duality, and binary subadditivity. -/
theorem IsUncertainMeasure.mono {A B : Set Γ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : M A ≤ M B := by
  have hcov : Aᶜ ∪ B = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    classical exact if hx : x ∈ A then Or.inr (hAB hx) else Or.inl hx
  have h1 : (1 : ℝ) = M (Aᶜ ∪ B) := by rw [hcov, IsUncertainMeasure.univ_eq_one (M := M)]
  linarith [IsUncertainMeasure.union_le (M := M) hA.compl hB,
    IsUncertainMeasure.compl_eq_one_sub (M := M) hA]

end UncertainMeasureAPI

/-- Any space carrying an uncertain measure is nonempty. -/
theorem IsUncertainMeasure.nonempty {Γ : Type*} [MeasurableSpace Γ] (M : Set Γ → ℝ)
    [IsUncertainMeasure M] : Nonempty Γ := by
  by_contra! h
  have h1 : M Set.univ = 1 := IsUncertainMeasure.univ_eq_one (M := M)
  rw [Set.univ_eq_empty_iff.mpr h, IsUncertainMeasure.empty_eq_zero (M := M)] at h1
  norm_num at h1

/-- The real-valued measure `P.real` associated with any probability measure `P` satisfies Liu's
uncertain measure axioms. -/
theorem isUncertainMeasure_measureReal {Γ : Type*} [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Γ) [MeasureTheory.IsProbabilityMeasure P] :
    IsUncertainMeasure P.real where
  nonneg _ _ := MeasureTheory.measureReal_nonneg
  univ_eq_one := by simp [MeasureTheory.Measure.real]
  add_compl _ hA := MeasureTheory.probReal_add_probReal_compl hA
  ofReal_iUnion_le_tsum A _ := by
    simp_rw [MeasureTheory.ofReal_measureReal (MeasureTheory.measure_ne_top P _)]
    exact MeasureTheory.measure_iUnion_le A

/-- Typeclass instance registering `P.real` as an uncertain measure for any probability measure. -/
instance instIsUncertainMeasureMeasureReal {Γ : Type*} [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Γ) [MeasureTheory.IsProbabilityMeasure P] :
    IsUncertainMeasure P.real :=
  isUncertainMeasure_measureReal P

/-! ### 2. Self-Dualization Engine and Non-Additive Witness -/

/-- Self-dualization of a set function `u : Set Γ → ℝ`. -/
noncomputable def selfDualize {Γ : Type*} (u : Set Γ → ℝ) (A : Set Γ) : ℝ :=
  if u A < 1 / 2 then u A else if u Aᶜ < 1 / 2 then 1 - u Aᶜ else 1 / 2

theorem selfDualize_def {Γ : Type*} (u : Set Γ → ℝ) :
    selfDualize u = fun A ↦
      if u A < 1 / 2 then u A else if u Aᶜ < 1 / 2 then 1 - u Aᶜ else 1 / 2 := by rfl

@[simp, grind =]
theorem selfDualize_apply {Γ : Type*} (u : Set Γ → ℝ) (A : Set Γ) :
    selfDualize u A =
      if u A < 1 / 2 then u A else if u Aᶜ < 1 / 2 then 1 - u Aᶜ else 1 / 2 := by rfl

private lemma add_compl_ge_one_of_subadd {Γ : Type*} [MeasurableSpace Γ] {u : Set Γ → ℝ}
    (hu0 : u ∅ = 0) (hu1 : u Set.univ = 1) (huIcc : ∀ A, MeasurableSet A → 0 ≤ u A ∧ u A ≤ 1)
    (husub : ∀ A : ℕ → Set Γ, (∀ i, MeasurableSet (A i)) →
      ENNReal.ofReal (u (⋃ i, A i)) ≤ ∑' i, ENNReal.ofReal (u (A i)))
    {A : Set Γ} (hA : MeasurableSet A) : 1 ≤ u A + u Aᶜ := by
  classical
  let seq : ℕ → Set Γ := fun n ↦ match n with | 0 => A | 1 => Aᶜ | _ + 2 => ∅
  have hmeas : ∀ n, MeasurableSet (seq n) := fun n ↦ by
    rcases n with _ | _ | _
    · exact hA
    · exact hA.compl
    · exact MeasurableSet.empty
  have hunion : (⋃ n, seq n) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    simp only [Set.mem_iUnion]; exact if hx : x ∈ A then ⟨0, hx⟩ else ⟨1, hx⟩
  have hsupp : ∀ n ∉ ({0, 1} : Finset ℕ), ENNReal.ofReal (u (seq n)) = 0 := by
    intro n hn; rcases n with _ | _ | _
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · simp [seq, hu0]
  have hle := husub seq hmeas
  rw [hunion, hu1, tsum_eq_sum hsupp, Finset.sum_pair zero_ne_one] at hle
  change ENNReal.ofReal 1 ≤ ENNReal.ofReal (u A) + ENNReal.ofReal (u Aᶜ) at hle
  rw [← ENNReal.ofReal_add (huIcc A hA).1 (huIcc Aᶜ hA.compl).1] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (huIcc A hA).1 (huIcc Aᶜ hA.compl).1)).mp hle

private lemma half_le_selfDualize_of_not_lt {Γ : Type*} {u : Set Γ → ℝ} {A : Set Γ}
    (h : ¬ u A < 1 / 2) : 1 / 2 ≤ selfDualize u A := by
  rw [selfDualize_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt h)]; split_ifs <;> linarith

/-- Any normalized, `[0, 1]`-valued, monotone, countably subadditive set function `u` becomes an
uncertain measure under `selfDualize`. -/
theorem isUncertainMeasure_selfDualize {Γ : Type*} [MeasurableSpace Γ] {u : Set Γ → ℝ}
    (hu0 : u ∅ = 0) (hu1 : u Set.univ = 1) (huIcc : ∀ A, MeasurableSet A → 0 ≤ u A ∧ u A ≤ 1)
    (humono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → u A ≤ u B)
    (husub : ∀ A : ℕ → Set Γ, (∀ i, MeasurableSet (A i)) →
      ENNReal.ofReal (u (⋃ i, A i)) ≤ ∑' i, ENNReal.ofReal (u (A i))) :
    IsUncertainMeasure (selfDualize u) where
  nonneg A hA := by
    have := (huIcc A hA).1; have := (huIcc Aᶜ hA.compl).2
    rw [selfDualize_apply]; split_ifs <;> linarith
  univ_eq_one := by rw [selfDualize_apply, Set.compl_univ, hu1, hu0]; norm_num
  add_compl A hA := by
    have := add_compl_ge_one_of_subadd hu0 hu1 huIcc husub hA
    rw [selfDualize_apply, selfDualize_apply, compl_compl]; split_ifs <;> linarith
  ofReal_iUnion_le_tsum A hA := by
    classical
    let f : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (selfDualize u (A i))
    change ENNReal.ofReal (selfDualize u (⋃ i, A i)) ≤ ∑' i, f i
    let U := ⋃ i, A i
    have hU : MeasurableSet U := MeasurableSet.iUnion hA
    by_cases hU_lt : u U < 1 / 2
    · have heq : ∀ i, f i = ENNReal.ofReal (u (A i)) := fun i ↦ by
        dsimp [f]; rw [selfDualize_apply, ite_eq_left_iff.mpr (fun h ↦ absurd
          ((humono (A i) U (hA i) hU (Set.subset_iUnion A i)).trans_lt hU_lt) h)]
      simp_rw [heq]
      rw [show (⋃ i, A i) = U from rfl, selfDualize_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hU_lt h)]
      exact husub A hA
    · by_cases hUc_lt : u Uᶜ < 1 / 2
      · rw [show (⋃ i, A i) = U from rfl, selfDualize_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hU_lt),
          ite_eq_left_iff.mpr (fun h ↦ absurd hUc_lt h)]
        by_cases hex : ∃ i, ¬ u (A i) < 1 / 2
        · rcases hex with ⟨i₀, hi₀⟩
          by_cases hex2 : ∃ j, j ≠ i₀ ∧ ¬ u (A j) < 1 / 2
          · rcases hex2 with ⟨j₀, hj_ne, hj₀⟩
            have hle1 : ENNReal.ofReal (1 - u Uᶜ) ≤
                ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by linarith [(huIcc Uᶜ hU.compl).1])
            calc ENNReal.ofReal (1 - u Uᶜ)
              _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := hle1
              _ ≤ f i₀ + f j₀ := add_le_add
                  (ENNReal.ofReal_le_ofReal (half_le_selfDualize_of_not_lt hi₀))
                  (ENNReal.ofReal_le_ofReal (half_le_selfDualize_of_not_lt hj₀))
              _ = ∑ k ∈ ({i₀, j₀} : Finset ℕ), f k := (Finset.sum_pair hj_ne.symm).symm
              _ ≤ ∑' k, f k := sum_le_tsum ({i₀, j₀} : Finset ℕ)
          · push Not at hex2
            let B : ℕ → Set Γ := fun n ↦ match n with
              | 0 => Uᶜ | k + 1 => if k = i₀ then ∅ else A k
            have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ by
              rcases n with _ | k
              · exact hU.compl
              · dsimp [B]; split_ifs; exacts [MeasurableSet.empty, hA k]
            have hcov : (A i₀)ᶜ ⊆ ⋃ n, B n := fun x hx ↦ by
              simp only [Set.mem_iUnion]
              by_cases hxU : x ∈ U
              · rcases Set.mem_iUnion.mp hxU with ⟨k, hxk⟩
                exact ⟨k + 1, by simp [B, show k ≠ i₀ from fun h ↦ hx (h ▸ hxk), hxk]⟩
              · exact ⟨0, hxU⟩
            have hAc_le : ENNReal.ofReal (u (A i₀)ᶜ) ≤
                ENNReal.ofReal (u Uᶜ) + ∑' k, (if k = i₀ then 0 else ENNReal.ofReal (u (A k))) := by
              refine (ENNReal.ofReal_le_ofReal
                (humono _ _ (hA i₀).compl (.iUnion hB_meas) hcov)).trans
                ((husub B hB_meas).trans_eq ?_)
              rw [tsum_eq_zero_add' CompleteLattice.summable]
              congr 1; refine tsum_congr fun k ↦ ?_
              dsimp [B]; split_ifs <;> simp [hu0]
            have h1_eq : ENNReal.ofReal (1 - u Uᶜ) + ENNReal.ofReal (u Uᶜ) = 1 := by
              rw [← ENNReal.ofReal_add (by linarith [(huIcc Uᶜ hU.compl).2]) (huIcc Uᶜ hU.compl).1]
              simp
            have h1_le : (1 : ℝ≥0∞) ≤ f i₀ + ENNReal.ofReal (u (A i₀)ᶜ) := by
              dsimp [f]
              rw [← ENNReal.ofReal_add (by linarith [half_le_selfDualize_of_not_lt hi₀])
                (huIcc (A i₀)ᶜ (hA i₀).compl).1, ENNReal.one_le_ofReal, selfDualize_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀)]
              split_ifs <;> linarith
            have hsum_A : (∑' k, f k) =
                f i₀ + ∑' k, (if k = i₀ then 0 else ENNReal.ofReal (u (A k))) := by
              rw [tsum_eq_add_tsum_ite (f := f) i₀]; congr 2; ext k
              split_ifs with hk; · rfl
              · dsimp [f]
                rw [selfDualize_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (hex2 k hk) h)]
            refine (ENNReal.add_le_add_iff_right (@ENNReal.ofReal_ne_top (u Uᶜ))).mp ?_
            rw [h1_eq, hsum_A]
            calc (1 : ℝ≥0∞)
              _ ≤ f i₀ + ENNReal.ofReal (u (A i₀)ᶜ) := h1_le
              _ ≤ f i₀ + (ENNReal.ofReal (u Uᶜ) +
                    ∑' k, (if k = i₀ then 0 else ENNReal.ofReal (u (A k)))) :=
                  add_le_add_right hAc_le (f i₀)
              _ = (f i₀ + ∑' k, (if k = i₀ then 0 else ENNReal.ofReal (u (A k)))) +
                    ENNReal.ofReal (u Uᶜ) := by ac_rfl
        · push Not at hex
          have heq : ∀ i, f i = ENNReal.ofReal (u (A i)) := fun i ↦ by
            dsimp [f]; rw [selfDualize_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (hex i) h)]
          simp_rw [heq]
          have := add_compl_ge_one_of_subadd hu0 hu1 huIcc husub hU
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (husub A hA)
      · rw [show (⋃ i, A i) = U from rfl, selfDualize_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hU_lt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hUc_lt)]
        by_cases hex : ∃ i, ¬ u (A i) < 1 / 2
        · rcases hex with ⟨i₀, hi₀⟩
          exact (ENNReal.ofReal_le_ofReal (half_le_selfDualize_of_not_lt hi₀)).trans (le_tsum f i₀)
        · push Not at hex
          have heq : ∀ i, f i = ENNReal.ofReal (u (A i)) := fun i ↦ by
            dsimp [f]; rw [selfDualize_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (hex i) h)]
          simp_rw [heq]
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (husub A hA)

/-- Whenever `u A + u Aᶜ = 1`, `selfDualize u` leaves the value at `A` unchanged. -/
theorem selfDualize_eq_of_add_compl_eq_one {Γ : Type*} [MeasurableSpace Γ] {u : Set Γ → ℝ}
    {A : Set Γ} (_hA : MeasurableSet A) (h : u A + u Aᶜ = 1) : selfDualize u A = u A := by
  rw [selfDualize_apply]; split_ifs <;> linarith

/-- Concrete witness on `Fin 3` showing that an uncertain measure need not be finitely additive on
disjoint events: `M ∅ = 0`, `M Set.univ = 1`, and `M S = 1 / 2` on nonempty proper subsets. -/
theorem exists_nonadditive_uncertainMeasure :
    ∃ M : Set (Fin 3) → ℝ, IsUncertainMeasure M ∧ M ({0} ∪ {1}) ≠ M {0} + M {1} := by
  classical
  let M : Set (Fin 3) → ℝ := fun S ↦ if S = ∅ then 0 else if S = Set.univ then 1 else 1 / 2
  have huniv : (Set.univ : Set (Fin 3)) ≠ ∅ := Set.univ_nonempty.ne_empty
  refine ⟨M, ⟨?_, by simp [M, huniv], ?_, ?_⟩, ?_⟩
  · intro A _; dsimp [M]; split_ifs <;> norm_num
  · intro A _
    by_cases h0 : A = ∅; · subst h0; simp [M, huniv]
    by_cases h1 : A = Set.univ; · subst h1; simp [M, huniv]
    have hc0 : Aᶜ ≠ ∅ := fun hc ↦ h1 (Set.compl_empty_iff.mp hc)
    have hc1 : Aᶜ ≠ Set.univ := fun hc ↦ h0 (Set.compl_univ_iff.mp hc)
    dsimp [M]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hc0), ite_eq_right_iff.mpr (fun h ↦ absurd h hc1)]
    norm_num
  · intro A _
    let f : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (M (A i))
    change ENNReal.ofReal (M (⋃ i, A i)) ≤ ∑' i, f i
    let U := ⋃ i, A i
    by_cases h0 : U = ∅; · rw [show (⋃ i, A i) = U from rfl]; simp [M, h0]
    by_cases h1 : U = Set.univ
    · rw [show (⋃ i, A i) = U from rfl, show M U = 1 by simp [M, h1, huniv], ENNReal.ofReal_one]
      by_cases hex_univ : ∃ i, A i = Set.univ
      · rcases hex_univ with ⟨i₀, hi₀⟩
        exact (show (1 : ℝ≥0∞) = f i₀ by simp [f, M, hi₀, huniv]) ▸ le_tsum f i₀
      · push Not at hex_univ
        rcases Set.mem_iUnion.mp (show (0 : Fin 3) ∈ U by simp [h1]) with ⟨i₀, hi₀⟩
        have hAi₀_ne : A i₀ ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, hi₀⟩
        have hex_compl : ∃ x : Fin 3, x ∉ A i₀ := by
          by_contra! hall; exact hex_univ i₀ (Set.eq_univ_of_forall hall)
        rcases hex_compl with ⟨x, hx⟩
        rcases Set.mem_iUnion.mp (show x ∈ U by simp [h1]) with ⟨j₀, hj₀⟩
        have hj_ne_i : j₀ ≠ i₀ := fun h ↦ hx (h ▸ hj₀)
        have hAj₀_ne : A j₀ ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hj₀⟩
        calc (1 : ℝ≥0∞)
          _ = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
          _ = ∑ k ∈ ({i₀, j₀} : Finset ℕ), f k := by
              rw [Finset.sum_pair hj_ne_i.symm]; dsimp [f, M]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hAi₀_ne),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (hex_univ i₀)),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hAj₀_ne),
                ite_eq_right_iff.mpr (fun h ↦ absurd h (hex_univ j₀))]
          _ ≤ ∑' k, f k := sum_le_tsum ({i₀, j₀} : Finset ℕ)
    · rw [show (⋃ i, A i) = U from rfl,
        show M U = 1 / 2 by dsimp [M]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]]
      rcases Set.nonempty_iff_ne_empty.mpr h0 with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨i₀, hi₀⟩
      have hle : (1 / 2 : ℝ) ≤ M (A i₀) := by
        dsimp [M]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Set.nonempty_iff_ne_empty.mp ⟨x, hi₀⟩))]
        split_ifs <;> norm_num
      exact (ENNReal.ofReal_le_ofReal hle).trans (le_tsum f i₀)
  · have h0_nu : ({0} : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
      have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 1; simp at this
    have h1_nu : ({1} : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
      have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 0; simp at this
    have hu_ne : ({0} ∪ {1} : Set (Fin 3)) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨0, Or.inl rfl⟩
    have hu_nu : ({0} ∪ {1} : Set (Fin 3)) ≠ Set.univ := fun h ↦ by
      have hm : (2 : Fin 3) ∈ ({0} ∪ {1} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 2
      simp only [Set.mem_union, Set.mem_singleton_iff] at hm; omega
    have h0_ne : ({0} : Set (Fin 3)) ≠ ∅ := Set.singleton_ne_empty 0
    have h1_ne : ({1} : Set (Fin 3)) ≠ ∅ := Set.singleton_ne_empty 1
    dsimp [M]; split_ifs <;> first | contradiction | norm_num

/-! ### 3. Uncertainty Distributions and Sharp Characterization -/

/-- The uncertainty distribution `Φ(x) = M {γ | ξ γ ≤ x}` of an uncertain variable `ξ : Γ → ℝ`. -/
def uncertaintyDist {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) (x : ℝ) : ℝ :=
  M {γ | ξ γ ≤ x}

theorem uncertaintyDist_def {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) :
    uncertaintyDist M ξ = fun x ↦ M {γ | ξ γ ≤ x} := by rfl

@[simp, grind =]
theorem uncertaintyDist_apply {Γ : Type*} (M : Set Γ → ℝ) (ξ : Γ → ℝ) (x : ℝ) :
    uncertaintyDist M ξ x = M {γ | ξ γ ≤ x} := by rfl

/-- A function `Φ : ℝ → ℝ` is an uncertainty distribution if it arises as `uncertaintyDist M ξ`
for some measurable uncertain variable `ξ` on an uncertainty space `(Γ, M)`. -/
def IsUncertaintyDist (Φ : ℝ → ℝ) : Prop :=
  ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ),
    @IsUncertainMeasure Γ inst M ∧
      ∃ ξ : Γ → ℝ, @Measurable Γ ℝ inst _ ξ ∧ uncertaintyDist M ξ = Φ

theorem isUncertaintyDist_def (Φ : ℝ → ℝ) :
    IsUncertaintyDist Φ =
      (∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ),
        @IsUncertainMeasure Γ inst M ∧
          ∃ ξ : Γ → ℝ, @Measurable Γ ℝ inst _ ξ ∧ uncertaintyDist M ξ = Φ) := by rfl

@[simp, grind =]
theorem isUncertaintyDist_iff_exists {Φ : ℝ → ℝ} :
    IsUncertaintyDist Φ ↔
      ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ),
        @IsUncertainMeasure Γ inst M ∧
          ∃ ξ : Γ → ℝ, @Measurable Γ ℝ inst _ ξ ∧ uncertaintyDist M ξ = Φ := by rfl

section UncertaintyDistNecessity

variable {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ} [IsUncertainMeasure M] {ξ : Γ → ℝ}

/-- Every uncertainty distribution of a measurable uncertain variable takes values in `[0, 1]`. -/
theorem uncertaintyDist_mem_Icc (hξ : Measurable ξ) (x : ℝ) :
    uncertaintyDist M ξ x ∈ Set.Icc (0 : ℝ) 1 :=
  IsUncertainMeasure.mem_Icc (hξ measurableSet_Iic)

/-- Every uncertainty distribution of a measurable uncertain variable is monotone nondecreasing. -/
theorem monotone_uncertaintyDist (hξ : Measurable ξ) : Monotone (uncertaintyDist M ξ) :=
  fun _ _ hxy ↦ IsUncertainMeasure.mono (hξ measurableSet_Iic) (hξ measurableSet_Iic)
    (fun _ h ↦ h.trans hxy)

/-- An uncertainty distribution cannot be identically `0`. -/
theorem exists_uncertaintyDist_ne_zero (hξ : Measurable ξ) :
    ∃ x : ℝ, uncertaintyDist M ξ x ≠ 0 := by
  by_contra! hall
  have hcov : (Set.univ : Set Γ) = ⋃ n : ℕ, {γ | ξ γ ≤ (n : ℝ)} :=
    (Set.eq_univ_of_forall fun γ ↦ Set.mem_iUnion.mpr (exists_nat_ge (ξ γ))).symm
  have hle := IsUncertainMeasure.ofReal_iUnion_le_tsum (M := M)
    (fun n : ℕ ↦ {γ | ξ γ ≤ (n : ℝ)}) (fun _ ↦ hξ measurableSet_Iic)
  rw [← hcov, IsUncertainMeasure.univ_eq_one (M := M)] at hle
  simp only [show ∀ n : ℕ, M {γ | ξ γ ≤ (n : ℝ)} = 0 from fun n ↦ hall n, ENNReal.ofReal_zero,
    tsum_zero, ENNReal.ofReal_one, nonpos_iff_eq_zero, one_ne_zero] at hle

/-- An uncertainty distribution cannot be identically `1`. -/
theorem exists_uncertaintyDist_ne_one (hξ : Measurable ξ) :
    ∃ x : ℝ, uncertaintyDist M ξ x ≠ 1 := by
  by_contra! hall
  have hcov : (Set.univ : Set Γ) = ⋃ n : ℕ, {γ | -(n : ℝ) < ξ γ} :=
    (Set.eq_univ_of_forall fun γ ↦ Set.mem_iUnion.mpr <|
      let ⟨n, hn⟩ := exists_nat_gt (-ξ γ); ⟨n, by change -(n : ℝ) < ξ γ; linarith⟩).symm
  have hzero : ∀ n : ℕ, M {γ | -(n : ℝ) < ξ γ} = 0 := fun n ↦ by
    have hc : {γ : Γ | -(n : ℝ) < ξ γ} = {γ : Γ | ξ γ ≤ -(n : ℝ)}ᶜ := by ext; simp [not_le]
    rw [hc, IsUncertainMeasure.compl_eq_one_sub (M := M) (A := {γ | ξ γ ≤ -(n : ℝ)})
      (hξ measurableSet_Iic)]
    linarith [show M {γ | ξ γ ≤ -(n : ℝ)} = 1 from hall (-(n : ℝ))]
  have hle := IsUncertainMeasure.ofReal_iUnion_le_tsum (M := M)
    (fun n : ℕ ↦ {γ | -(n : ℝ) < ξ γ}) (fun _ ↦ hξ measurableSet_Ioi)
  rw [← hcov, IsUncertainMeasure.univ_eq_one (M := M)] at hle
  simp only [hzero, ENNReal.ofReal_zero, tsum_zero, ENNReal.ofReal_one, nonpos_iff_eq_zero,
    one_ne_zero] at hle

/-- Right-continuity at level `1`: if `uncertaintyDist M ξ x = 1` for every `x > x₀`, then
`uncertaintyDist M ξ x₀ = 1`. -/
theorem uncertaintyDist_eq_one_of_forall_gt_eq_one (hξ : Measurable ξ) {x₀ : ℝ}
    (h : ∀ x > x₀, uncertaintyDist M ξ x = 1) : uncertaintyDist M ξ x₀ = 1 := by
  have hcov : {γ : Γ | x₀ < ξ γ} = ⋃ n : ℕ, {γ : Γ | x₀ + 1 / ((n : ℝ) + 1) < ξ γ} := by
    ext γ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hlt ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); ⟨n, by linarith⟩,
      fun ⟨n, hn⟩ ↦ ?_⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hzero : ∀ n : ℕ, M {γ : Γ | x₀ + 1 / ((n : ℝ) + 1) < ξ γ} = 0 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hc : {γ : Γ | x₀ + 1 / ((n : ℝ) + 1) < ξ γ} =
        {γ : Γ | ξ γ ≤ x₀ + 1 / ((n : ℝ) + 1)}ᶜ := by ext; simp [not_le]
    rw [hc, IsUncertainMeasure.compl_eq_one_sub (M := M)
      (A := {γ | ξ γ ≤ x₀ + 1 / ((n : ℝ) + 1)}) (hξ measurableSet_Iic)]
    have h1 : M {γ | ξ γ ≤ x₀ + 1 / ((n : ℝ) + 1)} = 1 :=
      h (x₀ + 1 / ((n : ℝ) + 1)) (lt_add_of_pos_right x₀ hpos)
    linarith
  have hle := IsUncertainMeasure.ofReal_iUnion_le_tsum (M := M)
    (fun n : ℕ ↦ {γ | x₀ + 1 / ((n : ℝ) + 1) < ξ γ}) (fun _ ↦ hξ measurableSet_Ioi)
  rw [← hcov] at hle
  simp only [hzero, ENNReal.ofReal_zero, tsum_zero, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hle
  have heq0 : M {γ : Γ | x₀ < ξ γ} = 0 :=
    le_antisymm hle (IsUncertainMeasure.nonneg _ (hξ measurableSet_Ioi))
  have hc0 : {γ : Γ | x₀ < ξ γ} = {γ : Γ | ξ γ ≤ x₀}ᶜ := by ext; simp [not_le]
  rw [hc0, IsUncertainMeasure.compl_eq_one_sub (M := M) (A := {γ | ξ γ ≤ x₀})
    (hξ measurableSet_Iic)] at heq0
  change M {γ | ξ γ ≤ x₀} = 1; linarith

end UncertaintyDistNecessity

/-- Piecewise linear function jumping to `1` strictly to the right of `x = 1`:
`jumpToOneUD x = 0` on `(-∞, 0]`, `x / 2` on `(0, 1]`, and `1` on `(1, ∞)`. -/
noncomputable def jumpToOneUD (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then x / 2 else 1

theorem jumpToOneUD_def :
    jumpToOneUD = fun x : ℝ ↦ if x ≤ 0 then 0 else if x ≤ 1 then x / 2 else 1 := by rfl

@[simp, grind =]
theorem jumpToOneUD_apply (x : ℝ) :
    jumpToOneUD x = if x ≤ 0 then 0 else if x ≤ 1 then x / 2 else 1 := by rfl

/-- `jumpToOneUD` takes values in `[0, 1]` everywhere on `ℝ`. -/
theorem jumpToOneUD_mem_Icc (x : ℝ) : jumpToOneUD x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [jumpToOneUD_apply, Set.mem_Icc]; split_ifs <;> constructor <;> linarith

/-- `jumpToOneUD` is monotone nondecreasing on `ℝ`. -/
theorem monotone_jumpToOneUD : Monotone jumpToOneUD := by
  intro x y hxy; simp only [jumpToOneUD_apply]; split_ifs <;> linarith

/-- `jumpToOneUD` is strictly increasing on `{x | 0 < jumpToOneUD x ∧ jumpToOneUD x < 1}`. -/
theorem strictMonoOn_jumpToOneUD :
    StrictMonoOn jumpToOneUD {x | 0 < jumpToOneUD x ∧ jumpToOneUD x < 1} := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hxp : ¬ x ≤ 0 := fun h ↦ by simp [jumpToOneUD_apply, h] at hx0
  have hxle1 : x ≤ 1 := by by_contra h; simp [jumpToOneUD_apply, hxp, h] at hx1
  have hyp : ¬ y ≤ 0 := fun h ↦ by simp [jumpToOneUD_apply, h] at hy0
  have hyle1 : y ≤ 1 := by by_contra h; simp [jumpToOneUD_apply, hyp, h] at hy1
  simp only [jumpToOneUD_apply, hxp, hxle1, hyp, hyle1, ↓reduceIte]; linarith

/-- `jumpToOneUD x → 0` as `x → -∞`. -/
theorem tendsto_jumpToOneUD_atBot : Filter.Tendsto jumpToOneUD Filter.atBot (nhds 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx; simp [jumpToOneUD_apply, hx]

/-- `jumpToOneUD x → 1` as `x → +∞`. -/
theorem tendsto_jumpToOneUD_atTop : Filter.Tendsto jumpToOneUD Filter.atTop (nhds 1) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    simp [jumpToOneUD_apply, show ¬ x ≤ 0 by linarith, not_le.mpr hx]

/-- `jumpToOneUD` is not identically `0`. -/
theorem exists_jumpToOneUD_ne_zero : ∃ x : ℝ, jumpToOneUD x ≠ 0 :=
  ⟨2, by norm_num [jumpToOneUD_apply]⟩

/-- `jumpToOneUD` is not identically `1`. -/
theorem exists_jumpToOneUD_ne_one : ∃ x : ℝ, jumpToOneUD x ≠ 1 :=
  ⟨0, by norm_num [jumpToOneUD_apply]⟩

/-- For every measurable uncertain variable `ξ` on any uncertainty space, `uncertaintyDist M ξ`
differs from `jumpToOneUD`. -/
theorem uncertaintyDist_ne_jumpToOneUD {Γ : Type*} [MeasurableSpace Γ] {M : Set Γ → ℝ}
    [IsUncertainMeasure M] {ξ : Γ → ℝ} (hξ : Measurable ξ) :
    uncertaintyDist M ξ ≠ jumpToOneUD := by
  intro heq
  have hgt : ∀ x > (1 : ℝ), uncertaintyDist M ξ x = 1 := fun x hx ↦ by
    rw [heq]; simp [jumpToOneUD_apply, show ¬ x ≤ 0 by linarith, not_le.mpr hx]
  have h1 := uncertaintyDist_eq_one_of_forall_gt_eq_one (M := M) hξ hgt
  rw [heq] at h1; norm_num [jumpToOneUD_apply] at h1

/-- `jumpToOneUD` is not an uncertainty distribution. -/
theorem not_isUncertaintyDist_jumpToOneUD : ¬ IsUncertaintyDist jumpToOneUD := by
  rintro ⟨Γ, inst, M, hM, ξ, hξ, heq⟩
  exact @uncertaintyDist_ne_jumpToOneUD Γ inst M hM ξ hξ heq

section RayCoverConstruction

private lemma iic_ne_ioi (x y : ℝ) : (Set.Iic x : Set ℝ) ≠ Set.Ioi y := fun h ↦ by
  have hm : max (x + 1) (y + 1) ∈ Set.Ioi y := by simp [lt_max_iff]
  rw [← h, Set.mem_Iic] at hm; linarith [le_max_left (x + 1) (y + 1)]

private lemma iic_inj {x₁ x₂ : ℝ} (h : (Set.Iic x₁ : Set ℝ) = Set.Iic x₂) : x₁ = x₂ :=
  le_antisymm (by have hm : x₁ ∈ Set.Iic x₁ := le_rfl; rwa [h, Set.mem_Iic] at hm)
    (by have hm : x₂ ∈ Set.Iic x₂ := le_rfl; rwa [← h, Set.mem_Iic] at hm)

private lemma ioi_inj {y₁ y₂ : ℝ} (h : (Set.Ioi y₁ : Set ℝ) = Set.Ioi y₂) : y₁ = y₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (y₁ + y₂) / 2 ∈ Set.Ioi y₁ := by dsimp [Set.Ioi]; linarith
    rw [h, Set.mem_Ioi] at hm; linarith
  · have hm : (y₁ + y₂) / 2 ∈ Set.Ioi y₂ := by dsimp [Set.Ioi]; linarith
    rw [← h, Set.mem_Ioi] at hm; linarith

private noncomputable def rayCost (Φ : ℝ → ℝ) (S : Set ℝ) : ℝ≥0∞ := by
  classical
  exact if S = ∅ then 0
    else if h₁ : ∃ x : ℝ, S = Set.Iic x then ENNReal.ofReal (Φ h₁.choose)
    else if h₂ : ∃ y : ℝ, S = Set.Ioi y then ENNReal.ofReal (1 - Φ h₂.choose)
    else 1

private lemma rayCost_empty (Φ : ℝ → ℝ) : rayCost Φ ∅ = 0 := by simp [rayCost]

private lemma rayCost_Iic (Φ : ℝ → ℝ) (x : ℝ) :
    rayCost Φ (Set.Iic x) = ENNReal.ofReal (Φ x) := by
  classical
  have hne : (Set.Iic x : Set ℝ) ≠ ∅ := Set.nonempty_Iic.ne_empty
  have hex : ∃ z : ℝ, (Set.Iic x : Set ℝ) = Set.Iic z := ⟨x, rfl⟩
  simp only [rayCost, hne, ↓reduceIte, hex, ↓reduceDIte]
  rw [iic_inj hex.choose_spec.symm]

private lemma rayCost_Ioi (Φ : ℝ → ℝ) (y : ℝ) :
    rayCost Φ (Set.Ioi y) = ENNReal.ofReal (1 - Φ y) := by
  classical
  have hne : (Set.Ioi y : Set ℝ) ≠ ∅ := Set.nonempty_Ioi.ne_empty
  have hno : ¬ ∃ x : ℝ, (Set.Ioi y : Set ℝ) = Set.Iic x := fun ⟨x, hx⟩ ↦ iic_ne_ioi x y hx.symm
  have hex : ∃ z : ℝ, (Set.Ioi y : Set ℝ) = Set.Ioi z := ⟨y, rfl⟩
  simp only [rayCost, hne, ↓reduceIte, hno, ↓reduceDIte, hex]
  rw [ioi_inj hex.choose_spec.symm]

private lemma rayCost_le_one {Φ : ℝ → ℝ} (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (S : Set ℝ) :
    rayCost Φ S ≤ 1 := by
  classical
  simp only [rayCost]; split_ifs with h0 h1 h2
  · exact zero_le_one
  · exact ENNReal.ofReal_le_one.mpr (hIcc h1.choose).2
  · exact ENNReal.ofReal_le_one.mpr (by linarith [(hIcc h2.choose).1])
  · exact le_rfl

private lemma rayCost_classify_of_lt_one {Φ : ℝ → ℝ} {S : Set ℝ} (h : rayCost Φ S < 1) :
    S = ∅ ∨ (∃ x, S = Set.Iic x) ∨ (∃ y, S = Set.Ioi y) := by
  classical
  by_cases h0 : S = ∅; · exact Or.inl h0
  by_cases h1 : ∃ x, S = Set.Iic x; · exact Or.inr (Or.inl h1)
  by_cases h2 : ∃ y, S = Set.Ioi y; · exact Or.inr (Or.inr h2)
  exfalso; exact ((by simp [rayCost, h0, h1, h2] : rayCost Φ S = 1) ▸ h).false

private noncomputable def rightRayTerm (Φ : ℝ → ℝ) (T : ℕ → Set ℝ) (n : ℕ) : ℝ≥0∞ := by
  classical exact if ∃ y, T n = Set.Ioi y then rayCost Φ (T n) else 0

private lemma rightRayTerm_le (Φ : ℝ → ℝ) (T : ℕ → Set ℝ) (n : ℕ) :
    rightRayTerm Φ T n ≤ rayCost Φ (T n) := by
  classical dsimp [rightRayTerm]; split_ifs <;> simp

private lemma finite_of_tsum_lt_top_of_ge_pos {f : ℕ → ℝ≥0∞} (hfin : (∑' n, f n) < ⊤)
    {P : ℕ → Prop} {c : ℝ≥0∞} (hc : 0 < c) (hge : ∀ n, P n → c ≤ f n) :
    {n : ℕ | P n}.Finite := by
  by_contra hinf
  have : Infinite ℕ := Infinite.of_injective _ Nat.succ_injective
  have : Infinite {n : ℕ | P n} := Set.infinite_coe_iff.mpr (Set.not_finite.mp hinf)
  let e : ℕ ↪ {n : ℕ | P n} := Infinite.natEmbedding {n : ℕ | P n}
  have htop : (∑' k : ℕ, f (e k)) = ⊤ := eq_top_iff.mpr <|
    (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hc.ne') ▸
      tsum_le_tsum (fun k ↦ hge (e k) (e k).2)
  exact ((htop ▸ tsum_comp_le_tsum_of_injective
    (Subtype.val_injective.comp e.injective) f).trans_lt hfin).false

private lemma rightRays_summary {Φ : ℝ → ℝ}
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (hmono : Monotone Φ)
    (hne1 : ∃ x, Φ x ≠ 1) (hrc1 : ∀ x₀, (∀ x > x₀, Φ x = 1) → Φ x₀ = 1)
    {T : ℕ → Set ℝ} (hsum : (∑' n, rayCost Φ (T n)) < ⊤) (hexR : ∃ n, ∃ y, T n = Set.Ioi y) :
    ∃ ystar : ℝ,
      (⋃ (n : ℕ) (_ : ∃ y, T n = Set.Ioi y), T n) = Set.Ioi ystar ∧
      ENNReal.ofReal (1 - Φ ystar) ≤ ∑' n, rightRayTerm Φ T n := by
  classical
  let R : Set ℕ := {n | ∃ y, T n = Set.Ioi y}
  let yOf : (n : ℕ) → n ∈ R → ℝ := fun n hn ↦ hn.choose
  have hyOf_eq : ∀ n (hn : n ∈ R), T n = Set.Ioi (yOf n hn) := fun n hn ↦ hn.choose_spec
  let Y : Set ℝ := {y | ∃ n, ∃ hn : n ∈ R, yOf n hn = y}
  rcases hexR with ⟨n₀, hn₀⟩
  have hY_ne : Y.Nonempty := ⟨yOf n₀ hn₀, n₀, hn₀, rfl⟩
  rcases hne1 with ⟨x_lt1, hx_lt1⟩
  have hx_lt1_lt : Φ x_lt1 < 1 := lt_of_le_of_ne (hIcc x_lt1).2 hx_lt1
  have hfin_low : {n : ℕ | ∃ hn : n ∈ R, yOf n hn ≤ x_lt1}.Finite := by
    refine finite_of_tsum_lt_top_of_ge_pos hsum
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx_lt1_lt)) ?_
    rintro n ⟨hn, hle⟩; rw [hyOf_eq n hn, rayCost_Ioi]
    exact ENNReal.ofReal_le_ofReal (by linarith [hmono hle])
  have hY_bdd : BddBelow Y := by
    have hfinY : {y ∈ Y | y ≤ x_lt1}.Finite :=
      (hfin_low.image (fun n ↦ if hn : n ∈ R then yOf n hn else x_lt1)).subset fun y ↦ by
        rintro ⟨⟨n, hn, rfl⟩, hyle⟩; exact ⟨n, ⟨hn, hyle⟩, by simp [hn]⟩
    rcases hfinY.bddBelow with ⟨b, hb⟩
    exact ⟨min b x_lt1, fun y hy ↦ if hyle : y ≤ x_lt1
      then (min_le_left _ _).trans (hb ⟨hy, hyle⟩)
      else (min_le_right _ _).trans (le_of_not_ge hyle)⟩
  let ystar := sInf Y
  refine ⟨ystar, ?_, ?_⟩
  · ext z; simp only [Set.mem_iUnion, Set.mem_Ioi]
    exact ⟨fun ⟨n, hn, hz⟩ ↦ lt_of_le_of_lt (csInf_le hY_bdd ⟨n, hn, rfl⟩)
      (by rwa [hyOf_eq n hn, Set.mem_Ioi] at hz),
      fun hlt ↦ let ⟨_, ⟨n, hn, rfl⟩, hyz⟩ := (csInf_lt_iff hY_bdd hY_ne).mp hlt
        ⟨n, hn, by rw [hyOf_eq n hn]; exact hyz⟩⟩
  · by_cases hmem : ystar ∈ Y
    · rcases hmem with ⟨n₁, hn₁, hy₁⟩
      have hterm : ENNReal.ofReal (1 - Φ ystar) = rightRayTerm Φ T n₁ := by
        have hex₁ : ∃ y, T n₁ = Set.Ioi y := hn₁
        dsimp [rightRayTerm]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex₁ h), hyOf_eq n₁ hn₁, hy₁, rayCost_Ioi]
      exact hterm ▸ le_tsum (rightRayTerm Φ T) n₁
    · have hall1 : ∀ x > ystar, Φ x = 1 := by
        intro x hx; by_contra hx_ne
        have hx_lt : Φ x < 1 := lt_of_le_of_ne (hIcc x).2 hx_ne
        have hfin_x : {n : ℕ | ∃ hn : n ∈ R, yOf n hn ≤ x}.Finite := by
          refine finite_of_tsum_lt_top_of_ge_pos hsum
            (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx_lt)) ?_
          rintro n ⟨hn, hle⟩; rw [hyOf_eq n hn, rayCost_Ioi]
          exact ENNReal.ofReal_le_ofReal (by linarith [hmono hle])
        have hYx_fin : {y ∈ Y | y ≤ x}.Finite :=
          (hfin_x.image (fun n ↦ if hn : n ∈ R then yOf n hn else x)).subset fun y ↦ by
            rintro ⟨⟨n, hn, rfl⟩, hyle⟩; exact ⟨n, ⟨hn, hyle⟩, by simp [hn]⟩
        rcases (csInf_lt_iff hY_bdd hY_ne).mp hx with ⟨y₀, hy₀Y, hy₀x⟩
        rcases hYx_fin.exists_minimalFor id _ ⟨y₀, hy₀Y, hy₀x.le⟩ with
          ⟨ymin, ⟨hyminY, hyminx⟩, hmin⟩
        have hlb : ∀ y ∈ Y, ymin ≤ y := fun y hy ↦ by
          by_cases hyle : y ≤ x
          · by_contra! hlt
            exact absurd (hmin ⟨hy, hyle⟩ hlt.le : id ymin ≤ id y) (not_le_of_gt hlt)
          · exact hyminx.trans (le_of_not_ge hyle)
        have hystar_eq : ystar = ymin := le_antisymm (csInf_le hY_bdd hyminY) (le_csInf hY_ne hlb)
        exact hmem (hystar_eq ▸ hyminY)
      rw [hrc1 ystar hall1, sub_self, ENNReal.ofReal_zero]; exact zero_le

private lemma exists_gt_notMem_leftRays {Φ : ℝ → ℝ}
    (hmono : Monotone Φ) (hne0 : ∃ x, Φ x ≠ 0) (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ → Set ℝ} (hsum : (∑' n, rayCost Φ (T n)) < ⊤) (a : ℝ) :
    ∃ b > a, b ∉ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n := by
  classical
  let L : Set ℕ := {n | ∃ x, T n = Set.Iic x}
  let xOf : (n : ℕ) → n ∈ L → ℝ := fun n hn ↦ hn.choose
  have hxOf_eq : ∀ n (hn : n ∈ L), T n = Set.Iic (xOf n hn) := fun n hn ↦ hn.choose_spec
  rcases hne0 with ⟨x_pos, hx_pos⟩
  have hfin_high : {n : ℕ | ∃ hn : n ∈ L, x_pos ≤ xOf n hn}.Finite := by
    refine finite_of_tsum_lt_top_of_ge_pos hsum
      (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hIcc x_pos).1 (Ne.symm hx_pos))) ?_
    rintro n ⟨hn, hge⟩; rw [hxOf_eq n hn, rayCost_Iic]; exact ENNReal.ofReal_le_ofReal (hmono hge)
  let s : Finset ℕ := insert 0 hfin_high.toFinset
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  let supVal := s.sup' hs_ne (fun n ↦ if hn : n ∈ L then xOf n hn else x_pos)
  let M : ℝ := max (max a x_pos) supVal
  have haM : a ≤ M := (le_max_left a x_pos).trans (le_max_left _ _)
  have hxpM : x_pos ≤ M := (le_max_right a x_pos).trans (le_max_left _ _)
  refine ⟨M + 1, by linarith, ?_⟩
  simp only [Set.mem_iUnion, not_exists]; intro n hn hmem
  rw [hxOf_eq n hn, Set.mem_Iic] at hmem
  have hxge : x_pos ≤ xOf n hn := by linarith
  have hns : n ∈ s := Finset.mem_insert_of_mem (hfin_high.mem_toFinset.mpr ⟨hn, hxge⟩)
  have hle_sup : xOf n hn ≤ supVal := by
    have hle := Finset.le_sup' (fun m ↦ if hm : m ∈ L then xOf m hm else x_pos) hns
    split_ifs at hle with hL; exacts [hle, absurd hn hL]
  linarith [hle_sup.trans (le_max_right (max a x_pos) supVal)]

private lemma left_add_rightRays_le_tsum (Φ : ℝ → ℝ) {T : ℕ → Set ℝ} {n₀ : ℕ}
    (hn₀ : ∃ x, T n₀ = Set.Iic x) :
    rayCost Φ (T n₀) + (∑' n, rightRayTerm Φ T n) ≤ ∑' n, rayCost Φ (T n) := by
  classical
  have hdisj : ¬ ∃ y, T n₀ = Set.Ioi y := by
    rcases hn₀ with ⟨x, hx⟩; exact fun ⟨y, hy⟩ ↦ iic_ne_ioi x y (hx.symm.trans hy)
  have hterm : ∀ n,
      (if n = n₀ then rayCost Φ (T n₀) else 0) + rightRayTerm Φ T n ≤ rayCost Φ (T n) := by
    intro n; dsimp [rightRayTerm]; split_ifs with h1 h2 h2
    · subst h1; exact absurd h2 hdisj
    · subst h1; simp
    · simp
    · simp
  calc rayCost Φ (T n₀) + (∑' n, rightRayTerm Φ T n)
    _ = (∑' n, if n = n₀ then rayCost Φ (T n₀) else 0) + (∑' n, rightRayTerm Φ T n) := by
        rw [tsum_ite_eq]
    _ = ∑' n, ((if n = n₀ then rayCost Φ (T n₀) else 0) + rightRayTerm Φ T n) :=
        tsum_add.symm
    _ ≤ ∑' n, rayCost Φ (T n) := tsum_le_tsum hterm

private lemma decompose_cover_of_tsum_lt_one {Φ : ℝ → ℝ} {T : ℕ → Set ℝ}
    (hlt1 : (∑' n, rayCost Φ (T n)) < 1) {z : ℝ} (hz : z ∈ ⋃ n, T n) :
    (z ∈ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n) ∨
      (z ∈ ⋃ (n : ℕ) (_ : ∃ y, T n = Set.Ioi y), T n) := by
  simp only [Set.mem_iUnion] at hz ⊢
  rcases hz with ⟨n, hzn⟩
  rcases rayCost_classify_of_lt_one
      ((le_tsum (fun k ↦ rayCost Φ (T k)) n).trans_lt hlt1) with
    h0 | hL | hR
  · rw [h0] at hzn; exact False.elim hzn
  · exact Or.inl ⟨n, hL, hzn⟩
  · exact Or.inr ⟨n, hR, hzn⟩

private lemma cost_ge_one_of_ystar_mem_left {Φ : ℝ → ℝ}
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (hmono : Monotone Φ) {T : ℕ → Set ℝ} {ystar : ℝ}
    (hUR_cost : ENNReal.ofReal (1 - Φ ystar) ≤ ∑' n, rightRayTerm Φ T n)
    (hL : ystar ∈ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n) :
    (1 : ℝ≥0∞) ≤ ∑' n, rayCost Φ (T n) := by
  simp only [Set.mem_iUnion] at hL
  rcases hL with ⟨n₀, ⟨x₁, hx₁⟩, hmem₁⟩
  rw [hx₁, Set.mem_Iic] at hmem₁
  calc (1 : ℝ≥0∞)
    _ = ENNReal.ofReal (Φ ystar) + ENNReal.ofReal (1 - Φ ystar) := by
        rw [← ENNReal.ofReal_add (hIcc ystar).1 (by linarith [(hIcc ystar).2])]; simp
    _ ≤ rayCost Φ (T n₀) + ∑' n, rightRayTerm Φ T n :=
        add_le_add (by rw [hx₁, rayCost_Iic]; exact ENNReal.ofReal_le_ofReal (hmono hmem₁)) hUR_cost
    _ ≤ ∑' n, rayCost Φ (T n) := left_add_rightRays_le_tsum Φ ⟨x₁, hx₁⟩

end RayCoverConstruction

/-- Necessary and sufficient characterization of single-fold uncertainty distributions:
`Φ : ℝ → ℝ` is an uncertainty distribution if and only if `Φ` maps into `[0, 1]`, is monotone, is
neither identically `0` nor identically `1`, and satisfies `(∀ x > x₀, Φ x = 1) → Φ x₀ = 1`. -/
theorem isUncertaintyDist_iff {Φ : ℝ → ℝ} :
    IsUncertaintyDist Φ ↔
      (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone Φ ∧
      (∃ x, Φ x ≠ 0) ∧ (∃ x, Φ x ≠ 1) ∧
      (∀ x₀, (∀ x > x₀, Φ x = 1) → Φ x₀ = 1) := by
  constructor
  · rintro ⟨Γ, inst, M, hM, ξ, hξ, rfl⟩
    exact ⟨@uncertaintyDist_mem_Icc Γ inst M hM ξ hξ, @monotone_uncertaintyDist Γ inst M hM ξ hξ,
      @exists_uncertaintyDist_ne_zero Γ inst M hM ξ hξ,
      @exists_uncertaintyDist_ne_one Γ inst M hM ξ hξ,
      fun x₀ h ↦ @uncertaintyDist_eq_one_of_forall_gt_eq_one Γ inst M hM ξ hξ x₀ h⟩
  · rintro ⟨hIcc, hmono, hne0, hne1, hrc1⟩
    let μ : MeasureTheory.OuterMeasure ℝ :=
      MeasureTheory.OuterMeasure.ofFunction (rayCost Φ) (rayCost_empty Φ)
    have hμ_univ : μ Set.univ = 1 := by
      refine le_antisymm
        ((MeasureTheory.OuterMeasure.ofFunction_le Set.univ).trans (rayCost_le_one hIcc Set.univ))
        (le_iInf₂ fun T hcov ↦ ?_)
      by_contra! hlt1
      have hfin : (∑' n, rayCost Φ (T n)) < ⊤ := hlt1.trans_le le_top
      have hexR : ∃ n, ∃ y, T n = Set.Ioi y := by
        rcases exists_gt_notMem_leftRays hmono hne0 hIcc hfin 0 with ⟨b, _, hbL⟩
        rcases decompose_cover_of_tsum_lt_one hlt1 (hcov (Set.mem_univ b)) with hbL' | hbR
        · exact False.elim (hbL hbL')
        · rcases Set.mem_iUnion.mp hbR with ⟨n, hn⟩
          exact ⟨n, (Set.mem_iUnion.mp hn).fst⟩
      rcases rightRays_summary hIcc hmono hne1 hrc1 hfin hexR with ⟨ystar, hUR_eq, hUR_cost⟩
      have hystar_L : ystar ∈ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n := by
        rcases decompose_cover_of_tsum_lt_one hlt1 (hcov (Set.mem_univ ystar)) with hL | hR
        · exact hL
        · rw [hUR_eq, Set.mem_Ioi] at hR; exact False.elim (lt_irrefl ystar hR)
      exact (hlt1.trans_le (cost_ge_one_of_ystar_mem_left hIcc hmono hUR_cost hystar_L)).false
    have hμ_Iic : ∀ x₀ : ℝ, μ (Set.Iic x₀) = ENNReal.ofReal (Φ x₀) := fun x₀ ↦ by
      refine le_antisymm ((MeasureTheory.OuterMeasure.ofFunction_le _).trans (rayCost_Iic Φ x₀).le)
        (le_iInf₂ fun T hcov ↦ ?_)
      by_cases hlt1 : (∑' n, rayCost Φ (T n)) < 1
      · have hfin : (∑' n, rayCost Φ (T n)) < ⊤ := hlt1.trans_le le_top
        by_cases hexR : ∃ n, ∃ y, T n = Set.Ioi y
        · rcases rightRays_summary hIcc hmono hne1 hrc1 hfin hexR with ⟨ystar, hUR_eq, hUR_cost⟩
          by_cases hxy : x₀ ≤ ystar
          · have hxL : x₀ ∈ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n := by
              rcases decompose_cover_of_tsum_lt_one hlt1 (hcov le_rfl) with hL | hR
              · exact hL
              · rw [hUR_eq, Set.mem_Ioi] at hR; exact False.elim (not_lt_of_ge hxy hR)
            simp only [Set.mem_iUnion] at hxL; rcases hxL with ⟨n₀, ⟨x₁, hx₁⟩, hm⟩
            rw [hx₁, Set.mem_Iic] at hm
            exact (show ENNReal.ofReal (Φ x₀) ≤ rayCost Φ (T n₀) by
              rw [hx₁, rayCost_Iic]; exact ENNReal.ofReal_le_ofReal (hmono hm)).trans
                (le_tsum (fun k ↦ rayCost Φ (T k)) n₀)
          · push Not at hxy
            have hystar_L : ystar ∈ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n := by
              rcases decompose_cover_of_tsum_lt_one hlt1 (hcov hxy.le) with hL | hR
              · exact hL
              · rw [hUR_eq, Set.mem_Ioi] at hR; exact False.elim (lt_irrefl ystar hR)
            exact (ENNReal.ofReal_le_one.mpr (hIcc x₀).2).trans
              (cost_ge_one_of_ystar_mem_left hIcc hmono hUR_cost hystar_L)
        · have hxL : x₀ ∈ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n := by
            rcases decompose_cover_of_tsum_lt_one hlt1 (hcov le_rfl) with hL | hR
            · exact hL
            · rcases Set.mem_iUnion.mp hR with ⟨n, hn⟩
              exact False.elim (hexR ⟨n, (Set.mem_iUnion.mp hn).fst⟩)
          simp only [Set.mem_iUnion] at hxL; rcases hxL with ⟨n₀, ⟨x₁, hx₁⟩, hm⟩
          rw [hx₁, Set.mem_Iic] at hm
          exact (show ENNReal.ofReal (Φ x₀) ≤ rayCost Φ (T n₀) by
            rw [hx₁, rayCost_Iic]; exact ENNReal.ofReal_le_ofReal (hmono hm)).trans
              (le_tsum (fun k ↦ rayCost Φ (T k)) n₀)
      · exact (ENNReal.ofReal_le_one.mpr (hIcc x₀).2).trans (le_of_not_gt hlt1)
    have hμ_Ioi : ∀ x₀ : ℝ, μ (Set.Ioi x₀) = ENNReal.ofReal (1 - Φ x₀) := fun x₀ ↦ by
      refine le_antisymm ((MeasureTheory.OuterMeasure.ofFunction_le _).trans (rayCost_Ioi Φ x₀).le)
        (le_iInf₂ fun T hcov ↦ ?_)
      by_cases hlt1 : (∑' n, rayCost Φ (T n)) < 1
      · have hfin : (∑' n, rayCost Φ (T n)) < ⊤ := hlt1.trans_le le_top
        have hexR : ∃ n, ∃ y, T n = Set.Ioi y := by
          rcases exists_gt_notMem_leftRays hmono hne0 hIcc hfin x₀ with ⟨b, hbx₀, hbL⟩
          rcases decompose_cover_of_tsum_lt_one hlt1 (hcov hbx₀) with hbL' | hbR
          · exact False.elim (hbL hbL')
          · rcases Set.mem_iUnion.mp hbR with ⟨n, hn⟩
            exact ⟨n, (Set.mem_iUnion.mp hn).fst⟩
        rcases rightRays_summary hIcc hmono hne1 hrc1 hfin hexR with ⟨ystar, hUR_eq, hUR_cost⟩
        by_cases hyx : ystar ≤ x₀
        · exact (ENNReal.ofReal_le_ofReal (by linarith [hmono hyx])).trans
            (hUR_cost.trans (tsum_le_tsum (rightRayTerm_le Φ T)))
        · push Not at hyx
          have hystar_L : ystar ∈ ⋃ (n : ℕ) (_ : ∃ x, T n = Set.Iic x), T n := by
            rcases decompose_cover_of_tsum_lt_one hlt1 (hcov hyx) with hL | hR
            · exact hL
            · rw [hUR_eq, Set.mem_Ioi] at hR; exact False.elim (lt_irrefl ystar hR)
          exact (ENNReal.ofReal_le_one.mpr (by linarith [(hIcc x₀).1])).trans
            (cost_ge_one_of_ystar_mem_left hIcc hmono hUR_cost hystar_L)
      · exact (ENNReal.ofReal_le_one.mpr (by linarith [(hIcc x₀).1])).trans (le_of_not_gt hlt1)
    let u : Set ℝ → ℝ := fun A ↦ (μ A).toReal
    have hμ_le_one : ∀ A : Set ℝ, μ A ≤ 1 := fun A ↦
      (μ.mono (Set.subset_univ A)).trans hμ_univ.le
    have hμ_ne_top : ∀ A : Set ℝ, μ A ≠ ⊤ := fun A ↦
      ((hμ_le_one A).trans_lt ENNReal.one_lt_top).ne
    refine ⟨ℝ, inferInstance, selfDualize u,
      isUncertainMeasure_selfDualize (by simp [u]) (by simp [u, hμ_univ])
        (fun A _ ↦ ⟨ENNReal.toReal_nonneg,
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ_le_one A)⟩)
        (fun A B _ _ hAB ↦ ENNReal.toReal_mono (hμ_ne_top B) (μ.mono hAB))
        (fun A _ ↦ by
          simp only [u, ENNReal.ofReal_toReal (hμ_ne_top _)]
          exact MeasureTheory.measure_iUnion_le A),
      id, measurable_id, ?_⟩
    ext x; simp only [uncertaintyDist_apply, id_eq]
    change selfDualize u (Set.Iic x) = Φ x
    rw [selfDualize_eq_of_add_compl_eq_one measurableSet_Iic]
    · simp [u, hμ_Iic x, ENNReal.toReal_ofReal (hIcc x).1]
    · rw [Set.compl_Iic]
      simp [u, hμ_Iic x, hμ_Ioi x, ENNReal.toReal_ofReal (hIcc x).1,
        ENNReal.toReal_ofReal (show 0 ≤ 1 - Φ x by linarith [(hIcc x).2])]

/-- Any continuous monotone `[0, 1]`-valued function on `ℝ` that is neither identically `0` nor
identically `1` is an uncertainty distribution. -/
theorem isUncertaintyDist_of_continuous {Φ : ℝ → ℝ}
    (hIcc : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (hmono : Monotone Φ) (hcont : Continuous Φ)
    (hne0 : ∃ x, Φ x ≠ 0) (hne1 : ∃ x, Φ x ≠ 1) : IsUncertaintyDist Φ := by
  refine isUncertaintyDist_iff.mpr ⟨hIcc, hmono, hne0, hne1, fun x₀ hgt ↦ ?_⟩
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Filter.Tendsto (fun n : ℕ ↦ x₀ + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds x₀) := by
    simpa only [add_zero] using tendsto_const_nhds.add htend0
  have hΦtend : Filter.Tendsto (fun n : ℕ ↦ Φ (x₀ + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (Φ x₀)) :=
    (hcont.continuousAt.tendsto).comp htend
  have hconst : (fun n : ℕ ↦ Φ (x₀ + 1 / ((n : ℝ) + 1))) = fun _ ↦ (1 : ℝ) := by
    ext n; exact hgt _ (lt_add_of_pos_right x₀ (by positivity))
  rw [hconst] at hΦtend
  exact tendsto_nhds_unique hΦtend tendsto_const_nhds

end Papers.arxiv_2302_01710
