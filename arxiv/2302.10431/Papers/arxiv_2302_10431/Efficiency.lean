module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivasan Arunachalam, Joao F. Doriguello,
   Rahul Jain, "A note on the partition bound for one-way classical communication complexity",
   arXiv:2302.10431v1, https://arxiv.org/abs/2302.10431v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10431.Defs
public import Papers.arxiv_2302_10431.Duality
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equivalence Between the One-Way Partition Bound and Zero-Communication Efficiency

This module proves Lemma 3 (`main.tex:222-266`) of `arXiv:2302.10431v1`:
for all `ε ∈ (0, 1/2)` (in fact all `ε ≥ 0`), the optimal value of the one-way partition bound
linear program equals the reciprocal of the optimal one-way zero-communication efficiency:

`oneWayPartitionBound ε f = 1 / oneWayEfficiency ε f`

and more generally for any relation `R : X → Y → Z → Prop`:

`oneWayPartitionBoundRel ε R = 1 / oneWayEfficiencyRel ε R`.

It also establishes attainment, positivity, and upper bound `≤ 1` of the optimal efficiency.
-/

public section

namespace Papers.arxiv_2302_10431

open Cslib.Probability

section Helper

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- On a finite type, splitting an event `p.accept x = true` by `R x y (p.output y)` versus
`¬ R x y (p.output y)` decomposes `nonAbortProb μ x` additively. -/
private theorem nonAbortProb_eq_succ_add_err_rel (μ : PublicCoinZeroComm X Y Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    nonAbortProb μ x =
      (μ.toOuterMeasure {p | p.accept x = true ∧ R x y (p.output y)}).toReal +
      (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal := by
  classical
  let := Fintype.ofFinite (DetZeroCommProtocol X Y Z)
  rw [nonAbortProb_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases ha : p.accept x = true
  · by_cases hr : R x y (p.output y) <;> simp [ha, hr]
  · simp [ha]

end Helper

section EfficiencyRel

variable {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]

/-- **Direction 1 of Lemma 3 (`main.tex:227-243`) for general relations**: every primal solution
`s` feasible for `R` induces a public-coin zero-communication protocol with uniform non-abort
probability `1 / s.obj` and worst-case conditional error at most `ε`. -/
theorem exists_zeroCommRel_of_primal [Nonempty X] [Nonempty Z] {ε : ℝ}
    {R : X → Y → Z → Prop} {s : PrimalSolution X Y Z} (hs : s.IsFeasibleRel ε R) :
    ∃ μ : PublicCoinZeroComm X Y Z,
      HasUniformEfficiency μ (1 / s.obj) ∧ ZeroCommSolvesRel μ ε R := by
  classical
  let := Fintype.ofFinite Y
  have hs1 := hs.cover
  have hs2 := hs.marginal
  have hs3 := hs.correct
  have hs4 := hs.wSet_nonneg
  have hs5 := hs.wOut_nonneg
  have hobj_ge_one : 1 ≤ s.obj := PrimalSolution.one_le_obj_rel hs
  have hobj_pos : 0 < s.obj := lt_of_lt_of_le zero_lt_one hobj_ge_one
  let aliceMass : Finset X → ENNReal := fun A => ENNReal.ofReal (s.wSet A / s.obj)
  have haliceSum : ∑ A : Finset X, aliceMass A = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => div_nonneg (hs4 A) hobj_pos.le),
      ← Finset.sum_div, ← PrimalSolution.obj_eq, div_self hobj_pos.ne', ENNReal.ofReal_one]
  let aliceDist : PMF (Finset X) := PMF.ofFintype aliceMass haliceSum
  let bobCoord : ∀ (A : Finset X), 0 < s.wSet A → Y → PMF Z := fun A hA y =>
    PMF.ofFintype (fun z => ENNReal.ofReal (s.wOut A y z / s.wSet A)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => div_nonneg (hs5 A y z) hA.le),
        ← Finset.sum_div, hs2 A y, div_self hA.ne', ENNReal.ofReal_one])
  let z₀ : Z := Classical.arbitrary Z
  let bobDist : Finset X → PMF (Y → Z) := fun A =>
    if hA : 0 < s.wSet A then
      Cslib.Probability.PMF.pi (bobCoord A hA)
    else
      PMF.pure (fun _ => z₀)
  let protOf : Finset X → (Y → Z) → DetZeroCommProtocol X Y Z := fun A g =>
    ⟨fun x => decide (x ∈ A), g⟩
  let μ : PublicCoinZeroComm X Y Z :=
    aliceDist.bind fun A => (bobDist A).map (protOf A)
  have halice_toReal (A : Finset X) : (aliceDist A).toReal = s.wSet A / s.obj :=
    ENNReal.toReal_ofReal (div_nonneg (hs4 A) hobj_pos.le)
  have hnonAbort (x : X) : nonAbortProb μ x = 1 / s.obj := by
    rw [nonAbortProb_eq, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hterm (A : Finset X) :
        (aliceDist A).toReal *
          (((bobDist A).map (protOf A)).toOuterMeasure {p | p.accept x = true}).toReal =
          if x ∈ A then s.wSet A / s.obj else 0 := by
      rw [halice_toReal, PMF.toOuterMeasure_map_apply]
      by_cases hxA : x ∈ A
      · have hpre : protOf A ⁻¹' {p | p.accept x = true} = Set.univ := by
          ext g; simp [protOf, hxA]
        rw [hpre, ((bobDist A).toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)]
        simp [hxA]
      · have hpre : protOf A ⁻¹' {p | p.accept x = true} = ∅ := by
          ext g; simp [protOf, hxA]
        rw [hpre, MeasureTheory.measure_empty]
        simp [hxA]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.sum_div]
    have hx1 : (∑ A : Finset X with x ∈ A, s.wSet A) = 1 := by convert hs1 x
    rw [hx1]
  refine ⟨μ, ⟨one_div_pos.mpr hobj_pos, hnonAbort⟩, zeroCommSolvesRel_iff.mpr fun x y hxy => ?_⟩
  have hsucc :
      (μ.toOuterMeasure {p | p.accept x = true ∧ R x y (p.output y)}).toReal =
        (∑ A : Finset X with x ∈ A, ∑ z : Z with R x y z, s.wOut A y z) / s.obj := by
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hterm (A : Finset X) :
        (aliceDist A).toReal *
          (((bobDist A).map (protOf A)).toOuterMeasure
            {p | p.accept x = true ∧ R x y (p.output y)}).toReal =
          if x ∈ A then (∑ z : Z with R x y z, s.wOut A y z) / s.obj else 0 := by
      rw [halice_toReal, PMF.toOuterMeasure_map_apply]
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceIte]
        by_cases hA : 0 < s.wSet A
        · have hpre : protOf A ⁻¹' {p | p.accept x = true ∧ R x y (p.output y)} =
              (fun g : Y → Z => g y) ⁻¹' {z | R x y z} := by
            ext g; simp [protOf, hxA]
          rw [hpre, ← PMF.toOuterMeasure_map_apply]
          have hmap : (bobDist A).map (fun g => g y) = bobCoord A hA y := by
            simp only [bobDist, hA, ↓reduceDIte]
            exact Cslib.Probability.PMF.pi_map_eval (bobCoord A hA) y
          rw [hmap, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          have hcoordSum :
              (∑ z : Z, if z ∈ {z | R x y z} then (bobCoord A hA y z).toReal else 0) =
                (∑ z : Z with R x y z, s.wOut A y z) / s.wSet A := by
            rw [Finset.sum_div, Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : R x y z
            · simp [hz, bobCoord, ENNReal.toReal_ofReal (div_nonneg (hs5 A y z) hA.le)]
            · simp [hz]
          rw [hcoordSum]
          field_simp [hA.ne', hobj_pos.ne']
        · have hAw0 : s.wSet A = 0 := le_antisymm (not_lt.mp hA) (hs4 A)
          have hsum0 : ∑ z' : Z, s.wOut A y z' = 0 := by rw [hs2 A y, hAw0]
          have hout0 : ∀ z : Z, s.wOut A y z = 0 := fun z =>
            (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => hs5 A y z').mp hsum0 z (Finset.mem_univ z)
          have hfilt0 : ∑ z : Z with R x y z, s.wOut A y z = 0 :=
            Finset.sum_eq_zero fun z _ => hout0 z
          simp [hAw0, hfilt0]
      · have hpre : protOf A ⁻¹' {p | p.accept x = true ∧ R x y (p.output y)} = ∅ := by
          ext g; simp [protOf, hxA]
        rw [hpre, MeasureTheory.measure_empty]
        simp [hxA]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.sum_div]
  have hfeas :
      1 - ε ≤ ∑ A : Finset X with x ∈ A, ∑ z : Z with R x y z, s.wOut A y z := by
    convert hs3 x y hxy
  have hdecomp := nonAbortProb_eq_succ_add_err_rel μ R x y
  rw [hnonAbort x, hsucc] at hdecomp
  have herr :
      (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal ≤ ε / s.obj := by
    have hdiv :
        (1 - ε) / s.obj ≤
          (∑ A : Finset X with x ∈ A, ∑ z : Z with R x y z, s.wOut A y z) / s.obj :=
      div_le_div_of_nonneg_right hfeas hobj_pos.le
    linarith [show (1 : ℝ) / s.obj - (1 - ε) / s.obj = ε / s.obj by ring]
  rw [condErrorProbRel_eq, hnonAbort x]
  calc (μ.toOuterMeasure {p | p.accept x = true ∧ ¬ R x y (p.output y)}).toReal / (1 / s.obj)
      ≤ (ε / s.obj) / (1 / s.obj) :=
        div_le_div_of_nonneg_right herr (one_div_pos.mpr hobj_pos).le
    _ = ε := by field_simp [hobj_pos.ne']

/-- **Direction 2 of Lemma 3 (`main.tex:245-265`) for general relations**: every public-coin
zero-communication protocol with uniform positive efficiency `η` and worst-case error at most `ε`
induces a primal LP solution feasible for `R` with objective `1 / η`. -/
theorem exists_primalRel_of_zeroComm {ε η : ℝ} {R : X → Y → Z → Prop}
    {μ : PublicCoinZeroComm X Y Z}
    (hη : HasUniformEfficiency μ η) (hsol : ZeroCommSolvesRel μ ε R) :
    ∃ s : PrimalSolution X Y Z, s.IsFeasibleRel ε R ∧ s.obj = 1 / η := by
  classical
  let := Fintype.ofFinite (DetZeroCommProtocol X Y Z)
  have hηpos : 0 < η := hη.pos
  let acceptSet : DetZeroCommProtocol X Y Z → Finset X := fun p =>
    Finset.univ.filter fun x => p.accept x = true
  let s : PrimalSolution X Y Z :=
    { wSet := fun A => (1 / η) * (μ.toOuterMeasure {p | acceptSet p = A}).toReal
      wOut := fun A y z =>
        (1 / η) * (μ.toOuterMeasure {p | acceptSet p = A ∧ p.output y = z}).toReal }
  refine ⟨s, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    have hsum :
        (∑ A : Finset X with x ∈ A, (μ.toOuterMeasure {p | acceptSet p = A}).toReal) =
          nonAbortProb μ x := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm, nonAbortProb_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpx : p.accept x = true
      · have hmem : acceptSet p ∈ Finset.univ.filter (fun A : Finset X => x ∈ A) := by
          simp [acceptSet, hpx]
        rw [Finset.sum_eq_single (acceptSet p)]
        · simp [hpx]
        · intro A _ hAne; simp [Ne.symm hAne]
        · intro hnot; exact absurd hmem hnot
      · simp only [Set.mem_ofPred_eq, hpx, Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_eq_zero fun A hA => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        have hne : acceptSet p ≠ A := by
          intro heq
          have hx : x ∈ acceptSet p := heq ▸ hA
          simp [acceptSet, hpx] at hx
        simp [hne]
    have hsum' :
        (∑ A : Finset X with x ∈ A, s.wSet A) = (1 / η) * nonAbortProb μ x := by
      simp only [s, ← Finset.mul_sum, hsum]
    have hxη : nonAbortProb μ x = η := hη.eq x
    have h1 : (1 / η) * η = 1 := one_div_mul_cancel hηpos.ne'
    convert hsum'.trans (by rw [hxη, h1])
  · intro A y
    have hsum :
        (∑ z : Z, (μ.toOuterMeasure {p | acceptSet p = A ∧ p.output y = z}).toReal) =
          (μ.toOuterMeasure {p | acceptSet p = A}).toReal := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (p.output y)]
      · by_cases hA : acceptSet p = A <;> simp [hA]
      · intro z _ hzne; simp [Ne.symm hzne]
      · intro hnot; exact absurd (Finset.mem_univ (p.output y)) hnot
    simp only [s, ← Finset.mul_sum, hsum]
  · intro x y hxy
    have hsum :
        (∑ A : Finset X with x ∈ A,
          ∑ z : Z with R x y z, (μ.toOuterMeasure {p | acceptSet p = A ∧ p.output y = z}).toReal) =
          (μ.toOuterMeasure {p | p.accept x = true ∧ R x y (p.output y)}).toReal := by
      have hinner (A : Finset X) :
          (∑ z : Z with R x y z,
            (μ.toOuterMeasure {p | acceptSet p = A ∧ p.output y = z}).toReal) =
            (μ.toOuterMeasure {p | acceptSet p = A ∧ R x y (p.output y)}).toReal := by
        simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpR : acceptSet p = A ∧ R x y (p.output y)
        · have hmem : p.output y ∈ Finset.univ.filter (fun z : Z => R x y z) := by
            simp [hpR.2]
          rw [Finset.sum_eq_single (p.output y)]
          · simp [hpR.1, hpR.2]
          · intro z _ hzne; simp [Ne.symm hzne]
          · intro hnot; exact absurd hmem hnot
        · rw [Finset.sum_eq_zero]
          · simp [hpR]
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hnot : ¬(acceptSet p = A ∧ p.output y = z) := fun ⟨h1, h2⟩ =>
              hpR ⟨h1, h2 ▸ hz⟩
            simp [hnot]
      simp_rw [hinner, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpx : p.accept x = true
      · have hmem : acceptSet p ∈ Finset.univ.filter (fun A : Finset X => x ∈ A) := by
          simp [acceptSet, hpx]
        rw [Finset.sum_eq_single (acceptSet p)]
        · by_cases hr : R x y (p.output y) <;> simp [hpx, hr]
        · intro A _ hAne; simp [Ne.symm hAne]
        · intro hnot; exact absurd hmem hnot
      · simp only [Set.mem_ofPred_eq, hpx, Bool.false_eq_true, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun A hA => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        have hne : acceptSet p ≠ A := by
          intro heq
          have hx : x ∈ acceptSet p := heq ▸ hA
          simp [acceptSet, hpx] at hx
        simp [hne]
    have hcond : condErrorProbRel μ R x y ≤ ε := zeroCommSolvesRel_iff.mp hsol x y hxy
    rw [condErrorProbRel_eq, hη.eq x, div_le_iff₀ hηpos] at hcond
    have hdecomp := nonAbortProb_eq_succ_add_err_rel μ R x y
    rw [hη.eq x] at hdecomp
    have hsucc_ge : (1 - ε) * η ≤
        (μ.toOuterMeasure {p | p.accept x = true ∧ R x y (p.output y)}).toReal := by
      linarith
    have hgoal :
        1 - ε ≤ ∑ A : Finset X with x ∈ A, ∑ z : Z with R x y z, s.wOut A y z := by
      simp only [s, ← Finset.mul_sum, hsum]
      calc 1 - ε = (1 / η) * ((1 - ε) * η) := by field_simp [hηpos.ne']
        _ ≤ (1 / η) * (μ.toOuterMeasure {p | p.accept x = true ∧ R x y (p.output y)}).toReal :=
          mul_le_mul_of_nonneg_left hsucc_ge (one_div_pos.mpr hηpos).le
    convert hgoal
  · intro A
    exact mul_nonneg (one_div_pos.mpr hηpos).le ENNReal.toReal_nonneg
  · intro A y z
    exact mul_nonneg (one_div_pos.mpr hηpos).le ENNReal.toReal_nonneg
  · have htot :
        (∑ A : Finset X, (μ.toOuterMeasure {p | acceptSet p = A}).toReal) = 1 := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      have hsum :
          (∑ p : DetZeroCommProtocol X Y Z,
            ∑ A : Finset X, if p ∈ {p | acceptSet p = A} then (μ p).toReal else 0) =
          ∑ p : DetZeroCommProtocol X Y Z, (μ p).toReal := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (acceptSet p)]
        · simp
        · intro A _ hAne; simp [Ne.symm hAne]
        · intro hnot; exact absurd (Finset.mem_univ (acceptSet p)) hnot
      have h1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
        rw [(μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _),
          ENNReal.toReal_one]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at h1
      have h1' : (∑ p : DetZeroCommProtocol X Y Z, (μ p).toReal) = 1 := by simpa using h1
      calc _ = ∑ p : DetZeroCommProtocol X Y Z, (μ p).toReal := by convert hsum
        _ = 1 := h1'
    rw [PrimalSolution.obj_eq]
    dsimp only [s]
    rw [← Finset.mul_sum, htot, mul_one]

/-- The optimal zero-communication efficiency `oneWayEfficiencyRel ε R` is attained and equals
`1 / oneWayPartitionBoundRel ε R`. -/
theorem oneWayEfficiencyRel_isGreatest_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolvesRel μ ε R}
      (1 / oneWayPartitionBoundRel ε R) := by
  have hprt_pos : 0 < oneWayPartitionBoundRel ε R := oneWayPartitionBoundRel_pos hε R
  obtain ⟨s, hs, hsobj⟩ := (oneWayPartitionBoundRel_isLeast hε R).1
  constructor
  · obtain ⟨μ, hμeff, hμsol⟩ := exists_zeroCommRel_of_primal hs
    exact ⟨μ, hsobj ▸ hμeff, hμsol⟩
  · rintro η ⟨μ, hμeff, hμsol⟩
    obtain ⟨s', hs', hs'obj⟩ := exists_primalRel_of_zeroComm hμeff hμsol
    have hle : oneWayPartitionBoundRel ε R ≤ 1 / η :=
      hs'obj ▸ oneWayPartitionBoundRel_le_obj hε hs'
    rw [le_div_iff₀ hμeff.pos] at hle
    exact (le_div_iff₀ hprt_pos).mpr (by linarith)

/-- `oneWayEfficiencyRel ε R = 1 / oneWayPartitionBoundRel ε R`. -/
theorem oneWayEfficiencyRel_eq_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    oneWayEfficiencyRel ε R = 1 / oneWayPartitionBoundRel ε R := by
  rw [oneWayEfficiencyRel_eq_sSup]
  exact (oneWayEfficiencyRel_isGreatest_inv_partitionBound hε R).csSup_eq

/-- **Lemma 3 (`main.tex:222-225`) for general relations**:
for all `ε ∈ (0, 1/2)`, `prt^1_ε(R) = 1 / eff^1_ε(R)`. -/
theorem lemma_partition_eq_inv_efficiency_rel [Nonempty X] [Nonempty Z]
    (R : X → Y → Z → Prop) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) :
    oneWayPartitionBoundRel ε R = 1 / oneWayEfficiencyRel ε R := by
  rw [oneWayEfficiencyRel_eq_inv_partitionBound hε0.le R, one_div_one_div]

end EfficiencyRel

section EfficiencyFiniteRel

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- The maximum `oneWayEfficiencyRel ε R` is attained by a valid zero-communication protocol. -/
theorem oneWayEfficiencyRel_isGreatest [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolvesRel μ ε R}
      (oneWayEfficiencyRel ε R) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  rw [oneWayEfficiencyRel_eq_inv_partitionBound hε R]
  exact oneWayEfficiencyRel_isGreatest_inv_partitionBound hε R

/-- `0 < oneWayEfficiencyRel ε R` for nonempty finite `X, Z` and `ε ≥ 0`. -/
theorem oneWayEfficiencyRel_pos [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    0 < oneWayEfficiencyRel ε R := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  rw [oneWayEfficiencyRel_eq_inv_partitionBound hε R]
  exact one_div_pos.mpr (oneWayPartitionBoundRel_pos hε R)

/-- `oneWayEfficiencyRel ε R ≤ 1` for nonempty finite `X, Z` and `ε ≥ 0`. -/
theorem oneWayEfficiencyRel_le_one [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (R : X → Y → Z → Prop) :
    oneWayEfficiencyRel ε R ≤ 1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  rw [oneWayEfficiencyRel_eq_inv_partitionBound hε R]
  exact div_le_one_of_le₀ (one_le_oneWayPartitionBoundRel hε R)
    (oneWayPartitionBoundRel_pos hε R).le

end EfficiencyFiniteRel

/-! ### Partial-function specializations (`arXiv:2302.10431v1`) -/

section Efficiency

variable {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]

/-- **Direction 1 of Lemma 3 (`main.tex:227-243`)**: every feasible primal solution `s` induces a
public-coin zero-communication protocol with uniform non-abort probability `1 / s.obj` and
worst-case conditional error at most `ε`. -/
theorem exists_zeroComm_of_primal [Nonempty X] [Nonempty Z] {ε : ℝ} {f : X → Y → Option Z}
    {s : PrimalSolution X Y Z} (hs : s.IsFeasible ε f) :
    ∃ μ : PublicCoinZeroComm X Y Z,
      HasUniformEfficiency μ (1 / s.obj) ∧ ZeroCommSolves μ ε f := by
  simpa only [zeroCommSolves_iff_rel] using
    exists_zeroCommRel_of_primal (PrimalSolution.isFeasible_iff_rel.mp hs)

/-- **Direction 2 of Lemma 3 (`main.tex:245-265`)**: every public-coin zero-communication
protocol with uniform positive efficiency `η` and worst-case error at most `ε` induces a
feasible primal LP solution of objective `1 / η`. -/
theorem exists_primal_of_zeroComm {ε η : ℝ} {f : X → Y → Option Z}
    {μ : PublicCoinZeroComm X Y Z}
    (hη : HasUniformEfficiency μ η) (hsol : ZeroCommSolves μ ε f) :
    ∃ s : PrimalSolution X Y Z, s.IsFeasible ε f ∧ s.obj = 1 / η := by
  simpa only [PrimalSolution.isFeasible_iff_rel] using
    exists_primalRel_of_zeroComm hη (zeroCommSolves_iff_rel.mp hsol)

/-- The optimal zero-communication efficiency `oneWayEfficiency ε f` is attained and equals
`1 / oneWayPartitionBound ε f`. -/
theorem oneWayEfficiency_isGreatest_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}
      (1 / oneWayPartitionBound ε f) := by
  simpa only [oneWayPartitionBound_eq_rel, zeroCommSolves_iff_rel] using
    oneWayEfficiencyRel_isGreatest_inv_partitionBound hε (fun x y z => f x y = some z)

/-- `oneWayEfficiency ε f = 1 / oneWayPartitionBound ε f`. -/
theorem oneWayEfficiency_eq_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayEfficiency ε f = 1 / oneWayPartitionBound ε f := by
  rw [oneWayEfficiency_eq_rel, oneWayPartitionBound_eq_rel]
  exact oneWayEfficiencyRel_eq_inv_partitionBound hε _

/-- **Lemma 3 (`main.tex:222-225`)**:
for all `ε ∈ (0, 1/2)`, `prt^1_ε(f) = 1 / eff^1_ε(f)`. -/
theorem lemma_partition_eq_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    oneWayPartitionBound ε f = 1 / oneWayEfficiency ε f := by
  rw [oneWayPartitionBound_eq_rel, oneWayEfficiency_eq_rel]
  exact lemma_partition_eq_inv_efficiency_rel _ hε0 hε1

end Efficiency

section EfficiencyFinite

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- The maximum `oneWayEfficiency ε f` is attained by a valid zero-communication protocol. -/
theorem oneWayEfficiency_isGreatest [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}
      (oneWayEfficiency ε f) := by
  simpa only [oneWayEfficiency_eq_rel, zeroCommSolves_iff_rel] using
    oneWayEfficiencyRel_isGreatest hε (fun x y z => f x y = some z)

/-- `0 < oneWayEfficiency ε f` for nonempty finite `X, Z` and `ε ≥ 0`. -/
theorem oneWayEfficiency_pos [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    0 < oneWayEfficiency ε f := by
  rw [oneWayEfficiency_eq_rel]
  exact oneWayEfficiencyRel_pos hε _

/-- `oneWayEfficiency ε f ≤ 1` for nonempty finite `X, Z` and `ε ≥ 0`. -/
theorem oneWayEfficiency_le_one [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayEfficiency ε f ≤ 1 := by
  rw [oneWayEfficiency_eq_rel]
  exact oneWayEfficiencyRel_le_one hε _

end EfficiencyFinite

end Papers.arxiv_2302_10431
