module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srinivasan Arunachalam, Joao F. Doriguello,
   Rahul Jain, "A note on the partition bound for one-way classical communication complexity",
   arXiv:2302.10431, https://arxiv.org/abs/2302.10431. Original paper copyright (c) 2026 the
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

This module proves Lemma 2 (`\label{thr:thr1}`, `main.tex:222-266`) of `arXiv:2302.10431`:
for all `ε ∈ (0, 1/2)` (in fact all `ε ≥ 0`), the optimal value of the one-way partition bound
linear program equals the reciprocal of the optimal one-way zero-communication efficiency:

`oneWayPartitionBound ε f = 1 / oneWayEfficiency ε f`.

It also establishes attainment of `oneWayEfficiency ε f` (`oneWayEfficiency_isGreatest`) and its
positivity (`oneWayEfficiency_pos`) and upper bound `oneWayEfficiency_le_one`.
-/

public section

namespace Papers.arxiv_2302_10431

open Cslib.Probability

section Helper

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- On a finite type, splitting an event `p.accept x = true` by `p.output y = z` versus
`p.output y ≠ z` decomposes `nonAbortProb μ x` additively. -/
private theorem nonAbortProb_eq_succ_add_err (μ : PublicCoinZeroComm X Y Z)
    (x : X) (y : Y) (z : Z) :
    nonAbortProb μ x =
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal +
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal := by
  classical
  let := Fintype.ofFinite (DetZeroCommProtocol X Y Z)
  rw [nonAbortProb_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases ha : p.accept x = true
  · by_cases hz : p.output y = z <;> simp [ha, hz]
  · simp [ha]

end Helper

section Efficiency

variable {X Y Z : Type*} [Fintype X] [Finite Y] [Fintype Z]

/-- **Direction 1 of Lemma 2 (`main.tex:227-243`)**: every feasible primal solution `s` induces a
public-coin zero-communication protocol with uniform non-abort probability `1 / s.obj` and
worst-case conditional error at most `ε`. -/
theorem exists_zeroComm_of_primal [Nonempty X] [Nonempty Z] {ε : ℝ} {f : X → Y → Option Z}
    {s : PrimalSolution X Y Z} (hs : s.IsFeasible ε f) :
    ∃ μ : PublicCoinZeroComm X Y Z,
      HasUniformEfficiency μ (1 / s.obj) ∧ ZeroCommSolves μ ε f := by
  classical
  let := Fintype.ofFinite Y
  have hs1 := hs.cover
  have hs2 := hs.marginal
  have hs3 := hs.correct
  have hs4 := hs.wSet_nonneg
  have hs5 := hs.wOut_nonneg
  have hobj_ge_one : 1 ≤ s.obj := PrimalSolution.one_le_obj hs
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
  refine ⟨μ, ⟨one_div_pos.mpr hobj_pos, hnonAbort⟩, zeroCommSolves_iff.mpr fun x y z hxyz => ?_⟩
  have hsucc :
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal =
        (∑ A : Finset X with x ∈ A, s.wOut A y z) / s.obj := by
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hterm (A : Finset X) :
        (aliceDist A).toReal *
          (((bobDist A).map (protOf A)).toOuterMeasure
            {p | p.accept x = true ∧ p.output y = z}).toReal =
          if x ∈ A then s.wOut A y z / s.obj else 0 := by
      rw [halice_toReal, PMF.toOuterMeasure_map_apply]
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceIte]
        by_cases hA : 0 < s.wSet A
        · have hpre : protOf A ⁻¹' {p | p.accept x = true ∧ p.output y = z} =
              (fun g : Y → Z => g y) ⁻¹' {z} := by
            ext g; simp [protOf, hxA]
          rw [hpre, ← PMF.toOuterMeasure_map_apply]
          have hmap : (bobDist A).map (fun g => g y) = bobCoord A hA y := by
            simp only [bobDist, hA, ↓reduceDIte]
            exact Cslib.Probability.PMF.pi_map_eval (bobCoord A hA) y
          rw [hmap, PMF.toOuterMeasure_apply_singleton]
          have hcoord : (bobCoord A hA y z).toReal = s.wOut A y z / s.wSet A :=
            ENNReal.toReal_ofReal (div_nonneg (hs5 A y z) hA.le)
          rw [hcoord]
          field_simp [hA.ne', hobj_pos.ne']
        · have hAw0 : s.wSet A = 0 := le_antisymm (not_lt.mp hA) (hs4 A)
          have hsum0 : ∑ z' : Z, s.wOut A y z' = 0 := by rw [hs2 A y, hAw0]
          have hout0 : s.wOut A y z = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => hs5 A y z').mp hsum0 z (Finset.mem_univ z)
          simp [hAw0, hout0]
      · have hpre : protOf A ⁻¹' {p | p.accept x = true ∧ p.output y = z} = ∅ := by
          ext g; simp [protOf, hxA]
        rw [hpre, MeasureTheory.measure_empty]
        simp [hxA]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.sum_div]
  have hfeas : 1 - ε ≤ ∑ A : Finset X with x ∈ A, s.wOut A y z := by convert hs3 x y z hxyz
  have hdecomp := nonAbortProb_eq_succ_add_err μ x y z
  rw [hnonAbort x, hsucc] at hdecomp
  have herr :
      (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal ≤ ε / s.obj := by
    have hdiv : (1 - ε) / s.obj ≤ (∑ A : Finset X with x ∈ A, s.wOut A y z) / s.obj :=
      div_le_div_of_nonneg_right hfeas hobj_pos.le
    linarith [show (1 : ℝ) / s.obj - (1 - ε) / s.obj = ε / s.obj by ring]
  rw [condErrorProb_eq, hnonAbort x]
  calc (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y ≠ z}).toReal / (1 / s.obj)
      ≤ (ε / s.obj) / (1 / s.obj) :=
        div_le_div_of_nonneg_right herr (one_div_pos.mpr hobj_pos).le
    _ = ε := by field_simp [hobj_pos.ne']

/-- **Direction 2 of Lemma 2 (`main.tex:245-265`)**: every public-coin zero-communication
protocol with uniform positive efficiency `η` and worst-case error at most `ε` induces a
feasible primal LP solution of objective `1 / η`. -/
theorem exists_primal_of_zeroComm {ε η : ℝ} {f : X → Y → Option Z}
    {μ : PublicCoinZeroComm X Y Z}
    (hη : HasUniformEfficiency μ η) (hsol : ZeroCommSolves μ ε f) :
    ∃ s : PrimalSolution X Y Z, s.IsFeasible ε f ∧ s.obj = 1 / η := by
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
  · intro x y z hxyz
    have hsum :
        (∑ A : Finset X with x ∈ A,
          (μ.toOuterMeasure {p | acceptSet p = A ∧ p.output y = z}).toReal) =
          (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpx : p.accept x = true
      · have hmem : acceptSet p ∈ Finset.univ.filter (fun A : Finset X => x ∈ A) := by
          simp [acceptSet, hpx]
        rw [Finset.sum_eq_single (acceptSet p)]
        · by_cases hz : p.output y = z <;> simp [hpx, hz]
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
    have hcond : condErrorProb μ x y z ≤ ε := zeroCommSolves_iff.mp hsol x y z hxyz
    rw [condErrorProb_eq, hη.eq x, div_le_iff₀ hηpos] at hcond
    have hdecomp := nonAbortProb_eq_succ_add_err μ x y z
    rw [hη.eq x] at hdecomp
    have hsucc_ge : (1 - ε) * η ≤
        (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal := by
      linarith
    have hgoal : 1 - ε ≤ ∑ A : Finset X with x ∈ A, s.wOut A y z := by
      simp only [s, ← Finset.mul_sum, hsum]
      calc 1 - ε = (1 / η) * ((1 - ε) * η) := by field_simp [hηpos.ne']
        _ ≤ (1 / η) * (μ.toOuterMeasure {p | p.accept x = true ∧ p.output y = z}).toReal :=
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

/-- The optimal zero-communication efficiency `oneWayEfficiency ε f` is attained and equals
`1 / oneWayPartitionBound ε f`. -/
theorem oneWayEfficiency_isGreatest_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}
      (1 / oneWayPartitionBound ε f) := by
  have hprt_pos : 0 < oneWayPartitionBound ε f := oneWayPartitionBound_pos hε f
  obtain ⟨s, hs, hsobj⟩ := (oneWayPartitionBound_isLeast hε f).1
  constructor
  · obtain ⟨μ, hμeff, hμsol⟩ := exists_zeroComm_of_primal hs
    exact ⟨μ, hsobj ▸ hμeff, hμsol⟩
  · rintro η ⟨μ, hμeff, hμsol⟩
    obtain ⟨s', hs', hs'obj⟩ := exists_primal_of_zeroComm hμeff hμsol
    have hle : oneWayPartitionBound ε f ≤ 1 / η := hs'obj ▸ oneWayPartitionBound_le_obj hε hs'
    rw [le_div_iff₀ hμeff.pos] at hle
    exact (le_div_iff₀ hprt_pos).mpr (by linarith)

/-- `oneWayEfficiency ε f = 1 / oneWayPartitionBound ε f`. -/
theorem oneWayEfficiency_eq_inv_partitionBound [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayEfficiency ε f = 1 / oneWayPartitionBound ε f := by
  rw [oneWayEfficiency_eq_sSup]
  exact (oneWayEfficiency_isGreatest_inv_partitionBound hε f).csSup_eq

/-- **Lemma 2 (`\label{thr:thr1}`, `main.tex:222-225`)**:
for all `ε ∈ (0, 1/2)`, `prt^1_ε(f) = 1 / eff^1_ε(f)`. -/
theorem lemma_partition_eq_inv_efficiency [Nonempty X] [Nonempty Z]
    (f : X → Y → Option Z) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1 / 2) :
    oneWayPartitionBound ε f = 1 / oneWayEfficiency ε f := by
  rw [oneWayEfficiency_eq_inv_partitionBound hε0.le f, one_div_one_div]

end Efficiency

section EfficiencyFinite

variable {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]

/-- The maximum `oneWayEfficiency ε f` is attained by a valid zero-communication protocol. -/
theorem oneWayEfficiency_isGreatest [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    IsGreatest
      {η : ℝ | ∃ μ : PublicCoinZeroComm X Y Z, HasUniformEfficiency μ η ∧ ZeroCommSolves μ ε f}
      (oneWayEfficiency ε f) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  rw [oneWayEfficiency_eq_inv_partitionBound hε f]
  exact oneWayEfficiency_isGreatest_inv_partitionBound hε f

/-- `0 < oneWayEfficiency ε f` for nonempty finite `X, Z` and `ε ≥ 0`. -/
theorem oneWayEfficiency_pos [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    0 < oneWayEfficiency ε f := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  rw [oneWayEfficiency_eq_inv_partitionBound hε f]
  exact one_div_pos.mpr (oneWayPartitionBound_pos hε f)

/-- `oneWayEfficiency ε f ≤ 1` for nonempty finite `X, Z` and `ε ≥ 0`. -/
theorem oneWayEfficiency_le_one [Nonempty X] [Nonempty Z]
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Option Z) :
    oneWayEfficiency ε f ≤ 1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  rw [oneWayEfficiency_eq_inv_partitionBound hε f]
  exact div_le_one_of_le₀ (one_le_oneWayPartitionBound hε f) (oneWayPartitionBound_pos hε f).le

end EfficiencyFinite

end Papers.arxiv_2302_10431
