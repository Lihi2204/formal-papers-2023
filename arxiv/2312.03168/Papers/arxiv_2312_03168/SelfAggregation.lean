module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Rozhkovskaya, "Lattice aggregations of boxes and symmetric functions", arXiv:2312.03168
(v1), https://arxiv.org/abs/2312.03168. Original paper copyright (c) 2023 Natasha Rozhkovskaya,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2312_03168.PartitionAggregation
public import Papers.arxiv_2312_03168.UnitBox

import Mathlib.Tactic.FinCases

/-!
# Markov Chains of Partition Aggregations and Highest-Weight Transitions

This module formalizes Section 7.1 and the first part of Section 7.2 (Definition 7.1, Table 8) of
Natasha Rozhkovskaya, *"Lattice aggregations of boxes and symmetric functions"*,
`arXiv:2312.03168v1`.

We define the $n$-step Markov chains for repeated aggregation with a fixed partition (in
particular, the unit partition $1^l$, linked directly to the unit-box Markov chain via $S_l$-orbit
summation) and for repeated self-aggregation $\tilde{p}^{(n)}_{\lambda, \nu}$, formalize highest
probability weight transitions (`IsHighestWeightResult`), and verify the benchmark table of most
frequent transitions together with the distinct-part repair for $[\lambda] + [1^l]$.

## Main declarations

* `Papers.arxiv_2312_03168.partitionFixedStepProb`,
  `Papers.arxiv_2312_03168.partitionUnitStepProb`,
  `Papers.arxiv_2312_03168.partitionUnitStepProb_eq_sum_unitBoxStepProb`: $n$-step transition
  probabilities for repeated aggregation with a fixed partition and reduction to `unitBoxStepProb`
  when aggregating with $1^l$.
* `Papers.arxiv_2312_03168.selfAggStepProb`, `Papers.arxiv_2312_03168.hasSum_selfAggStepProb`,
  `Papers.arxiv_2312_03168.tsum_selfAggStepProb`, `Papers.arxiv_2312_03168.selfAggStepProb_add`:
  $n$-step transition probabilities $\tilde{p}^{(n)}_{\lambda, \nu}$ of the partition
  self-aggregation Markov chain, normalization, and Chapman–Kolmogorov identity.
* `Papers.arxiv_2312_03168.IsHighestWeightResult`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_table_eight_row1`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_table_eight_row2`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_table_eight_row3`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_table_eight_row4`,
  `Papers.arxiv_2312_03168.table_eight_row5_counterexample`,
  `Papers.arxiv_2312_03168.incLastPart`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_unit_of_strictAnti`,
  `Papers.arxiv_2312_03168.isHighestWeightResult_unit_two`: definition of highest probability
  weight transitions (Definition 7.1), benchmark table (Table 8), and sharp
  unit-aggregation maximality for strictly decreasing partitions.

## Source correspondence

* Section 7.1 (lines 989–1001): `partitionFixedStepProb`, `partitionUnitStepProb`,
  `partitionUnitStepProb_eq_sum_unitBoxStepProb`, `selfAggStepProb`, `hasSum_selfAggStepProb`,
  `tsum_selfAggStepProb`, `selfAggStepProb_add`.
* Section 7.2 (Definition 7.1, Table 8, lines 1011–1038):
  `IsHighestWeightResult`, `isHighestWeightResult_table_eight_row1`,
  `isHighestWeightResult_table_eight_row2`, `isHighestWeightResult_table_eight_row3`,
  `isHighestWeightResult_table_eight_row4`, `table_eight_row5_counterexample`,
  `isHighestWeightResult_unit_of_strictAnti`, `isHighestWeightResult_unit_two`.

## Formalization notes

* In Section 7.2 of `arXiv:2312.03168v1`, the final row of Table 8 (line 1033)
  lists $(\lambda_1 \ge \dots \ge \lambda_{l-1} \ge \lambda_l + 1 > 0)$ as the highest probability
  weight result of $[\lambda] + [1^l]$ whenever that tuple is non-increasing. When $\lambda$ has
  repeated larger parts of multiplicity at least $3$, summing equal single-direction probabilities
  over the tied parts can exceed the probability of incrementing $\lambda_l$: for
  $\lambda = [2, 2, 2, 1]$ ($l = 4$), $P^{[2,2,2,2]}_{[2,2,2,1],[1,1,1,1]} = 16 / 184 <
  24 / 184 = P^{[3,2,2,1]}_{[2,2,2,1],[1,1,1,1]}$ (`table_eight_row5_counterexample`). The sharp
  result holds for all strictly decreasing partitions $\lambda_1 > \dots > \lambda_l > 0$
  (`isHighestWeightResult_unit_of_strictAnti`) and for all length-$2$ partitions with
  $\lambda_1 \ge \lambda_2 + 1$ (`isHighestWeightResult_unit_two`).
-/

public section

namespace Papers.arxiv_2312_03168

/-! ### Repeated partition aggregation and self-aggregation Markov chains -/

section MarkovChains

/-- The $n$-step transition probability of the Markov chain on length-$l$ partitions defined by
repeated aggregation with a fixed partition `mu`. -/
noncomputable def partitionFixedStepProb {l : ℕ} (mu : LengthPartition l) :
    ℕ → LengthPartition l → LengthPartition l → ℝ
  | 0, lam, nu => if lam = nu then 1 else 0
  | n + 1, lam, nu =>
      ∑' rho : LengthPartition l, partitionFixedStepProb mu n lam rho * partitionProb rho mu nu

@[simp, grind =]
theorem partitionFixedStepProb_zero {l : ℕ} (mu lam nu : LengthPartition l) :
    partitionFixedStepProb mu 0 lam nu = if lam = nu then 1 else 0 := by rfl

theorem partitionFixedStepProb_succ {l : ℕ} (mu : LengthPartition l) (n : ℕ)
    (lam nu : LengthPartition l) :
    partitionFixedStepProb mu (n + 1) lam nu =
      ∑' rho : LengthPartition l,
        partitionFixedStepProb mu n lam rho * partitionProb rho mu nu := by
  rfl

private def fixedStepSupportFinset {l : ℕ} (mu : LengthPartition l) :
    ℕ → LengthPartition l → Finset (LengthPartition l)
  | 0, lam => {lam}
  | n + 1, lam => (fixedStepSupportFinset mu n lam).biUnion (fun rho ↦ partitionSupport rho mu)

private lemma partitionFixedStepProb_eq_zero_of_notMem_support {l : ℕ} (mu : LengthPartition l)
    (n : ℕ) (lam nu : LengthPartition l) (hnu : nu ∉ fixedStepSupportFinset mu n lam) :
    partitionFixedStepProb mu n lam nu = 0 := by
  induction n generalizing nu with
  | zero =>
    simp only [fixedStepSupportFinset, Finset.mem_singleton] at hnu
    simp [Ne.symm hnu]
  | succ n ih =>
    rw [partitionFixedStepProb_succ]
    have hfun : (fun rho : LengthPartition l ↦
        partitionFixedStepProb mu n lam rho * partitionProb rho mu nu) = 0 := by
      ext rho
      by_cases hrho : rho ∈ fixedStepSupportFinset mu n lam
      · have hnot : nu ∉ partitionSupport rho mu := fun hmem ↦
          hnu (Finset.mem_biUnion.mpr ⟨rho, hrho, hmem⟩)
        simp [partitionProb_eq_zero_of_notMem_partitionSupport hnot]
      · simp [ih rho hrho]
    rw [hfun]
    exact tsum_zero

private lemma partitionFixedStepProb_succ_eq_sum_support {l : ℕ} (mu : LengthPartition l) (n : ℕ)
    (lam nu : LengthPartition l) :
    partitionFixedStepProb mu (n + 1) lam nu =
      ∑ rho ∈ fixedStepSupportFinset mu n lam,
        partitionFixedStepProb mu n lam rho * partitionProb rho mu nu := by
  rw [partitionFixedStepProb_succ]
  refine tsum_eq_sum fun rho hrho ↦ ?_
  rw [partitionFixedStepProb_eq_zero_of_notMem_support mu n lam rho hrho, zero_mul]

@[simp, grind =]
theorem partitionFixedStepProb_one {l : ℕ} (mu lam nu : LengthPartition l) :
    partitionFixedStepProb mu 1 lam nu = partitionProb lam mu nu := by
  simp [partitionFixedStepProb_succ_eq_sum_support, fixedStepSupportFinset]

/-- Every $n$-step transition probability `partitionFixedStepProb mu n lam nu` is nonnegative. -/
theorem partitionFixedStepProb_nonneg {l : ℕ} (mu : LengthPartition l) (n : ℕ)
    (lam nu : LengthPartition l) : 0 ≤ partitionFixedStepProb mu n lam nu := by
  induction n generalizing nu with
  | zero =>
    rw [partitionFixedStepProb_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [partitionFixedStepProb_succ_eq_sum_support]
    exact Finset.sum_nonneg fun rho _ ↦ mul_nonneg (ih rho) (partitionProb_nonneg rho mu nu)

private lemma sum_support_partitionFixedStepProb {l : ℕ} [NeZero l] (mu : LengthPartition l)
    (n : ℕ) (lam : LengthPartition l) :
    ∑ nu ∈ fixedStepSupportFinset mu n lam, partitionFixedStepProb mu n lam nu = 1 := by
  induction n with
  | zero => simp [fixedStepSupportFinset]
  | succ n ih =>
    simp_rw [partitionFixedStepProb_succ_eq_sum_support]
    rw [Finset.sum_comm]
    have hinner : ∀ rho ∈ fixedStepSupportFinset mu n lam,
        ∑ nu ∈ fixedStepSupportFinset mu (n + 1) lam,
          partitionFixedStepProb mu n lam rho * partitionProb rho mu nu =
            partitionFixedStepProb mu n lam rho := by
      intro rho hrho
      rw [← Finset.mul_sum]
      have hsub : partitionSupport rho mu ⊆ fixedStepSupportFinset mu (n + 1) lam := fun nu hnu ↦
        Finset.mem_biUnion.mpr ⟨rho, hrho, hnu⟩
      rw [← Finset.sum_subset hsub
          (fun nu _ hnu ↦ partitionProb_eq_zero_of_notMem_partitionSupport hnu),
        sum_partitionSupport_partitionProb, mul_one]
    rw [Finset.sum_congr rfl hinner, ih]

/-- In positive dimension $l \ge 1$, the $n$-step fixed-partition transition probabilities sum to
$1$. -/
theorem hasSum_partitionFixedStepProb {l : ℕ} [NeZero l] (mu : LengthPartition l) (n : ℕ)
    (lam : LengthPartition l) : HasSum (partitionFixedStepProb mu n lam) 1 := by
  rw [← sum_support_partitionFixedStepProb mu n lam]
  exact hasSum_sum_of_ne_finset_zero (partitionFixedStepProb_eq_zero_of_notMem_support mu n lam)

/-- In positive dimension $l \ge 1$, $\sum_\nu p^{(n)}_{\lambda, \nu} = 1$. -/
theorem tsum_partitionFixedStepProb {l : ℕ} [NeZero l] (mu : LengthPartition l) (n : ℕ)
    (lam : LengthPartition l) : (∑' nu, partitionFixedStepProb mu n lam nu) = 1 :=
  (hasSum_partitionFixedStepProb mu n lam).tsum_eq

/-- The $n$-step transition probability of repeated aggregation of partitions with the unit
partition $1^l$. -/
noncomputable def partitionUnitStepProb {l : ℕ} (n : ℕ) (lam nu : LengthPartition l) : ℝ :=
  partitionFixedStepProb (unitLengthPartition l) n lam nu

theorem partitionUnitStepProb_def {l : ℕ} (n : ℕ) (lam nu : LengthPartition l) :
    partitionUnitStepProb n lam nu = partitionFixedStepProb (unitLengthPartition l) n lam nu := by
  rfl

/-- Because $1^l$ is invariant under all coordinate permutations, the $n$-step unit-partition
transition probability from $[\lambda]$ to $[\nu]$ equals the sum of $n$-step unit-box transition
probabilities from any representative $x \in [\lambda]$ over all $z \in [\nu]$. -/
theorem partitionUnitStepProb_eq_sum_unitBoxStepProb {l : ℕ} (n : ℕ)
    {lam : LengthPartition l} {x : Fin l → ℕ+} (hx : x ∈ partitionOrbit lam)
    (nu : LengthPartition l) :
    partitionUnitStepProb n lam nu = ∑ z ∈ partitionOrbit nu, unitBoxStepProb n x z := by
  rw [partitionUnitStepProb_def]
  induction n generalizing lam x hx nu with
  | zero =>
    rw [partitionFixedStepProb_zero]
    simp_rw [unitBoxStepProb_zero]
    by_cases hln : lam = nu
    · subst hln
      simp [hx]
    · simp only [hln, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hxz : x ≠ z := by
        rintro rfl
        exact hln ((mem_partitionOrbit_iff.mp hx).symm.trans (mem_partitionOrbit_iff.mp hz))
      simp [hxz]
  | succ n ih =>
    rw [partitionFixedStepProb_succ_eq_sum_support]
    have hsum_z : ∀ z : Fin l → ℕ+,
        unitBoxStepProb (n + 1) x z =
          ∑ rho ∈ fixedStepSupportFinset (unitLengthPartition l) n lam,
            ∑ t ∈ partitionOrbit rho, unitBoxStepProb n x t * boxProb t (unitBox l) z := by
      intro z
      rw [unitBoxStepProb_succ]
      have hfin : (∑' t : Fin l → ℕ+, unitBoxStepProb n x t * boxProb t (unitBox l) z) =
          ∑ t ∈ (fixedStepSupportFinset (unitLengthPartition l) n lam).biUnion partitionOrbit,
            unitBoxStepProb n x t * boxProb t (unitBox l) z := by
        refine tsum_eq_sum fun t ht ↦ ?_
        have hnot_rho : boxToLengthPartition t ∉
            fixedStepSupportFinset (unitLengthPartition l) n lam := fun hmem ↦
          ht (Finset.mem_biUnion.mpr ⟨boxToLengthPartition t, hmem, mem_partitionOrbit_iff.mpr rfl⟩)
        have h0 : unitBoxStepProb n x t = 0 := by
          have hsum0 := ih hx (boxToLengthPartition t)
          rw [partitionFixedStepProb_eq_zero_of_notMem_support _ _ _ _ hnot_rho] at hsum0
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ unitBoxStepProb_nonneg n x w)).mp
            hsum0.symm t (mem_partitionOrbit_iff.mpr rfl)
        rw [h0, zero_mul]
      rw [hfin, Finset.sum_biUnion]
      intro rho₁ _ rho₂ _ hne
      exact Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦
        hne ((mem_partitionOrbit_iff.mp ht₁).symm.trans (mem_partitionOrbit_iff.mp ht₂))
    simp_rw [hsum_z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun rho _ ↦ ?_
    rw [ih hx rho, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    obtain ⟨σ, rfl⟩ := (boxToLengthPartition_eq_iff t rho).mp (mem_partitionOrbit_iff.mp ht)
    rw [partitionProb_unit_right]
    have hbij :
        (∑ z ∈ partitionOrbit nu, boxProb (rho.parts ∘ σ) (unitBox l) z) =
          ∑ z ∈ partitionOrbit nu, boxProb rho.parts (unitBox l) z := by
      refine Finset.sum_bij (fun z _ ↦ z ∘ σ.symm)
        (fun _ hz ↦ by
          rw [mem_partitionOrbit_iff, boxToLengthPartition_comp_equiv]
          exact mem_partitionOrbit_iff.mp hz)
        (fun _ _ _ _ h ↦ funext fun i ↦ by simpa [Function.comp_apply] using congr_fun h (σ i))
        (fun z hz ↦ ⟨z ∘ σ, by
          rw [mem_partitionOrbit_iff, boxToLengthPartition_comp_equiv]
          exact mem_partitionOrbit_iff.mp hz, by funext i; simp⟩) fun z _ ↦ ?_
      have h1 : boxProb (rho.parts ∘ σ) (unitBox l) z =
          boxProb ((rho.parts ∘ σ) ∘ σ.symm) (unitBox l ∘ σ.symm) (z ∘ σ.symm) :=
        (boxProb_comp_equiv (rho.parts ∘ σ) (unitBox l) z σ.symm).symm
      have hr : (rho.parts ∘ σ) ∘ σ.symm = rho.parts := by funext i; simp
      have hu : unitBox l ∘ σ.symm = unitBox l := by funext i; simp
      rw [h1, hr, hu]
    rw [hbij]
    have hsub :
        (boxSupport rho.parts (unitBox l)).filter (fun z ↦ boxToLengthPartition z = nu) ⊆
          partitionOrbit nu := fun z hz ↦
      mem_partitionOrbit_iff.mpr (Finset.mem_filter.mp hz).2
    refine Finset.sum_subset hsub ?_
    intro z hz hnot
    rw [Finset.mem_filter, not_and] at hnot
    exact boxProb_eq_zero_of_notMem_boxSupport fun hmem ↦
      hnot hmem (mem_partitionOrbit_iff.mp hz)

/-- The $n$-step transition probability $\tilde{p}^{(n)}_{\lambda, \nu}$ of the self-aggregation
Markov chain on length-$l$ partitions:
$\tilde{p}^{(0)}_{\lambda,\nu} = \delta_{\lambda,\nu}$,
$\tilde{p}^{(1)}_{\lambda,\nu} = P^\nu_{\lambda,\lambda}$, and
$\tilde{p}^{(n+1)}_{\lambda,\nu} = \sum_\mu \tilde{p}^{(n)}_{\lambda,\mu} P^\nu_{\mu,\mu}$. -/
noncomputable def selfAggStepProb {l : ℕ} : ℕ → LengthPartition l → LengthPartition l → ℝ
  | 0, lam, nu => if lam = nu then 1 else 0
  | n + 1, lam, nu => ∑' mu : LengthPartition l, selfAggStepProb n lam mu * partitionProb mu mu nu

@[simp, grind =]
theorem selfAggStepProb_zero {l : ℕ} (lam nu : LengthPartition l) :
    selfAggStepProb 0 lam nu = if lam = nu then 1 else 0 := by rfl

theorem selfAggStepProb_succ {l : ℕ} (n : ℕ) (lam nu : LengthPartition l) :
    selfAggStepProb (n + 1) lam nu =
      ∑' mu : LengthPartition l, selfAggStepProb n lam mu * partitionProb mu mu nu := by rfl

private def selfAggSupportFinset {l : ℕ} : ℕ → LengthPartition l → Finset (LengthPartition l)
  | 0, lam => {lam}
  | n + 1, lam => (selfAggSupportFinset n lam).biUnion (fun mu ↦ partitionSupport mu mu)

private lemma selfAggStepProb_eq_zero_of_notMem_support {l : ℕ} (n : ℕ)
    (lam nu : LengthPartition l) (hnu : nu ∉ selfAggSupportFinset n lam) :
    selfAggStepProb n lam nu = 0 := by
  induction n generalizing nu with
  | zero =>
    simp only [selfAggSupportFinset, Finset.mem_singleton] at hnu
    simp [Ne.symm hnu]
  | succ n ih =>
    rw [selfAggStepProb_succ]
    have hfun : (fun mu : LengthPartition l ↦
        selfAggStepProb n lam mu * partitionProb mu mu nu) = 0 := by
      ext mu
      by_cases hmu : mu ∈ selfAggSupportFinset n lam
      · have hnot : nu ∉ partitionSupport mu mu := fun hmem ↦
          hnu (Finset.mem_biUnion.mpr ⟨mu, hmu, hmem⟩)
        simp [partitionProb_eq_zero_of_notMem_partitionSupport hnot]
      · simp [ih mu hmu]
    rw [hfun]
    exact tsum_zero

private lemma selfAggStepProb_succ_eq_sum_support {l : ℕ} (n : ℕ) (lam nu : LengthPartition l) :
    selfAggStepProb (n + 1) lam nu =
      ∑ mu ∈ selfAggSupportFinset n lam, selfAggStepProb n lam mu * partitionProb mu mu nu := by
  rw [selfAggStepProb_succ]
  refine tsum_eq_sum fun mu hmu ↦ ?_
  rw [selfAggStepProb_eq_zero_of_notMem_support n lam mu hmu, zero_mul]

@[simp, grind =]
theorem selfAggStepProb_one {l : ℕ} (lam nu : LengthPartition l) :
    selfAggStepProb 1 lam nu = partitionProb lam lam nu := by
  simp [selfAggStepProb_succ_eq_sum_support, selfAggSupportFinset]

/-- Every $n$-step self-aggregation transition probability `selfAggStepProb n lam nu` is
nonnegative. -/
theorem selfAggStepProb_nonneg {l : ℕ} (n : ℕ) (lam nu : LengthPartition l) :
    0 ≤ selfAggStepProb n lam nu := by
  induction n generalizing nu with
  | zero =>
    rw [selfAggStepProb_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [selfAggStepProb_succ_eq_sum_support]
    exact Finset.sum_nonneg fun mu _ ↦ mul_nonneg (ih mu) (partitionProb_nonneg mu mu nu)

private lemma sum_support_selfAggStepProb {l : ℕ} [NeZero l] (n : ℕ) (lam : LengthPartition l) :
    ∑ nu ∈ selfAggSupportFinset n lam, selfAggStepProb n lam nu = 1 := by
  induction n with
  | zero => simp [selfAggSupportFinset]
  | succ n ih =>
    simp_rw [selfAggStepProb_succ_eq_sum_support]
    rw [Finset.sum_comm]
    have hinner : ∀ mu ∈ selfAggSupportFinset n lam,
        ∑ nu ∈ selfAggSupportFinset (n + 1) lam,
          selfAggStepProb n lam mu * partitionProb mu mu nu = selfAggStepProb n lam mu := by
      intro mu hmu
      rw [← Finset.mul_sum]
      have hsub : partitionSupport mu mu ⊆ selfAggSupportFinset (n + 1) lam := fun nu hnu ↦
        Finset.mem_biUnion.mpr ⟨mu, hmu, hnu⟩
      rw [← Finset.sum_subset hsub
          (fun nu _ hnu ↦ partitionProb_eq_zero_of_notMem_partitionSupport hnu),
        sum_partitionSupport_partitionProb, mul_one]
    rw [Finset.sum_congr rfl hinner, ih]

/-- In positive dimension $l \ge 1$, the $n$-step self-aggregation probabilities from $\lambda$
sum to $1$. -/
theorem hasSum_selfAggStepProb {l : ℕ} [NeZero l] (n : ℕ) (lam : LengthPartition l) :
    HasSum (selfAggStepProb n lam) 1 := by
  rw [← sum_support_selfAggStepProb n lam]
  exact hasSum_sum_of_ne_finset_zero (selfAggStepProb_eq_zero_of_notMem_support n lam)

/-- In positive dimension $l \ge 1$, $\sum_\nu \tilde{p}^{(n)}_{\lambda, \nu} = 1$. -/
theorem tsum_selfAggStepProb {l : ℕ} [NeZero l] (n : ℕ) (lam : LengthPartition l) :
    (∑' nu, selfAggStepProb n lam nu) = 1 :=
  (hasSum_selfAggStepProb n lam).tsum_eq

private lemma selfAggSupportFinset_subset_add {l : ℕ} (m n : ℕ) {lam mu : LengthPartition l}
    (hmu : mu ∈ selfAggSupportFinset m lam) :
    selfAggSupportFinset n mu ⊆ selfAggSupportFinset (m + n) lam := by
  induction n with
  | zero =>
    intro nu hnu
    rw [selfAggSupportFinset, Finset.mem_singleton] at hnu
    rwa [hnu, Nat.add_zero]
  | succ n ih =>
    intro nu hnu
    rw [selfAggSupportFinset, Finset.mem_biUnion] at hnu
    obtain ⟨rho, hrho, hrnu⟩ := hnu
    rw [Nat.add_succ, selfAggSupportFinset, Finset.mem_biUnion]
    exact ⟨rho, ih hrho, hrnu⟩

/-- Chapman–Kolmogorov equation for the partition self-aggregation Markov chain:
$\tilde{p}^{(m + n)}_{\lambda, \nu} = \sum_\mu \tilde{p}^{(m)}_{\lambda, \mu}
\tilde{p}^{(n)}_{\mu, \nu}$. -/
theorem selfAggStepProb_add {l : ℕ} (m n : ℕ) (lam nu : LengthPartition l) :
    selfAggStepProb (m + n) lam nu =
      ∑' mu : LengthPartition l, selfAggStepProb m lam mu * selfAggStepProb n mu nu := by
  induction n generalizing nu with
  | zero =>
    rw [Nat.add_zero]
    simp_rw [selfAggStepProb_zero, mul_ite, mul_one, mul_zero]
    symm
    exact (tsum_eq_single nu fun mu hmu ↦ by simp [hmu]).trans (by simp)
  | succ n ih =>
    have hsum_m : ∀ (k : ℕ) (nu' : LengthPartition l),
        ∑' mu : LengthPartition l, selfAggStepProb m lam mu * selfAggStepProb k mu nu' =
          ∑ mu ∈ selfAggSupportFinset m lam,
            selfAggStepProb m lam mu * selfAggStepProb k mu nu' := by
      intro k nu'
      refine tsum_eq_sum fun mu hmu ↦ ?_
      rw [selfAggStepProb_eq_zero_of_notMem_support m lam mu hmu, zero_mul]
    rw [Nat.add_succ, selfAggStepProb_succ_eq_sum_support, hsum_m (n + 1) nu]
    simp_rw [ih, hsum_m n, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mu hmu ↦ ?_
    rw [selfAggStepProb_succ_eq_sum_support, Finset.mul_sum]
    have hsub := selfAggSupportFinset_subset_add m n hmu
    refine (Finset.sum_subset hsub fun rho _ hrho ↦ ?_).symm.trans ?_
    · rw [selfAggStepProb_eq_zero_of_notMem_support n mu rho hrho, mul_zero, zero_mul]
    · exact Finset.sum_congr rfl fun rho _ ↦ mul_assoc _ _ _

end MarkovChains

/-! ### Highest probability weight transitions and benchmark table -/

section HighestWeight

/-- Partition $\nu$ is an aggregation result of $\lambda$ and $\mu$ with the highest
probability weight (`\label{Sec_7.3}`, Definition 7.1) if $[\lambda] + [\mu] \to [\nu]$ and
$P^\rho_{\lambda,\mu} \le P^\nu_{\lambda,\mu}$ for every partition $\rho$. -/
def IsHighestWeightResult {l : ℕ} (lam mu nu : LengthPartition l) : Prop :=
  PartitionAggregatesTo lam mu nu ∧
    ∀ rho : LengthPartition l, partitionProb lam mu rho ≤ partitionProb lam mu nu

theorem isHighestWeightResult_def {l : ℕ} (lam mu nu : LengthPartition l) :
    IsHighestWeightResult lam mu nu =
      (PartitionAggregatesTo lam mu nu ∧
        ∀ rho : LengthPartition l, partitionProb lam mu rho ≤ partitionProb lam mu nu) := by rfl

/-- Equivalent characterization of `IsHighestWeightResult` quantifying only over
`rho ∈ partitionSupport lam mu`. -/
theorem isHighestWeightResult_iff_forall_mem_partitionSupport {l : ℕ}
    (lam mu nu : LengthPartition l) :
    IsHighestWeightResult lam mu nu ↔
      nu ∈ partitionSupport lam mu ∧
        ∀ rho ∈ partitionSupport lam mu, partitionProb lam mu rho ≤ partitionProb lam mu nu := by
  rw [isHighestWeightResult_def, mem_partitionSupport_iff]
  refine and_congr_right fun _ ↦ ⟨fun h rho _ ↦ h rho, fun h rho ↦ ?_⟩
  by_cases hmem : rho ∈ partitionSupport lam mu
  · exact h rho hmem
  · rw [partitionProb_eq_zero_of_notMem_partitionSupport hmem]
    exact partitionProb_nonneg lam mu nu

/-- Table 8, row 1: `[4, 2]` is the highest probability weight result of
`[3, 1] + [2, 1]`. -/
theorem isHighestWeightResult_table_eight_row1 :
    IsHighestWeightResult (mkPart2 3 1 (by decide)) (mkPart2 2 1 (by decide))
      (mkPart2 4 2 (by decide)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, hoth⟩ := partitionProb_table_four
  rw [isHighestWeightResult_def, ← partitionProb_ne_zero_iff]
  refine ⟨by rw [p4]; norm_num, fun rho ↦ ?_⟩
  by_cases h1 : rho = mkPart2 5 2 (by decide); · rw [h1, p1, p4]; norm_num
  by_cases h2 : rho = mkPart2 5 1 (by decide); · rw [h2, p2, p4]; norm_num
  by_cases h3 : rho = mkPart2 4 3 (by decide); · rw [h3, p3, p4]; norm_num
  by_cases h4 : rho = mkPart2 4 2 (by decide); · rw [h4]
  by_cases h5 : rho = mkPart2 3 3 (by decide); · rw [h5, p5, p4]; norm_num
  by_cases h6 : rho = mkPart2 3 2 (by decide); · rw [h6, p6, p4]; norm_num
  rw [hoth rho (by simp [h1, h2, h3, h4, h5, h6]), p4]; norm_num

/-- Table 8, row 2: `[6, 4]` is the highest probability weight result of
`[4, 2] + [4, 1]`. -/
theorem isHighestWeightResult_table_eight_row2 :
    IsHighestWeightResult (mkPart2 4 2 (by decide)) (mkPart2 4 1 (by decide))
      (mkPart2 6 4 (by decide)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, hoth⟩ := partitionProb_table_six
  rw [isHighestWeightResult_def, ← partitionProb_ne_zero_iff]
  refine ⟨by rw [p5]; norm_num, fun rho ↦ ?_⟩
  by_cases h1 : rho = mkPart2 8 3 (by decide); · rw [h1, p1, p5]; norm_num
  by_cases h2 : rho = mkPart2 8 2 (by decide); · rw [h2, p2, p5]; norm_num
  by_cases h3 : rho = mkPart2 7 3 (by decide); · rw [h3, p3, p5]; norm_num
  by_cases h4 : rho = mkPart2 6 5 (by decide); · rw [h4, p4, p5]; norm_num
  by_cases h5 : rho = mkPart2 6 4 (by decide); · rw [h5]
  by_cases h6 : rho = mkPart2 6 3 (by decide); · rw [h6, p6, p5]; norm_num
  by_cases h7 : rho = mkPart2 5 5 (by decide); · rw [h7, p7, p5]; norm_num
  by_cases h8 : rho = mkPart2 5 4 (by decide); · rw [h8, p8, p5]; norm_num
  by_cases h9 : rho = mkPart2 5 3 (by decide); · rw [h9, p9, p5]; norm_num
  by_cases h10 : rho = mkPart2 4 3 (by decide); · rw [h10, p10, p5]; norm_num
  rw [hoth rho (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]), p5]; norm_num

/-- Table 8, row 3: `[5, 4]` is the highest probability weight result of
`[4, 2] + [3, 1]`. -/
theorem isHighestWeightResult_table_eight_row3 :
    IsHighestWeightResult (mkPart2 4 2 (by decide)) (mkPart2 3 1 (by decide))
      (mkPart2 5 4 (by decide)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, hoth⟩ := partitionProb_table_five
  rw [isHighestWeightResult_def, ← partitionProb_ne_zero_iff]
  refine ⟨by rw [p5]; norm_num, fun rho ↦ ?_⟩
  by_cases h1 : rho = mkPart2 7 3 (by decide); · rw [h1, p1, p5]; norm_num
  by_cases h2 : rho = mkPart2 7 2 (by decide); · rw [h2, p2, p5]; norm_num
  by_cases h3 : rho = mkPart2 6 3 (by decide); · rw [h3, p3, p5]; norm_num
  by_cases h4 : rho = mkPart2 5 5 (by decide); · rw [h4, p4, p5]; norm_num
  by_cases h5 : rho = mkPart2 5 4 (by decide); · rw [h5]
  by_cases h6 : rho = mkPart2 5 3 (by decide); · rw [h6, p6, p5]; norm_num
  by_cases h7 : rho = mkPart2 4 3 (by decide); · rw [h7, p7, p5]; norm_num
  rw [hoth rho (by simp [h1, h2, h3, h4, h5, h6, h7]), p5]; norm_num

/-- Table 8, row 4: `[4, 3, 2]` is the highest probability weight result of
`[3, 1, 1] + [3, 1, 1]`. -/
theorem isHighestWeightResult_table_eight_row4 :
    IsHighestWeightResult (mkPart3 3 1 1 (by decide) (by decide))
      (mkPart3 3 1 1 (by decide) (by decide)) (mkPart3 4 3 2 (by decide) (by decide)) := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, hoth⟩ :=
    partitionProb_table_seven
  rw [isHighestWeightResult_def, ← partitionProb_ne_zero_iff]
  refine ⟨by rw [q8]; norm_num, fun rho ↦ ?_⟩
  by_cases h1 : rho = mkPart3 6 2 2 (by decide) (by decide); · rw [h1, q1, q8]; norm_num
  by_cases h2 : rho = mkPart3 6 2 1 (by decide) (by decide); · rw [h2, q2, q8]; norm_num
  by_cases h3 : rho = mkPart3 6 1 1 (by decide) (by decide); · rw [h3, q3, q8]; norm_num
  by_cases h4 : rho = mkPart3 5 2 2 (by decide) (by decide); · rw [h4, q4, q8]; norm_num
  by_cases h5 : rho = mkPart3 5 2 1 (by decide) (by decide); · rw [h5, q5, q8]; norm_num
  by_cases h6 : rho = mkPart3 4 4 2 (by decide) (by decide); · rw [h6, q6, q8]; norm_num
  by_cases h7 : rho = mkPart3 4 4 1 (by decide) (by decide); · rw [h7, q7, q8]; norm_num
  by_cases h8 : rho = mkPart3 4 3 2 (by decide) (by decide); · rw [h8]
  by_cases h9 : rho = mkPart3 4 3 1 (by decide) (by decide); · rw [h9, q9, q8]; norm_num
  by_cases h10 : rho = mkPart3 4 2 2 (by decide) (by decide); · rw [h10, q10, q8]; norm_num
  by_cases h11 : rho = mkPart3 4 2 1 (by decide) (by decide); · rw [h11, q11, q8]; norm_num
  by_cases h12 : rho = mkPart3 3 3 2 (by decide) (by decide); · rw [h12, q12, q8]; norm_num
  by_cases h13 : rho = mkPart3 3 2 2 (by decide) (by decide); · rw [h13, q13, q8]; norm_num
  by_cases h14 : rho = mkPart3 3 2 1 (by decide) (by decide); · rw [h14, q14, q8]; norm_num
  rw [hoth rho (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]), q8]
  norm_num

/-- Counterexample to the unrestricted fifth row of Table `\label{table:11}`: for
$\lambda = [2, 2, 2, 1]$ ($l = 4$), $(\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge \lambda_4 + 1)$
holds, yet $P^{[2,2,2,2]}_{[2,2,2,1],[1,1,1,1]} < P^{[3,2,2,1]}_{[2,2,2,1],[1,1,1,1]}$. -/
theorem table_eight_row5_counterexample :
    let lam : LengthPartition 4 := ⟨![2, 2, 2, 1], by decide⟩
    let nuLast : LengthPartition 4 := ⟨![2, 2, 2, 2], by decide⟩
    let nuTop : LengthPartition 4 := ⟨![3, 2, 2, 1], by decide⟩
    partitionProb lam (unitLengthPartition 4) nuLast <
      partitionProb lam (unitLengthPartition 4) nuTop := by
  intro lam nuLast nuTop
  have hinj : Function.Injective (addIndicatorBox lam.parts) := by
    intro I J hIJ
    ext i
    have hi := congr_fun hIJ i
    by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J <;>
      simp [addIndicatorBox_apply, hiI, hiJ, ← PNat.coe_inj, PNat.add_coe, PNat.val_ofNat] at hi ⊢
  have htot : (totalAttachments lam.parts (unitBox 4) : ℝ) = 184 := by
    have hnat : totalAttachments lam.parts (unitBox 4) = 184 := by
      rw [totalAttachments_unitBox]
      decide
    exact_mod_cast hnat
  have h1 : partitionProb lam (unitLengthPartition 4) nuLast = 16 / 184 := by
    rw [partitionProb_unit_right, boxSupport_unitBox, Finset.filter_image,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hfilt :
        (Finset.univ.powerset.erase (∅ : Finset (Fin 4))).filter
          (fun I ↦ boxToLengthPartition (addIndicatorBox lam.parts I) = nuLast) =
          {({3} : Finset (Fin 4))} := by
      clear hinj htot
      ext I
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.powerset_univ, Finset.mem_univ,
        and_true, Finset.mem_singleton, boxToLengthPartition_eq_iff, funext_iff,
        Function.comp_apply, addIndicatorBox_apply]
      decide +revert
    rw [hfilt, Finset.sum_singleton,
      boxProb_unitBox_addIndicatorBox_eq_compl _ (Finset.singleton_nonempty 3), htot]
    have hp3 : (∏ x ∈ Finset.univ \ ({3} : Finset (Fin 4)), (lam.parts x : ℝ)) = 8 := by
      exact_mod_cast (by decide :
        (∏ x ∈ Finset.univ \ ({3} : Finset (Fin 4)), (lam.parts x : ℕ)) = 8)
    rw [hp3]
    norm_num
  have h2 : partitionProb lam (unitLengthPartition 4) nuTop = 24 / 184 := by
    rw [partitionProb_unit_right, boxSupport_unitBox, Finset.filter_image,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hfilt :
        (Finset.univ.powerset.erase (∅ : Finset (Fin 4))).filter
          (fun I ↦ boxToLengthPartition (addIndicatorBox lam.parts I) = nuTop) =
          ({{0}, {1}, {2}} : Finset (Finset (Fin 4))) := by
      clear hinj htot h1
      ext I
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.powerset_univ, Finset.mem_univ,
        and_true, Finset.mem_insert, Finset.mem_singleton, boxToLengthPartition_eq_iff,
        funext_iff, Function.comp_apply, addIndicatorBox_apply]
      decide +revert
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      boxProb_unitBox_addIndicatorBox_eq_compl _ (Finset.singleton_nonempty 0),
      boxProb_unitBox_addIndicatorBox_eq_compl _ (Finset.singleton_nonempty 1),
      boxProb_unitBox_addIndicatorBox_eq_compl _ (Finset.singleton_nonempty 2), htot]
    have hp0 : (∏ x ∈ Finset.univ \ ({0} : Finset (Fin 4)), (lam.parts x : ℝ)) = 4 := by
      exact_mod_cast (by decide :
        (∏ x ∈ Finset.univ \ ({0} : Finset (Fin 4)), (lam.parts x : ℕ)) = 4)
    have hp1 : (∏ x ∈ Finset.univ \ ({1} : Finset (Fin 4)), (lam.parts x : ℝ)) = 4 := by
      exact_mod_cast (by decide :
        (∏ x ∈ Finset.univ \ ({1} : Finset (Fin 4)), (lam.parts x : ℕ)) = 4)
    have hp2 : (∏ x ∈ Finset.univ \ ({2} : Finset (Fin 4)), (lam.parts x : ℝ)) = 4 := by
      exact_mod_cast (by decide :
        (∏ x ∈ Finset.univ \ ({2} : Finset (Fin 4)), (lam.parts x : ℕ)) = 4)
    rw [hp0, hp1, hp2]
    norm_num
  rw [h1, h2]
  norm_num

private def finLastPos (l : ℕ) [NeZero l] : Fin l :=
  ⟨l - 1, Nat.sub_lt (NeZero.pos l) Nat.one_pos⟩

private lemma le_finLastPos {l : ℕ} [NeZero l] (j : Fin l) : j ≤ finLastPos l := by
  rw [Fin.le_def]
  have hj := j.isLt
  have hl := NeZero.pos l
  dsimp [finLastPos]
  omega

private lemma addIndicatorBox_coe {l : ℕ} (x : Fin l → ℕ+) (I : Finset (Fin l)) (i : Fin l) :
    ((addIndicatorBox x I i : ℕ+) : ℕ) = (x i : ℕ) + if i ∈ I then 1 else 0 := by
  by_cases hi : i ∈ I
  · simp [addIndicatorBox_apply, hi]
  · simp [addIndicatorBox_apply, hi]

private lemma addIndicatorBox_antitone_of_strictAnti {l : ℕ} (x : Fin l → ℕ+)
    (hx : StrictAnti x) (I : Finset (Fin l)) : Antitone (addIndicatorBox x I) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hlt_ab : (x b : ℕ) < (x a : ℕ) := hx hlt
    rw [← PNat.coe_le_coe, addIndicatorBox_coe, addIndicatorBox_coe]
    split_ifs <;> omega

/-- Partition obtained from a strictly decreasing partition $\lambda_0 > \lambda_1 > \dots >
\lambda_{l-1} > 0$ by incrementing its smallest part $\lambda_{l-1}$ by $1$. -/
def incLastPart {l : ℕ} [NeZero l] (lam : LengthPartition l) (hstrict : StrictAnti lam.parts) :
    LengthPartition l where
  parts := addIndicatorBox lam.parts {finLastPos l}
  antitone := addIndicatorBox_antitone_of_strictAnti lam.parts hstrict {finLastPos l}

/-- For any strictly decreasing partition $\lambda_0 > \lambda_1 > \dots > \lambda_{l-1} > 0$
($l \ge 1$), incrementing the smallest part $\lambda_{l-1} \mapsto \lambda_{l-1} + 1$ produces a
highest probability weight result of $[\lambda] + [1^l]$. -/
theorem isHighestWeightResult_unit_of_strictAnti {l : ℕ} [NeZero l]
    (lam : LengthPartition l) (hstrict : StrictAnti lam.parts) :
    IsHighestWeightResult lam (unitLengthPartition l) (incLastPart lam hstrict) := by
  let iLast : Fin l := finLastPos l
  have hterm_last :
      boxProb lam.parts (unitBox l) (addIndicatorBox lam.parts {iLast}) ≤
        partitionProb lam (unitLengthPartition l) (incLastPart lam hstrict) := by
    rw [partitionProb_unit_right]
    refine Finset.single_le_sum (fun z _ ↦ boxProb_nonneg _ _ z) ?_
    rw [Finset.mem_filter]
    refine ⟨mem_boxSupport_iff.mpr ((boxAggregatesTo_unitBox_iff _ _).mpr
      ⟨{iLast}, Finset.singleton_nonempty iLast, rfl⟩), ?_⟩
    exact boxToLengthPartition_parts (incLastPart lam hstrict)
  have hagg : PartitionAggregatesTo lam (unitLengthPartition l) (incLastPart lam hstrict) := by
    rw [← partitionProb_ne_zero_iff]
    have hpos : 0 < boxProb lam.parts (unitBox l) (addIndicatorBox lam.parts {iLast}) := by
      rw [boxProb_unitBox_addIndicatorBox_eq_compl _ (Finset.singleton_nonempty iLast)]
      have htot_pos : 0 < (totalAttachments lam.parts (unitBox l) : ℝ) :=
        Nat.cast_pos.mpr (totalAttachments_pos _ _)
      have hprod_pos : 0 < ∏ j ∈ Finset.univ \ {iLast}, (lam.parts j : ℝ) :=
        Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (lam.parts j).pos
      positivity
    linarith
  refine ⟨hagg, fun rho ↦ ?_⟩
  rw [partitionProb_unit_right]
  let S := (boxSupport lam.parts (unitBox l)).filter (fun z ↦ boxToLengthPartition z = rho)
  by_cases hS : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hS
    have hS_sub : S ⊆ {z₀} := by
      intro z hz
      rw [Finset.mem_singleton]
      have hz₀_mem := Finset.mem_filter.mp hz₀
      have hz_mem := Finset.mem_filter.mp hz
      obtain ⟨I₀, _, rfl⟩ :=
        (boxAggregatesTo_unitBox_iff _ _).mp (mem_boxSupport_iff.mp hz₀_mem.1)
      obtain ⟨I, _, rfl⟩ :=
        (boxAggregatesTo_unitBox_iff _ _).mp (mem_boxSupport_iff.mp hz_mem.1)
      have hsort_eq : boxToLengthPartition (addIndicatorBox lam.parts I) =
          boxToLengthPartition (addIndicatorBox lam.parts I₀) := hz_mem.2.trans hz₀_mem.2.symm
      have hparts_eq : addIndicatorBox lam.parts I = addIndicatorBox lam.parts I₀ := by
        have h1 := congr_arg LengthPartition.parts
          (boxToLengthPartition_parts ⟨addIndicatorBox lam.parts I,
            addIndicatorBox_antitone_of_strictAnti lam.parts hstrict I⟩)
        have h2 := congr_arg LengthPartition.parts
          (boxToLengthPartition_parts ⟨addIndicatorBox lam.parts I₀,
            addIndicatorBox_antitone_of_strictAnti lam.parts hstrict I₀⟩)
        exact h1.symm.trans ((congr_arg LengthPartition.parts hsort_eq).trans h2)
      have hI_eq : I = I₀ := by
        ext i
        have hi := congr_fun hparts_eq i
        by_cases hiI : i ∈ I <;> by_cases hiI₀ : i ∈ I₀ <;>
          simp [addIndicatorBox_apply, hiI, hiI₀, ← PNat.coe_inj,
            PNat.add_coe, PNat.val_ofNat] at hi ⊢
      rw [hI_eq]
    have hsum_le : ∑ z ∈ S, boxProb lam.parts (unitBox l) z ≤
        boxProb lam.parts (unitBox l) z₀ := by
      calc
        ∑ z ∈ S, boxProb lam.parts (unitBox l) z ≤
            ∑ z ∈ ({z₀} : Finset (Fin l → ℕ+)), boxProb lam.parts (unitBox l) z :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ boxProb_nonneg _ _ _
        _ = boxProb lam.parts (unitBox l) z₀ := Finset.sum_singleton _ _
    obtain ⟨I, hI, rfl⟩ :=
      (boxAggregatesTo_unitBox_iff _ _).mp (mem_boxSupport_iff.mp (Finset.mem_filter.mp hz₀).1)
    refine hsum_le.trans ((?_: boxProb lam.parts (unitBox l) (addIndicatorBox lam.parts I) ≤
      boxProb lam.parts (unitBox l) (addIndicatorBox lam.parts {iLast})).trans hterm_last)
    rw [boxProb_unitBox_addIndicatorBox_eq_compl _ hI,
      boxProb_unitBox_addIndicatorBox_eq_compl _ (Finset.singleton_nonempty iLast)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    let j₀ : Fin l := I.max' hI
    have hj₀ : j₀ ∈ I := Finset.max'_mem I hI
    have hnum_le : (2 : ℝ) ^ I.card * (∏ j ∈ Finset.univ \ I, (lam.parts j : ℝ)) ≤
        (2 : ℝ) ^ (1 : ℕ) * (∏ j ∈ Finset.univ \ {j₀}, (lam.parts j : ℝ)) := by
      have hsub_sdiff : Finset.univ \ I ⊆ Finset.univ \ {j₀} :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hj₀)
      have hcard_sdiff : ((Finset.univ \ {j₀}) \ (Finset.univ \ I)).card = I.card - 1 := by
        rw [Finset.card_sdiff_of_subset hsub_sdiff,
          Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_singleton, Finset.card_fin]
        have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
        have h2 : I.card ≤ l := (Finset.card_le_univ I).trans_eq (Fintype.card_fin l)
        omega
      rw [← Finset.prod_sdiff hsub_sdiff]
      have htwo_le : (2 : ℝ) ^ I.card ≤
          (2 : ℝ) ^ (1 : ℕ) *
            ∏ j ∈ (Finset.univ \ {j₀}) \ (Finset.univ \ I), (lam.parts j : ℝ) := by
        have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
        have hpow : (2 : ℝ) ^ I.card = (2 : ℝ) ^ (1 : ℕ) * (2 : ℝ) ^ (I.card - 1) := by
          rw [← pow_add, Nat.add_sub_of_le h1]
        rw [hpow]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hge2 : ∀ j ∈ (Finset.univ \ {j₀}) \ (Finset.univ \ I),
            (2 : ℝ) ≤ (lam.parts j : ℝ) := by
          intro j hj
          have hj_ne : j ≠ j₀ := by
            intro h
            have := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2
            exact this (Finset.mem_singleton.mpr h)
          have hjI : j ∈ I := by
            by_contra hnot
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
          have hj_lt_j₀ : j < j₀ := lt_of_le_of_ne (Finset.le_max' I j hjI) hj_ne
          have hj_lt : j < iLast := lt_of_lt_of_le hj_lt_j₀ (le_finLastPos j₀)
          have h1_le : (1 : ℕ) ≤ (lam.parts iLast : ℕ) := (lam.parts iLast).pos
          have hlt_ij : (lam.parts iLast : ℕ) < (lam.parts j : ℕ) := hstrict hj_lt
          exact_mod_cast (show 2 ≤ (lam.parts j : ℕ) by omega)
        calc
          (2 : ℝ) ^ (I.card - 1) =
              ∏ _j ∈ (Finset.univ \ {j₀}) \ (Finset.univ \ I), (2 : ℝ) := by
            rw [Finset.prod_const, hcard_sdiff]
          _ ≤ ∏ j ∈ (Finset.univ \ {j₀}) \ (Finset.univ \ I), (lam.parts j : ℝ) := by
            gcongr with j hj
            exact hge2 j hj
      calc
        (2 : ℝ) ^ I.card * ∏ j ∈ Finset.univ \ I, (lam.parts j : ℝ)
            ≤ ((2 : ℝ) ^ (1 : ℕ) *
                ∏ j ∈ (Finset.univ \ {j₀}) \ (Finset.univ \ I), (lam.parts j : ℝ)) *
              ∏ j ∈ Finset.univ \ I, (lam.parts j : ℝ) := by
          gcongr
        _ = (2 : ℝ) ^ (1 : ℕ) *
              ((∏ j ∈ (Finset.univ \ {j₀}) \ (Finset.univ \ I), (lam.parts j : ℝ)) *
                ∏ j ∈ Finset.univ \ I, (lam.parts j : ℝ)) := by ring
    refine hnum_le.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hlast_le : (lam.parts iLast : ℝ) ≤ (lam.parts j₀ : ℝ) := by
      exact_mod_cast lam.antitone (le_finLastPos j₀)
    have hp1 : (lam.parts j₀ : ℝ) * (∏ j ∈ Finset.univ \ {j₀}, (lam.parts j : ℝ)) =
        ∏ j : Fin l, (lam.parts j : ℝ) := by
      simpa [Finset.sdiff_singleton_eq_erase] using
        Finset.mul_prod_erase Finset.univ (fun j ↦ (lam.parts j : ℝ)) (Finset.mem_univ j₀)
    have hp2 : (lam.parts iLast : ℝ) * (∏ j ∈ Finset.univ \ {iLast}, (lam.parts j : ℝ)) =
        ∏ j : Fin l, (lam.parts j : ℝ) := by
      simpa [Finset.sdiff_singleton_eq_erase] using
        Finset.mul_prod_erase Finset.univ (fun j ↦ (lam.parts j : ℝ)) (Finset.mem_univ iLast)
    have hlast_pos : 0 < (lam.parts iLast : ℝ) := Nat.cast_pos.mpr (lam.parts iLast).pos
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.univ \ {j₀}, (lam.parts j : ℝ) :=
      Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _
    have hmul_le : (lam.parts iLast : ℝ) * (∏ j ∈ Finset.univ \ {j₀}, (lam.parts j : ℝ)) ≤
        (lam.parts iLast : ℝ) * (∏ j ∈ Finset.univ \ {iLast}, (lam.parts j : ℝ)) := by
      rw [hp2, ← hp1]
      exact mul_le_mul_of_nonneg_right hlast_le hprod_nonneg
    exact le_of_mul_le_mul_left hmul_le hlast_pos
  · change ∑ z ∈ S, boxProb lam.parts (unitBox l) z ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact partitionProb_nonneg _ _ _

/-- For every two-dimensional partition $\lambda = [\lambda_0, \lambda_1]$ with
$\lambda_1 + 1 \le \lambda_0$, $[\lambda_0, \lambda_1 + 1]$ is a highest probability weight
result of $[\lambda] + [1^2]$. -/
theorem isHighestWeightResult_unit_two (lam : LengthPartition 2)
    (h : lam.parts 1 + 1 ≤ lam.parts 0) :
    IsHighestWeightResult lam (unitLengthPartition 2)
      (mkPart2 (lam.parts 0) (lam.parts 1 + 1) h) := by
  have hlt : lam.parts 1 < lam.parts 0 := by
    have h' : (lam.parts 1 : ℕ) + 1 ≤ (lam.parts 0 : ℕ) := by
      simpa only [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat] using h
    rw [← PNat.coe_lt_coe]
    omega
  have hstrict : StrictAnti lam.parts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hlt
  have heq : mkPart2 (lam.parts 0) (lam.parts 1 + 1) h = incLastPart lam hstrict := by
    ext i
    fin_cases i <;>
      simp [incLastPart, addIndicatorBox_apply, finLastPos, mkPart2_parts_zero, mkPart2_parts_one]
  rw [heq]
  exact isHighestWeightResult_unit_of_strictAnti lam hstrict

end HighestWeight

end Papers.arxiv_2312_03168

end
