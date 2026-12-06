module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Plastic pairs of
   metric spaces", arXiv:2301.06589, https://arxiv.org/abs/2301.06589v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127435. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Plasticity
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Strong Plasticity versus Uniform Strong Plasticity on Totally Bounded and Compact Pairs

This module formalizes Subsection 3.3 of V. Kadets and O. Zavarzina, *Plastic pairs of metric
spaces* (`arXiv:2301.06589v1`), under standard Lean axioms. On the totally bounded Euclidean
subspaces `X = [0, 1] ∪ {3}` and `Y = [0, 1) ∪ {4}`, we prove that no noncontractive map `X → Y`
exists (via the infinite set of points at distance strictly greater than `2` from `3`), so
`(X, Y)` is strongly plastic, whereas the scaling maps `x ↦ t x` on `[0, 1]` with `3 ↦ 4` for
`t ∈ (0, 1)` force `strongPlasticityModulus X Y (1 / 2) = 0`, refuting uniform strong plasticity.
Conversely, for compact metric spaces `X` and `Y`, we prove that strong plasticity upgrades to
uniform strong plasticity via sequential compactness, transposition perturbations, and pointwise
limits along a free ultrafilter on `ℕ`, together with single-space/EC corollaries and an infinite
compact witness.

## Main declarations

- `closedIntervalPointSet`, `halfOpenIntervalPointSet`,
  `totallyBounded_closedIntervalPointSet`, `totallyBounded_halfOpenIntervalPointSet`: totally
  bounded subspaces `X = [0, 1] ∪ {3}` and `Y = [0, 1) ∪ {4}`.
- `not_exists_isNoncontractive_closedIntervalPoint_halfOpenIntervalPoint`,
  `isStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint`, `intervalPointScaling`,
  `strongPlasticityModulus_closedIntervalPoint_halfOpenIntervalPoint_half`,
  `not_isUniformlyStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint`: strong
  plasticity and failure of uniform strong plasticity for `(X, Y)`.
- `isUniformlyStronglyPlasticPair_of_compactSpace`,
  `isUniformlyStronglyPlasticSpace_of_compactSpace`,
  `isUniformlyECPlasticPair_of_compactSpace`: compact upgrade from strong plasticity to uniform
  strong and uniform expand-contract plasticity.
- `isStronglyPlasticPair_Icc_two_one`, `isUniformlyStronglyPlasticPair_Icc_two_one`: infinite
  compact pair `([0, 2], [0, 1])` witnessing the compact upgrade theorem.

## Source correspondence

- Subsection 3.3, Example 3.7 (`main.tex`, lines 614–621): `closedIntervalPointSet`,
  `halfOpenIntervalPointSet`, `totallyBounded_closedIntervalPointSet`,
  `totallyBounded_halfOpenIntervalPointSet`, `infinite_gt_two_dist_three_closedIntervalPointSet`,
  `not_exists_isNoncontractive_closedIntervalPoint_halfOpenIntervalPoint`,
  `isStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint`, `intervalPointScaling`,
  `dist_zero_three_lt_intervalPointScaling`, `dist_sub_le_dist_intervalPointScaling`,
  `strongPlasticityModulus_closedIntervalPoint_halfOpenIntervalPoint_half`,
  `not_isUniformlyStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint`,
  `closedIntervalPoint_halfOpenIntervalPoint_stronglyPlastic_not_uniform`
- Theorem 3.8 (`main.tex`, lines 626–707): `isUniformlyStronglyPlasticPair_of_compactSpace`,
  `isUniformlyStronglyPlasticSpace_of_compactSpace`, `isUniformlyECPlasticPair_of_compactSpace`,
  `isStronglyPlasticPair_Icc_two_one`, `isUniformlyStronglyPlasticPair_Icc_two_one`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06589

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

/-! ### Totally bounded strongly plastic pair failing uniform strong plasticity -/

/-- The subspace `X = [0, 1] ∪ {3}` of `ℝ`. -/
def closedIntervalPointSet : Set ℝ := Set.Icc 0 1 ∪ {3}

theorem closedIntervalPointSet_def : closedIntervalPointSet = Set.Icc 0 1 ∪ {3} := by rfl

@[simp] theorem mem_closedIntervalPointSet_iff {x : ℝ} :
    x ∈ closedIntervalPointSet ↔ (0 ≤ x ∧ x ≤ 1) ∨ x = 3 := by
  simp [closedIntervalPointSet]; tauto

/-- The subspace `Y = [0, 1) ∪ {4}` of `ℝ`. -/
def halfOpenIntervalPointSet : Set ℝ := Set.Ico 0 1 ∪ {4}

theorem halfOpenIntervalPointSet_def : halfOpenIntervalPointSet = Set.Ico 0 1 ∪ {4} := by rfl

@[simp] theorem mem_halfOpenIntervalPointSet_iff {y : ℝ} :
    y ∈ halfOpenIntervalPointSet ↔ (0 ≤ y ∧ y < 1) ∨ y = 4 := by
  simp [halfOpenIntervalPointSet]; tauto

/-- The metric subspace `closedIntervalPointSet = [0, 1] ∪ {3}` is totally bounded. -/
theorem totallyBounded_closedIntervalPointSet :
    TotallyBounded (Set.univ : Set closedIntervalPointSet) := by
  refine (totallyBounded_preimage isometry_subtype_coe.isUniformInducing
      (totallyBounded_Icc 0 3)).subset fun x _ ↦ ?_
  rcases mem_closedIntervalPointSet_iff.mp x.2 with ⟨hx0, hx1⟩ | hx3
  · exact ⟨hx0, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- The metric subspace `halfOpenIntervalPointSet = [0, 1) ∪ {4}` is totally bounded. -/
theorem totallyBounded_halfOpenIntervalPointSet :
    TotallyBounded (Set.univ : Set halfOpenIntervalPointSet) := by
  refine (totallyBounded_preimage isometry_subtype_coe.isUniformInducing
      (totallyBounded_Icc 0 4)).subset fun y _ ↦ ?_
  rcases mem_halfOpenIntervalPointSet_iff.mp y.2 with ⟨hy0, hy1⟩ | hy4
  · exact ⟨hy0, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- In `X = [0, 1] ∪ {3}`, infinitely many points lie at distance strictly greater than `2` from
the isolated point `3`. -/
theorem infinite_gt_two_dist_three_closedIntervalPointSet :
    {x : closedIntervalPointSet |
      2 < dist (⟨3, mem_closedIntervalPointSet_iff.mpr (Or.inr rfl)⟩ :
        closedIntervalPointSet) x}.Infinite := by
  let seq : ℕ → closedIntervalPointSet := fun k ↦
    ⟨1 / ((k : ℝ) + 2), mem_closedIntervalPointSet_iff.mpr (Or.inl ⟨by positivity,
      div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)⟩)⟩
  have hinj : Injective seq := fun m n hmn ↦ by
    have hval : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congrArg Subtype.val hmn
    rw [div_eq_div_iff (by positivity) (by positivity)] at hval
    exact Nat.cast_injective (add_right_cancel (by linarith : (m : ℝ) + 2 = (n : ℝ) + 2))
  refine Set.infinite_of_injective_forall_mem hinj fun k ↦ ?_
  change 2 < dist (3 : ℝ) (1 / ((k : ℝ) + 2))
  have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith

private lemma eq_four_of_infinite_gt_two_dist_halfOpenIntervalPoint {y : halfOpenIntervalPointSet}
    (hinf : {w : halfOpenIntervalPointSet | 2 < dist y w}.Infinite) : (y : ℝ) = 4 := by
  rcases mem_halfOpenIntervalPointSet_iff.mp y.2 with ⟨hy0, hy1⟩ | hy4
  · refine False.elim (hinf ((Set.finite_singleton ⟨4, Or.inr rfl⟩).subset fun w hw ↦ ?_))
    rcases mem_halfOpenIntervalPointSet_iff.mp w.2 with ⟨hw0, hw1⟩ | hw4
    · have hd : dist y w < 1 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      linarith [show (2 : ℝ) < dist y w from hw]
    · exact Subtype.ext hw4
  · exact hy4

/-- There exists no noncontractive mapping from `closedIntervalPointSet = [0, 1] ∪ {3}` into
`halfOpenIntervalPointSet = [0, 1) ∪ {4}`. -/
theorem not_exists_isNoncontractive_closedIntervalPoint_halfOpenIntervalPoint :
    ¬ ∃ f : closedIntervalPointSet → halfOpenIntervalPointSet, IsNoncontractive f := by
  rintro ⟨f, hf⟩
  let p0 : closedIntervalPointSet := ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩
  let p1 : closedIntervalPointSet := ⟨1, Or.inl ⟨zero_le_one, le_rfl⟩⟩
  let p3 : closedIntervalPointSet := ⟨3, Or.inr rfl⟩
  have hnc := isNoncontractive_iff.mp hf
  have hinj : Injective f := hf.injective
  have hf3_val : (f p3 : ℝ) = 4 := by
    refine eq_four_of_infinite_gt_two_dist_halfOpenIntervalPoint
      ((infinite_gt_two_dist_three_closedIntervalPointSet.image hinj.injOn).mono ?_)
    rintro _ ⟨x, hx, rfl⟩; exact lt_of_lt_of_le hx (hnc p3 x)
  have hf_Ico : ∀ x : closedIntervalPointSet, (x : ℝ) ∈ Set.Icc 0 1 →
      (f x : ℝ) ∈ Set.Ico 0 1 := by
    intro x hx
    rcases mem_halfOpenIntervalPointSet_iff.mp (f x).2 with hIco | hf4
    · exact hIco
    · have hx3 : (x : ℝ) = 3 :=
        congrArg Subtype.val (hinj (Subtype.ext (hf4.trans hf3_val.symm)))
      linarith [hx.2]
  have hf0 := hf_Ico p0 ⟨le_rfl, zero_le_one⟩
  have hf1 := hf_Ico p1 ⟨zero_le_one, le_rfl⟩
  have h01 : dist p0 p1 = 1 := by change dist (0 : ℝ) 1 = 1; norm_num [Real.dist_eq]
  have hdlt : dist (f p0) (f p1) < 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hf0.1, hf1.2], by linarith [hf0.2, hf1.1]⟩
  linarith [hnc p0 p1]

/-- The pair `([0, 1] ∪ {3}, [0, 1) ∪ {4})` is strongly plastic. -/
theorem isStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint :
    IsStronglyPlasticPair closedIntervalPointSet halfOpenIntervalPointSet :=
  isStronglyPlasticPair_iff.mpr fun f hf ↦
    False.elim (not_exists_isNoncontractive_closedIntervalPoint_halfOpenIntervalPoint ⟨f, hf⟩)

private lemma intervalPointScaling_mem {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (x : closedIntervalPointSet) [Decidable ((x : ℝ) = 3)] :
    (if (x : ℝ) = 3 then (4 : ℝ) else t * (x : ℝ)) ∈ halfOpenIntervalPointSet := by
  split_ifs with hx3
  · exact Or.inr rfl
  · rcases mem_closedIntervalPointSet_iff.mp x.2 with ⟨hx0, hx1⟩ | h3
    · exact Or.inl ⟨mul_nonneg ht.1.le hx0, (mul_le_of_le_one_right ht.1.le hx1).trans_lt ht.2⟩
    · exact absurd h3 hx3

/-- For `t ∈ (0, 1)`, `intervalPointScaling t ht` maps `x ∈ [0, 1]` to `t * x` and `3` to `4`
from `closedIntervalPointSet` into `halfOpenIntervalPointSet`. -/
noncomputable def intervalPointScaling (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    closedIntervalPointSet → halfOpenIntervalPointSet := by
  classical
  exact fun x ↦ ⟨if (x : ℝ) = 3 then 4 else t * (x : ℝ), intervalPointScaling_mem ht x⟩

/-- On `[0, 1]`, `intervalPointScaling t ht` multiplies the coordinate by `t`. -/
theorem intervalPointScaling_coe_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {x : closedIntervalPointSet} (hx : (x : ℝ) ∈ Set.Icc 0 1) :
    (intervalPointScaling t ht x : ℝ) = t * (x : ℝ) := by
  classical
  change (if (x : ℝ) = 3 then (4 : ℝ) else t * (x : ℝ)) = t * (x : ℝ)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hx.2])

/-- At the isolated point `3`, `intervalPointScaling t ht` evaluates to `4`. -/
theorem intervalPointScaling_coe_of_eq_three {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {x : closedIntervalPointSet} (hx : (x : ℝ) = 3) :
    (intervalPointScaling t ht x : ℝ) = 4 := by
  classical
  change (if (x : ℝ) = 3 then (4 : ℝ) else t * (x : ℝ)) = 4
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- For every `t ∈ (0, 1)`, `intervalPointScaling t ht` expands `dist 0 3` by strictly more than
`1 / 2` (from `3` to `4`). -/
theorem dist_zero_three_lt_intervalPointScaling {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    dist (⟨0, mem_closedIntervalPointSet_iff.mpr (Or.inl ⟨le_rfl, zero_le_one⟩)⟩ :
        closedIntervalPointSet)
        ⟨3, mem_closedIntervalPointSet_iff.mpr (Or.inr rfl)⟩ + 1 / 2 <
      dist (intervalPointScaling t ht
          ⟨0, mem_closedIntervalPointSet_iff.mpr (Or.inl ⟨le_rfl, zero_le_one⟩)⟩)
        (intervalPointScaling t ht ⟨3, mem_closedIntervalPointSet_iff.mpr (Or.inr rfl)⟩) := by
  rw [Subtype.dist_eq, Subtype.dist_eq,
    intervalPointScaling_coe_of_mem_Icc ht ⟨le_rfl, zero_le_one⟩,
    intervalPointScaling_coe_of_eq_three ht rfl]
  change dist (0 : ℝ) 3 + 1 / 2 < dist (t * (0 : ℝ)) 4; norm_num [Real.dist_eq]

/-- For every `t ∈ (0, 1)` and all `u, v ∈ [0, 1] ∪ {3}`, `intervalPointScaling t ht` contracts
`dist u v` by at most `1 - t`. -/
theorem dist_sub_le_dist_intervalPointScaling {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (u v : closedIntervalPointSet) :
    dist u v - (1 - t) ≤ dist (intervalPointScaling t ht u) (intervalPointScaling t ht v) := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  rcases mem_closedIntervalPointSet_iff.mp u.2 with hu | hu3 <;>
    rcases mem_closedIntervalPointSet_iff.mp v.2 with hv | hv3
  · rw [intervalPointScaling_coe_of_mem_Icc ht hu, intervalPointScaling_coe_of_mem_Icc ht hv,
      Real.dist_eq, Real.dist_eq,
      show t * (u : ℝ) - t * (v : ℝ) = t * ((u : ℝ) - (v : ℝ)) by ring, abs_mul, abs_of_pos ht.1]
    have habs : |(u : ℝ) - (v : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    nlinarith [ht.2, abs_nonneg ((u : ℝ) - (v : ℝ))]
  · rw [intervalPointScaling_coe_of_mem_Icc ht hu, intervalPointScaling_coe_of_eq_three ht hv3,
      hv3, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hu.2]),
      abs_of_nonpos (by nlinarith [ht.1, ht.2, hu.1, hu.2])]
    nlinarith [ht.1, ht.2, hu.1, hu.2]
  · rw [intervalPointScaling_coe_of_eq_three ht hu3, intervalPointScaling_coe_of_mem_Icc ht hv,
      hu3, Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hv.2]),
      abs_of_nonneg (by nlinarith [ht.1, ht.2, hv.1, hv.2])]
    nlinarith [ht.1, ht.2, hv.1, hv.2]
  · rw [intervalPointScaling_coe_of_eq_three ht hu3, intervalPointScaling_coe_of_eq_three ht hv3,
      hu3, hv3, dist_self, dist_self]; linarith [ht.2]

/-- At `ε = 1 / 2`, the strong plasticity modulus of `([0, 1] ∪ {3}, [0, 1) ∪ {4})` vanishes. -/
theorem strongPlasticityModulus_closedIntervalPoint_halfOpenIntervalPoint_half :
    strongPlasticityModulus closedIntervalPointSet halfOpenIntervalPointSet (1 / 2) = 0 := by
  by_contra hne
  obtain ⟨δ, hδpos, hadm⟩ := strongPlasticityModulus_pos_iff.mp (pos_iff_ne_zero.mpr hne)
  let t : ℝ := max (1 / 2) (1 - δ / 2)
  have ht : t ∈ Set.Ioo 0 1 :=
    ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hupper :
      strongPlasticityModulus closedIntervalPointSet halfOpenIntervalPointSet (1 / 2) ≤
        ENNReal.ofReal (1 - t) :=
    strongPlasticityModulus_le_of_exists_map
      ⟨⟨0, mem_closedIntervalPointSet_iff.mpr (Or.inl ⟨le_rfl, zero_le_one⟩)⟩,
        ⟨3, mem_closedIntervalPointSet_iff.mpr (Or.inr rfl)⟩,
        dist_zero_three_lt_intervalPointScaling ht⟩
      (dist_sub_le_dist_intervalPointScaling ht)
  have hreal : δ ≤ 1 - t := (ENNReal.ofReal_le_ofReal_iff (by linarith [ht.2])).mp
    (hadm.ofReal_le_strongPlasticityModulus.trans hupper)
  linarith [le_max_right (1 / 2) (1 - δ / 2)]

/-- The strongly plastic pair `([0, 1] ∪ {3}, [0, 1) ∪ {4})` is not uniformly strongly plastic. -/
theorem not_isUniformlyStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint :
    ¬ IsUniformlyStronglyPlasticPair closedIntervalPointSet halfOpenIntervalPointSet := by
  rw [isUniformlyStronglyPlasticPair_iff]
  intro h
  have hpos := h (1 / 2) (by positivity)
  rw [strongPlasticityModulus_closedIntervalPoint_halfOpenIntervalPoint_half] at hpos
  exact lt_irrefl 0 hpos

/-- The totally bounded subspaces `X = [0, 1] ∪ {3}` and `Y = [0, 1) ∪ {4}` form a strongly
plastic pair that fails to be uniformly strongly plastic. -/
theorem closedIntervalPoint_halfOpenIntervalPoint_stronglyPlastic_not_uniform :
    IsStronglyPlasticPair closedIntervalPointSet halfOpenIntervalPointSet ∧
      ¬ IsUniformlyStronglyPlasticPair closedIntervalPointSet halfOpenIntervalPointSet :=
  ⟨isStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint,
    not_isUniformlyStronglyPlasticPair_closedIntervalPoint_halfOpenIntervalPoint⟩

/-! ### Upgrade from strong plasticity to uniform strong plasticity on compact spaces -/

section CompactUpgradeHelpers

private lemma dist_sub_le_dist_swap {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (a b z₁ z₂ : X) :
    dist z₁ z₂ - dist a b ≤ dist (Equiv.swap a b z₁) (Equiv.swap a b z₂) := by
  have hmove : ∀ w : X, dist (Equiv.swap a b w) w ≤ dist a b := fun w ↦ by
    by_cases hwa : w = a
    · subst hwa; rw [Equiv.swap_apply_left, dist_comm]
    · by_cases hwb : w = b
      · subst hwb; rw [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb, dist_self]; exact dist_nonneg
  by_cases hz1 : z₁ = a ∨ z₁ = b
  · by_cases hz2 : z₂ = a ∨ z₂ = b
    · rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
      · simp [dist_nonneg]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hnn : 0 ≤ dist z₁ z₂ := dist_nonneg
        rw [dist_comm z₂ z₁]; linarith
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
        have hnn : 0 ≤ dist z₂ z₁ := dist_nonneg
        rw [dist_comm z₁ z₂]; linarith
      · simp [dist_nonneg]
    · push Not at hz2
      rw [Equiv.swap_apply_of_ne_of_ne hz2.1 hz2.2]
      have hm : dist z₁ (Equiv.swap a b z₁) ≤ dist a b := by rw [dist_comm]; exact hmove z₁
      linarith [dist_triangle z₁ (Equiv.swap a b z₁) z₂]
  · push Not at hz1
    rw [Equiv.swap_apply_of_ne_of_ne hz1.1 hz1.2]
    linarith [dist_triangle z₁ (Equiv.swap a b z₂) z₂, hmove z₂]

private lemma dist_sub_le_dist_swap_swap {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (a₁ b₁ a₂ b₂ z₁ z₂ : X) :
    dist z₁ z₂ - (dist a₁ b₁ + dist a₂ b₂) ≤
      dist (Equiv.swap a₁ b₁ (Equiv.swap a₂ b₂ z₁)) (Equiv.swap a₁ b₁ (Equiv.swap a₂ b₂ z₂)) := by
  linarith [dist_sub_le_dist_swap a₁ b₁ (Equiv.swap a₂ b₂ z₁) (Equiv.swap a₂ b₂ z₂),
    dist_sub_le_dist_swap a₂ b₂ z₁ z₂]

private lemma tendsto_one_div_nat_succ_atTop :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hmul : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  nlinarith

private lemma exists_ultrafilter_lim {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (𝓕 : Ultrafilter ℕ) (seq : ℕ → Y) : ∃ y : Y, Tendsto seq (𝓕 : Filter ℕ) (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds' (Ultrafilter.map seq 𝓕) univ_mem
  exact ⟨y, hy⟩

private noncomputable def ulim {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (𝓕 : Ultrafilter ℕ) (seq : ℕ → Y) : Y :=
  (exists_ultrafilter_lim 𝓕 seq).choose

private lemma tendsto_ulim {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (𝓕 : Ultrafilter ℕ) (seq : ℕ → Y) : Tendsto seq (𝓕 : Filter ℕ) (𝓝 (ulim 𝓕 seq)) :=
  (exists_ultrafilter_lim 𝓕 seq).choose_spec

private lemma ulim_eq_of_tendsto {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {𝓕 : Ultrafilter ℕ} (h𝓕 : (𝓕 : Filter ℕ) ≤ atTop) {seq : ℕ → Y} {y : Y}
    (h : Tendsto seq atTop (𝓝 y)) : ulim 𝓕 seq = y :=
  tendsto_nhds_unique (tendsto_ulim 𝓕 seq) (h.mono_left h𝓕)

private lemma ulim_congr_eventually {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {𝓕 : Ultrafilter ℕ} (h𝓕 : (𝓕 : Filter ℕ) ≤ atTop) {seq₁ seq₂ : ℕ → Y}
    (h : ∀ᶠ n in atTop, seq₁ n = seq₂ n) : ulim 𝓕 seq₁ = ulim 𝓕 seq₂ :=
  tendsto_nhds_unique (tendsto_ulim 𝓕 seq₁)
    ((tendsto_ulim 𝓕 seq₂).congr' (Eventually.filter_mono h𝓕 (h.mono fun _ hn ↦ hn.symm)))

private lemma isNoncontractive_ulim {X Y : Type*}
    [PseudoMetricSpace X] [MetricSpace Y] [CompactSpace Y]
    {𝓕 : Ultrafilter ℕ} (h𝓕 : (𝓕 : Filter ℕ) ≤ atTop)
    {F : ℕ → X → Y} {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (hF : ∀ n z₁ z₂, dist z₁ z₂ - err n ≤ dist (F n z₁) (F n z₂)) :
    IsNoncontractive (fun z ↦ ulim 𝓕 (fun n ↦ F n z)) := by
  rw [isNoncontractive_iff]
  intro z₁ z₂
  have hlow : Tendsto (fun n ↦ dist z₁ z₂ - err n) (𝓕 : Filter ℕ) (𝓝 (dist z₁ z₂)) := by
    simpa using (tendsto_const_nhds.sub herr).mono_left h𝓕
  exact le_of_tendsto_of_tendsto hlow ((tendsto_ulim 𝓕 _).dist (tendsto_ulim 𝓕 _))
    (Eventually.of_forall fun n ↦ hF n z₁ z₂)

private lemma compactUpgrade_case_eq {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [CompactSpace Y]
    (h : IsStronglyPlasticPair X Y) {f : ℕ → X → Y} {x y : ℕ → X} {x₀ : X} {u₀ v₀ : Y}
    {η : ℕ → ℝ} (hcontr : ∀ n z₁ z₂, dist z₁ z₂ - η n ≤ dist (f n z₁) (f n z₂))
    (hx_lim : Tendsto x atTop (𝓝 x₀)) (hy_lim : Tendsto y atTop (𝓝 x₀))
    (hfx_lim : Tendsto (fun n ↦ f n (x n)) atTop (𝓝 u₀))
    (hfy_lim : Tendsto (fun n ↦ f n (y n)) atTop (𝓝 v₀))
    (herr_lim : Tendsto (fun n ↦ η n + (dist (x n) x₀ + dist (y n) x₀)) atTop (𝓝 0)) :
    u₀ = v₀ := by
  classical
  let 𝓕 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝓕 : (𝓕 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let gSeq : ℕ → X → Y := fun n z ↦ f n (Equiv.swap (x n) x₀ z)
  let hSeq : ℕ → X → Y := fun n z ↦ f n (Equiv.swap (y n) x₀ z)
  let gLim : X → Y := fun z ↦ ulim 𝓕 (fun n ↦ gSeq n z)
  let hLim : X → Y := fun z ↦ ulim 𝓕 (fun n ↦ hSeq n z)
  have hg_iso : Isometry gLim := isStronglyPlasticPair_iff.mp h gLim <|
    isNoncontractive_ulim h𝓕 herr_lim fun n z₁ z₂ ↦ by
      linarith [hcontr n (Equiv.swap (x n) x₀ z₁) (Equiv.swap (x n) x₀ z₂),
        dist_sub_le_dist_swap (x n) x₀ z₁ z₂, dist_nonneg (x := y n) (y := x₀)]
  have hh_iso : Isometry hLim := isStronglyPlasticPair_iff.mp h hLim <|
    isNoncontractive_ulim h𝓕 herr_lim fun n z₁ z₂ ↦ by
      linarith [hcontr n (Equiv.swap (y n) x₀ z₁) (Equiv.swap (y n) x₀ z₂),
        dist_sub_le_dist_swap (y n) x₀ z₁ z₂, dist_nonneg (x := x n) (y := x₀)]
  have hg_x0 : gLim x₀ = u₀ := by
    simpa [gLim, gSeq] using ulim_eq_of_tendsto h𝓕 hfx_lim
  have hh_x0 : hLim x₀ = v₀ := by
    simpa [hLim, hSeq] using ulim_eq_of_tendsto h𝓕 hfy_lim
  have hgh_ne : ∀ z ≠ x₀, gLim z = hLim z := fun z hz ↦ by
    have hcompl : ({z}ᶜ : Set X) ∈ 𝓝 x₀ := isOpen_compl_singleton.mem_nhds hz.symm
    have hx_ne : ∀ᶠ n in atTop, x n ≠ z := hx_lim.eventually hcompl
    have hy_ne : ∀ᶠ n in atTop, y n ≠ z := hy_lim.eventually hcompl
    refine ulim_congr_eventually h𝓕 ?_
    filter_upwards [hx_ne, hy_ne] with n hxn hyn
    simp only [gSeq, hSeq, Equiv.swap_apply_of_ne_of_ne hxn.symm hz,
      Equiv.swap_apply_of_ne_of_ne hyn.symm hz]
  have hgh_x0 : gLim x₀ = hLim x₀ := by
    by_cases hacc : (𝓝[{x₀}ᶜ] x₀).NeBot
    · exact tendsto_nhds_unique
        (hg_iso.continuous.continuousWithinAt.congr'
          (eventually_nhdsWithin_of_forall (s := {x₀}ᶜ) fun z hz ↦ hgh_ne z hz))
        hh_iso.continuous.continuousWithinAt
    · rw [not_neBot, ← empty_mem_iff_bot, mem_nhdsWithin] at hacc
      obtain ⟨U, hUopen, hxU, hUempty⟩ := hacc
      have hsing : ({x₀} : Set X) ∈ 𝓝 x₀ :=
        mem_of_superset (hUopen.mem_nhds hxU) fun z hzU ↦ by_contra fun hzx ↦ hUempty ⟨hzU, hzx⟩
      refine ulim_congr_eventually h𝓕 ?_
      filter_upwards [hx_lim.eventually hsing, hy_lim.eventually hsing] with n hxn hyn
      simp [gSeq, hSeq, hxn, hyn]
  exact hg_x0.symm.trans (hgh_x0.trans hh_x0)

end CompactUpgradeHelpers

/-- Every strongly plastic pair `(X, Y)` of compact metric spaces is uniformly strongly
plastic. -/
theorem isUniformlyStronglyPlasticPair_of_compactSpace {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (h : IsStronglyPlasticPair X Y) :
    IsUniformlyStronglyPlasticPair X Y := by
  classical
  by_contra hnot
  rw [isUniformlyStronglyPlasticPair_iff_exists_pos] at hnot
  push Not at hnot
  obtain ⟨ε, hεpos, hno_δ⟩ := hnot
  have hex_n : ∀ n : ℕ, ∃ (f : X → Y) (a b : X),
      dist a b + ε < dist (f a) (f b) ∧
      ∀ x' y' : X, dist x' y' - 1 / ((n : ℝ) + 1) ≤ dist (f x') (f y') := fun n ↦ by
    obtain ⟨f, ⟨a, b, hexp⟩, hcontr⟩ := hno_δ (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨f, a, b, hexp, hcontr⟩
  choose f₀ a₀ b₀ hexp₀ hcontr₀ using hex_n
  obtain ⟨⟨⟨x₀, y₀⟩, ⟨u₀, v₀⟩⟩, φ, hφ_mono, hφ_lim⟩ :=
    CompactSpace.tendsto_subseq fun n : ℕ ↦ ((a₀ n, b₀ n), (f₀ n (a₀ n), f₀ n (b₀ n)))
  let f : ℕ → X → Y := fun n ↦ f₀ (φ n)
  let x : ℕ → X := fun n ↦ a₀ (φ n)
  let y : ℕ → X := fun n ↦ b₀ (φ n)
  let η : ℕ → ℝ := fun n ↦ 1 / ((φ n : ℝ) + 1)
  let δSeq : ℕ → ℝ := fun n ↦ dist (x n) x₀ + dist (y n) y₀
  have hx_lim : Tendsto x atTop (𝓝 x₀) :=
    ((continuous_fst.comp continuous_fst).tendsto _).comp hφ_lim
  have hy_lim : Tendsto y atTop (𝓝 y₀) :=
    ((continuous_snd.comp continuous_fst).tendsto _).comp hφ_lim
  have hfx_lim : Tendsto (fun n ↦ f n (x n)) atTop (𝓝 u₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hfy_lim : Tendsto (fun n ↦ f n (y n)) atTop (𝓝 v₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
  have hη_lim : Tendsto η atTop (𝓝 0) := tendsto_one_div_nat_succ_atTop.comp hφ_mono.tendsto_atTop
  have hδ_lim : Tendsto δSeq atTop (𝓝 0) := by
    simpa [δSeq] using (hx_lim.dist (tendsto_const_nhds (x := x₀))).add
      (hy_lim.dist (tendsto_const_nhds (x := y₀)))
  have herr_lim : Tendsto (fun n ↦ η n + δSeq n) atTop (𝓝 0) := by simpa using hη_lim.add hδ_lim
  have huv_ge : dist x₀ y₀ + ε ≤ dist u₀ v₀ :=
    le_of_tendsto_of_tendsto ((hx_lim.dist hy_lim).add tendsto_const_nhds)
      (hfx_lim.dist hfy_lim) (Eventually.of_forall fun n ↦ (hexp₀ (φ n)).le)
  by_cases hxy : x₀ = y₀
  · subst hxy
    have huv_eq : u₀ = v₀ := compactUpgrade_case_eq h (fun n ↦ hcontr₀ (φ n)) hx_lim hy_lim
      hfx_lim hfy_lim herr_lim
    rw [huv_eq, dist_self, dist_self] at huv_ge; linarith
  · let 𝓕 : Ultrafilter ℕ := Ultrafilter.of atTop
    have h𝓕 : (𝓕 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    let wSeq : ℕ → X → Y := fun n z ↦ f n (Equiv.swap (x n) x₀ (Equiv.swap (y n) y₀ z))
    let wLim : X → Y := fun z ↦ ulim 𝓕 (fun n ↦ wSeq n z)
    have hw_iso : Isometry wLim := isStronglyPlasticPair_iff.mp h wLim <|
      isNoncontractive_ulim h𝓕 herr_lim fun n z₁ z₂ ↦ by
        linarith [hcontr₀ (φ n) (Equiv.swap (x n) x₀ (Equiv.swap (y n) y₀ z₁))
            (Equiv.swap (x n) x₀ (Equiv.swap (y n) y₀ z₂)),
          dist_sub_le_dist_swap_swap (x n) x₀ (y n) y₀ z₁ z₂]
    have hdpos : 0 < dist x₀ y₀ := dist_pos.mpr hxy
    have hx_ball : ∀ᶠ n in atTop, dist (x n) x₀ < dist x₀ y₀ / 2 := by
      have hx0 : Tendsto (fun n ↦ dist (x n) x₀) atTop (𝓝 0) := by
        simpa using hx_lim.dist (tendsto_const_nhds (x := x₀))
      exact hx0.eventually (gt_mem_nhds (by positivity))
    have hy_ball : ∀ᶠ n in atTop, dist (y n) y₀ < dist x₀ y₀ / 2 := by
      have hy0 : Tendsto (fun n ↦ dist (y n) y₀) atTop (𝓝 0) := by
        simpa using hy_lim.dist (tendsto_const_nhds (x := y₀))
      exact hy0.eventually (gt_mem_nhds (by positivity))
    have hw_x0 : wLim x₀ = u₀ := by
      refine (ulim_congr_eventually h𝓕 ?_).trans (ulim_eq_of_tendsto h𝓕 hfx_lim)
      filter_upwards [hy_ball] with n hyn
      have hyn_x0 : x₀ ≠ y n := fun heq ↦ by rw [← heq] at hyn; linarith
      simp [wSeq, Equiv.swap_apply_of_ne_of_ne hyn_x0 hxy]
    have hw_y0 : wLim y₀ = v₀ := by
      refine (ulim_congr_eventually h𝓕 ?_).trans (ulim_eq_of_tendsto h𝓕 hfy_lim)
      filter_upwards [hx_ball, hy_ball] with n hxn hyn
      have hy_ne_xn : y n ≠ x n := fun heq ↦ by
        have htri : dist x₀ y₀ ≤ dist x₀ (x n) + dist (y n) y₀ := by
          simpa [heq] using dist_triangle x₀ (x n) y₀
        rw [dist_comm x₀ (x n)] at htri; linarith
      have hy_ne_x0 : y n ≠ x₀ := fun heq ↦ by rw [heq] at hyn; linarith
      simp [wSeq, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy_ne_xn hy_ne_x0]
    have hdist_eq : dist u₀ v₀ = dist x₀ y₀ := by
      rw [← hw_x0, ← hw_y0]; exact hw_iso.dist_eq x₀ y₀
    linarith

/-- Every strongly plastic compact metric space is uniformly strongly plastic. -/
theorem isUniformlyStronglyPlasticSpace_of_compactSpace {X : Type*}
    [MetricSpace X] [CompactSpace X] (h : IsStronglyPlasticSpace X) :
    IsUniformlyStronglyPlasticSpace X :=
  isUniformlyStronglyPlasticSpace_iff_isUniformlyStronglyPlasticPair.mpr
    (isUniformlyStronglyPlasticPair_of_compactSpace
      (isStronglyPlasticSpace_iff_isStronglyPlasticPair.mp h))

/-- Every strongly plastic pair `(X, Y)` of compact metric spaces is uniformly expand-contract
plastic. -/
theorem isUniformlyECPlasticPair_of_compactSpace {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (h : IsStronglyPlasticPair X Y) :
    IsUniformlyECPlasticPair X Y :=
  (isUniformlyStronglyPlasticPair_of_compactSpace h).isUniformlyECPlasticPair

/-! ### Non-degenerate infinite compact interval-pair witness -/

/-- The infinite compact real intervals `[0, 2]` and `[0, 1]` form a strongly plastic pair, since
`dist 0 2 = 2` exceeds the diameter `1` of `[0, 1]`. -/
theorem isStronglyPlasticPair_Icc_two_one :
    IsStronglyPlasticPair (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 1) := by
  rw [isStronglyPlasticPair_iff]
  intro f hf
  let p0 : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num⟩
  let p2 : Set.Icc (0 : ℝ) 2 := ⟨2, by norm_num⟩
  have hnc : dist p0 p2 ≤ dist (f p0) (f p2) := isNoncontractive_iff.mp hf p0 p2
  have hd02 : dist p0 p2 = 2 := by change dist (0 : ℝ) 2 = 2; norm_num [Real.dist_eq]
  have hdf : dist (f p0) (f p2) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [(f p0).2.1, (f p2).2.2], by linarith [(f p0).2.2, (f p2).2.1]⟩
  linarith

/-- The infinite compact interval pair `([0, 2], [0, 1])` is uniformly strongly plastic,
witnessing `isUniformlyStronglyPlasticPair_of_compactSpace` on infinite compact metric spaces. -/
theorem isUniformlyStronglyPlasticPair_Icc_two_one :
    IsUniformlyStronglyPlasticPair (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 1) :=
  isUniformlyStronglyPlasticPair_of_compactSpace isStronglyPlasticPair_Icc_two_one

end Papers.arxiv_2301_06589
