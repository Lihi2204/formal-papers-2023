module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqi Wang, Gregory Gutin, Yaping Mao,
   Donglei Du, Xiaoyan Zhang, "Streaming Algorithms for the $k$-Submodular Cover Problem",
   arXiv:2312.03593, https://arxiv.org/abs/2312.03593. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03593.Algorithm3
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses on Intended-Domain Instances

This module constructs two concrete, non-degenerate $2$-submodular instances on `Fin 3` with
non-uniform positive weights `w = (1, 2, 3)`, threshold `τ = 4`, `ε = 1 / 2`, upper bound `B = 6`,
and stream `[0, 1, 2]`:

1. `witnessMonotoneFun`: a coordinate-dependent, strictly submodular (non-additive), normalized,
   non-negative, monotone $2$-submodular function jointly inhabiting all hypotheses of
   `theorem1_monotone`, `theorem2_monotone`, and `theorem3_monotone`.
2. `witnessNonmonotoneFun`: a genuinely non-monotone (`¬Monotone`), normalized, non-negative
   $2$-submodular pairwise cut energy on the path `0 - 1 - 2` jointly inhabiting all hypotheses of
   `theorem1_nonmonotone`, `theorem2_nonmonotone`, and `theorem3_nonmonotone`.

## Main results

* `Papers.arxiv_2312_03593.monotone_joint_nonvacuity`: joint non-vacuity witness for the
  monotone theorems (`theorem1_monotone`, `theorem2_monotone`, `theorem3_monotone`).
* `Papers.arxiv_2312_03593.nonmonotone_joint_nonvacuity`: joint non-vacuity witness for the
  non-monotone theorems (`theorem1_nonmonotone`, `theorem2_nonmonotone`, `theorem3_nonmonotone`).
-/

public section

namespace Papers.arxiv_2312_03593

/-- Non-uniform positive weight function `w(0) = 1, w(1) = 2, w(2) = 3` on `Fin 3`. -/
def witnessWeight : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 3

private theorem witnessWeight_pos (x : Fin 3) : 0 < witnessWeight x := by
  fin_cases x <;> dsimp only [witnessWeight] <;> norm_num

private theorem witnessWeight_le_six (s : KSet (Fin 3) 2) : s.weight witnessWeight ≤ 6 := by
  rw [KSet.weight_eq_sum_support]
  have hsub : s.support ⊆ Finset.univ := Finset.subset_univ _
  calc ∑ x ∈ s.support, witnessWeight x
      ≤ ∑ x ∈ (Finset.univ : Finset (Fin 3)), witnessWeight x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ le_of_lt (witnessWeight_pos x)
    _ = 6 := by simp [Fin.sum_univ_three, witnessWeight]; norm_num

private theorem witnessStream_isStream : IsStream ([0, 1, 2] : List (Fin 3)) := by
  refine ⟨by decide, fun x ↦ ?_⟩
  fin_cases x <;> simp

/-! ## Coordinate-dependent monotone non-additive $2$-submodular witness -/

private def coordCap0 : Fin 3 → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => 1

private def coordCap1 : Fin 3 → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 2

/-- Coordinate-dependent capped modular $2$-submodular function on `Fin 3`:
`g(S₀, S₁) = min (∑_{x ∈ S₀} a₀ x) 3 + min (∑_{x ∈ S₁} a₁ x) 3`. -/
def witnessMonotoneFun (s : KSet (Fin 3) 2) : ℝ :=
  min (∑ x ∈ s.coord 0, coordCap0 x) 3 + min (∑ x ∈ s.coord 1, coordCap1 x) 3

private theorem cappedCoord_ksubmodular (i : Fin 2) (u : Fin 3 → ℝ) (hu : ∀ x, 0 ≤ u x) (C : ℝ) :
    IsKSubmodular (fun s : KSet (Fin 3) 2 ↦ min (∑ x ∈ s.coord i, u x) C) := by
  intro s t
  dsimp only
  have hsub_join : (s.kJoin t).coord i ⊆ s.coord i ∪ t.coord i := by
    rw [KSet.coord_kJoin]
    exact Finset.sdiff_subset
  have hsum : (∑ x ∈ (s ⊓ t).coord i, u x) + (∑ x ∈ (s.kJoin t).coord i, u x) ≤
      (∑ x ∈ s.coord i, u x) + (∑ x ∈ t.coord i, u x) := by
    rw [KSet.coord_inf]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_join fun x _ _ ↦ hu x
    have hui := Finset.sum_union_inter (s₁ := s.coord i) (s₂ := t.coord i) (f := u)
    linarith
  have hinf_s : ∑ x ∈ (s ⊓ t).coord i, u x ≤ ∑ x ∈ s.coord i, u x := by
    rw [KSet.coord_inf]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun x _ _ ↦ hu x
  have hinf_t : ∑ x ∈ (s ⊓ t).coord i, u x ≤ ∑ x ∈ t.coord i, u x := by
    rw [KSet.coord_inf]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ ↦ hu x
  have hm1 := min_le_min_right C hinf_s
  have hm2 := min_le_min_right C hinf_t
  rcases le_total (∑ x ∈ s.coord i, u x) C with hsC | hCs <;>
    rcases le_total (∑ x ∈ t.coord i, u x) C with htC | hCt
  · rw [min_eq_left hsC, min_eq_left htC]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans hsum
  · rw [min_eq_left hsC, min_eq_right hCt]
    exact add_le_add (by rwa [min_eq_left hsC] at hm1) (min_le_right _ _)
  · rw [min_eq_right hCs, min_eq_left htC, add_comm C]
    exact add_le_add (by rwa [min_eq_left htC] at hm2) (min_le_right _ _)
  · rw [min_eq_right hCs, min_eq_right hCt]
    exact add_le_add (min_le_right _ _) (min_le_right _ _)

private theorem witnessMonotoneFun_ksubmodular : IsKSubmodular witnessMonotoneFun := by
  have hu0 : ∀ x : Fin 3, 0 ≤ coordCap0 x := fun x ↦ by
    fin_cases x <;> dsimp only [coordCap0] <;> norm_num
  have hu1 : ∀ x : Fin 3, 0 ≤ coordCap1 x := fun x ↦ by
    fin_cases x <;> dsimp only [coordCap1] <;> norm_num
  have h0 := cappedCoord_ksubmodular 0 coordCap0 hu0 3
  have h1 := cappedCoord_ksubmodular 1 coordCap1 hu1 3
  intro s t
  have a := h0 s t
  have b := h1 s t
  dsimp only [witnessMonotoneFun] at a b ⊢
  linarith

private theorem witnessMonotoneFun_monotone : Monotone witnessMonotoneFun := by
  have hu0 : ∀ x : Fin 3, 0 ≤ coordCap0 x := fun x ↦ by
    fin_cases x <;> dsimp only [coordCap0] <;> norm_num
  have hu1 : ∀ x : Fin 3, 0 ≤ coordCap1 x := fun x ↦ by
    fin_cases x <;> dsimp only [coordCap1] <;> norm_num
  intro s t hst
  have hsub := (KSet.le_iff_coord_subset s t).mp hst
  dsimp only [witnessMonotoneFun]
  exact add_le_add
    (min_le_min_right 3 (Finset.sum_le_sum_of_subset_of_nonneg (hsub 0) fun x _ _ ↦ hu0 x))
    (min_le_min_right 3 (Finset.sum_le_sum_of_subset_of_nonneg (hsub 1) fun x _ _ ↦ hu1 x))

/-- Joint non-vacuity witness for the monotone theorems (`theorem1_monotone`, `theorem2_monotone`,
and `theorem3_monotone`) on a strictly submodular (non-additive), coordinate-dependent monotone
$2$-submodular instance over `Fin 3` with non-uniform weights `(1, 2, 3)`. -/
theorem monotone_joint_nonvacuity :
    IsKSubmodular witnessMonotoneFun ∧
      witnessMonotoneFun ⊥ = 0 ∧
      Monotone witnessMonotoneFun ∧
      (witnessMonotoneFun ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 0) <
        witnessMonotoneFun (KSet.single 0 0) + witnessMonotoneFun (KSet.single 1 0)) ∧
      (∃ s : KSet (Fin 3) 2, IsFeasible witnessMonotoneFun 4 s) ∧
      IsBicriteriaApprox witnessMonotoneFun witnessWeight 4
        ((3 - (1 / 2 : ℝ)) / (2 * (1 / 2) * (1 - 1 / 2))) ((1 - 1 / 2) / 2)
        ((alg2MultiPass (by decide : 0 < 2) witnessMonotoneFun witnessWeight 4 (1 / 2) true).run 2
          [0, 1, 2]) ∧
      IsBicriteriaApprox witnessMonotoneFun witnessWeight 4
        ((3 - (1 / 2 : ℝ)) / (2 * (1 / 2) * (1 - 1 / 2))) ((1 - 1 / 2) / 2)
        ((alg3Streaming (by decide : 0 < 2) witnessMonotoneFun witnessWeight 4 6 (1 / 2) true).run
          [0, 1, 2]) := by
  have hbot : witnessMonotoneFun ⊥ = 0 := by
    dsimp only [witnessMonotoneFun]
    have hc0 : (⊥ : KSet (Fin 3) 2).coord 0 = ∅ := by
      ext x; simp [KSet.mem_coord]
    have hc1 : (⊥ : KSet (Fin 3) 2).coord 1 = ∅ := by
      ext x; simp [KSet.mem_coord]
    rw [hc0, hc1]
    norm_num
  have hstrict : witnessMonotoneFun ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 0) <
      witnessMonotoneFun (KSet.single 0 0) + witnessMonotoneFun (KSet.single 1 0) := by
    dsimp only [witnessMonotoneFun]
    have h01_0 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 0).coord 0 = {0, 1} := by
      ext x
      rw [KSet.mem_coord, KSet.insert_apply_of_none (by decide)]
      fin_cases x <;> decide
    have h01_1 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 0).coord 1 = ∅ := by
      ext x
      rw [KSet.mem_coord, KSet.insert_apply_of_none (by decide)]
      fin_cases x <;> decide
    have hs0_0 : (KSet.single (0 : Fin 3) (0 : Fin 2)).coord 0 = {0} := by
      ext x; rw [KSet.mem_coord]; fin_cases x <;> decide
    have hs0_1 : (KSet.single (0 : Fin 3) (0 : Fin 2)).coord 1 = ∅ := by
      ext x; rw [KSet.mem_coord]; fin_cases x <;> decide
    have hs1_0 : (KSet.single (1 : Fin 3) (0 : Fin 2)).coord 0 = {1} := by
      ext x; rw [KSet.mem_coord]; fin_cases x <;> decide
    have hs1_1 : (KSet.single (1 : Fin 3) (0 : Fin 2)).coord 1 = ∅ := by
      ext x; rw [KSet.mem_coord]; fin_cases x <;> decide
    rw [h01_0, h01_1, hs0_0, hs0_1, hs1_0, hs1_1]
    simp [coordCap0]
    norm_num
  have hfeas : ∃ s : KSet (Fin 3) 2, IsFeasible witnessMonotoneFun 4 s := by
    refine ⟨(KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 1, IsFeasible.of_le ?_⟩
    dsimp only [witnessMonotoneFun]
    have hc0 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 1).coord 0 = {0} := by
      ext x
      rw [KSet.mem_coord, KSet.insert_apply_of_none (by decide)]
      fin_cases x <;> decide
    have hc1 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 1).coord 1 = {1} := by
      ext x
      rw [KSet.mem_coord, KSet.insert_apply_of_none (by decide)]
      fin_cases x <;> decide
    rw [hc0, hc1]
    simp [coordCap0, coordCap1]
    norm_num
  refine ⟨witnessMonotoneFun_ksubmodular, hbot, witnessMonotoneFun_monotone, hstrict, hfeas, ?_,
    ?_⟩
  · exact theorem2_monotone (hk := by decide) witnessMonotoneFun_ksubmodular hbot
      witnessMonotoneFun_monotone witnessWeight_pos (by norm_num) (by norm_num) (by norm_num)
      hfeas witnessStream_isStream
  · exact theorem3_monotone (hk := by decide) witnessMonotoneFun_ksubmodular hbot
      witnessMonotoneFun_monotone witnessWeight_pos (by norm_num) (by norm_num) (by norm_num)
      hfeas (fun v _ ↦ witnessWeight_le_six v) witnessStream_isStream

/-! ## Genuinely non-monotone $2$-submodular witness -/

/-- Pairwise anti-ferromagnetic $2$-submodular edge energy: `0` on `(none, none)`, `2` when
exactly one endpoint is assigned, `1` on equal coordinates, and `3` on distinct coordinates. -/
private def pairEnergy : Option (Fin 2) → Option (Fin 2) → ℝ
  | none, none => 0
  | some _, none => 2
  | none, some _ => 2
  | some i, some j => if i = j then 1 else 3

private theorem pairEnergy_ksubmodular (a b : Fin 3) :
    IsKSubmodular (fun s : KSet (Fin 3) 2 ↦ pairEnergy (s a) (s b)) := by
  intro s t
  dsimp only
  have hma := KSet.inf_apply s t a
  have hmb := KSet.inf_apply s t b
  have hja := KSet.kJoin_apply s t a
  have hjb := KSet.kJoin_apply s t b
  rw [hma, hmb, hja, hjb]
  rcases s a with _ | ia <;> rcases t a with _ | ja <;>
    rcases s b with _ | ib <;> rcases t b with _ | jb
  all_goals try (fin_cases ia)
  all_goals try (fin_cases ja)
  all_goals try (fin_cases ib)
  all_goals try (fin_cases jb)
  all_goals simp [pairEnergy]
  all_goals norm_num

/-- Genuinely non-monotone $2$-submodular function on `Fin 3` given by the sum of pairwise
anti-ferromagnetic edge energies along the path `0 - 1 - 2`. -/
def witnessNonmonotoneFun (s : KSet (Fin 3) 2) : ℝ :=
  pairEnergy (s 0) (s 1) + pairEnergy (s 1) (s 2)

private theorem witnessNonmonotoneFun_ksubmodular : IsKSubmodular witnessNonmonotoneFun := by
  have h01 := pairEnergy_ksubmodular 0 1
  have h12 := pairEnergy_ksubmodular 1 2
  intro s t
  have a := h01 s t
  have b := h12 s t
  dsimp only [witnessNonmonotoneFun] at a b ⊢
  linarith

/-- Joint non-vacuity witness for the non-monotone theorems (`theorem1_nonmonotone`,
`theorem2_nonmonotone`, and `theorem3_nonmonotone`) on a genuinely non-monotone (`¬Monotone`)
$2$-submodular instance over `Fin 3` with non-uniform weights `(1, 2, 3)`. -/
theorem nonmonotone_joint_nonvacuity :
    IsKSubmodular witnessNonmonotoneFun ∧
      witnessNonmonotoneFun ⊥ = 0 ∧
      (∀ s, 0 ≤ witnessNonmonotoneFun s) ∧
      ¬Monotone witnessNonmonotoneFun ∧
      (∃ s : KSet (Fin 3) 2, IsFeasible witnessNonmonotoneFun 4 s) ∧
      IsBicriteriaApprox witnessNonmonotoneFun witnessWeight 4
        ((4 - (1 / 2 : ℝ)) / (3 * (1 / 2) * (1 - 1 / 2))) ((1 - 1 / 2) / 3)
        ((alg2MultiPass (by decide : 0 < 2) witnessNonmonotoneFun witnessWeight 4 (1 / 2)
          false).run 2 [0, 1, 2]) ∧
      IsBicriteriaApprox witnessNonmonotoneFun witnessWeight 4
        ((4 - (1 / 2 : ℝ)) / (3 * (1 / 2) * (1 - 1 / 2))) ((1 - 1 / 2) / 3)
        ((alg3Streaming (by decide : 0 < 2) witnessNonmonotoneFun witnessWeight 4 6 (1 / 2)
          false).run [0, 1, 2]) := by
  have hbot : witnessNonmonotoneFun ⊥ = 0 := by
    simp [witnessNonmonotoneFun, pairEnergy]
  have hnonneg : ∀ s, 0 ≤ witnessNonmonotoneFun s := by
    intro s
    have hpe : ∀ x y : Option (Fin 2), 0 ≤ pairEnergy x y := by
      rintro (_ | i) (_ | j) <;> simp only [pairEnergy] <;> (try split_ifs) <;> norm_num
    exact add_nonneg (hpe (s 0) (s 1)) (hpe (s 1) (s 2))
  have hnotmono : ¬Monotone witnessNonmonotoneFun := by
    intro hmono
    let s₁ : KSet (Fin 3) 2 := (KSet.single (0 : Fin 3) (0 : Fin 2)).insert 2 0
    let s₂ : KSet (Fin 3) 2 := s₁.insert 1 0
    have hnone1 : s₁ 1 = none := by
      dsimp only [s₁]
      rw [KSet.insert_apply_of_none (by decide)]
      decide
    have hle : s₁ ≤ s₂ := KSet.le_insert_of_none hnone1 0
    have hval1 : witnessNonmonotoneFun s₁ = 4 := by
      dsimp only [witnessNonmonotoneFun, s₁]
      have h0 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 2 0) 0 = some 0 := by
        rw [KSet.insert_apply_of_none (by decide)]; decide
      have h1 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 2 0) 1 = none := by
        rw [KSet.insert_apply_of_none (by decide)]; decide
      have h2 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 2 0) 2 = some 0 := by
        rw [KSet.insert_apply_of_none (by decide)]; decide
      rw [h0, h1, h2]
      norm_num [pairEnergy]
    have hval2 : witnessNonmonotoneFun s₂ = 2 := by
      dsimp only [witnessNonmonotoneFun, s₂]
      have h0 : s₁.insert 1 0 0 = some 0 := by
        rw [KSet.insert_apply_of_none hnone1]
        dsimp only [s₁]
        rw [KSet.insert_apply_of_none (by decide)]; decide
      have h1 : s₁.insert 1 0 1 = some 0 := by
        rw [KSet.insert_apply_of_none hnone1]; decide
      have h2 : s₁.insert 1 0 2 = some 0 := by
        rw [KSet.insert_apply_of_none hnone1]
        dsimp only [s₁]
        rw [KSet.insert_apply_of_none (by decide)]; decide
      rw [h0, h1, h2]
      norm_num [pairEnergy]
    have h := hmono hle
    linarith
  have hfeas : ∃ s : KSet (Fin 3) 2, IsFeasible witnessNonmonotoneFun 4 s := by
    refine ⟨(KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 1, IsFeasible.of_le ?_⟩
    dsimp only [witnessNonmonotoneFun]
    have h0 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 1) 0 = some 0 := by
      rw [KSet.insert_apply_of_none (by decide)]; decide
    have h1 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 1) 1 = some 1 := by
      rw [KSet.insert_apply_of_none (by decide)]; decide
    have h2 : ((KSet.single (0 : Fin 3) (0 : Fin 2)).insert 1 1) 2 = none := by
      rw [KSet.insert_apply_of_none (by decide)]; decide
    rw [h0, h1, h2]
    norm_num [pairEnergy]
  refine ⟨witnessNonmonotoneFun_ksubmodular, hbot, hnonneg, hnotmono, hfeas, ?_, ?_⟩
  · exact theorem2_nonmonotone (by decide : 2 ≤ 2) witnessNonmonotoneFun_ksubmodular hbot
      witnessWeight_pos (by norm_num) (by norm_num) (by norm_num) hfeas witnessStream_isStream
  · exact theorem3_nonmonotone (by decide : 2 ≤ 2) witnessNonmonotoneFun_ksubmodular hbot
      witnessWeight_pos (by norm_num) (by norm_num) (by norm_num) hfeas
      (fun v _ ↦ witnessWeight_le_six v) witnessStream_isStream

end Papers.arxiv_2312_03593
