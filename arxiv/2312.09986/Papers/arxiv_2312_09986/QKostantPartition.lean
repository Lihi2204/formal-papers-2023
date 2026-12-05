module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly J. Harry, "Computing the
   $q$-Multiplicity of the Positive Roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$ and Products of
   Fibonacci Numbers", arXiv:2312.09986 (v2), https://arxiv.org/abs/2312.09986v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09986.Nonconsecutive
public import Papers.arxiv_2312_09986.TypeARoots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $q$-Analog of Kostant's Partition Function on Positive Roots in Type $A_r$

This module evaluates the $q$-analog `\wp_q` of Kostant's partition function on positive roots
`\alpha_i + \dots + \alpha_j` of `\mathfrak{sl}_{r+1}(\mathbb{C})` (Lemma 3.4), computes the
positive root-cone height `h(\mu)` (Definition 3.3), and proves the disjoint-support factorization
of `\wp_q` across intervals of simple roots.

## Main results

* `Papers.arxiv_2312_09986.rootConeHeight_typeAPosRoot`: height
  `h(\alpha_i + \dots + \alpha_j) = j - i + 1` (Definition 3.3).
* `Papers.arxiv_2312_09986.qKostantPartition_typeAPosRoot_eq` (Lemma 3.4):
  `\wp_q(\alpha_i + \dots + \alpha_j) = q(1 + q)^{j - i}`.
* `Papers.arxiv_2312_09986.qKostantPartition_reindex_eq` (Lemma 3.4):
  `\wp_q(\alpha_1 + \dots + \alpha_s) = \wp_q(\alpha_t + \dots + \alpha_{s + t - 1}) =`
  `q(1 + q)^{s - 1}`.
* `Papers.arxiv_2312_09986.qKostantPartition_simpleRootSpan_Icc`: `\wp_q` on the sum of simple
  roots in `[a, b]`.
* `Papers.arxiv_2312_09986.qKostantPartition_simpleRootSpan_Icc_sdiff_right`: `\wp_q` on the sum
  of simple roots in `[a, b] \setminus S` for a nonconsecutive subset `S \subseteq [a, b - 1]`.

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Definition 3.3 and Lemma 3.4,
  `arXiv:2312.09986v2`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09986

open TauCeti TauCeti.DynkinType

section TypeAQKostant

variable (r : ℕ) (hr : 1 ≤ r)

/-- **Definition 3.3** applied to a positive root `\mu = \alpha_i + \dots + \alpha_j`:
its height `h(\mu)` in the positive root cone is `j - i + 1`. -/
theorem rootConeHeight_typeAPosRoot {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    rootConeHeight (typeARootSystem r hr) (typeABase r hr)
      (typeAPosRoot r hr i j hi hij hj) = j - i + 1 := by
  let c₀ : (typeABase r hr).support → ℕ := fun idx ↦
    if i ≤ (idx.1 : ℕ) + 1 ∧ (idx.1 : ℕ) + 1 ≤ j then 1 else 0
  have hc₀_span : ∑ idx : (typeABase r hr).support,
      (c₀ idx : ℚ) • (typeARootSystem r hr).root idx.1 =
      simpleRootSpan r hr fun k ↦
        if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j then (1 : ℚ) else 0 := by
    refine Finset.sum_nbij'
      (fun idx : (typeABase r hr).support ↦
        (⟨⟨(idx.1 : ℕ), ((DynkinType.A r).mem_support_rationalBase
          (DynkinType.valid_A.mpr hr)).mp idx.2⟩, trivial⟩ :
          {l : Fin r // True}).1)
      (fun k : Fin (DynkinType.A r).rank ↦
        ⟨⟨(k : ℕ), by
          have hk : (k : ℕ) < r := k.isLt
          have hmul : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
          change (k : ℕ) < r * (r + 1)
          omega⟩,
          ((DynkinType.A r).mem_support_rationalBase
            (DynkinType.valid_A.mpr hr)).mpr k.isLt⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro idx _; exact Subtype.ext (Fin.ext rfl)
    · intro k _; exact Fin.ext rfl
    · intro idx _
      dsimp only [c₀]
      congr 1
      · split_ifs <;> simp
      · congr 1
        exact Fin.ext (by
          change (idx.1 : ℕ) = (typeASimpleIndex r ⟨(idx.1 : ℕ), _⟩ : ℕ)
          rw [typeASimpleIndex_val])
  have hc₀_eq : ∑ idx : (typeABase r hr).support,
      (c₀ idx : ℚ) • (typeARootSystem r hr).root idx.1 =
      typeAPosRoot r hr i j hi hij hj := by
    rw [hc₀_span, typeAPosRoot_eq_sub_stdBasis,
      typeAStdBasisWeight_sub_eq_simpleRootSpan r hr (by omega) hj]
    congr 1
    funext k
    have hk : (k : ℕ) < r := k.isLt
    by_cases h1' : i ≤ (k : ℕ) + 1 <;>
      by_cases h2' : (k : ℕ) + 1 ≤ j <;>
      by_cases h3' : (k : ℕ) + 1 ≤ i - 1 <;>
      simp only [h1', h2', h3', and_true, and_false, ↓reduceIte] <;>
      first | (norm_num; done) | (exfalso; (try simp only [not_le] at *); omega)
  have hex : ∃ c : (typeABase r hr).support → ℕ,
      ∑ idx : (typeABase r hr).support, (c idx : ℚ) • (typeARootSystem r hr).root idx.1 =
        typeAPosRoot r hr i j hi hij hj := ⟨c₀, hc₀_eq⟩
  rw [rootConeHeight_def _ _ _ hex]
  have huniq : ∀ idx : (typeABase r hr).support, hex.choose idx = c₀ idx := by
    let g₁ : Fin (DynkinType.A r).rank → ℚ := fun k ↦
      (hex.choose ⟨⟨(k : ℕ), by
        have hk : (k : ℕ) < r := k.isLt
        have hmul : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
        change (k : ℕ) < r * (r + 1)
        omega⟩,
        ((DynkinType.A r).mem_support_rationalBase
          (DynkinType.valid_A.mpr hr)).mpr k.isLt⟩ : ℚ)
    let g₂ : Fin (DynkinType.A r).rank → ℚ := fun k ↦
      (c₀ ⟨⟨(k : ℕ), by
        have hk : (k : ℕ) < r := k.isLt
        have hmul : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
        change (k : ℕ) < r * (r + 1)
        omega⟩,
        ((DynkinType.A r).mem_support_rationalBase
          (DynkinType.valid_A.mpr hr)).mpr k.isLt⟩ : ℚ)
    have hspan_eq : simpleRootSpan r hr g₁ = simpleRootSpan r hr g₂ := by
      have h1 : simpleRootSpan r hr g₁ =
          ∑ idx : (typeABase r hr).support,
            (hex.choose idx : ℚ) • (typeARootSystem r hr).root idx.1 := by
        refine (Finset.sum_nbij'
          (fun idx : (typeABase r hr).support ↦
            (⟨(idx.1 : ℕ), ((DynkinType.A r).mem_support_rationalBase
              (DynkinType.valid_A.mpr hr)).mp idx.2⟩ : Fin r))
          (fun k : Fin (DynkinType.A r).rank ↦
            ⟨⟨(k : ℕ), by
              have hk : (k : ℕ) < r := k.isLt
              have hmul : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
              change (k : ℕ) < r * (r + 1)
              omega⟩,
              ((DynkinType.A r).mem_support_rationalBase
                (DynkinType.valid_A.mpr hr)).mpr k.isLt⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun idx _ ↦ Subtype.ext (Fin.ext rfl))
          (fun k _ ↦ Fin.ext rfl)
          (fun idx _ ↦ by
            have hidx_lt : (idx.1 : ℕ) < r :=
              ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mp idx.2
            congr 1
            exact congrArg (typeARootSystem r hr).root
              (Fin.ext (typeASimpleIndex_val (⟨(idx.1 : ℕ), hidx_lt⟩ : Fin r)).symm))).symm
      rw [h1, hex.choose_spec, ← hc₀_eq, hc₀_span]
      congr 1
      funext k
      by_cases hc : i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ j <;>
        simp [g₂, c₀, hc]; omega
    have hg := congrFun (simpleRootSpan_injective r hr hspan_eq)
    intro idx
    have hidx_lt : (idx.1 : ℕ) < r :=
      ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mp idx.2
    have hgk := hg ⟨(idx.1 : ℕ), hidx_lt⟩
    dsimp only [g₁, g₂] at hgk
    have hsub_eq : (⟨⟨(idx.1 : ℕ), by
        have hmul : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
        change (idx.1 : ℕ) < r * (r + 1)
        omega⟩,
        ((DynkinType.A r).mem_support_rationalBase
          (DynkinType.valid_A.mpr hr)).mpr hidx_lt⟩ : (typeABase r hr).support) = idx :=
      Subtype.ext (Fin.ext rfl)
    rw [hsub_eq] at hgk
    exact Nat.cast_injective hgk
  simp_rw [huniq]
  have hcard :
      (∑ idx ∈ Finset.univ.filter (fun idx : (typeABase r hr).support ↦ c₀ idx ≠ 0), c₀ idx) =
      ((Finset.Icc i j).image (fun m ↦ m - 1)).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_nbij'
      (fun idx : (typeABase r hr).support ↦ (idx.1 : ℕ))
      (fun m : ℕ ↦
        if hm : m < r then
          ⟨⟨m, by
            have hmul : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
            change m < r * (r + 1)
            omega⟩,
            ((DynkinType.A r).mem_support_rationalBase
              (DynkinType.valid_A.mpr hr)).mpr hm⟩
        else ⟨⟨0, by
          change 0 < r * (r + 1)
          exact mul_pos (by omega) (by omega)⟩,
          ((DynkinType.A r).mem_support_rationalBase
            (DynkinType.valid_A.mpr hr)).mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      dsimp only [c₀] at hidx
      split_ifs at hidx with hcond
      · rw [Finset.mem_image]
        refine ⟨(idx.1 : ℕ) + 1, Finset.mem_Icc.mpr hcond, Nat.add_sub_cancel _ 1⟩
      · exact absurd rfl hidx
    · intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨u, hu, rfl⟩
      rcases Finset.mem_Icc.mp hu with ⟨hiu, huj⟩
      have hm_lt : u - 1 < r := by omega
      simp only [hm_lt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, c₀]
      have hu_eq : u - 1 + 1 = u := by omega
      rw [hu_eq]
      simp [hiu, huj]
    · intro idx _
      have hidx_lt : (idx.1 : ℕ) < r :=
        ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mp idx.2
      simp only [hidx_lt, ↓reduceDIte]
    · intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨u, hu, rfl⟩
      rcases Finset.mem_Icc.mp hu with ⟨hiu, huj⟩
      have hm_lt : u - 1 < r := by omega
      simp only [hm_lt, ↓reduceDIte]
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      dsimp only [c₀] at hidx
      split_ifs at hidx with hcond
      · simp [c₀, hcond]; omega
      · exact absurd rfl hidx
  rw [← Finset.sum_filter_ne_zero, hcard,
    Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      omega),
    Nat.card_Icc]
  omega

/-- Lower simple-root endpoint `1 ≤ lo ≤ r` of a positive root index `α`. -/
def posRootLo (α : Fin (DynkinType.A r).numRoots) : ℕ :=
  (((typeAIndexEquiv r).symm α).1.1 : ℕ) + 1

/-- Equation lemma unfolding `posRootLo`. -/
theorem posRootLo_def (α : Fin (DynkinType.A r).numRoots) :
    posRootLo r α = (((typeAIndexEquiv r).symm α).1.1 : ℕ) + 1 :=
  rfl

/-- Upper simple-root endpoint `1 ≤ hi ≤ r` of a positive root index `α`. -/
def posRootHi (α : Fin (DynkinType.A r).numRoots) : ℕ :=
  (((typeAIndexEquiv r).symm α).1.2.1 : ℕ)

/-- Equation lemma unfolding `posRootHi`. -/
theorem posRootHi_def (α : Fin (DynkinType.A r).numRoots) :
    posRootHi r α = (((typeAIndexEquiv r).symm α).1.2.1 : ℕ) :=
  rfl

/-- `posRootLo` of `typeAPosRootIdx r i j` is `i`. -/
theorem posRootLo_typeAPosRootIdx {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    posRootLo r (typeAPosRootIdx r i j hi hij hj) = i := by
  have hidx : typeAPosRootIdx r i j hi hij hj =
      typeAIndexEquiv r ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), by simp [Fin.ext_iff]; omega⟩ := by
    ext; rfl
  simp only [posRootLo, hidx, Equiv.symm_apply_apply]
  omega

/-- `posRootHi` of `typeAPosRootIdx r i j` is `j`. -/
theorem posRootHi_typeAPosRootIdx {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    posRootHi r (typeAPosRootIdx r i j hi hij hj) = j := by
  have hidx : typeAPosRootIdx r i j hi hij hj =
      typeAIndexEquiv r ⟨(⟨i - 1, by omega⟩, ⟨j, by omega⟩), by simp [Fin.ext_iff]; omega⟩ := by
    ext; rfl
  simp only [posRootHi, hidx, Equiv.symm_apply_apply]

/-- Every positive root index `α ∈ posRootsFinset` satisfies `1 ≤ lo ≤ hi ≤ r` and equals
`typeAPosRootIdx r lo hi`. -/
theorem posRoot_bounds {α : Fin (DynkinType.A r).numRoots}
    (hα : α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr)) :
    1 ≤ posRootLo r α ∧ posRootLo r α ≤ posRootHi r α ∧ posRootHi r α ≤ r ∧
      α = typeAPosRootIdx r (posRootLo r α) (posRootHi r α)
        (by
          obtain ⟨⟨⟨i, j⟩, hi, hij, hj⟩, rfl, _⟩ := existsUnique_posRootIdx r hr hα
          rw [posRootLo_typeAPosRootIdx]
          exact hi)
        (by
          obtain ⟨⟨⟨i, j⟩, hi, hij, hj⟩, rfl, _⟩ := existsUnique_posRootIdx r hr hα
          rw [posRootLo_typeAPosRootIdx, posRootHi_typeAPosRootIdx]
          exact hij)
        (by
          obtain ⟨⟨⟨i, j⟩, hi, hij, hj⟩, rfl, _⟩ := existsUnique_posRootIdx r hr hα
          rw [posRootHi_typeAPosRootIdx]
          exact hj) := by
  obtain ⟨⟨⟨i, j⟩, hi, hij, hj⟩, rfl, _⟩ := existsUnique_posRootIdx r hr hα
  have hlo : posRootLo r (typeAPosRootIdx r i j hi hij hj) = i :=
    posRootLo_typeAPosRootIdx r hi hij hj
  have hhi : posRootHi r (typeAPosRootIdx r i j hi hij hj) = j :=
    posRootHi_typeAPosRootIdx r hi hij hj
  simp only [hlo, hhi]
  exact ⟨hi, hij, hj, trivial⟩

private lemma root_eq_simpleRootSpan_indicator
    {α : Fin (DynkinType.A r).numRoots}
    (hα : α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr)) :
    (typeARootSystem r hr).root α =
      simpleRootSpan r hr fun k ↦
        if posRootLo r α ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α then (1 : ℚ) else 0 := by
  obtain ⟨h1, h2, h3, heq⟩ := posRoot_bounds r hr hα
  conv_lhs => rw [heq]
  change typeAPosRoot r hr (posRootLo r α) (posRootHi r α) h1 h2 h3 = _
  rw [typeAPosRoot_eq_sub_stdBasis,
    typeAStdBasisWeight_sub_eq_simpleRootSpan r hr (by omega) h3]
  congr 1
  funext k
  have hk : (k : ℕ) < r := k.isLt
  by_cases h1' : (k : ℕ) + 1 ≤ posRootHi r α <;>
    by_cases h2' : (k : ℕ) + 1 ≤ posRootLo r α - 1 <;>
    by_cases h3' : posRootLo r α ≤ (k : ℕ) + 1 <;>
    simp only [h1', h2', h3', and_true, and_false, ↓reduceIte] <;>
    first | (norm_num; done) | (exfalso; (try simp only [not_le] at *); omega)

/-- `IsKostantPartition` for `simpleRootSpan r hr (fun k ↦ (c k : ℚ))` is equivalent to support
in `posRoots` together with matching the simple-root multiplicities at every coordinate `k`. -/
theorem isKostantPartition_simpleRootSpan_iff
    (c : Fin (DynkinType.A r).rank → ℕ)
    (p : Fin (DynkinType.A r).numRoots → ℕ) :
    IsKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (simpleRootSpan r hr fun k ↦ (c k : ℚ)) p ↔
      Function.support p ⊆ posRoots (typeARootSystem r hr) (typeABase r hr) ∧
      ∀ k : Fin (DynkinType.A r).rank,
        (∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
          if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
            p α.1 else 0) = c k := by
  rw [TauCeti.isKostantPartition_iff]
  refine and_congr Iff.rfl ?_
  rw [← Finset.sum_coe_sort (posRootsFinset (typeARootSystem r hr) (typeABase r hr))
    (fun i ↦ p i • (typeARootSystem r hr).root i)]
  have hroot_span : ∀ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
      p α.1 • (typeARootSystem r hr).root α.1 =
        simpleRootSpan r hr fun k ↦
          if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
            (p α.1 : ℚ)
          else 0 := by
    intro α
    rw [← Nat.cast_smul_eq_nsmul ℚ (p α.1), root_eq_simpleRootSpan_indicator r hr α.2,
      ← simpleRootSpan_smul]
    congr 1
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hroot_span]
  have hsum_span : ∀ (s : Finset (posRootsFinset (typeARootSystem r hr) (typeABase r hr)))
      (g : posRootsFinset (typeARootSystem r hr) (typeABase r hr) → TypeAWeightSpace r),
      ∑ x ∈ s, simpleRootSpan r hr (g x) = simpleRootSpan r hr (∑ x ∈ s, g x) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      funext k
      rw [simpleRootSpan_def, Finset.sum_apply, Pi.zero_apply]
      exact (Finset.sum_eq_zero fun _ _ ↦ by rw [Pi.zero_apply, zero_smul, Pi.zero_apply]).symm
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← simpleRootSpan_add, Finset.sum_insert ha]
  rw [hsum_span]
  constructor
  · intro heq k
    have hk := congrFun (simpleRootSpan_injective r hr heq) k
    simp only [Finset.sum_apply] at hk
    have hk' : ((∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
        if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
          p α.1 else 0 : ℕ) : ℚ) =
        (c k : ℚ) := by
      push_cast
      exact hk
    exact Nat.cast_injective hk'
  · intro hall
    congr 1
    funext k
    simp only [Finset.sum_apply]
    have hk : ((∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
        if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
          p α.1 else 0 : ℕ) : ℚ) =
        (c k : ℚ) := congrArg Nat.cast (hall k)
    push_cast at hk
    exact hk

/-- When `c₁` vanishes for `(k : ℕ) + 1 > m` and `c₂` vanishes for `(k : ℕ) + 1 ≤ m + 1`,
`\wp_q` factors multiplicatively across `simpleRootSpan (c₁ + c₂)`. -/
theorem qKostantPartition_simpleRootSpan_add_of_sep
    (m : ℕ) (c₁ c₂ : Fin (DynkinType.A r).rank → ℕ)
    (hc₁ : ∀ k : Fin (DynkinType.A r).rank, m < (k : ℕ) + 1 → c₁ k = 0)
    (hc₂ : ∀ k : Fin (DynkinType.A r).rank, (k : ℕ) + 1 ≤ m + 1 → c₂ k = 0) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (simpleRootSpan r hr fun k ↦ ((c₁ k + c₂ k : ℕ) : ℚ)) =
      qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (simpleRootSpan r hr fun k ↦ (c₁ k : ℚ)) *
      qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (simpleRootSpan r hr fun k ↦ (c₂ k : ℚ)) := by
  have hadd_vec : simpleRootSpan r hr (fun k ↦ ((c₁ k + c₂ k : ℕ) : ℚ)) =
      simpleRootSpan r hr (fun k ↦ (c₁ k : ℚ)) +
        simpleRootSpan r hr (fun k ↦ (c₂ k : ℚ)) := by
    rw [← simpleRootSpan_add]
    congr 1
    funext k
    push_cast
    rfl
  rw [hadd_vec]
  let J₁ : Finset (Fin (DynkinType.A r).numRoots) :=
    (typeABase r hr).support.filter fun α ↦ (α : ℕ) + 1 ≤ m
  let J₂ : Finset (Fin (DynkinType.A r).numRoots) :=
    (typeABase r hr).support.filter fun α ↦ m + 2 ≤ (α : ℕ) + 1
  have hJ₁ : J₁ ⊆ (typeABase r hr).support := Finset.filter_subset _ _
  have hJ₂ : J₂ ⊆ (typeABase r hr).support := Finset.filter_subset _ _
  have hdisj : Disjoint J₁ J₂ := Finset.disjoint_left.mpr fun α hα₁ hα₂ ↦ by
    have h1 := (Finset.mem_filter.mp hα₁).2
    have h2 := (Finset.mem_filter.mp hα₂).2
    omega
  have hsimple_val : ∀ k : Fin (DynkinType.A r).rank,
      (typeASimpleIndex r k : ℕ) = (k : ℕ) := fun k ↦ by
    change (typeASimpleIndex r (⟨(k : ℕ), k.isLt⟩ : Fin r) : ℕ) = (k : ℕ)
    rw [typeASimpleIndex_val]
  have hspan_nat : ∀ (c : Fin (DynkinType.A r).rank → ℕ)
      (J : Finset (Fin (DynkinType.A r).numRoots)),
      J ⊆ (typeABase r hr).support →
      (∀ k : Fin (DynkinType.A r).rank, c k ≠ 0 → typeASimpleIndex r k ∈ J) →
      simpleRootSpan r hr (fun k ↦ (c k : ℚ)) =
        ∑ α ∈ J, (if h : (α : ℕ) < (DynkinType.A r).rank then c ⟨(α : ℕ), h⟩ else 0) •
          (typeARootSystem r hr).root α := by
    intro c J hJ hcJ
    have hsupp : simpleRootSpan r hr (fun k ↦ (c k : ℚ)) =
        ∑ α ∈ (typeABase r hr).support,
          (if h : (α : ℕ) < (DynkinType.A r).rank then c ⟨(α : ℕ), h⟩ else 0) •
            (typeARootSystem r hr).root α := by
      rw [simpleRootSpan_def]
      refine Finset.sum_nbij'
        (fun k : Fin (DynkinType.A r).rank ↦ typeASimpleIndex r k)
        (fun α : Fin (DynkinType.A r).numRoots ↦
          if h : (α : ℕ) < (DynkinType.A r).rank then ⟨(α : ℕ), h⟩
          else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro k _
        exact ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr
          (by rw [hsimple_val]; exact k.isLt)
      · intro _ _
        exact Finset.mem_univ _
      · intro k _
        have hlt : (typeASimpleIndex r k : ℕ) < (DynkinType.A r).rank := by
          rw [hsimple_val]; exact k.isLt
        simp only [hlt, ↓reduceDIte]
        exact Fin.ext (hsimple_val k)
      · intro α hα
        have hlt := ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mp hα
        simp only [hlt, ↓reduceDIte]
        exact Fin.ext (hsimple_val _)
      · intro k _
        have hlt : (typeASimpleIndex r k : ℕ) < (DynkinType.A r).rank := by
          rw [hsimple_val]; exact k.isLt
        rw [Nat.cast_smul_eq_nsmul]
        refine congrArg (fun n ↦ n • (typeARootSystem r hr).root (typeASimpleIndex r k)) ?_
        simp only [hlt, ↓reduceDIte]
        exact congrArg c (Fin.ext (hsimple_val k)).symm
    rw [hsupp]
    refine (Finset.sum_subset hJ fun α hα hnot ↦ ?_).symm
    have hlt := ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mp hα
    have hc0 : c ⟨(α : ℕ), hlt⟩ = 0 := by
      by_contra hne
      have hmem := hcJ ⟨(α : ℕ), hlt⟩ hne
      have hα_eq : typeASimpleIndex r ⟨(α : ℕ), hlt⟩ = α := Fin.ext (hsimple_val _)
      exact hnot (hα_eq ▸ hmem)
    simp only [hlt, ↓reduceDIte, hc0, zero_smul]
  have hnoStraddle :
      ∀ α ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr),
      ∀ f : (typeABase r hr).support → ℕ,
        (typeARootSystem r hr).root α =
          ∑ k : (typeABase r hr).support, f k • (typeARootSystem r hr).root k.1 →
        (∀ k : (typeABase r hr).support, f k ≠ 0 →
          (k : Fin (DynkinType.A r).numRoots) ∈ (J₁ ∪ J₂ : Finset _)) →
        (∀ k : (typeABase r hr).support, f k ≠ 0 →
          (k : Fin (DynkinType.A r).numRoots) ∈ J₁) ∨
        (∀ k : (typeABase r hr).support, f k ≠ 0 →
          (k : Fin (DynkinType.A r).numRoots) ∈ J₂) := by
    intro α hα f hf hfJ
    have hhi_r := (posRoot_bounds r hr hα).2.2.1
    let g_ind : (typeABase r hr).support → ℕ := fun k ↦
      if posRootLo r α ≤ (k.1 : ℕ) + 1 ∧ (k.1 : ℕ) + 1 ≤ posRootHi r α then 1 else 0
    have hg : (typeARootSystem r hr).root α =
        ∑ k : (typeABase r hr).support, g_ind k • (typeARootSystem r hr).root k.1 := by
      rw [root_eq_simpleRootSpan_indicator r hr hα, simpleRootSpan_def]
      refine Finset.sum_nbij'
        (fun k : Fin (DynkinType.A r).rank ↦
          ⟨typeASimpleIndex r k,
            ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr
              (by rw [hsimple_val]; exact k.isLt)⟩)
        (fun k : (typeABase r hr).support ↦
          ⟨(k.1 : ℕ),
            ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mp k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun k _ ↦ Fin.ext (hsimple_val k))
        (fun k _ ↦ Subtype.ext (Fin.ext (hsimple_val _)))
        (fun k _ ↦ by
          dsimp only [g_ind]
          rw [hsimple_val]
          split_ifs
          · simp only [one_smul]
          · simp only [zero_smul])
    have hf_eq : ∀ k : (typeABase r hr).support, f k = g_ind k := by
      have hzero : ∑ k : (typeABase r hr).support,
          ((f k : ℚ) - (g_ind k : ℚ)) • (typeARootSystem r hr).root k.1 = 0 := by
        simp_rw [sub_smul, Nat.cast_smul_eq_nsmul, Finset.sum_sub_distrib, sub_eq_zero]
        exact hf.symm.trans hg
      intro k
      have hk := Fintype.linearIndependent_iff.mp (typeABase r hr).linearIndepOn_root
        (fun m ↦ (f m : ℚ) - (g_ind m : ℚ)) hzero k
      exact Nat.cast_injective (sub_eq_zero.mp hk)
    by_cases hhi : posRootHi r α ≤ m
    · left
      intro k hk
      have hg1 : g_ind k ≠ 0 := hf_eq k ▸ hk
      dsimp only [g_ind] at hg1
      split_ifs at hg1 with hcond
      · have hle : (k.1 : ℕ) + 1 ≤ m := by omega
        exact Finset.mem_filter.mpr ⟨k.2, hle⟩
      · exact absurd rfl hg1
    · by_cases hlo : posRootLo r α ≤ m + 1
      · exfalso
        have hm_lt : m < r := by omega
        have hmul : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
        let k_mid_idx : Fin (DynkinType.A r).numRoots :=
          ⟨m, by change m < r * (r + 1); omega⟩
        have hk_mid_supp : k_mid_idx ∈ (typeABase r hr).support :=
          ((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr hm_lt
        let k_mid : (typeABase r hr).support := ⟨k_mid_idx, hk_mid_supp⟩
        have hval : ((k_mid : Fin (DynkinType.A r).numRoots) : ℕ) = m := rfl
        have hg_mid : g_ind k_mid = 1 := by
          dsimp only [g_ind]
          rw [hval]
          simp only [hlo, show m + 1 ≤ posRootHi r α by omega, and_self, ↓reduceIte]
        have hf_mid : f k_mid ≠ 0 := by rw [hf_eq, hg_mid]; exact Nat.one_ne_zero
        have hmem := hfJ k_mid hf_mid
        simp only [J₁, J₂, Finset.mem_union, Finset.mem_filter, hval] at hmem
        rcases hmem with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
      · right
        intro k hk
        have hg1 : g_ind k ≠ 0 := hf_eq k ▸ hk
        dsimp only [g_ind] at hg1
        split_ifs at hg1 with hcond
        · have hge : m + 2 ≤ (k.1 : ℕ) + 1 := by omega
          exact Finset.mem_filter.mpr ⟨k.2, hge⟩
        · exact absurd rfl hg1
  let a₁ : Fin (DynkinType.A r).numRoots → ℕ := fun α ↦
    if h : (α : ℕ) < (DynkinType.A r).rank then c₁ ⟨(α : ℕ), h⟩ else 0
  let a₂ : Fin (DynkinType.A r).numRoots → ℕ := fun α ↦
    if h : (α : ℕ) < (DynkinType.A r).rank then c₂ ⟨(α : ℕ), h⟩ else 0
  have hν₁ : simpleRootSpan r hr (fun k ↦ (c₁ k : ℚ)) =
      ∑ α ∈ J₁, a₁ α • (typeARootSystem r hr).root α :=
    hspan_nat c₁ J₁ hJ₁ fun k hk ↦ Finset.mem_filter.mpr
      ⟨((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr
        (by rw [hsimple_val]; exact k.isLt),
       by
         rw [hsimple_val]
         by_contra hlt
         exact hk (hc₁ k (by omega))⟩
  have hν₂ : simpleRootSpan r hr (fun k ↦ (c₂ k : ℚ)) =
      ∑ α ∈ J₂, a₂ α • (typeARootSystem r hr).root α :=
    hspan_nat c₂ J₂ hJ₂ fun k hk ↦ Finset.mem_filter.mpr
      ⟨((DynkinType.A r).mem_support_rationalBase (DynkinType.valid_A.mpr hr)).mpr
        (by rw [hsimple_val]; exact k.isLt),
       by
         rw [hsimple_val]
         by_contra hlt
         exact hk (hc₂ k (by omega))⟩
  exact RootPairing.kostantQPartition_add_of_nonStraddling
    (typeARootSystem r hr) (typeABase r hr) hJ₁ hJ₂ hdisj hnoStraddle hν₁ hν₂

/-- **Lemma 3.4**:
For `1 \le i \le j \le r`, the $q$-analog of Kostant's partition function on the positive root
`\gamma = \alpha_i + \alpha_{i+1} + \dots + \alpha_j` equals `q (1 + q)^{j - i}`. -/
theorem qKostantPartition_typeAPosRoot_eq {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
      (typeAPosRoot r hr i j hi hij hj) =
      Polynomial.X * (1 + Polynomial.X) ^ (j - i) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    have hspan_ij : typeAPosRoot r hr i (i + d) hi (by omega) hj =
        simpleRootSpan r hr fun k ↦
          if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + d then (1 : ℚ) else 0 := by
      rw [typeAPosRoot_eq_sub_stdBasis,
        typeAStdBasisWeight_sub_eq_simpleRootSpan r hr (by omega) hj]
      congr 1
      funext k
      have hk : (k : ℕ) < r := k.isLt
      split_ifs <;> norm_num at * <;> omega
    let c₀ : Fin (DynkinType.A r).rank → ℕ := fun k ↦
      if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + d then 1 else 0
    have hc₀_eq : (fun k : Fin (DynkinType.A r).rank ↦ (c₀ k : ℚ)) =
        (fun k : Fin (DynkinType.A r).rank ↦
          if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + d then (1 : ℚ) else 0) := by
      funext k; simp [c₀]
    rw [hspan_ij, ← hc₀_eq, Nat.add_sub_cancel_left]
    let μ₀ : TypeAWeightSpace r := simpleRootSpan r hr fun k ↦ (c₀ k : ℚ)
    let _ : Fintype {p : Fin (DynkinType.A r).numRoots → ℕ //
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ₀ p} :=
      Fintype.ofFinite _
    let P_all : Finset {p : Fin (DynkinType.A r).numRoots → ℕ //
        IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ₀ p} :=
      Finset.univ
    change RootPairing.kostantQPartition (typeARootSystem r hr) (typeABase r hr) μ₀ = _
    rw [RootPairing.kostantQPartition_eq_sum]
    have h_unique_top :
        ∀ p : {p : Fin (DynkinType.A r).numRoots → ℕ //
          IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ₀ p},
        ∃! u ∈ Finset.Icc i (i + d),
          ∀ (v : ℕ) (hv : v ∈ Finset.Icc i (i + d)),
            p.1 (typeAPosRootIdx r v (i + d)
              (by have := Finset.mem_Icc.mp hv; omega) (Finset.mem_Icc.mp hv).2 hj) =
              if v = u then 1 else 0 := by
      intro p
      have hp := (isKostantPartition_simpleRootSpan_iff r hr c₀ p.1).mp p.2
      let k_top : Fin (DynkinType.A r).rank := ⟨i + d - 1, by
        change i + d - 1 < r; omega⟩
      have hktop_val : (k_top : ℕ) + 1 = i + d := by
        change i + d - 1 + 1 = i + d; omega
      have hsum_top := hp.2 k_top
      have hck_top : c₀ k_top = 1 := by
        simp only [c₀, hktop_val, hij, le_rfl, and_self, ↓reduceIte]
      rw [hck_top] at hsum_top
      have hex_star :
          ∃ α_star ∈
            (Finset.univ : Finset (posRootsFinset (typeARootSystem r hr) (typeABase r hr))),
            (if posRootLo r α_star.1 ≤ (k_top : ℕ) + 1 ∧
                (k_top : ℕ) + 1 ≤ posRootHi r α_star.1 then
              p.1 α_star.1 else 0) ≠ 0 := by
        by_contra hall
        push Not at hall
        rw [Finset.sum_eq_zero hall] at hsum_top
        exact zero_ne_one hsum_top
      obtain ⟨α_star, _, hα_star_ne⟩ := hex_star
      have hcond_star :
          posRootLo r α_star.1 ≤ (k_top : ℕ) + 1 ∧ (k_top : ℕ) + 1 ≤ posRootHi r α_star.1 := by
        by_contra hnot
        simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hα_star_ne
      let f_top : posRootsFinset (typeARootSystem r hr) (typeABase r hr) → ℕ := fun α ↦
        if posRootLo r α.1 ≤ (k_top : ℕ) + 1 ∧ (k_top : ℕ) + 1 ≤ posRootHi r α.1 then
          p.1 α.1 else 0
      have hα_star_other :
          ∀ β ∈ (Finset.univ : Finset (posRootsFinset (typeARootSystem r hr) (typeABase r hr))),
          β ≠ α_star → f_top β = 0 := by
        intro β _ hne_β
        have h2 := Finset.add_sum_erase Finset.univ f_top (Finset.mem_univ α_star)
        have h3 := Finset.add_sum_erase (Finset.univ.erase α_star) f_top
          (Finset.mem_erase.mpr ⟨hne_β, Finset.mem_univ β⟩)
        change ∑ α ∈ Finset.univ, f_top α = 1 at hsum_top
        have hf_star : f_top α_star = p.1 α_star.1 := by
          dsimp only [f_top]
          simp only [hcond_star, and_self, ↓reduceIte]
        have hp_pos : 1 ≤ p.1 α_star.1 := by
          have hne_p : p.1 α_star.1 ≠ 0 := by
            intro hp0
            apply hα_star_ne
            simp only [hcond_star, and_self, ↓reduceIte, hp0]
          omega
        linarith [Nat.zero_le (∑ x ∈ (Finset.univ.erase α_star).erase β, f_top x)]
      have hα_star_eq : p.1 α_star.1 = 1 := by
        have h2 := Finset.add_sum_erase Finset.univ f_top (Finset.mem_univ α_star)
        have hsum_zero : ∑ β ∈ Finset.univ.erase α_star, f_top β = 0 :=
          Finset.sum_eq_zero fun β hβ ↦
            hα_star_other β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ)
        change ∑ α ∈ Finset.univ, f_top α = 1 at hsum_top
        have hf_star : f_top α_star = p.1 α_star.1 := by
          dsimp only [f_top]
          simp only [hcond_star, and_self, ↓reduceIte]
        have hp_pos : 1 ≤ p.1 α_star.1 := by
          have hne_p : p.1 α_star.1 ≠ 0 := by
            intro hp0
            apply hα_star_ne
            simp only [hcond_star, and_self, ↓reduceIte, hp0]
          omega
        linarith
      obtain ⟨⟨⟨u, v⟩, hu, huv, hv⟩, hα_star_v, _⟩ := existsUnique_posRootIdx r hr α_star.2
      dsimp only at hu huv hv hα_star_v
      have hlo_star : posRootLo r α_star.1 = u := by
        rw [← hα_star_v]; exact posRootLo_typeAPosRootIdx r hu huv hv
      have hhi_star : posRootHi r α_star.1 = v := by
        rw [← hα_star_v]; exact posRootHi_typeAPosRootIdx r hu huv hv
      rw [hlo_star, hhi_star, hktop_val] at hcond_star
      have hv_le : v ≤ i + d := by
        by_contra hgt_v
        let k_v : Fin (DynkinType.A r).rank := ⟨i + d, by change i + d < r; omega⟩
        have hkv_val : (k_v : ℕ) + 1 = i + d + 1 := rfl
        have hsum_v := hp.2 k_v
        have hck_v : c₀ k_v = 0 := by
          simp only [c₀, hkv_val]
          split_ifs <;> omega
        rw [hck_v, Finset.sum_eq_zero_iff] at hsum_v
        have hterm := hsum_v α_star (Finset.mem_univ α_star)
        simp only [hlo_star, hhi_star, hkv_val] at hterm
        split_ifs at hterm with hcov
        · omega
        · exact absurd ⟨by omega, by omega⟩ hcov
      have hv_eq : v = i + d := by omega
      subst hv_eq
      have hu_ge : i ≤ u := by
        by_contra hlt_i
        let k_u : Fin (DynkinType.A r).rank := ⟨u - 1, by change u - 1 < r; omega⟩
        have hku_val : (k_u : ℕ) + 1 = u := by change u - 1 + 1 = u; omega
        have hsum_u := hp.2 k_u
        have hck_u : c₀ k_u = 0 := by
          simp only [c₀, hku_val]
          split_ifs <;> omega
        rw [hck_u, Finset.sum_eq_zero_iff] at hsum_u
        have hterm := hsum_u α_star (Finset.mem_univ α_star)
        simp only [hlo_star, hhi_star, hku_val, le_rfl, huv, and_self, ↓reduceIte] at hterm
        omega
      refine ⟨u, ⟨Finset.mem_Icc.mpr ⟨hu_ge, huv⟩, ?_⟩, ?_⟩
      · intro w hw
        have hw' := Finset.mem_Icc.mp hw
        split_ifs with hwu
        · subst hwu
          rw [hα_star_v, hα_star_eq]
        · let β : posRootsFinset (typeARootSystem r hr) (typeABase r hr) :=
            ⟨typeAPosRootIdx r w (i + d) (by omega) hw'.2 hj,
              typeAPosRootIdx_mem_posRootsFinset r hr (by omega) hw'.2 hj⟩
          have hne_β : β ≠ α_star := fun h ↦ by
            have h1 := congrArg (fun x : posRootsFinset (typeARootSystem r hr) (typeABase r hr) ↦
              posRootLo r x.1) h
            have hlo_β : posRootLo r β.1 = w :=
              posRootLo_typeAPosRootIdx r (by omega) hw'.2 hj
            rw [hlo_β, hlo_star] at h1
            exact hwu h1
          have hterm := hα_star_other β (Finset.mem_univ β) hne_β
          have hlo_β : posRootLo r β.1 = w :=
            posRootLo_typeAPosRootIdx r (by omega) hw'.2 hj
          have hhi_β : posRootHi r β.1 = i + d :=
            posRootHi_typeAPosRootIdx r (by omega) hw'.2 hj
          dsimp only [f_top] at hterm
          simp only [hlo_β, hhi_β, hktop_val, hw'.2, le_rfl, and_self, ↓reduceIte] at hterm
          exact hterm
      · rintro u' ⟨hu', hall'⟩
        have h1 := hall' u (Finset.mem_Icc.mpr ⟨hu_ge, huv⟩)
        split_ifs at h1 with huu'
        · exact huu'.symm
        · rw [hα_star_v, hα_star_eq] at h1
          omega
    -- Partition `P_all` by the unique `u ∈ Icc i (i + d)` whose root `[u, i + d]` appears
    let topRoot : ℕ → posRootsFinset (typeARootSystem r hr) (typeABase r hr) := fun u ↦
      if h : i ≤ u ∧ u ≤ i + d then
        ⟨typeAPosRootIdx r u (i + d) (by omega) h.2 hj,
          typeAPosRootIdx_mem_posRootsFinset r hr (by omega) h.2 hj⟩
      else
        ⟨typeAPosRootIdx r i (i + d) hi hij hj,
          typeAPosRootIdx_mem_posRootsFinset r hr hi hij hj⟩
    have hpart :
        (∑ p ∈ P_all,
          Polynomial.X ^
            RootPairing.kostantPartitionPartCount (typeARootSystem r hr) (typeABase r hr) p.1) =
        Polynomial.X + ∑ m ∈ (Finset.range d).attach,
          Polynomial.X * qKostantPartition (typeARootSystem r hr) (typeABase r hr)
            (typeAPosRoot r hr i (i + m.1) hi (by omega)
              (by have := Finset.mem_range.mp m.2; omega)) := by
      have hfib :
          (∑ p ∈ P_all,
            (Polynomial.X : Polynomial ℤ) ^
              RootPairing.kostantPartitionPartCount
                (typeARootSystem r hr) (typeABase r hr) p.1) =
          ∑ u ∈ Finset.Icc i (i + d),
            ∑ p ∈ P_all.filter (fun p ↦ p.1 (topRoot u).1 = 1),
              (Polynomial.X : Polynomial ℤ) ^
                RootPairing.kostantPartitionPartCount
                  (typeARootSystem r hr) (typeABase r hr) p.1 := by
        let g : {p : Fin (DynkinType.A r).numRoots → ℕ //
            IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ₀ p} → ℕ :=
          fun p ↦ (h_unique_top p).choose
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := P_all) (t := Finset.Icc i (i + d)) (g := g)
          (fun p _ ↦ (h_unique_top p).choose_spec.1.1)]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu' := Finset.mem_Icc.mp hu
        have htop_u : topRoot u =
            ⟨typeAPosRootIdx r u (i + d) (by omega) hu'.2 hj,
              typeAPosRootIdx_mem_posRootsFinset r hr (by omega) hu'.2 hj⟩ := by
          dsimp only [topRoot]; exact dite_eq_left hu'
        refine Finset.sum_congr (Finset.ext fun p ↦ ?_) (fun _ _ ↦ rfl)
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hp, hch⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hp1⟩ ↦ ⟨hp, ?_⟩⟩
        · have h := (h_unique_top p).choose_spec.1.2 u hu
          change (h_unique_top p).choose = u at hch
          rw [hch] at h
          rw [congrArg Subtype.val htop_u]
          simpa using h
        · refine ((h_unique_top p).choose_spec.2 u ⟨hu, fun v hv ↦ ?_⟩).symm
          split_ifs with hvu
          · subst hvu; rw [congrArg Subtype.val htop_u] at hp1; exact hp1
          · by_contra hne
            have h0 := (h_unique_top p).choose_spec.1.2 v hv
            split_ifs at h0 with hvch
            · subst hvch
              have h1 := (h_unique_top p).choose_spec.1.2 u hu
              rw [congrArg Subtype.val htop_u] at hp1
              rw [hp1] at h1
              split_ifs at h1 with huv'
              exact hvu huv'.symm
            · exact hne h0
      rw [hfib]
      have hIcc_split :
          Finset.Icc i (i + d) = insert i ((Finset.range d).image fun m ↦ i + m + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hix, hxd⟩
          by_cases hxi : x = i
          · exact Or.inl hxi
          · right
            refine ⟨x - i - 1, by omega, by omega⟩
        · rintro (rfl | ⟨m, hm, rfl⟩) <;> omega
      have hnot_i : i ∉ (Finset.range d).image (fun m ↦ i + m + 1) := by
        simp only [Finset.mem_image, Finset.mem_range]
        rintro ⟨m, _, h⟩; omega
      rw [hIcc_split, Finset.sum_insert hnot_i,
        Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega),
        ← Finset.sum_attach (Finset.range d) (fun m ↦
          ∑ p ∈ P_all.filter (fun p ↦ p.1 (topRoot (i + m + 1)).1 = 1),
            Polynomial.X ^
              RootPairing.kostantPartitionPartCount
                (typeARootSystem r hr) (typeABase r hr) p.1)]
      congr 1
      · -- `u = i`: unique partition is `Pi.single α_full.1 1`
        let α_full : posRootsFinset (typeARootSystem r hr) (typeABase r hr) :=
          ⟨typeAPosRootIdx r i (i + d) hi (by omega) hj,
            typeAPosRootIdx_mem_posRootsFinset r hr hi (by omega) hj⟩
        have htop_i : topRoot i = α_full := by
          dsimp only [topRoot, α_full]
          exact dite_eq_left ⟨le_rfl, hij⟩
        rw [htop_i]
        have hlo_full : posRootLo r α_full.1 = i :=
          posRootLo_typeAPosRootIdx r hi (by omega) hj
        have hhi_full : posRootHi r α_full.1 = i + d :=
          posRootHi_typeAPosRootIdx r hi (by omega) hj
        have hp_full_is : IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ₀
            (Pi.single α_full.1 1) := by
          rw [isKostantPartition_simpleRootSpan_iff]
          constructor
          · intro β hβ
            rw [Function.mem_support] at hβ
            by_cases hβα : β = α_full.1
            · rw [hβα]
              exact (mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) _).mp α_full.2
            · exfalso
              exact hβ (Pi.single_eq_of_ne hβα 1)
          · intro k
            rw [Finset.sum_eq_single α_full]
            · simp only [Pi.single_eq_same, hlo_full, hhi_full, c₀]
            · intro β _ hne
              have hne' : β.1 ≠ α_full.1 := fun h ↦ hne (Subtype.ext h)
              rw [Pi.single_eq_of_ne hne']
              simp
            · intro hnot
              exact absurd (Finset.mem_univ α_full) hnot
        let p_full : {p : Fin (DynkinType.A r).numRoots → ℕ //
            IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ₀ p} :=
          ⟨Pi.single α_full.1 1, hp_full_is⟩
        have hsing : P_all.filter (fun p ↦ p.1 α_full.1 = 1) = {p_full} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton, P_all, Finset.mem_univ, true_and]
          constructor
          · intro hp1
            apply Subtype.ext
            ext β
            dsimp only [p_full]
            by_cases hβα : β = α_full.1
            · rw [hβα, hp1, Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne hβα]
              have hp_is := (isKostantPartition_simpleRootSpan_iff r hr c₀ p.1).mp p.2
              by_cases hβ_pos : β ∈ posRootsFinset (typeARootSystem r hr) (typeABase r hr)
              · let β' : posRootsFinset (typeARootSystem r hr) (typeABase r hr) := ⟨β, hβ_pos⟩
                have hβα' : β' ≠ α_full := fun h ↦ hβα (congrArg Subtype.val h)
                obtain ⟨h1, h2, h3, _⟩ := posRoot_bounds r hr hβ_pos
                let k_β : Fin (DynkinType.A r).rank := ⟨posRootLo r β - 1, by
                  change posRootLo r β - 1 < r; omega⟩
                have hkβ_val : (k_β : ℕ) + 1 = posRootLo r β := by
                  change posRootLo r β - 1 + 1 = posRootLo r β; omega
                have hsum_β := hp_is.2 k_β
                by_cases hcond_full : i ≤ posRootLo r β ∧ posRootLo r β ≤ i + d
                · have hck : c₀ k_β = 1 := by
                    simp only [c₀, hkβ_val, hcond_full, and_self, ↓reduceIte]
                  rw [hck] at hsum_β
                  have hfull_cond : posRootLo r α_full.1 ≤ (k_β : ℕ) + 1 ∧
                      (k_β : ℕ) + 1 ≤ posRootHi r α_full.1 := by
                    rw [hlo_full, hhi_full, hkβ_val]; exact hcond_full
                  let f_β : posRootsFinset (typeARootSystem r hr) (typeABase r hr) → ℕ :=
                    fun α ↦ if posRootLo r α.1 ≤ (k_β : ℕ) + 1 ∧
                      (k_β : ℕ) + 1 ≤ posRootHi r α.1 then p.1 α.1 else 0
                  have h2sum := Finset.add_sum_erase Finset.univ f_β (Finset.mem_univ α_full)
                  have h3sum := Finset.add_sum_erase (Finset.univ.erase α_full) f_β
                    (Finset.mem_erase.mpr ⟨hβα', Finset.mem_univ β'⟩)
                  change ∑ α ∈ Finset.univ, f_β α = 1 at hsum_β
                  rw [← h2sum, ← h3sum] at hsum_β
                  dsimp only [f_β, β'] at hsum_β
                  rw [hp1] at hsum_β
                  simp only [hfull_cond, and_self, ↓reduceIte] at hsum_β
                  split_ifs at hsum_β with hβ_cond
                  · omega
                  · exact absurd ⟨by omega, by omega⟩ hβ_cond
                · have hck : c₀ k_β = 0 := by
                    simp only [c₀, hkβ_val, hcond_full, ↓reduceIte]
                  rw [hck, Finset.sum_eq_zero_iff] at hsum_β
                  have h0 := hsum_β β' (Finset.mem_univ β')
                  dsimp only [β'] at h0
                  simp only [hkβ_val, le_rfl, h2, and_self, ↓reduceIte] at h0
                  exact h0
              · by_contra hne
                exact hβ_pos ((mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) β).mpr
                  (hp_is.1 (Function.mem_support.mpr hne)))
          · rintro rfl
            simp only [p_full, Pi.single_eq_same]
        have hpart_full :
            RootPairing.kostantPartitionPartCount
              (typeARootSystem r hr) (typeABase r hr) p_full.1 = 1 := by
          rw [RootPairing.kostantPartitionPartCount_def]
          dsimp only [p_full]
          rw [Finset.sum_eq_single α_full.1]
          · simp only [Pi.single_eq_same]
          · intro β _ hne
            exact Pi.single_eq_of_ne hne 1
          · intro hnot
            exact absurd α_full.2 hnot
        rw [hsing, Finset.sum_singleton, hpart_full, pow_one]
      · -- `u = i + m + 1` (`m < d`): bijection with Kostant partitions of `[i, i + m]`
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm := Finset.mem_range.mp m.2
        let α_tail : posRootsFinset (typeARootSystem r hr) (typeABase r hr) :=
          ⟨typeAPosRootIdx r (i + m.1 + 1) (i + d) (by omega) (by omega) hj,
            typeAPosRootIdx_mem_posRootsFinset r hr (by omega) (by omega) hj⟩
        have htop_m : topRoot (i + m.1 + 1) = α_tail := by
          dsimp only [topRoot, α_tail]
          exact dite_eq_left ⟨by omega, by omega⟩
        rw [htop_m]
        have hlo_tail : posRootLo r α_tail.1 = i + m.1 + 1 :=
          posRootLo_typeAPosRootIdx r (by omega) (by omega) hj
        have hhi_tail : posRootHi r α_tail.1 = i + d :=
          posRootHi_typeAPosRootIdx r (by omega) (by omega) hj
        let c_im : Fin (DynkinType.A r).rank → ℕ := fun k ↦
          if i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + m.1 then 1 else 0
        let μ_im : TypeAWeightSpace r := simpleRootSpan r hr fun k ↦ (c_im k : ℚ)
        have hspan_im : typeAPosRoot r hr i (i + m.1) hi (by omega) (by omega) = μ_im := by
          rw [typeAPosRoot_eq_sub_stdBasis,
            typeAStdBasisWeight_sub_eq_simpleRootSpan r hr (by omega) (by omega)]
          dsimp only [μ_im]
          congr 1
          funext k
          have hk : (k : ℕ) < r := k.isLt
          dsimp only [c_im]
          split_ifs <;> norm_num at * <;> omega
        let _ : Fintype {q : Fin (DynkinType.A r).numRoots → ℕ //
            IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ_im q} :=
          Fintype.ofFinite _
        have h_rhs_q : qKostantPartition (typeARootSystem r hr) (typeABase r hr)
              (typeAPosRoot r hr i (i + m.1) hi (by omega) (by omega)) =
            ∑ q : {q : Fin (DynkinType.A r).numRoots → ℕ //
                IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ_im q},
              Polynomial.X ^
                RootPairing.kostantPartitionPartCount
                  (typeARootSystem r hr) (typeABase r hr) q.1 := by
          rw [hspan_im]
          change RootPairing.kostantQPartition (typeARootSystem r hr) (typeABase r hr) μ_im = _
          rw [RootPairing.kostantQPartition_eq_sum]
        rw [h_rhs_q, Finset.mul_sum]
        have hq_tail0 : ∀ q : {q : Fin (DynkinType.A r).numRoots → ℕ //
            IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ_im q},
            q.1 α_tail.1 = 0 := by
          intro q
          have hq := (isKostantPartition_simpleRootSpan_iff r hr c_im q.1).mp q.2
          by_contra hne
          let k_t : Fin (DynkinType.A r).rank := ⟨i + d - 1, by change i + d - 1 < r; omega⟩
          have hkt_val : (k_t : ℕ) + 1 = i + d := by change i + d - 1 + 1 = i + d; omega
          have hsum_t := hq.2 k_t
          have h0 : c_im k_t = 0 := by
            dsimp only [c_im]; split_ifs <;> omega
          rw [h0, Finset.sum_eq_zero_iff] at hsum_t
          have ht := hsum_t α_tail (Finset.mem_univ α_tail)
          simp only [hlo_tail, hhi_tail, hkt_val, le_rfl, and_true,
            show i + m.1 + 1 ≤ i + d by omega, ↓reduceIte] at ht
          exact hne ht
        let toSub : ∀ p ∈ P_all.filter (fun p ↦ p.1 α_tail.1 = 1),
            {q : Fin (DynkinType.A r).numRoots → ℕ //
              IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ_im q} :=
          fun p hp ↦ ⟨fun β ↦ if β = α_tail.1 then 0 else p.1 β, by
            rw [isKostantPartition_simpleRootSpan_iff]
            have hp_is := (isKostantPartition_simpleRootSpan_iff r hr c₀ p.1).mp p.2
            have hp_mem := Finset.mem_filter.mp hp
            refine ⟨fun β hβ ↦ ?_, fun k ↦ ?_⟩
            · rw [Function.mem_support] at hβ
              by_cases hβα : β = α_tail.1
              · simp [hβα] at hβ
              · simp only [hβα, ↓reduceIte] at hβ
                exact hp_is.1 (Function.mem_support.mpr hβ)
            · have hsum_k := hp_is.2 k
              have hsplit : (∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
                    if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
                      p.1 α.1 else 0) =
                  (if posRootLo r α_tail.1 ≤ (k : ℕ) + 1 ∧
                      (k : ℕ) + 1 ≤ posRootHi r α_tail.1 then p.1 α_tail.1 else 0) +
                  ∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
                    if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
                      (if α.1 = α_tail.1 then 0 else p.1 α.1)
                    else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α_tail)]
                symm
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α_tail)]
                simp only [↓reduceIte, ite_self, zero_add]
                congr 1
                refine Finset.sum_congr rfl fun β hβ ↦ ?_
                have hne : β.1 ≠ α_tail.1 := fun h ↦ Finset.ne_of_mem_erase hβ (Subtype.ext h)
                simp only [hne, ↓reduceIte]
              rw [hsplit, hp_mem.2, hlo_tail, hhi_tail] at hsum_k
              dsimp only [c₀] at hsum_k
              dsimp only [c_im]
              by_cases h1' : i + m.1 + 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + d
              · have h2' : i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + d := by omega
                have h3' : ¬((k : ℕ) + 1 ≤ i + m.1) := by omega
                simp only [h1', h2', h3', true_and, and_false, ↓reduceIte] at hsum_k ⊢
                omega
              · simp only [h1', ↓reduceIte, zero_add] at hsum_k
                by_cases h2' : i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + d
                · have h3' : (k : ℕ) + 1 ≤ i + m.1 := by omega
                  simp only [h2', h3', and_true, ↓reduceIte] at hsum_k ⊢
                  exact hsum_k
                · have h3' : ¬(i ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + m.1) := by omega
                  simp only [h2', h3', ↓reduceIte] at hsum_k ⊢
                  exact hsum_k⟩
        let ofSub : ∀ q ∈ (Finset.univ : Finset {q : Fin (DynkinType.A r).numRoots → ℕ //
              IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ_im q}),
            {p : Fin (DynkinType.A r).numRoots → ℕ //
              IsKostantPartition (typeARootSystem r hr) (typeABase r hr) μ₀ p} :=
          fun q _ ↦ ⟨fun β ↦ if β = α_tail.1 then 1 else q.1 β, by
            rw [isKostantPartition_simpleRootSpan_iff]
            have hq := (isKostantPartition_simpleRootSpan_iff r hr c_im q.1).mp q.2
            refine ⟨fun β hβ ↦ ?_, fun k ↦ ?_⟩
            · rw [Function.mem_support] at hβ
              by_cases hβα : β = α_tail.1
              · rw [hβα]
                exact (mem_posRootsFinset (typeARootSystem r hr) (typeABase r hr) _).mp α_tail.2
              · simp only [hβα, ↓reduceIte] at hβ
                exact hq.1 (Function.mem_support.mpr hβ)
            · have hq_k := hq.2 k
              have hsplit : (∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
                    if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
                      (if α.1 = α_tail.1 then 1 else q.1 α.1)
                    else 0) =
                  (if i + m.1 + 1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ i + d then 1 else 0) +
                  ∑ α : posRootsFinset (typeARootSystem r hr) (typeABase r hr),
                    if posRootLo r α.1 ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ posRootHi r α.1 then
                      q.1 α.1 else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α_tail)]
                symm
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α_tail)]
                simp only [hlo_tail, hhi_tail, hq_tail0 q, ↓reduceIte, ite_self, zero_add]
                congr 1
                refine Finset.sum_congr rfl fun β hβ ↦ ?_
                have hne : β.1 ≠ α_tail.1 := fun h ↦ Finset.ne_of_mem_erase hβ (Subtype.ext h)
                simp only [hne, ↓reduceIte]
              rw [hsplit, hq_k]
              dsimp only [c₀, c_im]
              split_ifs <;> omega⟩
        refine Finset.sum_bij' toSub ofSub ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro q _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [ofSub]
          simp only [↓reduceIte]
        · intro p hp
          apply Subtype.ext
          funext β
          dsimp only [toSub, ofSub]
          by_cases hβ : β = α_tail.1
          · simp only [hβ, ↓reduceIte, (Finset.mem_filter.mp hp).2]
          · simp only [hβ, ↓reduceIte]
        · intro q _
          apply Subtype.ext
          funext β
          dsimp only [toSub, ofSub]
          by_cases hβ : β = α_tail.1
          · simp only [hβ, ↓reduceIte, hq_tail0 q]
          · simp only [hβ, ↓reduceIte]
        · intro p hp
          have hp_eq : p.1 α_tail.1 = 1 := (Finset.mem_filter.mp hp).2
          have hsum_p :
              RootPairing.kostantPartitionPartCount
                  (typeARootSystem r hr) (typeABase r hr) p.1 =
                1 + RootPairing.kostantPartitionPartCount
                  (typeARootSystem r hr) (typeABase r hr) (toSub p hp).1 := by
            rw [RootPairing.kostantPartitionPartCount_def,
              RootPairing.kostantPartitionPartCount_def,
              ← Finset.add_sum_erase (posRootsFinset (typeARootSystem r hr) (typeABase r hr))
                p.1 α_tail.2, hp_eq]
            symm
            rw [← Finset.add_sum_erase (posRootsFinset (typeARootSystem r hr) (typeABase r hr))
              (toSub p hp).1 α_tail.2]
            dsimp only [toSub]
            simp only [↓reduceIte, zero_add]
            congr 1
            refine Finset.sum_congr rfl fun β hβ ↦ ?_
            have hne : β ≠ α_tail.1 := Finset.ne_of_mem_erase hβ
            simp only [hne, ↓reduceIte]
          rw [hsum_p, pow_add, pow_one]
    change (∑ p ∈ P_all,
        Polynomial.X ^
          RootPairing.kostantPartitionPartCount (typeARootSystem r hr) (typeABase r hr) p.1) = _
    rw [hpart]
    have h_ih : ∑ m ∈ (Finset.range d).attach,
          Polynomial.X * qKostantPartition (typeARootSystem r hr) (typeABase r hr)
            (typeAPosRoot r hr i (i + m.1) hi (by omega)
              (by have := Finset.mem_range.mp m.2; omega)) =
        ∑ m ∈ Finset.range d, Polynomial.X * (Polynomial.X * (1 + Polynomial.X) ^ m) := by
      rw [← Finset.sum_attach (Finset.range d)
        (fun m ↦ Polynomial.X * (Polynomial.X * (1 + Polynomial.X) ^ m))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := Finset.mem_range.mp m.2
      rw [ih m.1 hm hi (by omega) (by omega) rfl, Nat.add_sub_cancel_left]
    rw [h_ih]
    have hgeom : ∀ n : ℕ, (Polynomial.X : Polynomial ℤ) +
          ∑ m ∈ Finset.range n,
            (Polynomial.X : Polynomial ℤ) * ((Polynomial.X : Polynomial ℤ) *
              (1 + (Polynomial.X : Polynomial ℤ)) ^ m) =
        (Polynomial.X : Polynomial ℤ) * (1 + (Polynomial.X : Polynomial ℤ)) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ← add_assoc, ihn]
        ring
    exact hgeom d

/-- **Lemma 3.4** (`\label{reindex poly}`, literal reindexing statement):
For `s, t \ge 1` with `s + t - 1 \le r`, reindexing
`\beta = \alpha_1 + \dots + \alpha_s` to `\gamma = \alpha_t + \dots + \alpha_{s + t - 1}`
preserves `\wp_q` and gives `\wp_q(\beta) = \wp_q(\gamma) = q (1 + q)^{s - 1}`. -/
theorem qKostantPartition_reindex_eq {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hstr : s + t - 1 ≤ r) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (typeAPosRoot r hr 1 s le_rfl hs (by omega)) =
      qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (typeAPosRoot r hr t (s + t - 1) ht (by omega) hstr) ∧
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
        (typeAPosRoot r hr t (s + t - 1) ht (by omega) hstr) =
      Polynomial.X * (1 + Polynomial.X) ^ (s - 1) := by
  have h1 := qKostantPartition_typeAPosRoot_eq r hr (i := 1) (j := s) le_rfl hs (by omega)
  have h2 := qKostantPartition_typeAPosRoot_eq r hr (i := t) (j := s + t - 1) ht (by omega) hstr
  have hexp : s + t - 1 - t = s - 1 := by omega
  rw [hexp] at h2
  exact ⟨h1.trans h2.symm, h2⟩

/-- Helper: `\wp_q` on the simple-root indicator of `[a, b]` (`1 ≤ a ≤ b ≤ r`) equals
`q (1 + q)^{b - a}`. -/
theorem qKostantPartition_simpleRootSpan_Icc {a b : ℕ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbr : b ≤ r) :
    qKostantPartition (typeARootSystem r hr) (typeABase r hr)
      (simpleRootSpan r hr fun k ↦
        if a ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ b then (1 : ℚ) else 0) =
      Polynomial.X * (1 + Polynomial.X) ^ (b - a) := by
  have heq : simpleRootSpan r hr (fun k ↦
        if a ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ b then (1 : ℚ) else 0) =
      typeAPosRoot r hr a b ha1 hab hbr := by
    rw [typeAPosRoot_eq_sub_stdBasis,
      typeAStdBasisWeight_sub_eq_simpleRootSpan r hr (by omega) hbr]
    congr 1
    funext k
    have hk : (k : ℕ) < r := k.isLt
    split_ifs <;> norm_num at * <;> omega
  rw [heq, qKostantPartition_typeAPosRoot_eq]

/-- Helper for Proposition 3.6(1): `\wp_q` on the simple-root indicator of `[a, b] \setminus S`
when `S \subseteq [a, b - 1]` is nonconsecutive and `1 ≤ a ≤ b ≤ r`. -/
theorem qKostantPartition_simpleRootSpan_Icc_sdiff_right :
    ∀ (n : ℕ) {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ r → ∀ {S : Finset ℕ},
      S.card = n →
      S ⊆ Finset.Icc a (b - 1) →
      IsNonconsecutive S →
      qKostantPartition (typeARootSystem r hr) (typeABase r hr)
          (simpleRootSpan r hr fun k ↦
            if (k : ℕ) + 1 ∈ Finset.Icc a b \ S then (1 : ℚ) else 0) =
        if a ∈ S then
          Polynomial.X ^ S.card * (1 + Polynomial.X) ^ (b - a + 1 - 2 * S.card)
        else
          Polynomial.X ^ (S.card + 1) * (1 + Polynomial.X) ^ (b - a - 2 * S.card) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha1 hab hbr S hcard hsub hnc
    by_cases hS : S = ∅
    · subst hS
      have ha_not : a ∉ (∅ : Finset ℕ) := Finset.notMem_empty a
      simp only [ha_not, ↓reduceIte, Finset.card_empty, zero_add, pow_one, Nat.mul_zero,
        Nat.sub_zero, Finset.sdiff_empty, Finset.mem_Icc]
      exact qKostantPartition_simpleRootSpan_Icc r hr ha1 hab hbr
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      have hn1 : 1 ≤ n := hcard ▸ Finset.card_pos.mpr hne
      generalize hℓ_def : S.min' hne = ℓ
      have hℓS : ℓ ∈ S := hℓ_def ▸ Finset.min'_mem S hne
      rcases Finset.mem_Icc.mp (hsub hℓS) with ⟨haℓ, hℓb1⟩
      let S' := S.erase ℓ
      have hS'_card : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hℓS, hcard]
      have hS'_nc : IsNonconsecutive S' := hnc.subset (Finset.erase_subset _ _)
      have hS'_gt : ∀ x ∈ S', ℓ + 2 ≤ x := by
        intro x hx
        have hx' := Finset.mem_of_mem_erase hx
        have hne_x : x ≠ ℓ := (Finset.mem_erase.mp hx).1
        have hle_x : ℓ ≤ x := hℓ_def ▸ Finset.min'_le S x hx'
        have hnc_x : ℓ + 1 ≠ x := (isNonconsecutive_iff_forall_ne _).mp hnc ℓ hℓS x hx'
        omega
      by_cases hℓa : ℓ = a
      · -- `a ∈ S`: `[a, b] \ S = [a + 1, b] \ S'` with `a + 1 ∉ S'` and `a + 1 ≤ b`
        have haS : a ∈ S := hℓa ▸ hℓS
        have ha1_b : a + 1 ≤ b := by omega
        have hS'_sub : S' ⊆ Finset.Icc (a + 1) (b - 1) := by
          intro x hx
          have := hS'_gt x hx
          have := Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase hx))
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have ha1_not : a + 1 ∉ S' := fun h ↦ by
          have := hS'_gt (a + 1) h; omega
        have hset_eq : Finset.Icc a b \ S = Finset.Icc (a + 1) b \ S' := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_Icc, S', Finset.mem_erase]
          constructor
          · rintro ⟨⟨hax, hxb⟩, hxS⟩
            have hxa : x ≠ a := fun h ↦ hxS (h ▸ haS)
            exact ⟨⟨by omega, hxb⟩, fun ⟨_, hxS₁⟩ ↦ hxS hxS₁⟩
          · rintro ⟨⟨ha1x, hxb⟩, hxS'⟩
            exact ⟨⟨by omega, hxb⟩, fun hxS ↦ hxS' ⟨by omega, hxS⟩⟩
        rw [hset_eq, ih (n - 1) (by omega) (by omega) ha1_b hbr hS'_card hS'_sub hS'_nc]
        simp only [haS, ha1_not, ↓reduceIte]
        have hcard_eq : S.card = S'.card + 1 := by
          rw [Finset.card_erase_of_mem hℓS] at *; omega
        rw [hcard_eq]
        congr 2
        omega
      · -- `a ∉ S`: `a < ℓ`, split at `m = ℓ - 1` into `[a, ℓ - 1]` and `[ℓ + 1, b] \ S'`
        have ha_not : a ∉ S := fun haS ↦ by
          have := hℓ_def ▸ Finset.min'_le S a haS; omega
        have hℓ1_b : ℓ + 1 ≤ b := by omega
        have hS'_sub : S' ⊆ Finset.Icc (ℓ + 1) (b - 1) := by
          intro x hx
          have := hS'_gt x hx
          have := Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase hx))
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        let c₁ : Fin (DynkinType.A r).rank → ℕ := fun k ↦
          if a ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ ℓ - 1 then 1 else 0
        let c₂ : Fin (DynkinType.A r).rank → ℕ := fun k ↦
          if (k : ℕ) + 1 ∈ Finset.Icc (ℓ + 1) b \ S' then 1 else 0
        have hspan_split : (simpleRootSpan r hr fun k ↦
              if (k : ℕ) + 1 ∈ Finset.Icc a b \ S then (1 : ℚ) else 0) =
            simpleRootSpan r hr fun k ↦ ((c₁ k + c₂ k : ℕ) : ℚ) := by
          congr 1
          funext k
          have hk : (k : ℕ) < r := k.isLt
          simp only [c₁, c₂, Finset.mem_sdiff, Finset.mem_Icc, S', Finset.mem_erase]
          push_cast
          by_cases hmem : (k : ℕ) + 1 ∈ S
          · have hge_ℓ : ℓ ≤ (k : ℕ) + 1 := hℓ_def ▸ Finset.min'_le S _ hmem
            simp only [hmem, not_true_eq_false, and_false, ↓reduceIte]
            split_ifs <;> norm_num at * <;> omega
          · have hne_ℓ : (k : ℕ) + 1 ≠ ℓ := fun h ↦ hmem (h ▸ hℓS)
            simp only [hmem, not_false_eq_true, and_true]
            split_ifs <;> norm_num at * <;> omega
        rw [hspan_split, qKostantPartition_simpleRootSpan_add_of_sep r hr (ℓ - 1) c₁ c₂
          (fun k hk ↦ by simp only [c₁]; split_ifs <;> omega)
          (fun k hk ↦ by simp only [c₂, Finset.mem_sdiff, Finset.mem_Icc]; split_ifs <;> omega)]
        have hc₁_eq : qKostantPartition (typeARootSystem r hr) (typeABase r hr)
              (simpleRootSpan r hr fun k ↦ (c₁ k : ℚ)) =
            Polynomial.X * (1 + Polynomial.X) ^ (ℓ - 1 - a) := by
          have hc₁_span : (simpleRootSpan r hr fun k ↦ (c₁ k : ℚ)) =
              simpleRootSpan r hr fun k ↦
                if a ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ ℓ - 1 then (1 : ℚ) else 0 := by
            congr 1; funext k; simp [c₁]
          rw [hc₁_span, qKostantPartition_simpleRootSpan_Icc r hr ha1 (by omega) (by omega)]
        have hc₂_span : (simpleRootSpan r hr fun k ↦ (c₂ k : ℚ)) =
            simpleRootSpan r hr fun k ↦
              if (k : ℕ) + 1 ∈ Finset.Icc (ℓ + 1) b \ S' then (1 : ℚ) else 0 := by
          congr 1; funext k; simp [c₂]
        rw [hc₁_eq, hc₂_span, ih (n - 1) (by omega) (by omega) hℓ1_b hbr hS'_card hS'_sub hS'_nc]
        simp only [ha_not, ↓reduceIte]
        have hcard_eq : S.card = S'.card + 1 := by
          rw [Finset.card_erase_of_mem hℓS] at *; omega
        rw [hcard_eq]
        split_ifs with hℓ1S'
        · exfalso
          have := hS'_gt (ℓ + 1) hℓ1S'
          omega
        · have hS'_sub2 : S' ⊆ Finset.Icc (ℓ + 2) (b - 1) := by
            intro x hx
            have := hS'_gt x hx
            have := Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase hx))
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have h2S' : 2 * S'.card ≤ b - ℓ - 1 := by
            by_cases hS'0 : S' = ∅
            · simp [hS'0]
            · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS'0
              have hx₀' := Finset.mem_Icc.mp (hS'_sub2 hx₀)
              have hne' : (nonconsecutiveIccOfCard (ℓ + 2) (b - 1) S'.card).card ≠ 0 :=
                Finset.card_ne_zero.mpr
                  ⟨S', mem_nonconsecutiveIccOfCard_iff.mpr ⟨hS'_sub2, hS'_nc, rfl⟩⟩
              rw [card_nonconsecutiveIccOfCard (by omega) (by omega)] at hne'
              have hle : S'.card ≤ (b - 1) + 2 - (ℓ + 2) - S'.card := by
                by_contra hlt; exact hne' (Nat.choose_eq_zero_of_lt (by omega))
              omega
          rw [mul_mul_mul_comm, ← pow_succ', ← pow_add]
          congr 2
          omega


end TypeAQKostant

end Papers.arxiv_2312_09986
