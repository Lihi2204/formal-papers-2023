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

public import Papers.arxiv_2312_09986.Defs
public import Papers.arxiv_2312_09986.WeylSubsetAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weyl Alternation Sets and Fibonacci Enumeration in Type $A_r$

This module characterizes the Weyl alternation set `\mathcal{A}(\tilde{\alpha}, \mu)` for the
highest root `\tilde{\alpha}` and any positive root `\mu = \alpha_i + \dots + \alpha_j` of
`\mathfrak{sl}_{r+1}(\mathbb{C})`, establishes its Fibonacci product cardinality, and proves the
refined length-stratified counts and length bounds using reduced-word simple-reflection membership
`containsSimpleReflTypeA` across the full source parameter ranges (including the `j = r - 1` and
`i = 2` empty-subset boundaries).

## Main results

* `Papers.arxiv_2312_09986.mem_weylAlternationSet_iff_exists_nonconsecutive` (Theorem 2.1):
  `w \in \mathcal{A}(\tilde{\alpha}, \alpha_i + \dots + \alpha_j)` iff `w = weylProdOfSubset r hr S`
  for a nonconsecutive subset `S \subseteq [2, i-1] \cup [j+1, r-1]`.
* `Papers.arxiv_2312_09986.card_weylAlternationSet` (Corollary 2.5):
  `|\mathcal{A}(\tilde{\alpha}, \alpha_i + \dots + \alpha_j)| = F_i \cdot F_{r-j+1}`.
* `Papers.arxiv_2312_09986.card_weylAlternationSet_length_mem_right`,
  `Papers.arxiv_2312_09986.card_weylAlternationSet_length_not_mem_right`,
  `Papers.arxiv_2312_09986.card_weylAlternationSet_length_mem_left`, and
  `Papers.arxiv_2312_09986.card_weylAlternationSet_length_not_mem_left` (repaired Lemma 3.1,
  using `containsSimpleReflTypeA` on the full source ranges `1 ≤ j ≤ r - 1` and `2 ≤ i ≤ r`).
* `Papers.arxiv_2312_09986.weylAlternationSet_mem_right_eq_empty`,
  `Papers.arxiv_2312_09986.weylAlternationSet_mem_left_eq_empty`,
  `Papers.arxiv_2312_09986.max_length_weylAlternationSet_mem_right`,
  `Papers.arxiv_2312_09986.max_length_weylAlternationSet_not_mem_right`,
  `Papers.arxiv_2312_09986.max_length_weylAlternationSet_mem_left`, and
  `Papers.arxiv_2312_09986.max_length_weylAlternationSet_not_mem_left` (repaired Lemma 3.2,
  using `containsSimpleReflTypeA` and documenting the empty `j = r - 1` and `i = 2` boundaries).

## Source correspondence

* `ArticleForTypeA_Edit_.tex` Theorem 2.1, Corollary 2.5, Lemma 3.1
  (`\label{Sum for r-j}`, with off-by-one shift in `k` and boundary handling repaired), and
  Lemma 3.2 (`\label{bound for r-j}`, with off-by-one shift in the maximum length and empty
  `j = r - 1` / `i = 2` boundary handling repaired), `arXiv:2312.09986v2`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09986

open TauCeti TauCeti.DynkinType

/-- `Fintype` structure on the Type `A_r` Weyl group transported from `Equiv.Perm (Fin (r + 1))`. -/
@[instance_reducible]
noncomputable def instFintypeTypeAWeylGroup (r : ℕ) (hr : 1 ≤ r) :
    Fintype (typeARootSystem r hr).weylGroup :=
  Fintype.ofEquiv _ (typeAWeylPermEquiv r hr).toEquiv.symm

attribute [scoped instance] instFintypeTypeAWeylGroup

private lemma isNonconsecutive_union_of_Icc {r i j : ℕ} (hij : i ≤ j) {S₁ S₂ : Finset ℕ}
    (h1 : S₁ ⊆ Finset.Icc 2 (i - 1)) (hnc1 : IsNonconsecutive S₁)
    (h2 : S₂ ⊆ Finset.Icc (j + 1) (r - 1)) (hnc2 : IsNonconsecutive S₂) :
    IsNonconsecutive (S₁ ∪ S₂) := by
  rw [isNonconsecutive_iff_forall_ne]
  intro a ha b hb hab
  rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
    rcases Finset.mem_union.mp hb with hb1 | hb2
  · exact (isNonconsecutive_iff_forall_ne _).mp hnc1 a ha1 b hb1 hab
  · have := Finset.mem_Icc.mp (h1 ha1); have := Finset.mem_Icc.mp (h2 hb2); omega
  · have := Finset.mem_Icc.mp (h2 ha2); have := Finset.mem_Icc.mp (h1 hb1); omega
  · exact (isNonconsecutive_iff_forall_ne _).mp hnc2 a ha2 b hb2 hab

section TypeAAlternation

variable (r : ℕ) (hr : 1 ≤ r)

attribute [local instance] Classical.propDecidable

/-- **Theorem 2.1**:
For `1 \le i \le j \le r` and `\mu = \alpha_i + \dots + \alpha_j \in \Phi^+`, an element
`w \in W` lies in `\mathcal{A}(\tilde{\alpha}, \mu)` if and only if `w = weylProdOfSubset r hr S`
for a nonconsecutive subset `S \subseteq [2, i-1] \cup [j+1, r-1]`. -/
theorem mem_weylAlternationSet_iff_exists_nonconsecutive
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r)
    (w : (typeARootSystem r hr).weylGroup) :
    w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj) ↔
      ∃ S : Finset ℕ,
        S ⊆ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) ∧
        IsNonconsecutive S ∧
        w = weylProdOfSubset r hr S := by
  rw [mem_weylAlternationSet_iff, kostantPartition_pos_iff_exists_nat_simpleRootSpan]
  constructor
  · rintro ⟨c, hc_nat, hc⟩
    rw [TauCeti.dotAction_def] at hc
    rw [weylDotAction_highestRoot_sub_eq_simpleRootSpan r hr w hi hij hj] at hc
    have hcoord := simpleRootSpan_injective r hr hc
    let σ := typeAWeylPermEquiv r hr w
    have hnat : ∀ m : ℕ, 1 ≤ m → m ≤ r →
        ∃ cm : ℕ,
          ((if m ≤ (σ ⟨r, Nat.lt_succ_self r⟩ : ℕ) then (1 : ℚ) else 0) -
              (if m ≤ (σ ⟨0, Nat.succ_pos r⟩ : ℕ) then 1 else 0)) -
            (cutExcess r σ m : ℚ) -
            (if i ≤ m ∧ m ≤ j then 1 else 0) = (cm : ℚ) := by
      intro m hm1 hmr
      have hm_lt : m - 1 < (DynkinType.A r).rank := by change m - 1 < r; omega
      obtain ⟨n, hn⟩ := hc_nat ⟨m - 1, hm_lt⟩
      refine ⟨n, ?_⟩
      have h := congrFun hcoord ⟨m - 1, hm_lt⟩
      dsimp only at h
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq, hn] at h
      simpa only [cutExcess_def, σ, Int.cast_sub, Int.cast_natCast] using h
    have h0 : σ ⟨0, Nat.succ_pos r⟩ = ⟨0, Nat.succ_pos r⟩ := by
      by_contra hne0
      have hpos0 : 1 ≤ (σ ⟨0, Nat.succ_pos r⟩ : ℕ) := by
        have : (σ ⟨0, Nat.succ_pos r⟩ : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        omega
      obtain ⟨c1, hc1⟩ := hnat 1 le_rfl hr
      have hcut0 : 0 ≤ cutExcess r σ 1 := cutExcess_nonneg r σ 1
      have hcut_pos : 0 < cutExcess r σ 1 := by
        by_contra hle0
        have heq0 : cutExcess r σ 1 = 0 := by omega
        have hall := (cutExcess_eq_zero_iff r σ 1).mp heq0 ⟨0, Nat.succ_pos r⟩
        simp only [Nat.lt_one_iff] at hall
        exact absurd (hall.mpr trivial) (by omega)
      have hc1_int : ((if 1 ≤ (σ ⟨r, Nat.lt_succ_self r⟩ : ℕ) then (1 : ℤ) else 0) -
          (if 1 ≤ (σ ⟨0, Nat.succ_pos r⟩ : ℕ) then 1 else 0)) -
          cutExcess r σ 1 - (if i ≤ 1 ∧ 1 ≤ j then 1 else 0) = (c1 : ℤ) := by
        exact_mod_cast hc1
      split_ifs at hc1_int <;> omega
    have hr_fix : σ ⟨r, Nat.lt_succ_self r⟩ = ⟨r, Nat.lt_succ_self r⟩ := by
      by_contra hner
      have hltr : (σ ⟨r, Nat.lt_succ_self r⟩ : ℕ) < r := by
        have hle := Nat.lt_succ_iff.mp (σ ⟨r, Nat.lt_succ_self r⟩).isLt
        have hne : (σ ⟨r, Nat.lt_succ_self r⟩ : ℕ) ≠ r := fun h ↦ hner (Fin.ext h)
        omega
      obtain ⟨cr, hcr⟩ := hnat r hr le_rfl
      have hcut0 : 0 ≤ cutExcess r σ r := cutExcess_nonneg r σ r
      have hcut_pos : 0 < cutExcess r σ r := by
        by_contra hle0
        have heq0 : cutExcess r σ r = 0 := by omega
        have hall := (cutExcess_eq_zero_iff r σ r).mp heq0 ⟨r, Nat.lt_succ_self r⟩
        simp only [lt_self_iff_false, iff_false, not_lt] at hall
        omega
      have hcr_int : ((if r ≤ (σ ⟨r, Nat.lt_succ_self r⟩ : ℕ) then (1 : ℤ) else 0) -
          (if r ≤ (σ ⟨0, Nat.succ_pos r⟩ : ℕ) then 1 else 0)) -
          cutExcess r σ r - (if i ≤ r ∧ r ≤ j then 1 else 0) = (cr : ℤ) := by
        exact_mod_cast hcr
      split_ifs at hcr_int <;> omega
    have hcut_range : ∀ m : ℕ, 1 ≤ m → m ≤ r →
        (cutExcess r σ m = 0 ∨ cutExcess r σ m = 1) ∧
        (cutExcess r σ m = 1 → m ∈ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1)) := by
      intro m hm1 hmr
      obtain ⟨cm, hcm⟩ := hnat m hm1 hmr
      rw [h0, hr_fix] at hcm
      have hcm_int : ((if m ≤ r then (1 : ℤ) else 0) - (if m ≤ 0 then 1 else 0)) -
          cutExcess r σ m - (if i ≤ m ∧ m ≤ j then 1 else 0) = (cm : ℤ) := by
        exact_mod_cast hcm
      have hcut0 : 0 ≤ cutExcess r σ m := cutExcess_nonneg r σ m
      have h1S : m = 1 → cutExcess r σ m = 0 := by
        rintro rfl
        rw [cutExcess_eq_zero_iff]
        intro a
        constructor
        · intro ha
          have ha0 : σ a = ⟨0, Nat.succ_pos r⟩ := Fin.ext (by change (σ a : ℕ) = 0; omega)
          have : a = ⟨0, Nat.succ_pos r⟩ := σ.injective (ha0.trans h0.symm)
          simp [this]
        · intro ha
          have ha0 : a = ⟨0, Nat.succ_pos r⟩ := Fin.ext (by change (a : ℕ) = 0; omega)
          rw [ha0, h0]
          simp
      have hrS : m = r → cutExcess r σ m = 0 := by
        intro hmr_eq
        rw [hmr_eq, cutExcess_eq_zero_iff]
        intro a
        constructor
        · intro ha
          have har : σ a ≠ ⟨r, Nat.lt_succ_self r⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have har' : a ≠ ⟨r, Nat.lt_succ_self r⟩ := fun h ↦ har (h ▸ hr_fix)
          have hle := Nat.lt_succ_iff.mp a.isLt
          have hne : (a : ℕ) ≠ r := fun h ↦ har' (Fin.ext h)
          omega
        · intro ha
          have har : a ≠ ⟨r, Nat.lt_succ_self r⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have har' : σ a ≠ ⟨r, Nat.lt_succ_self r⟩ := fun h ↦
            har (σ.injective (h.trans hr_fix.symm))
          have hle := Nat.lt_succ_iff.mp (σ a).isLt
          have hne : (σ a : ℕ) ≠ r := fun h ↦ har' (Fin.ext h)
          omega
      simp only [Finset.mem_union, Finset.mem_Icc]
      split_ifs at hcm_int <;> simp at * <;> omega
    let S := (Finset.Icc 1 r).filter fun m ↦ cutExcess r σ m = 1
    have hS_sub : S ⊆ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      exact (hcut_range m hm.1.1 hm.1.2).2 hm.2
    have hS_1r : S ⊆ Finset.Icc 1 r := Finset.filter_subset _ _
    have hS_nc : IsNonconsecutive S := by
      rw [isNonconsecutive_iff_forall_ne]
      intro a ha b hb hab
      subst hab
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
      have hA_a := (cutExcess_eq_one_iff r σ ha.1.1 ha.1.2).mp ha.2
      have hA_b := (cutExcess_eq_one_iff r σ hb.1.1 hb.1.2).mp hb.2
      have hmem_a : (⟨a, by omega⟩ : Fin (r + 1)) ∈
          Finset.univ.filter fun x : Fin (r + 1) ↦ (σ x : ℕ) < a := by
        rw [hA_a]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem_a
      have hmem_b : (⟨a, by omega⟩ : Fin (r + 1)) ∈
          Finset.univ.filter fun x : Fin (r + 1) ↦ (σ x : ℕ) < a + 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hA_b, Finset.mem_insert, Finset.mem_erase] at hmem_b
      rcases hmem_b with h1 | ⟨h2, _⟩
      · have := congrArg Fin.val h1; simp at this
      · exact h2 (Fin.ext (by simp))
    have hw_eq : w = weylProdOfSubset r hr S := by
      apply (typeAWeylPermEquiv r hr).injective
      rw [typeAWeylPermEquiv_weylProdOfSubset]
      change σ = permOfSubset r S
      ext x
      have hiff_all : ∀ m ∈ Finset.Icc 1 r,
          ((σ x : ℕ) < m ↔ (permOfSubset r S x : ℕ) < m) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hperm_m := permOfSubset_apply_lt_iff r hS_1r hS_nc hm'.1 hm'.2 x
        by_cases hmS : m ∈ S
        · simp only [hmS, ↓reduceIte] at hperm_m
          have hcut1 : cutExcess r σ m = 1 := (Finset.mem_filter.mp hmS).2
          have hA := (cutExcess_eq_one_iff r σ hm'.1 hm'.2).mp hcut1
          have h1 : (σ x : ℕ) < m ↔
              x ∈ Finset.univ.filter fun a : Fin (r + 1) ↦ (σ a : ℕ) < m := by simp
          rw [h1, hA, ← hperm_m]
        · simp only [hmS, ↓reduceIte] at hperm_m
          have hcut0 : cutExcess r σ m = 0 := by
            have hor := (hcut_range m hm'.1 hm'.2).1
            have hne1 : cutExcess r σ m ≠ 1 := fun h1 ↦
              hmS (Finset.mem_filter.mpr ⟨hm, h1⟩)
            omega
          rw [(cutExcess_eq_zero_iff r σ m).mp hcut0 x, ← hperm_m]
      have h1 := (σ x).isLt
      have h2 := (permOfSubset r S x).isLt
      by_cases hx0 : (σ x : ℕ) = 0
      · have hlt1 : (permOfSubset r S x : ℕ) < 1 :=
          (hiff_all 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).mp (by omega)
        omega
      · have hge1 : (permOfSubset r S x : ℕ) ≥ 1 := by
          by_contra hlt
          have := (hiff_all 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).mpr (by omega)
          omega
        by_cases hxr : (σ x : ℕ) = r
        · have hnotr : ¬((permOfSubset r S x : ℕ) < r) := by
            intro hlt
            have := (hiff_all r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)).mpr hlt
            omega
          omega
        · have hlt_m : (permOfSubset r S x : ℕ) < (σ x : ℕ) + 1 :=
            (hiff_all ((σ x : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp (by omega)
          have hge_m : ¬((permOfSubset r S x : ℕ) < (σ x : ℕ)) := by
            intro hlt
            have := (hiff_all (σ x : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr hlt
            omega
          omega
    exact ⟨S, hS_sub, hS_nc, hw_eq⟩
  · rintro ⟨S, hsub, hnc, rfl⟩
    refine ⟨fun k ↦
      let m : ℕ := (k : ℕ) + 1
      if m ∈ (Finset.Icc 1 (i - 1) ∪ Finset.Icc (j + 1) r) \ S then 1 else 0, ?_, ?_⟩
    · intro k
      by_cases hmem : (k : ℕ) + 1 ∈ (Finset.Icc 1 (i - 1) ∪ Finset.Icc (j + 1) r) \ S
      · exact ⟨1, by simp [hmem]⟩
      · exact ⟨0, by simp [hmem]⟩
    · rw [TauCeti.dotAction_def, weylDotAction_weylProdOfSubset_sub r hr hi hij hj hsub hnc]

/-- **Corollary 2.5**:
The cardinality of `\mathcal{A}(\tilde{\alpha}, \alpha_i + \dots + \alpha_j)` is
`F_i \cdot F_{r - j + 1}`. -/
theorem card_weylAlternationSet {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    (weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj)).card =
      Nat.fib i * Nat.fib (r - j + 1) := by
  have hbij : (weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj)).card =
      (nonconsecutiveIcc 2 (i - 1) ×ˢ nonconsecutiveIcc (j + 1) (r - 1)).card := by
    refine Finset.card_bij'
      (fun w _ ↦
        let S :=
          (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp ‹_› |>.choose
        (S ∩ Finset.Icc 2 (i - 1), S ∩ Finset.Icc (j + 1) (r - 1)))
      (fun p _ ↦ weylProdOfSubset r hr (p.1 ∪ p.2))
      ?_ ?_ ?_ ?_
    · intro w hw
      dsimp only
      have hspec :=
        (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp hw |>.choose_spec
      rw [Finset.mem_product, mem_nonconsecutiveIcc_iff, mem_nonconsecutiveIcc_iff]
      exact ⟨⟨Finset.inter_subset_right, hspec.2.1.subset Finset.inter_subset_left⟩,
        ⟨Finset.inter_subset_right, hspec.2.1.subset Finset.inter_subset_left⟩⟩
    · intro p hp
      rw [Finset.mem_product, mem_nonconsecutiveIcc_iff, mem_nonconsecutiveIcc_iff] at hp
      rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
      refine ⟨p.1 ∪ p.2, Finset.union_subset_union hp.1.1 hp.2.1,
        isNonconsecutive_union_of_Icc hij hp.1.1 hp.1.2 hp.2.1 hp.2.2, rfl⟩
    · intro w hw
      dsimp only
      have hspec :=
        (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp hw |>.choose_spec
      set S := (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp hw |>.choose
      have hunion : (S ∩ Finset.Icc 2 (i - 1)) ∪ (S ∩ Finset.Icc (j + 1) (r - 1)) = S := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hspec.1]
      rw [hunion, ← hspec.2.2]
    · intro p hp
      rw [Finset.mem_product, mem_nonconsecutiveIcc_iff, mem_nonconsecutiveIcc_iff] at hp
      have hp_mem : weylProdOfSubset r hr (p.1 ∪ p.2) ∈
          weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
            (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj) := by
        rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
        exact ⟨p.1 ∪ p.2, Finset.union_subset_union hp.1.1 hp.2.1,
          isNonconsecutive_union_of_Icc hij hp.1.1 hp.1.2 hp.2.1 hp.2.2, rfl⟩
      have hspec := (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj
        (weylProdOfSubset r hr (p.1 ∪ p.2))).mp hp_mem |>.choose_spec
      set S := (mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj
        (weylProdOfSubset r hr (p.1 ∪ p.2))).mp hp_mem |>.choose
      have hS_1r : S ⊆ Finset.Icc 1 r := by
        intro x hx
        rcases Finset.mem_union.mp (hspec.1 hx) with h | h <;>
          have := Finset.mem_Icc.mp h <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hp_1r : p.1 ∪ p.2 ⊆ Finset.Icc 1 r := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · have := Finset.mem_Icc.mp (hp.1.1 h); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have := Finset.mem_Icc.mp (hp.2.1 h); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hp_nc : IsNonconsecutive (p.1 ∪ p.2) :=
        isNonconsecutive_union_of_Icc hij hp.1.1 hp.1.2 hp.2.1 hp.2.2
      have hSeq : S = p.1 ∪ p.2 :=
        weylProdOfSubset_injOn r hr ⟨hS_1r, hspec.2.1⟩ ⟨hp_1r, hp_nc⟩ hspec.2.2.symm
      rw [hSeq]
      refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_)
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hx_icc⟩
          · exact hx1
          · have := Finset.mem_Icc.mp (hp.2.1 hx2); have := Finset.mem_Icc.mp hx_icc; omega
        · intro hx1
          exact ⟨Or.inl hx1, hp.1.1 hx1⟩
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hx_icc⟩
          · have := Finset.mem_Icc.mp (hp.1.1 hx1); have := Finset.mem_Icc.mp hx_icc; omega
          · exact hx2
        · intro hx2
          exact ⟨Or.inr hx2, hp.2.1 hx2⟩
  rw [hbij, Finset.card_product]
  have hleft_card : (nonconsecutiveIcc 2 (i - 1)).card = Nat.fib i := by
    by_cases hi1 : i = 1
    · subst hi1
      have hemp : nonconsecutiveIcc 2 0 = {∅} := by
        ext S
        simp only [mem_nonconsecutiveIcc_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _⟩
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have := Finset.mem_Icc.mp (hsub hx)
          omega
        · rintro rfl
          exact ⟨Finset.empty_subset _, isNonconsecutive_empty⟩
      rw [hemp, Finset.card_singleton]
      rfl
    · rw [card_nonconsecutiveIcc (by omega : 2 ≤ (i - 1) + 1)]
      congr 1
      omega
  have hright_card : (nonconsecutiveIcc (j + 1) (r - 1)).card = Nat.fib (r - j + 1) := by
    by_cases hjr : j = r
    · rw [hjr]
      have hemp : nonconsecutiveIcc (r + 1) (r - 1) = {∅} := by
        ext S
        simp only [mem_nonconsecutiveIcc_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _⟩
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have := Finset.mem_Icc.mp (hsub hx)
          omega
        · rintro rfl
          exact ⟨Finset.empty_subset _, isNonconsecutive_empty⟩
      rw [hemp, Finset.card_singleton, Nat.sub_self]
      rfl
    · rw [card_nonconsecutiveIcc (by omega : j + 1 ≤ (r - 1) + 1)]
      congr 1
      omega
  rw [hleft_card, hright_card]

private lemma card_filter_weylAlternationSet_eq_card_filter_nonconsecutiveIcc
    {i j a b k : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r)
    (ha1 : 1 ≤ a) (hbr : b ≤ r)
    (hunion : Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) = Finset.Icc a b)
    (Q : (typeARootSystem r hr).weylGroup → Prop) [DecidablePred Q]
    (P : Finset ℕ → Prop) [DecidablePred P]
    (hQP : ∀ S : Finset ℕ, S ⊆ Finset.Icc a b → IsNonconsecutive S →
      (Q (weylProdOfSubset r hr S) ↔ P S)) :
    ((weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj)).filter
      fun w ↦ weylLengthTypeA r hr w = k ∧ Q w).card =
      ((nonconsecutiveIccOfCard a b k).filter P).card := by
  refine Finset.card_bij (fun w hw ↦
      ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp
        (Finset.mem_filter.mp hw).1).choose) ?_ ?_ ?_
  · intro w hw
    set S := ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp
      (Finset.mem_filter.mp hw).1).choose
    have hspec : S ⊆ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) ∧
        IsNonconsecutive S ∧ w = weylProdOfSubset r hr S :=
      ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w).mp
        (Finset.mem_filter.mp hw).1).choose_spec
    have hlen := (Finset.mem_filter.mp hw).2.1
    have hQw := (Finset.mem_filter.mp hw).2.2
    have hS_ab : S ⊆ Finset.Icc a b := by rw [← hunion]; exact hspec.1
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hS_ab hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hspec.2.2, weylLengthTypeA_weylProdOfSubset r hr hsub_1r hspec.2.1] at hlen
    rw [hspec.2.2] at hQw
    rw [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff]
    exact ⟨⟨hS_ab, hspec.2.1, hlen⟩, (hQP S hS_ab hspec.2.1).mp hQw⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w₁).mp
      (Finset.mem_filter.mp hw₁).1).choose_spec.2.2
    have h2 := ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj w₂).mp
      (Finset.mem_filter.mp hw₂).1).choose_spec.2.2
    rw [h1, h2, heq]
  · intro S hS
    rw [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff] at hS
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hS.1.1 hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsub_union : S ⊆ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) := by
      rw [hunion]; exact hS.1.1
    have hw_mem : weylProdOfSubset r hr S ∈
        (weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
          (typeAHighestRoot r hr) (typeAPosRoot r hr i j hi hij hj)).filter
        fun w ↦ weylLengthTypeA r hr w = k ∧ Q w := by
      rw [Finset.mem_filter, mem_weylAlternationSet_iff_exists_nonconsecutive]
      exact ⟨⟨S, hsub_union, hS.1.2.1, rfl⟩,
        by rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hS.1.2.1, hS.1.2.2],
        (hQP S hS.1.1 hS.1.2.1).mpr hS.2⟩
    refine ⟨weylProdOfSubset r hr S, hw_mem, ?_⟩
    set S' := ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj
      (weylProdOfSubset r hr S)).mp (Finset.mem_filter.mp hw_mem).1).choose
    have hspec : S' ⊆ Finset.Icc 2 (i - 1) ∪ Finset.Icc (j + 1) (r - 1) ∧
        IsNonconsecutive S' ∧ weylProdOfSubset r hr S = weylProdOfSubset r hr S' :=
      ((mem_weylAlternationSet_iff_exists_nonconsecutive r hr hi hij hj
        (weylProdOfSubset r hr S)).mp (Finset.mem_filter.mp hw_mem).1).choose_spec
    have hsub'_ab : S' ⊆ Finset.Icc a b := by rw [← hunion]; exact hspec.1
    have hsub'_1r : S' ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub'_ab hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact weylProdOfSubset_injOn r hr ⟨hsub'_1r, hspec.2.1⟩ ⟨hsub_1r, hS.1.2.1⟩ hspec.2.2.symm

/-- **Repaired Lemma 3.1 (right factor, containing `s_{j+1}`)**:
For `\mu = \alpha_1 + \dots + \alpha_j` (`1 \le j \le r - 1`), the number of elements of
`\mathcal{A}(\tilde{\alpha}, \mu)` of length `k` containing `s_{j+1}` in a reduced expression
is `0` when `j = r - 1` or `k = 0`, and `\binom{r - j - 1 - k}{k - 1}` when `j \le r - 2` and
`k \ge 1`. -/
theorem card_weylAlternationSet_length_mem_right {j k : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) :
    ((weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega))).filter
      fun w ↦ weylLengthTypeA r hr w = k ∧
        containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega)).card =
      if j = r - 1 ∨ k = 0 then 0 else Nat.choose (r - j - 1 - k) (k - 1) := by
  have hunion : Finset.Icc 2 (1 - 1) ∪ Finset.Icc (j + 1) (r - 1) =
      Finset.Icc (j + 1) (r - 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [card_filter_weylAlternationSet_eq_card_filter_nonconsecutiveIcc r hr le_rfl hj1 (by omega)
    (by omega) (by omega) hunion
    (fun w ↦ containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega))
    (fun S ↦ j + 1 ∈ S)
    (fun S hsub hnc ↦ containsSimpleReflTypeA_weylProdOfSubset_iff r hr
      (fun x hx ↦ by
        have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      hnc (by omega) (by omega))]
  by_cases hjr_eq : j = r - 1
  · rw [ite_eq_left (Or.inl hjr_eq), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hmem
    rw [mem_nonconsecutiveIccOfCard_iff] at hS
    have := Finset.mem_Icc.mp (hS.1 hmem)
    omega
  · rcases k with _ | k
    · rw [ite_eq_left (Or.inr rfl), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hmem
      rw [mem_nonconsecutiveIccOfCard_iff] at hS
      rw [Finset.card_eq_zero.mp hS.2.2] at hmem
      exact Finset.notMem_empty _ hmem
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel k 1]
      rw [card_nonconsecutiveIccOfCard_mem_left (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ r - 1)]
      congr 1
      omega

/-- **Repaired Lemma 3.1 (right factor, omitting `s_{j+1}`)**:
For `\mu = \alpha_1 + \dots + \alpha_j` (`1 \le j \le r - 1`), the number of elements of
`\mathcal{A}(\tilde{\alpha}, \mu)` of length `k` not containing `s_{j+1}` in any reduced
expression is `\binom{r - j - 1 - k}{k}`. -/
theorem card_weylAlternationSet_length_not_mem_right {j k : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) :
    ((weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega))).filter
      fun w ↦ weylLengthTypeA r hr w = k ∧
        ¬ containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega)).card =
      Nat.choose (r - j - 1 - k) k := by
  have hunion : Finset.Icc 2 (1 - 1) ∪ Finset.Icc (j + 1) (r - 1) =
      Finset.Icc (j + 1) (r - 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [card_filter_weylAlternationSet_eq_card_filter_nonconsecutiveIcc r hr le_rfl hj1 (by omega)
    (by omega) (by omega) hunion
    (fun w ↦ ¬ containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega))
    (fun S ↦ j + 1 ∉ S)
    (fun S hsub hnc ↦ not_congr <| containsSimpleReflTypeA_weylProdOfSubset_iff r hr
      (fun x hx ↦ by
        have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      hnc (by omega) (by omega))]
  by_cases hjr' : j = r - 1
  · rw [hjr']
    rcases k with _ | k
    · have hsingle : ((nonconsecutiveIccOfCard (r - 1 + 1) (r - 1) 0).filter
          fun S ↦ r - 1 + 1 ∉ S) = {∅} := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _, hcard⟩, _⟩; exact Finset.card_eq_zero.mp hcard
        · rintro rfl
          exact ⟨⟨Finset.empty_subset _, isNonconsecutive_empty, rfl⟩, Finset.notMem_empty _⟩
      rw [hsingle, Finset.card_singleton]
      simp
    · have hemp : ((nonconsecutiveIccOfCard (r - 1 + 1) (r - 1) (k + 1)).filter
          fun S ↦ r - 1 + 1 ∉ S) = ∅ := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hsub, _, hcard⟩ _
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have := Finset.mem_Icc.mp (hsub hx)
        omega
      rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have hj_lt : j + 1 ≤ r - 1 := by omega
    rw [card_nonconsecutiveIccOfCard_not_mem_left (by omega : 1 ≤ j + 1) hj_lt]
    rw [Nat.sub_add_cancel hr]
    have h_idx : r - (j + 1) = r - j - 1 := by omega
    rw [h_idx]

/-- **Repaired Lemma 3.1 (left factor, containing `s_{i-1}`)**:
For `\mu = \alpha_i + \dots + \alpha_r` (`2 \le i \le r`), the number of elements of
`\mathcal{A}(\tilde{\alpha}, \mu)` of length `k` containing `s_{i-1}` in a reduced expression
is `0` when `i = 2` or `k = 0`, and `\binom{i - 2 - k}{k - 1}` when `3 \le i` and `k \ge 1`. -/
theorem card_weylAlternationSet_length_mem_left {i k : ℕ} (hi2 : 2 ≤ i) (hir : i ≤ r) :
    ((weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl)).filter
      fun w ↦ weylLengthTypeA r hr w = k ∧
        containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega)).card =
      if i = 2 ∨ k = 0 then 0 else Nat.choose (i - 2 - k) (k - 1) := by
  have hunion : Finset.Icc 2 (i - 1) ∪ Finset.Icc (r + 1) (r - 1) = Finset.Icc 2 (i - 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [card_filter_weylAlternationSet_eq_card_filter_nonconsecutiveIcc r hr (by omega) hir le_rfl
    (by omega) (by omega) hunion
    (fun w ↦ containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega))
    (fun S ↦ i - 1 ∈ S)
    (fun S hsub hnc ↦ containsSimpleReflTypeA_weylProdOfSubset_iff r hr
      (fun x hx ↦ by
        have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      hnc (by omega) (by omega))]
  by_cases hi2_eq : i = 2
  · rw [ite_eq_left (Or.inl hi2_eq), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hmem
    rw [mem_nonconsecutiveIccOfCard_iff] at hS
    have := Finset.mem_Icc.mp (hS.1 hmem)
    omega
  · rcases k with _ | k
    · rw [ite_eq_left (Or.inr rfl), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hmem
      rw [mem_nonconsecutiveIccOfCard_iff] at hS
      rw [Finset.card_eq_zero.mp hS.2.2] at hmem
      exact Finset.notMem_empty _ hmem
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel k 1]
      rw [card_nonconsecutiveIccOfCard_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1)]
      congr 1
      omega

/-- **Repaired Lemma 3.1 (left factor, omitting `s_{i-1}`)**:
For `\mu = \alpha_i + \dots + \alpha_r` (`2 \le i \le r`), the number of elements of
`\mathcal{A}(\tilde{\alpha}, \mu)` of length `k` not containing `s_{i-1}` in any reduced
expression is `\binom{i - 2 - k}{k}`. -/
theorem card_weylAlternationSet_length_not_mem_left {i k : ℕ} (hi2 : 2 ≤ i) (hir : i ≤ r) :
    ((weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl)).filter
      fun w ↦ weylLengthTypeA r hr w = k ∧
        ¬ containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega)).card =
      Nat.choose (i - 2 - k) k := by
  have hunion : Finset.Icc 2 (i - 1) ∪ Finset.Icc (r + 1) (r - 1) = Finset.Icc 2 (i - 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [card_filter_weylAlternationSet_eq_card_filter_nonconsecutiveIcc r hr (by omega) hir le_rfl
    (by omega) (by omega) hunion
    (fun w ↦ ¬ containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega))
    (fun S ↦ i - 1 ∉ S)
    (fun S hsub hnc ↦ not_congr <| containsSimpleReflTypeA_weylProdOfSubset_iff r hr
      (fun x hx ↦ by
        have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      hnc (by omega) (by omega))]
  by_cases hi2' : i = 2
  · rw [hi2']
    rcases k with _ | k
    · have hsingle : ((nonconsecutiveIccOfCard 2 (2 - 1) 0).filter fun S ↦ 2 - 1 ∉ S) = {∅} := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _, hcard⟩, _⟩; exact Finset.card_eq_zero.mp hcard
        · rintro rfl
          exact ⟨⟨Finset.empty_subset _, isNonconsecutive_empty, rfl⟩, Finset.notMem_empty _⟩
      rw [hsingle, Finset.card_singleton]
      simp
    · have hemp : ((nonconsecutiveIccOfCard 2 (2 - 1) (k + 1)).filter
          fun S ↦ 2 - 1 ∉ S) = ∅ := by
        ext S
        simp only [Finset.mem_filter, mem_nonconsecutiveIccOfCard_iff, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hsub, _, hcard⟩ _
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have := Finset.mem_Icc.mp (hsub hx)
        omega
      rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have hi_gt : 3 ≤ i := by omega
    rw [card_nonconsecutiveIccOfCard_not_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1)]
    have h_idx : i - 1 + 1 - 2 = i - 2 := by omega
    rw [h_idx]

private lemma image_add_two_mul_props {a lo hi m : ℕ} (hlo : lo ≤ a)
    (hhi : ∀ t < m, a + 2 * t ≤ hi) :
    let S := (Finset.range m).image fun t ↦ a + 2 * t
    S ⊆ Finset.Icc lo hi ∧ IsNonconsecutive S ∧ S.card = m := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    exact Finset.mem_Icc.mpr ⟨by omega, hhi t ht⟩
  · rw [isNonconsecutive_iff_forall_ne]
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t₂, _, rfl⟩
    omega
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]

private lemma image_sub_two_mul_props {a lo hi m : ℕ} (hhi : a ≤ hi)
    (hlo : ∀ t < m, lo + 2 * t ≤ a) :
    let S := (Finset.range m).image fun t ↦ a - 2 * t
    S ⊆ Finset.Icc lo hi ∧ IsNonconsecutive S ∧ S.card = m := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    have := hlo t ht
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [isNonconsecutive_iff_forall_ne]
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t₂, ht₂, rfl⟩
    rw [Finset.mem_range] at ht₁ ht₂
    have := hlo t₁ ht₁
    have := hlo t₂ ht₂
    omega
  · rw [Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have := hlo t₁ ht₁
      have := hlo t₂ ht₂
      omega), Finset.card_range]

/-- **Lemma 3.2 (right factor, `s_{j+1}` boundary emptiness)**:
When `j = r - 1` (`1 \le j`), no element of
`\mathcal{A}(\tilde{\alpha}, \alpha_1 + \dots + \alpha_j)` contains `s_{j+1}` in a reduced
expression, so the filtered subset is empty. -/
theorem weylAlternationSet_mem_right_eq_empty {j : ℕ} (hj1 : 1 ≤ j) (hjr : j = r - 1) :
    ((weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega))).filter
      fun w ↦ containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro w hw hcont
  rw [mem_weylAlternationSet_iff_exists_nonconsecutive] at hw
  rcases hw with ⟨S, hsub, hnc, rfl⟩
  have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
    rcases Finset.mem_union.mp (hsub hx) with h | h <;>
      have := Finset.mem_Icc.mp h <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmem := (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
    (by omega) (by omega)).mp hcont
  rcases Finset.mem_union.mp (hsub hmem) with h | h <;>
    have := Finset.mem_Icc.mp h <;> omega

/-- **Repaired Lemma 3.2 (right factor, `s_{j+1}` present)**:
For `\mu = \alpha_1 + \dots + \alpha_j` with `1 \le j \le r - 2`, the subset of
`\mathcal{A}(\tilde{\alpha}, \mu)` consisting of elements whose reduced expression contains
`s_{j+1}` is nonempty and has maximum Coxeter length `\lfloor (r - j) / 2 \rfloor =
1 + \lfloor (r - j - 2) / 2 \rfloor`. -/
theorem max_length_weylAlternationSet_mem_right {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r - 2) :
    (∀ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega)),
      containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega) →
      weylLengthTypeA r hr w ≤ (r - j) / 2) ∧
    (∃ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega)),
      containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega) ∧
      weylLengthTypeA r hr w = (r - j) / 2) := by
  constructor
  · intro w hw hcont
    rw [mem_weylAlternationSet_iff_exists_nonconsecutive] at hw
    rcases hw with ⟨S, hsub, hnc, rfl⟩
    have hsub_right : S ⊆ Finset.Icc (j + 1) (r - 1) := fun x hx ↦ by
      rcases Finset.mem_union.mp (hsub hx) with h | h
      · have := Finset.mem_Icc.mp h; omega
      · exact h
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub_right hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj1S : j + 1 ∈ S :=
      (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc (by omega) (by omega)).mp hcont
    rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc]
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j + 1, hj1S⟩
    have hne0 :
        ((nonconsecutiveIccOfCard (j + 1) (r - 1) S.card).filter fun T ↦ j + 1 ∈ T).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr ⟨mem_nonconsecutiveIccOfCard_iff.mpr
        ⟨hsub_right, hnc, rfl⟩, hj1S⟩⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
    rw [hk, card_nonconsecutiveIccOfCard_mem_left (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ r - 1)]
      at hne0
    have hle : k ≤ (r - 1) - (j + 1) - k := by
      by_contra hlt
      exact hne0 (Nat.choose_eq_zero_of_lt (by omega))
    omega
  · let m := (r - j) / 2
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hsub, hnc, hcard⟩ :=
      image_add_two_mul_props (a := j + 1) (lo := j + 1) (hi := r - 1) (m := m) le_rfl
        (fun t ht ↦ by omega)
    let S := (Finset.range m).image fun t ↦ j + 1 + 2 * t
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj1S : j + 1 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm1, by omega⟩
    refine ⟨weylProdOfSubset r hr S, ?_, ?_, ?_⟩
    · rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
      exact ⟨S, hsub.trans Finset.subset_union_right, hnc, rfl⟩
    · exact (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
        (by omega) (by omega)).mpr hj1S
    · rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc, hcard]

/-- **Lemma 3.2 (left factor, `s_{i-1}` boundary emptiness)**:
When `i = 2` (`i \le r`), no element of `\mathcal{A}(\tilde{\alpha}, \alpha_i + \dots + \alpha_r)`
contains `s_{i-1}` in a reduced expression, so the filtered subset is empty. -/
theorem weylAlternationSet_mem_left_eq_empty {i : ℕ} (hi2 : i = 2) (hir : i ≤ r) :
    ((weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl)).filter
      fun w ↦ containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro w hw hcont
  rw [mem_weylAlternationSet_iff_exists_nonconsecutive] at hw
  rcases hw with ⟨S, hsub, hnc, rfl⟩
  have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
    rcases Finset.mem_union.mp (hsub hx) with h | h <;>
      have := Finset.mem_Icc.mp h <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmem := (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
    (by omega) (by omega)).mp hcont
  rcases Finset.mem_union.mp (hsub hmem) with h | h <;>
    have := Finset.mem_Icc.mp h <;> omega

/-- **Repaired Lemma 3.2 (left factor, `s_{i-1}` present)**:
For `\mu = \alpha_i + \dots + \alpha_r` with `3 \le i \le r`, the subset of
`\mathcal{A}(\tilde{\alpha}, \mu)` consisting of elements whose reduced expression contains
`s_{i-1}` is nonempty and has maximum Coxeter length `\lfloor (i - 1) / 2 \rfloor =
1 + \lfloor (i - 3) / 2 \rfloor`. -/
theorem max_length_weylAlternationSet_mem_left {i : ℕ} (hi3 : 3 ≤ i) (hir : i ≤ r) :
    (∀ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl),
      containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega) →
      weylLengthTypeA r hr w ≤ (i - 1) / 2) ∧
    (∃ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl),
      containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega) ∧
      weylLengthTypeA r hr w = (i - 1) / 2) := by
  constructor
  · intro w hw hcont
    rw [mem_weylAlternationSet_iff_exists_nonconsecutive] at hw
    rcases hw with ⟨S, hsub, hnc, rfl⟩
    have hsub_left : S ⊆ Finset.Icc 2 (i - 1) := fun x hx ↦ by
      rcases Finset.mem_union.mp (hsub hx) with h | h
      · exact h
      · have := Finset.mem_Icc.mp h; omega
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub_left hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi1S : i - 1 ∈ S :=
      (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc (by omega) (by omega)).mp hcont
    rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc]
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i - 1, hi1S⟩
    have hne0 : ((nonconsecutiveIccOfCard 2 (i - 1) S.card).filter fun T ↦ i - 1 ∈ T).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr ⟨mem_nonconsecutiveIccOfCard_iff.mpr
        ⟨hsub_left, hnc, rfl⟩, hi1S⟩⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.card ≠ 0)
    rw [hk, card_nonconsecutiveIccOfCard_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1)]
      at hne0
    have hle : k ≤ (i - 1) - 2 - k := by
      by_contra hlt
      exact hne0 (Nat.choose_eq_zero_of_lt (by omega))
    omega
  · let m := (i - 1) / 2
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hsub, hnc, hcard⟩ :=
      image_sub_two_mul_props (a := i - 1) (lo := 2) (hi := i - 1) (m := m) le_rfl
        (fun t ht ↦ by omega)
    let S := (Finset.range m).image fun t ↦ i - 1 - 2 * t
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi1S : i - 1 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm1, by omega⟩
    refine ⟨weylProdOfSubset r hr S, ?_, ?_, ?_⟩
    · rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
      exact ⟨S, hsub.trans Finset.subset_union_left, hnc, rfl⟩
    · exact (containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
        (by omega) (by omega)).mpr hi1S
    · rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc, hcard]

/-- **Lemma 3.2 (right factor, `s_{j+1}` absent)**:
For `\mu = \alpha_1 + \dots + \alpha_j` with `1 \le j \le r - 1`, the subset of
`\mathcal{A}(\tilde{\alpha}, \mu)` consisting of elements whose reduced expression does not
contain `s_{j+1}` is nonempty and has maximum Coxeter length `\lfloor (r - j - 1) / 2 \rfloor`. -/
theorem max_length_weylAlternationSet_not_mem_right {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r - 1) :
    (∀ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega)),
      ¬ containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega) →
      weylLengthTypeA r hr w ≤ (r - j - 1) / 2) ∧
    (∃ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr 1 j le_rfl hj1 (by omega)),
      ¬ containsSimpleReflTypeA r hr w (j + 1) (by omega) (by omega) ∧
      weylLengthTypeA r hr w = (r - j - 1) / 2) := by
  constructor
  · intro w hw hncont
    rw [mem_weylAlternationSet_iff_exists_nonconsecutive] at hw
    rcases hw with ⟨S, hsub, hnc, rfl⟩
    have hsub_right : S ⊆ Finset.Icc (j + 1) (r - 1) := fun x hx ↦ by
      rcases Finset.mem_union.mp (hsub hx) with h | h
      · have := Finset.mem_Icc.mp h; omega
      · exact h
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub_right hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj1S : j + 1 ∉ S := fun hmem ↦
      hncont ((containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
        (by omega) (by omega)).mpr hmem)
    rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc]
    by_cases hS_empty : S = ∅
    · subst hS_empty; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hx_icc := Finset.mem_Icc.mp (hsub_right hx)
      have hne0 :
          ((nonconsecutiveIccOfCard (j + 1) (r - 1) S.card).filter fun T ↦ j + 1 ∉ T).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr ⟨mem_nonconsecutiveIccOfCard_iff.mpr
          ⟨hsub_right, hnc, rfl⟩, hj1S⟩⟩
      rw [card_nonconsecutiveIccOfCard_not_mem_left
        (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ r - 1)] at hne0
      have hle : S.card ≤ r - 1 + 1 - (j + 1) - S.card := by
        by_contra hlt
        exact hne0 (Nat.choose_eq_zero_of_lt (by omega))
      omega
  · let m := (r - j - 1) / 2
    obtain ⟨hsub, hnc, hcard⟩ :=
      image_add_two_mul_props (a := j + 2) (lo := j + 1) (hi := r - 1) (m := m) (by omega)
        (fun t ht ↦ by omega)
    let S := (Finset.range m).image fun t ↦ j + 2 + 2 * t
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj1S : j + 1 ∉ S := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩; omega
    refine ⟨weylProdOfSubset r hr S, ?_, ?_, ?_⟩
    · rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
      exact ⟨S, hsub.trans Finset.subset_union_right, hnc, rfl⟩
    · exact fun hcont ↦ hj1S ((containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
        (by omega) (by omega)).mp hcont)
    · rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc, hcard]

/-- **Lemma 3.2 (left factor, `s_{i-1}` absent)**:
For `\mu = \alpha_i + \dots + \alpha_r` with `2 \le i \le r`, the subset of
`\mathcal{A}(\tilde{\alpha}, \mu)` consisting of elements whose reduced expression does not
contain `s_{i-1}` is nonempty and has maximum Coxeter length `\lfloor (i - 2) / 2 \rfloor`. -/
theorem max_length_weylAlternationSet_not_mem_left {i : ℕ} (hi2 : 2 ≤ i) (hir : i ≤ r) :
    (∀ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl),
      ¬ containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega) →
      weylLengthTypeA r hr w ≤ (i - 2) / 2) ∧
    (∃ w ∈ weylAlternationSet (typeARootSystem r hr) (typeABase r hr)
        (typeAHighestRoot r hr) (typeAPosRoot r hr i r (by omega) hir le_rfl),
      ¬ containsSimpleReflTypeA r hr w (i - 1) (by omega) (by omega) ∧
      weylLengthTypeA r hr w = (i - 2) / 2) := by
  constructor
  · intro w hw hncont
    rw [mem_weylAlternationSet_iff_exists_nonconsecutive] at hw
    rcases hw with ⟨S, hsub, hnc, rfl⟩
    have hsub_left : S ⊆ Finset.Icc 2 (i - 1) := fun x hx ↦ by
      rcases Finset.mem_union.mp (hsub hx) with h | h
      · exact h
      · have := Finset.mem_Icc.mp h; omega
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub_left hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi1S : i - 1 ∉ S := fun hmem ↦
      hncont ((containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
        (by omega) (by omega)).mpr hmem)
    rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc]
    by_cases hS_empty : S = ∅
    · subst hS_empty; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hx_icc := Finset.mem_Icc.mp (hsub_left hx)
      have hne0 : ((nonconsecutiveIccOfCard 2 (i - 1) S.card).filter fun T ↦ i - 1 ∉ T).card ≠ 0 :=
        Finset.card_ne_zero.mpr ⟨S, Finset.mem_filter.mpr ⟨mem_nonconsecutiveIccOfCard_iff.mpr
          ⟨hsub_left, hnc, rfl⟩, hi1S⟩⟩
      rw [card_nonconsecutiveIccOfCard_not_mem_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i - 1)]
        at hne0
      have hle : S.card ≤ i - 1 + 1 - 2 - S.card := by
        by_contra hlt
        exact hne0 (Nat.choose_eq_zero_of_lt (by omega))
      omega
  · let m := (i - 2) / 2
    obtain ⟨hsub, hnc, hcard⟩ :=
      image_sub_two_mul_props (a := i - 2) (lo := 2) (hi := i - 1) (m := m) (by omega)
        (fun t ht ↦ by omega)
    let S := (Finset.range m).image fun t ↦ i - 2 - 2 * t
    have hsub_1r : S ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (hsub hx); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi1S : i - 1 ∉ S := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hval⟩
      rw [Finset.mem_range] at ht
      omega
    refine ⟨weylProdOfSubset r hr S, ?_, ?_, ?_⟩
    · rw [mem_weylAlternationSet_iff_exists_nonconsecutive]
      exact ⟨S, hsub.trans Finset.subset_union_left, hnc, rfl⟩
    · exact fun hcont ↦ hi1S ((containsSimpleReflTypeA_weylProdOfSubset_iff r hr hsub_1r hnc
        (by omega) (by omega)).mp hcont)
    · rw [weylLengthTypeA_weylProdOfSubset r hr hsub_1r hnc, hcard]

end TypeAAlternation

end Papers.arxiv_2312_09986
