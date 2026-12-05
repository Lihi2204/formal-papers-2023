module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Justo Puerto, Antonio M.
   Rodríguez-Chía, Francisco Temprano, "A Mathematical Programming approach to Overlapping
   community detection by cluster's Shapley value", arXiv:2301.10580,
   https://arxiv.org/abs/2301.10580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10580.Defs
public import PaperLib.Optimization.GameTheory.CooperativeGame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cooperative Game Properties of the Weighted Graph Community Game

This module proves the cooperative-game, stability, weight, convexity, and modularity results from
Section 2 of Benati, Puerto, Rodríguez-Chía, and Temprano (`arXiv:2301.10580`) under standard Lean
axioms.

## Main results

- `Papers.arxiv_2301_10580.wgcCharFun_eq_sum_lt`, `Papers.arxiv_2301_10580.wgcCharFun_insert`:
  the ordered-pair sum formula and marginal contribution identity for the WGC characteristic
  function.
- `Papers.arxiv_2301_10580.shapleyValue_wgcGameRestrict`,
  `Papers.arxiv_2301_10580.sum_wgcShapleyPayoff_eq_wgcCharFun`:
  closed-form Shapley value of the restricted WGC game and efficiency identity.
- `Papers.arxiv_2301_10580.isStableCoalition_iff_sum_ge`,
  `Papers.arxiv_2301_10580.isStableCoalition_iff_two_mul`,
  `Papers.arxiv_2301_10580.IsStrictlyStableCoalition.isStableCoalition`,
  `Papers.arxiv_2301_10580.isStrictlyStableCoalition_iff_of_nonneg`,
  `Papers.arxiv_2301_10580.isStableCoalition_univ_of_nonneg`,
  `Papers.arxiv_2301_10580.wgcShapleyPayoff_mono`:
  equivalent characterizations of coalition stability, monotonicity of payoffs, and equivalence
  with stricter internal stability under nonnegative weights.
- `Papers.arxiv_2301_10580.jkWeight_symm`, `Papers.arxiv_2301_10580.jkWeight_nonneg`,
  `Papers.arxiv_2301_10580.jkWeight_eq_of_not_adj`,
  `Papers.arxiv_2301_10580.jkWeight_eq_of_adj_deg_one`,
  `Papers.arxiv_2301_10580.jkWeight_eq_of_adj_one_lt_deg`:
  symmetry, nonnegativity, and branch simplifications of the Jonnalagadda--Kuppusamy weights.
- `Papers.arxiv_2301_10580.wgcCharFun_marginal_mono`,
  `Papers.arxiv_2301_10580.isConvexGame_wgcGame_of_nonneg`,
  `Papers.arxiv_2301_10580.isConvexGame_wgcGame_jkWeight`,
  `Papers.arxiv_2301_10580.not_isConvexGame_wgcGame_of_neg`:
  convexity for nonnegative weights and non-convexity whenever a negative off-diagonal weight
  exists.
- `Papers.arxiv_2301_10580.newmanModularityWeight_symm`,
  `Papers.arxiv_2301_10580.sum_newmanModularityWeight_eq_zero`,
  `Papers.arxiv_2301_10580.exists_neg_newmanModularityWeight_and_nonconvex`:
  symmetry, zero total sum, and concrete non-convexity witness for Newman modularity weights.

## Source correspondence

Corresponds to Section 2 (`templateArxiv.tex`, `\label{chf}`, `\label{eq:stable}`,
`\label{eq:stable_stricter}`, `\label{eq:weights}`, `\label{w_prime}`) of `arXiv:2301.10580`.
-/

namespace Papers.arxiv_2301_10580

open scoped BigOperators

public section

/-! ### Characteristic Function Identities -/

/-- For symmetric weights on a linearly ordered vertex set, the WGC characteristic function equals
the sum over strictly ordered pairs `i < j` in `S`. -/
theorem wgcCharFun_eq_sum_lt {V : Type*} [LinearOrder V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i) (S : Finset V) :
    wgcCharFun W S = ∑ i ∈ S, ∑ j ∈ S with i < j, W i j := by
  rw [wgcCharFun_def]
  have hsplit : ∀ i ∈ S,
      ∑ j ∈ S.erase i, W i j =
        (∑ j ∈ S with i < j, W i j) + ∑ j ∈ S with j < i, W i j := by
    intro i _
    have hdisj : Disjoint (S.filter fun j ↦ i < j) (S.filter fun j ↦ j < i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      exact lt_asymm hj1.2 hj2.2
    have hunion : (S.filter fun j ↦ i < j) ∪ (S.filter fun j ↦ j < i) = S.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hj, hij⟩ | ⟨hj, hji⟩)
        · exact ⟨ne_of_gt hij, hj⟩
        · exact ⟨ne_of_lt hji, hj⟩
      · rintro ⟨hne, hj⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl ⟨hj, hgt⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hsum :
      ∑ i ∈ S, ∑ j ∈ S.erase i, W i j =
        (∑ i ∈ S, ∑ j ∈ S with i < j, W i j) + ∑ i ∈ S, ∑ j ∈ S with j < i, W i j := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap :
      ∑ i ∈ S, ∑ j ∈ S with j < i, W i j = ∑ i ∈ S, ∑ j ∈ S with i < j, W i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hW i j]
  rw [hsum, hswap]
  ring

/-- Marginal contribution of adding a new player `i ∉ S` to coalition `S` in a symmetric WGC
game. -/
theorem wgcCharFun_insert {V : Type*} [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) {S : Finset V} {i : V} (hi : i ∉ S) :
    wgcCharFun W (insert i S) - wgcCharFun W S = ∑ j ∈ S, W i j := by
  rw [wgcCharFun_def, wgcCharFun_def, Finset.sum_insert hi, Finset.erase_insert hi]
  have hterm : ∀ a ∈ S,
      ∑ b ∈ (insert i S).erase a, W a b = W i a + ∑ b ∈ S.erase a, W a b := by
    intro a ha
    have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
    have herase : (insert i S).erase a = insert i (S.erase a) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hba, rfl | hbS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hba, hbS⟩
      · rintro (rfl | ⟨hba, hbS⟩)
        · exact ⟨hai.symm, Or.inl rfl⟩
        · exact ⟨hba, Or.inr hbS⟩
    have hi_erase : i ∉ S.erase a := fun h ↦ hi (Finset.mem_of_mem_erase h)
    rw [herase, Finset.sum_insert hi_erase, hW a i]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  ring

/-! ### Shapley Value of the Restricted WGC Game -/

/-- Pair unanimity game assigning `1` to coalitions containing both `a` and `b`, and `0`
otherwise. -/
private def pairGame {ι : Type*} [DecidableEq ι] (a b : ι) (T : Finset ι) : ℝ :=
  if a ∈ T ∧ b ∈ T then 1 else 0

private theorem shapleyValue_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset α) (f : α → Finset ι → ℝ) (i : ι) :
    GameTheory.shapleyValue (fun T ↦ ∑ a ∈ A, f a T) i =
      ∑ a ∈ A, GameTheory.shapleyValue (f a) i := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact GameTheory.shapleyValue_zero i
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [GameTheory.shapleyValue_add, ih]

private theorem shapleyValue_pairGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (i : ι) :
    GameTheory.shapleyValue (pairGame a b) i = if i = a ∨ i = b then (1 / 2 : ℝ) else 0 := by
  have hdummy : ∀ x : ι, x ≠ a → x ≠ b → GameTheory.shapleyValue (pairGame a b) x = 0 := by
    intro x hxa hxb
    apply (GameTheory.isDummyAllocation_iff.mp (GameTheory.isDummyAllocation_shapleyValue _)) x
    intro T _
    simp only [pairGame, Finset.mem_insert, hxa.symm, hxb.symm, false_or]
  have hsymm : GameTheory.shapleyValue (pairGame a b) a =
      GameTheory.shapleyValue (pairGame a b) b := by
    apply (GameTheory.isSymmetricAllocation_iff.mp
      (GameTheory.isSymmetricAllocation_shapleyValue _)) a b
    intro T haT hbT
    simp only [pairGame, Finset.mem_insert, true_or, true_and, and_true, hab, hab.symm, false_or,
      haT, hbT]
  have heff : ∑ x : ι, GameTheory.shapleyValue (pairGame a b) x = 1 := by
    have h := GameTheory.isEfficientAllocation_iff.mp
      (GameTheory.isEfficientAllocation_shapleyValue (pairGame a b))
    have huniv : pairGame a b Finset.univ = 1 := by simp [pairGame]
    have hempty : pairGame a b ∅ = 0 := by simp [pairGame]
    linarith
  have hsum_pair :
      ∑ x : ι, GameTheory.shapleyValue (pairGame a b) x =
        GameTheory.shapleyValue (pairGame a b) a + GameTheory.shapleyValue (pairGame a b) b := by
    have hsub : ({a, b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hab]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hdummy x hx.1 hx.2
  have ha_val : GameTheory.shapleyValue (pairGame a b) a = 1 / 2 := by linarith
  have hb_val : GameTheory.shapleyValue (pairGame a b) b = 1 / 2 := by linarith
  split_ifs with h
  · rcases h with rfl | rfl
    · exact ha_val
    · exact hb_val
  · push Not at h
    exact hdummy i h.1 h.2

/-- The Shapley value of the WGC game restricted to a coalition `S` equals the closed-form payoff
`\varphi_i(S) = \frac{1}{2} \sum_{j \in S \setminus \{i\}} W_{ij}`. -/
theorem shapleyValue_wgcGameRestrict {V : Type*} [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (S : Finset V) (i : S) :
    GameTheory.shapleyValue (wgcGameRestrict W S) i = wgcShapleyPayoff W S i.1 := by
  have hfun : wgcGameRestrict W S =
      fun T : Finset S ↦
        (1 / 2 : ℝ) * ∑ a : S, ∑ b ∈ Finset.univ.erase a, W a.1 b.1 * pairGame a b T := by
    funext T
    rw [wgcGameRestrict_def, wgcCharFun_def]
    congr 1
    have hmap :
        ∑ x ∈ T.map (Function.Embedding.subtype fun v ↦ v ∈ S),
          ∑ y ∈ (T.map (Function.Embedding.subtype fun v ↦ v ∈ S)).erase x, W x y =
          ∑ a ∈ T, ∑ b ∈ T.erase a, W a.1 b.1 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have her :
          (T.map (Function.Embedding.subtype fun v ↦ v ∈ S)).erase a.1 =
            (T.erase a).map (Function.Embedding.subtype fun v ↦ v ∈ S) := by
        ext v
        simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.subtype_apply]
        constructor
        · rintro ⟨hva, ⟨b, hbT, rfl⟩⟩
          exact ⟨b, ⟨fun hba ↦ hva (congrArg Subtype.val hba), hbT⟩, rfl⟩
        · rintro ⟨b, ⟨hba, hbT⟩, rfl⟩
          exact ⟨fun h ↦ hba (Subtype.ext h), ⟨b, hbT, rfl⟩⟩
      simp only [Function.Embedding.subtype_apply]
      rw [her, Finset.sum_map]
      rfl
    rw [hmap]
    have hinner : ∀ a : S,
        ∑ b ∈ Finset.univ.erase a, W a.1 b.1 * pairGame a b T =
          if a ∈ T then ∑ b ∈ T.erase a, W a.1 b.1 else 0 := by
      intro a
      by_cases haT : a ∈ T
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd haT h)]
        have hsub : T.erase a ⊆ Finset.univ.erase a :=
          Finset.erase_subset_erase a (Finset.subset_univ T)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbT : b ∈ T := Finset.mem_of_mem_erase hb
          simp [pairGame, haT, hbT]
        · intro b hb hbn
          have hbT : b ∉ T := by
            intro hbT
            exact hbn (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, hbT⟩)
          simp [pairGame, hbT]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h haT)]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [pairGame, haT]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hfun, GameTheory.shapleyValue_smul, shapleyValue_sum]
  have hrow : ∀ a : S,
      GameTheory.shapleyValue
        (fun T ↦ ∑ b ∈ Finset.univ.erase a, W a.1 b.1 * pairGame a b T) i =
        ∑ b ∈ Finset.univ.erase a,
          W a.1 b.1 * (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) := by
    intro a
    rw [shapleyValue_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [GameTheory.shapleyValue_smul]
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    rw [shapleyValue_pairGame hab i]
  simp_rw [hrow]
  have hsplit_if : ∀ a : S, ∀ b ∈ Finset.univ.erase a,
      W a.1 b.1 * (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) =
        (if i = a then (1 / 2 : ℝ) * W a.1 b.1 else 0) +
          (if i = b then (1 / 2 : ℝ) * W a.1 b.1 else 0) := by
    intro a b hb
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    by_cases hia : i = a
    · subst hia
      have hib : i ≠ b := hab
      simp [hib, mul_comm]
    · by_cases hib : i = b
      · subst hib
        simp [hia, mul_comm]
      · simp [hia, hib]
  have hsum_eq :
      ∑ a : S, ∑ b ∈ Finset.univ.erase a,
        W a.1 b.1 * (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) =
        ∑ b ∈ Finset.univ.erase i, W i.1 b.1 := by
    have h1 :
        ∑ a : S, ∑ b ∈ Finset.univ.erase a,
          W a.1 b.1 * (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) =
          (∑ a : S, ∑ b ∈ Finset.univ.erase a, if i = a then (1 / 2 : ℝ) * W a.1 b.1 else 0) +
            ∑ a : S, ∑ b ∈ Finset.univ.erase a,
              if i = b then (1 / 2 : ℝ) * W a.1 b.1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb ↦ hsplit_if a b hb
    have hfirst :
        ∑ a : S, ∑ b ∈ Finset.univ.erase a, (if i = a then (1 / 2 : ℝ) * W a.1 b.1 else 0) =
          (1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase i, W i.1 b.1 := by
      have ha : ∀ a : S,
          ∑ b ∈ Finset.univ.erase a, (if i = a then (1 / 2 : ℝ) * W a.1 b.1 else 0) =
            if a = i then (1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase a, W a.1 b.1 else 0 := by
        intro a
        by_cases hai : a = i
        · subst hai
          simp only [↓reduceIte, Finset.mul_sum]
        · have hia : i ≠ a := fun h ↦ hai h.symm
          simp [hai, hia]
      simp_rw [ha]
      simp
    have hsecond :
        ∑ a : S, ∑ b ∈ Finset.univ.erase a, (if i = b then (1 / 2 : ℝ) * W a.1 b.1 else 0) =
          (1 / 2 : ℝ) * ∑ a ∈ Finset.univ.erase i, W i.1 a.1 := by
      have ha : ∀ a : S,
          ∑ b ∈ Finset.univ.erase a, (if i = b then (1 / 2 : ℝ) * W a.1 b.1 else 0) =
            if a ≠ i then (1 / 2 : ℝ) * W i.1 a.1 else 0 := by
        intro a
        by_cases hai : a = i
        · subst hai
          have hzero : ∀ b ∈ Finset.univ.erase a,
              (if a = b then (1 / 2 : ℝ) * W a.1 b.1 else 0) = 0 := by
            intro b hb
            have hba : a ≠ b := (Finset.mem_erase.mp hb).1.symm
            simp [hba]
          rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
          simp
        · have hi_mem : i ∈ Finset.univ.erase a :=
            Finset.mem_erase.mpr ⟨fun h ↦ hai h.symm, Finset.mem_univ i⟩
          rw [Finset.sum_eq_single i]
          · simp [hai, hW a.1 i.1]
          · intro b _ hbi
            simp [hbi.symm]
          · intro hi_not
            exact absurd hi_mem hi_not
      simp_rw [ha]
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp
    rw [h1, hfirst, hsecond]
    ring
  rw [hsum_eq, wgcShapleyPayoff_def]
  congr 1
  have hbij :
      ∑ b ∈ Finset.univ.erase i, W i.1 b.1 = ∑ j ∈ S.erase i.1, W i.1 j := by
    refine Finset.sum_bij (fun b _ ↦ b.1) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.2⟩
    · intro b₁ _ b₂ _ h
      exact Subtype.ext h
    · intro j hj
      have hj' := Finset.mem_erase.mp hj
      exact ⟨⟨j, hj'.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ hj'.1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩
    · intro _ _
      rfl
  exact hbij

/-- Efficiency of the closed-form WGC Shapley payoffs: they sum to the coalition value. -/
theorem sum_wgcShapleyPayoff_eq_wgcCharFun {V : Type*} [DecidableEq V]
    (W : V → V → ℝ) (S : Finset V) :
    ∑ i ∈ S, wgcShapleyPayoff W S i = wgcCharFun W S := by
  simp only [wgcShapleyPayoff_def, wgcCharFun_def, Finset.mul_sum]

/-! ### Stability Properties -/

/-- A coalition `S` is stable if and only if for every member `i ∈ S`, its total weight to
`S \ {i}` is at least its total weight to the complement `V \ S`. -/
theorem isStableCoalition_iff_sum_ge {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {S : Finset V} :
    IsStableCoalition W S ↔
      ∀ i ∈ S, ∑ j ∈ Finset.univ \ S, W i j ≤ ∑ j ∈ S.erase i, W i j := by
  rw [isStableCoalition_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
  have hi_not : i ∉ Finset.univ \ S := by
    simp [hi]
  rw [Finset.erase_insert hi_not]
  constructor <;> intro h <;> linarith

/-- Linearized stability characterization: `S` is stable if and only if every `i ∈ S` achieves at
least half of its total incident weight inside `S \ {i}`. -/
theorem isStableCoalition_iff_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {S : Finset V} :
    IsStableCoalition W S ↔
      ∀ i ∈ S, (∑ j ∈ Finset.univ.erase i, W i j) / 2 ≤ ∑ j ∈ S.erase i, W i j := by
  rw [isStableCoalition_iff_sum_ge]
  refine forall₂_congr fun i hi ↦ ?_
  have hdisj : Disjoint (S.erase i) (Finset.univ \ S) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
  have hunion : S.erase i ∪ (Finset.univ \ S) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
      and_true]
    constructor
    · rintro (⟨hji, _⟩ | hjS)
      · exact hji
      · exact fun h ↦ hjS (h ▸ hi)
    · intro hji
      by_cases hjS : j ∈ S
      · exact Or.inl ⟨hji, hjS⟩
      · exact Or.inr hjS
  have htot :
      ∑ j ∈ Finset.univ.erase i, W i j =
        (∑ j ∈ S.erase i, W i j) + ∑ j ∈ Finset.univ \ S, W i j := by
    rw [← hunion, Finset.sum_union hdisj]
  rw [htot]
  constructor <;> intro h <;> linarith

/-- Under nonnegative off-diagonal weights, the WGC Shapley payoff of any player is monotone with
respect to coalition inclusion. -/
theorem wgcShapleyPayoff_mono {V : Type*} [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ a b, a ≠ b → 0 ≤ W a b) {S T : Finset V} (hST : S ⊆ T) (i : V) :
    wgcShapleyPayoff W S i ≤ wgcShapleyPayoff W T i := by
  rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
  have hsub : S.erase i ⊆ T.erase i := Finset.erase_subset_erase i hST
  have hsum : ∑ j ∈ S.erase i, W i j ≤ ∑ j ∈ T.erase i, W i j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
      hW i j (Finset.ne_of_mem_erase hj).symm
  linarith

/-- Stricter internal stability implies stability against the full complement. -/
theorem IsStrictlyStableCoalition.isStableCoalition {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {S : Finset V} (h : IsStrictlyStableCoalition W S) :
    IsStableCoalition W S := by
  rw [isStableCoalition_iff]
  intro i hi
  exact (isStrictlyStableCoalition_iff.mp h) i hi (Finset.univ \ S) Finset.Subset.rfl

/-- Under nonnegative off-diagonal weights, stricter internal stability and stability are
equivalent. -/
theorem isStrictlyStableCoalition_iff_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {S : Finset V} :
    IsStrictlyStableCoalition W S ↔ IsStableCoalition W S := by
  constructor
  · exact IsStrictlyStableCoalition.isStableCoalition
  · intro hS
    rw [isStrictlyStableCoalition_iff]
    intro i hi S' hS'
    have hsub : insert i S' ⊆ insert i (Finset.univ \ S) :=
      Finset.insert_subset_insert i hS'
    exact (wgcShapleyPayoff_mono hW hsub i).trans ((isStableCoalition_iff.mp hS) i hi)

/-- Under nonnegative off-diagonal weights, the grand coalition is always stable. -/
theorem isStableCoalition_univ_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W i j) :
    IsStableCoalition W Finset.univ := by
  rw [isStableCoalition_iff_sum_ge]
  intro i _
  simp only [Finset.sdiff_self, Finset.sum_empty]
  exact Finset.sum_nonneg fun j hj ↦ hW i j (Finset.ne_of_mem_erase hj).symm

/-! ### Jonnalagadda--Kuppusamy Topological Weights -/

/-- The Jonnalagadda--Kuppusamy topological weight matrix is symmetric. -/
theorem jkWeight_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    jkWeight G i j = jkWeight G j i := by
  rw [jkWeight_def, jkWeight_def]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    have h1 : (1 ≤ G.degree i ∧ 1 ≤ G.degree j ∧ ¬ G.Adj i j) ↔
        (1 ≤ G.degree j ∧ 1 ≤ G.degree i ∧ ¬ G.Adj j i) := by
      rw [G.adj_comm]; tauto
    have h2 : ((G.degree i = 1 ∨ G.degree j = 1) ∧ G.Adj i j) ↔
        ((G.degree j = 1 ∨ G.degree i = 1) ∧ G.Adj j i) := by
      rw [G.adj_comm]; tauto
    have h3 : (1 < G.degree i ∧ 1 < G.degree j ∧ G.Adj i j) ↔
        (1 < G.degree j ∧ 1 < G.degree i ∧ G.Adj j i) := by
      rw [G.adj_comm]; tauto
    simp only [hij, hji, ↓reduceIte, h1, h2, h3, neighborhoodRatio_comm, partitionRatio_comm]

/-- Every Jonnalagadda--Kuppusamy topological weight is nonnegative. -/
theorem jkWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ jkWeight G i j := by
  rw [jkWeight_def]
  have hp : 0 ≤ partitionRatio (G.degree i) (G.degree j) :=
    partitionRatio_nonneg (G.degree i) (G.degree j)
  have hcn_sub :
      neighborhoodRatio G i j - partitionRatio (G.degree i) (G.degree j) =
        (commonNeighborCount G i j : ℝ) * partitionRatio (G.degree i) (G.degree j) := by
    rw [neighborhoodRatio_def]
    ring
  have hcn_nonneg : 0 ≤ neighborhoodRatio G i j := by
    rw [neighborhoodRatio_def]
    positivity
  split_ifs
  · exact le_rfl
  · rw [hcn_sub]
    positivity
  · exact hp
  · linarith
  · exact le_rfl

/-- Simplified Jonnalagadda--Kuppusamy weight formula for distinct non-adjacent vertices of
positive degree. -/
theorem jkWeight_eq_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (hne : i ≠ j)
    (hi : 1 ≤ G.degree i) (hj : 1 ≤ G.degree j) (hnadj : ¬ G.Adj i j) :
    jkWeight G i j =
      (commonNeighborCount G i j : ℝ) * partitionRatio (G.degree i) (G.degree j) / 4 := by
  rw [jkWeight_def]
  simp only [hne, hi, hj, hnadj, not_false_eq_true, and_self, ↓reduceIte, neighborhoodRatio_def]
  ring

/-- Simplified Jonnalagadda--Kuppusamy weight formula for adjacent vertices when at least one has
degree `1`. -/
theorem jkWeight_eq_of_adj_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V}
    (hadj : G.Adj i j) (hdeg : G.degree i = 1 ∨ G.degree j = 1) :
    jkWeight G i j = partitionRatio (G.degree i) (G.degree j) := by
  rw [jkWeight_def]
  simp only [hadj.ne, hadj, not_true_eq_false, and_false, hdeg, and_self, ↓reduceIte]

/-- Simplified Jonnalagadda--Kuppusamy weight formula for adjacent vertices both having degree
greater than `1`. -/
theorem jkWeight_eq_of_adj_one_lt_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V}
    (hadj : G.Adj i j) (hi : 1 < G.degree i) (hj : 1 < G.degree j) :
    jkWeight G i j =
      (2 * (commonNeighborCount G i j : ℝ) + 3) * partitionRatio (G.degree i) (G.degree j) := by
  rw [jkWeight_def]
  have hi1 : G.degree i ≠ 1 := Nat.ne_of_gt hi
  have hj1 : G.degree j ≠ 1 := Nat.ne_of_gt hj
  simp only [hadj.ne, hadj, hi, hj, hi1, hj1, or_self, false_and, not_true_eq_false, and_false,
    and_self, ↓reduceIte, neighborhoodRatio_def]
  ring

/-! ### Convexity and Non-Convexity of WGC Games -/

/-- Monotonicity of marginal contributions for a symmetric WGC game with nonnegative off-diagonal
weights. -/
theorem wgcCharFun_marginal_mono {V : Type*} [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (hW0 : ∀ a b, a ≠ b → 0 ≤ W a b)
    {S T : Finset V} (hST : S ⊆ T) {i : V} (hi : i ∉ T) :
    wgcCharFun W (insert i S) - wgcCharFun W S ≤
      wgcCharFun W (insert i T) - wgcCharFun W T := by
  have hiS : i ∉ S := fun h ↦ hi (hST h)
  rw [wgcCharFun_insert hW hiS, wgcCharFun_insert hW hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun j hj _ ↦
    hW0 i j fun h ↦ hi (h ▸ hj)

/-- A symmetric WGC game with nonnegative off-diagonal weights is a convex cooperative game. -/
theorem isConvexGame_wgcGame_of_nonneg {V : Type*} [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (hW0 : ∀ a b, a ≠ b → 0 ≤ W a b) :
    (wgcGame W).IsConvexGame := by
  rw [GameTheory.CooperativeGame.isConvexGame_iff_marginal_mono]
  intro S T i hST hi
  simp only [wgcGame_apply]
  exact wgcCharFun_marginal_mono hW hW0 hST hi

/-- The WGC game equipped with Jonnalagadda--Kuppusamy topological weights is convex. -/
theorem isConvexGame_wgcGame_jkWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (wgcGame (jkWeight G)).IsConvexGame :=
  isConvexGame_wgcGame_of_nonneg (jkWeight_symm G) (fun a b _ ↦ jkWeight_nonneg G a b)

/-- Whenever a symmetric weight matrix has a strictly negative off-diagonal entry, the resulting
WGC cooperative game is not convex. -/
theorem not_isConvexGame_wgcGame_of_neg {V : Type*} [DecidableEq V]
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a)
    (hneg : ∃ i j, i ≠ j ∧ W i j < 0) :
    ¬ (wgcGame W).IsConvexGame := by
  rcases hneg with ⟨i, j, hij, hlt⟩
  intro hconv
  have hmono := GameTheory.CooperativeGame.isConvexGame_iff_marginal_mono.mp hconv
    ∅ {j} i (Finset.empty_subset _) (by simp [hij])
  simp only [wgcGame_apply] at hmono
  rw [wgcCharFun_insert hW (by simp), wgcCharFun_insert hW (by simp [hij])] at hmono
  simp only [Finset.sum_empty, Finset.sum_singleton] at hmono
  linarith

/-! ### Newman Weighted Modularity Weights -/

/-- Newman weighted modularity weights preserve symmetry of the base weight matrix. -/
theorem newmanModularityWeight_symm {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hW : ∀ a b, W a b = W b a) (i j : V) :
    newmanModularityWeight W i j = newmanModularityWeight W j i := by
  rw [newmanModularityWeight_def, newmanModularityWeight_def, hW i j, mul_comm]

/-- When the total half-weight is nonzero, the Newman weighted modularity matrix has total sum
zero. -/
theorem sum_newmanModularityWeight_eq_zero {V : Type*} [Fintype V]
    {W : V → V → ℝ} (hW : totalHalfWeight W ≠ 0) :
    ∑ i : V, ∑ j : V, newmanModularityWeight W i j = 0 := by
  simp_rw [newmanModularityWeight_def, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have htot : ∑ i : V, ∑ j : V, W i j = 2 * totalHalfWeight W := by
    rw [totalHalfWeight_def]
    ring
  have hdeg : ∑ i : V, vertexWeightSum W i = 2 * totalHalfWeight W := by
    simp_rw [vertexWeightSum_def]
    exact htot
  rw [htot, hdeg]
  have h2W : 2 * totalHalfWeight W ≠ 0 := mul_ne_zero two_ne_zero hW
  rw [mul_div_cancel_right₀ _ h2W, sub_self]

/-- Two disjoint edges `{0, 1}` and `{2, 3}` on `Fin 4`, used as a concrete non-degenerate graph
witnessing negative Newman modularity weights and non-convexity. -/
private def twoEdgesGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

private instance instDecidableRelTwoEdgesGraph : DecidableRel twoEdgesGraph.Adj := by
  intro u v
  change Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  infer_instance

private theorem twoEdgesGraph_degree (v : Fin 4) : twoEdgesGraph.degree v = 1 := by
  fin_cases v <;> decide

private theorem twoEdgesGraph_jkWeight (u v : Fin 4) :
    jkWeight twoEdgesGraph u v =
      if twoEdgesGraph.Adj u v then (2 : ℝ) else 0 := by
  by_cases huv : twoEdgesGraph.Adj u v
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huv h)]
    rw [jkWeight_eq_of_adj_deg_one twoEdgesGraph huv (Or.inl (twoEdgesGraph_degree u))]
    rw [twoEdgesGraph_degree u, twoEdgesGraph_degree v, partitionRatio_def]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)]
    by_cases heq : u = v
    · subst heq
      exact jkWeight_self twoEdgesGraph u
    · have hcn : commonNeighborCount twoEdgesGraph u v = 0 := by
        rw [commonNeighborCount_def]
        revert heq huv
        fin_cases u <;> fin_cases v <;> decide
      rw [jkWeight_eq_of_not_adj twoEdgesGraph heq (by rw [twoEdgesGraph_degree])
        (by rw [twoEdgesGraph_degree]) huv, hcn]
      norm_num

/-- Concrete non-degenerate graph witness on `Fin 4`: the disjoint union of two edges has positive
total Jonnalagadda--Kuppusamy weight, a strictly negative Newman modularity weight between distinct
components, and a non-convex Newman modularity WGC game. -/
theorem exists_neg_newmanModularityWeight_and_nonconvex :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      0 < totalHalfWeight (jkWeight G) ∧
      (∃ i j : Fin 4, i ≠ j ∧ newmanModularityWeight (jkWeight G) i j < 0) ∧
      ¬ (wgcGame (newmanModularityWeight (jkWeight G))).IsConvexGame := by
  have hrow : ∀ u : Fin 4, vertexWeightSum (jkWeight twoEdgesGraph) u = 2 := by
    intro u
    rw [vertexWeightSum_def]
    simp_rw [twoEdgesGraph_jkWeight]
    fin_cases u <;> simp [twoEdgesGraph]
  have htot : totalHalfWeight (jkWeight twoEdgesGraph) = 4 := by
    rw [totalHalfWeight_def]
    have hsum : ∀ u : Fin 4, ∑ v : Fin 4, jkWeight twoEdgesGraph u v = 2 := by
      intro u
      simpa [vertexWeightSum_def] using hrow u
    simp_rw [hsum]
    norm_num
  have hneg : newmanModularityWeight (jkWeight twoEdgesGraph) 0 2 < 0 := by
    rw [newmanModularityWeight_def, twoEdgesGraph_jkWeight, hrow 0, hrow 2, htot]
    have hnadj : ¬ twoEdgesGraph.Adj 0 2 := by decide
    simp only [hnadj, ↓reduceIte]
    norm_num
  refine ⟨twoEdgesGraph, instDecidableRelTwoEdgesGraph, ?_, ⟨0, 2, by decide, hneg⟩, ?_⟩
  · rw [htot]
    norm_num
  · exact not_isConvexGame_wgcGame_of_neg
      (newmanModularityWeight_symm (jkWeight_symm twoEdgesGraph))
      ⟨0, 2, by decide, hneg⟩

end

end Papers.arxiv_2301_10580
