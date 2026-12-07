module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Yang, "Weak degeneracy of regular
   graphs", arXiv:2309.12670v1, https://arxiv.org/abs/2309.12670v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeakDegeneracy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Odd-Regular Graphs of Low Weak Degeneracy

This module formalizes under standard Lean axioms Section 3 of Yuxuan Yang, *Weak degeneracy of
regular graphs* (`arXiv:2309.12670v2`). For `1 ≤ k`, we construct a nonempty `(2 * k + 1)`-regular
graph `yangOddGraph k` on `YangOddVertex k = (Fin 3 × Fin (yangParamS k)) ⊕ YangV2 k` with deletion
order `yangDeletionOrder k` and greedy `DeleteSave` schedule `yangSaveTarget k` witnessing
`(yangOddGraph k).weakDegeneracy ≤ k + 1`, and deduce `exists_odd_regular_weakDegeneracy_le` for all
`k : ℕ` (via `(⊤ : SimpleGraph (Fin 2))` at `k = 0`).

## Main declarations

- `Papers.arxiv_2309_12670.yangV2Card`, `Papers.arxiv_2309_12670.yangParamS`,
  `Papers.arxiv_2309_12670.yangParamS_eq`, `Papers.arxiv_2309_12670.YangV2`,
  `Papers.arxiv_2309_12670.card_yangV2`, `Papers.arxiv_2309_12670.YangOddVertex`
- `Papers.arxiv_2309_12670.yangV1Graph`, `Papers.arxiv_2309_12670.yangAbnormalFinset`,
  `Papers.arxiv_2309_12670.card_yangAbnormalFinset`,
  `Papers.arxiv_2309_12670.sum_deficit_yangAbnormalFinset`,
  `Papers.arxiv_2309_12670.yangBoundaryOfV2`, `Papers.arxiv_2309_12670.yangPhi`,
  `Papers.arxiv_2309_12670.card_yangPhi_preimage`
- `Papers.arxiv_2309_12670.yangOddGraph`, `Papers.arxiv_2309_12670.instDecidableAdjYangOddGraph`,
  `Papers.arxiv_2309_12670.yangOddGraph_nonempty`,
  `Papers.arxiv_2309_12670.yangOddGraph_isRegularOfDegree`,
  `Papers.arxiv_2309_12670.yangOddGraph_isIndepSet_V2`
- `Papers.arxiv_2309_12670.yangDeletionOrder`, `Papers.arxiv_2309_12670.yangSaveTarget`,
  `Papers.arxiv_2309_12670.yangOddGraph_V1_earlier_neighbors_le`,
  `Papers.arxiv_2309_12670.yangOddGraph_V1_stepVal_add_earlier_eq`,
  `Papers.arxiv_2309_12670.yangOddGraph_interior_A_stepVal_eq_two`,
  `Papers.arxiv_2309_12670.yangOddGraph_V2_stepVal_pos_after_interior`,
  `Papers.arxiv_2309_12670.yangOddGraph_V2_unsaved_earlier_le`,
  `Papers.arxiv_2309_12670.yangOddGraph_isWeakRemovalSchedule`
- `Papers.arxiv_2309_12670.yangOddGraph_isWeaklyDegenerate`,
  `Papers.arxiv_2309_12670.yangOddGraph_weakDegeneracy_le`,
  `Papers.arxiv_2309_12670.exists_odd_regular_weakDegeneracy_le`

## Source correspondence

Corresponds to `arXiv:2309.12670v2`, Section 3:
- Eq. (3.1) and Figure 1 ($E_1$ on $G[V_1]$): `yangV1Adj`, `yangV1Graph`, `yangV1Graph_adj`.
- Eq. (3.2)–Eq. (3.3) and Figure 2 ($D$, $E_2$, deficit): `yangAbnormalFinset`,
  `card_yangAbnormalFinset`, `card_yangAbnormalSubtype`, `yangBoundaryOfV2`,
  `card_yangBoundaryOfV2_fiber`, `sum_deficit_yangAbnormalFinset`.
- Eq. (3.4) ($|V_2|$, $s$, $\phi$, $E_3$, regularity): `yangV2Card`, `yangV2Card_eq_six_mul_sum`,
  `yangParamS`, `yangParamS_eq`, `YangV2`, `card_yangV2`, `yangPhi`, `card_yangPhi_preimage`,
  `yangOddGraph`, `yangOddGraph_isRegularOfDegree`.
- Lemma 1 and Lemma 2: `yangDeletionOrder`, `yangSaveTarget`,
  `yangOddGraph_V1_earlier_neighbors_le`, `yangOddGraph_V1_stepVal_add_earlier_eq`,
  `yangOddGraph_V1_stepVal_pos_of_lt`, `yangOddGraph_interior_A_stepVal_eq_two`.
- Lemma 3 and Theorem 3 upper bound: `yangOddGraph_isIndepSet_V2`,
  `yangOddGraph_V2_stepVal_pos_after_interior`, `yangOddGraph_V2_unsaved_earlier_le`,
  `yangOddGraph_V2_stepVal_add_unsaved_eq`, `yangOddGraph_isWeakRemovalSchedule`,
  `yangOddGraph_isWeaklyDegenerate`, `yangOddGraph_weakDegeneracy_le`,
  `exists_odd_regular_weakDegeneracy_le`.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2309_12670

/-! ### Size Parameters and Vertex Types -/

/-- Target cardinality `3 * k * (k + 1)` of the auxiliary independent set `V₂`. -/
def yangV2Card (k : ℕ) : ℕ := 3 * k * (k + 1)

/-- Definitional expansion of `yangV2Card`. -/
theorem yangV2Card_def (k : ℕ) : yangV2Card k = 3 * k * (k + 1) := by rfl

/-- Summation identity `yangV2Card k = 6 * ∑ i ∈ Finset.range k, (i + 1)`. -/
theorem yangV2Card_eq_six_mul_sum (k : ℕ) : yangV2Card k = 6 * ∑ i ∈ Finset.range k, (i + 1) := by
  induction k with
  | zero => simp [yangV2Card]
  | succ m ih => rw [Finset.sum_range_succ, Nat.mul_add, ← ih]; unfold yangV2Card; ring

/-- Block length `s = 2 * k + 2 * k * yangV2Card k` of each of the three vertex parts `A, B, C`. -/
def yangParamS (k : ℕ) : ℕ := 2 * k + 2 * k * yangV2Card k

/-- Definitional expansion of `yangParamS`. -/
theorem yangParamS_def (k : ℕ) : yangParamS k = 2 * k + 2 * k * yangV2Card k := by rfl

/-- Polynomial expansion `yangParamS k = 6 * k ^ 3 + 6 * k ^ 2 + 2 * k`. -/
theorem yangParamS_eq (k : ℕ) : yangParamS k = 6 * k ^ 3 + 6 * k ^ 2 + 2 * k := by
  unfold yangParamS yangV2Card; ring

private lemma two_mul_le_yangParamS (k : ℕ) : 2 * k ≤ yangParamS k := Nat.le_add_right _ _

/-- For `1 ≤ k`, `6 ≤ yangV2Card k`. -/
theorem six_le_yangV2Card {k : ℕ} (hk : 1 ≤ k) : 6 ≤ yangV2Card k :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk) (Nat.add_le_add_right hk 1)

/-- For `1 ≤ k`, `2 * k < yangParamS k`. -/
theorem two_mul_lt_yangParamS {k : ℕ} (hk : 1 ≤ k) : 2 * k < yangParamS k := by
  have hv2 := six_le_yangV2Card hk
  have : 0 < 2 * k * yangV2Card k := Nat.mul_pos (by omega) (by omega); unfold yangParamS; omega

/-- Coordinate type for `V₂`, indexing for each block `Fin 3`, side `Bool`, and offset `r : Fin k`
the `k - r.val` pendant neighbors needed to raise degree `k + 1 + r.val` to `2 * k + 1`. -/
abbrev YangV2 (k : ℕ) : Type := Fin 3 × Bool × Σ r : Fin k, Fin (k - r.val)

private lemma two_mul_sum_fin_sub (k : ℕ) : 2 * (∑ r : Fin k, (k - r.val)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]; rw [Nat.mul_add, ih]; ring

/-- The cardinality of `YangV2 k` equals `yangV2Card k = 3 * k * (k + 1)`. -/
theorem card_yangV2 (k : ℕ) : Fintype.card (YangV2 k) = yangV2Card k := by
  simp only [YangV2, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_sigma]
  rw [two_mul_sum_fin_sub, yangV2Card_def, Nat.mul_assoc]

/-- Canonical equivalence `Fin (yangV2Card k) ≃ YangV2 k` obtained from `card_yangV2`. -/
noncomputable def yangV2Equiv (k : ℕ) : Fin (yangV2Card k) ≃ YangV2 k :=
  (Fintype.equivFinOfCardEq (card_yangV2 k)).symm

/-- Disjoint-union vertex type `V(G) = (Fin 3 × Fin (yangParamS k)) ⊕ YangV2 k`. -/
abbrev YangOddVertex (k : ℕ) : Type := (Fin 3 × Fin (yangParamS k)) ⊕ YangV2 k

/-- For `1 ≤ k`, `YangOddVertex k` is nonempty. -/
theorem yangOddGraph_nonempty {k : ℕ} (hk : 1 ≤ k) : Nonempty (YangOddVertex k) :=
  ⟨.inl (0, ⟨0, lt_of_le_of_lt (Nat.zero_le _) (two_mul_lt_yangParamS hk)⟩)⟩

/-! ### Main Block Graph $G[V_1]$, Abnormal Boundary $D$, and Deficit Identity -/

private lemma card_fin_lt_dist_le {s : ℕ} (d : ℕ) (i : Fin s) :
    #(Finset.univ.filter fun j : Fin s ↦
      j < i ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ d) = min d i.val := by
  rw [← Fintype.card_fin (min d i.val), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun x _ ↦ ⟨i.val - 1 - x.val, by have := x.isLt; have := i.isLt; omega⟩)
    (fun x _ ↦ by
      have := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega)
    (fun x₁ _ x₂ _ h ↦ by
      have := x₁.isLt; have := x₂.isLt; have hv := congrArg Fin.val h
      dsimp only at hv; exact Fin.ext (by omega)) (fun j hj ↦ ?_)
  obtain ⟨hji, _⟩ := (Finset.mem_filter.mp hj).2; rw [Fin.lt_def] at hji
  exact ⟨⟨i.val - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩

private lemma card_fin_gt_dist_le {s : ℕ} (d : ℕ) (i : Fin s) :
    #(Finset.univ.filter fun j : Fin s ↦
      i < j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ d) = min d (s - 1 - i.val) := by
  rw [← Fintype.card_fin (min d (s - 1 - i.val)), ← Finset.card_univ]; symm
  refine Finset.card_bij
    (fun x _ ↦ ⟨i.val + 1 + x.val, by have := x.isLt; have := i.isLt; omega⟩)
    (fun x _ ↦ by
      have := x.isLt; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega)
    (fun _ _ _ _ h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
    (fun j hj ↦ ?_)
  obtain ⟨hij, _⟩ := (Finset.mem_filter.mp hj).2; rw [Fin.lt_def] at hij; have := j.isLt
  exact ⟨⟨j.val - 1 - i.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩

private lemma card_fin_dist_le {s : ℕ} (d : ℕ) (i : Fin s) :
    #(Finset.univ.filter fun j : Fin s ↦ j ≠ i ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ d) =
      min d i.val + min d (s - 1 - i.val) := by
  let L := Finset.univ.filter fun j : Fin s ↦ j < i ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ d
  let R := Finset.univ.filter fun j : Fin s ↦ i < j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ d
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hjL hjR ↦
    lt_asymm (Finset.mem_filter.mp hjL).2.1 (Finset.mem_filter.mp hjR).2.1
  rw [show (Finset.univ.filter fun j : Fin s ↦
        j ≠ i ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ d) = L ∪ R by
      ext j; simp only [L, R, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, hd⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨·, hd⟩) (⟨·, hd⟩),
        by rintro (⟨h, hd⟩ | ⟨h, hd⟩) <;> [exact ⟨h.ne, hd⟩; exact ⟨h.ne', hd⟩]⟩,
    Finset.card_union_of_disjoint hdisj, card_fin_lt_dist_le, card_fin_gt_dist_le]

/-- Adjacency relation `E₁` on `V₁ = Fin 3 × Fin (yangParamS k)`: pairs in `A` (`0`) at distance
`[1, k - 1]` (`dist + 1 ≤ k`), pairs in `B` (`1`) or `C` (`2`) at distance `[1, k]` (`dist ≤ k`),
and cross-block edges `aᵢ bᵢ` and `aᵢ cᵢ` at each index `i`. -/
def yangV1Adj (k : ℕ) (u v : Fin 3 × Fin (yangParamS k)) : Prop :=
  if u.1 = v.1 then
    u.2 ≠ v.2 ∧
      if u.1 = 0 then Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) + 1 ≤ k
      else Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) ≤ k
  else u.2 = v.2 ∧ (u.1 = 0 ∨ v.1 = 0)

private lemma yangV1Adj_symm {k : ℕ} {u v : Fin 3 × Fin (yangParamS k)}
    (h : yangV1Adj k u v) : yangV1Adj k v u := by
  rcases u with ⟨b₁, i₁⟩; rcases v with ⟨b₂, i₂⟩
  have hdist : Int.natAbs ((i₂.val : ℤ) - (i₁.val : ℤ)) =
      Int.natAbs ((i₁.val : ℤ) - (i₂.val : ℤ)) := by omega
  unfold yangV1Adj at h ⊢; dsimp only at h ⊢
  by_cases h1 : b₁ = b₂
  · subst h1; simp only [↓reduceIte, hdist] at h ⊢; exact ⟨h.1.symm, h.2⟩
  · simp only [h1, Ne.symm h1, ↓reduceIte] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩

/-- The main block simple graph `G[V₁]` on `Fin 3 × Fin (yangParamS k)` with edge set `E₁`. -/
def yangV1Graph (k : ℕ) : SimpleGraph (Fin 3 × Fin (yangParamS k)) where
  Adj := yangV1Adj k
  symm := ⟨fun _ _ h ↦ yangV1Adj_symm h⟩
  loopless := ⟨fun _ ↦ by simp [yangV1Adj]⟩

/-- Definitional expansion of `yangV1Graph`. -/
theorem yangV1Graph_def (k : ℕ) : (yangV1Graph k).Adj = yangV1Adj k := by rfl

@[simp, grind =] theorem yangV1Graph_adj {k : ℕ} {u v : Fin 3 × Fin (yangParamS k)} :
    (yangV1Graph k).Adj u v ↔ yangV1Adj k u v := by rfl

/-- Decidable adjacency instance on `yangV1Graph k`. -/
instance instDecidableAdjYangV1Graph (k : ℕ) : DecidableRel (yangV1Graph k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (if u.1 = v.1 then
      u.2 ≠ v.2 ∧
        if u.1 = 0 then Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) + 1 ≤ k
        else Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) ≤ k
    else u.2 = v.2 ∧ (u.1 = 0 ∨ v.1 = 0)))

/-- Abnormal boundary finset `D ⊆ V₁` consisting of vertices `(b, i)` whose coordinate `i` lies
within distance `< k` of either end (`i.val < k` or `yangParamS k - k ≤ i.val`). -/
def yangAbnormalFinset (k : ℕ) : Finset (Fin 3 × Fin (yangParamS k)) :=
  Finset.univ.filter fun v ↦ v.2.val < k ∨ yangParamS k - k ≤ v.2.val

@[simp, grind =] theorem mem_yangAbnormalFinset {k : ℕ} {v : Fin 3 × Fin (yangParamS k)} :
    v ∈ yangAbnormalFinset k ↔ v.2.val < k ∨ yangParamS k - k ≤ v.2.val := by
  simp [yangAbnormalFinset]

private def yangBoundaryCoord {k : ℕ} (side : Bool) (r : Fin k) : Fin (yangParamS k) :=
  if side then ⟨yangParamS k - 1 - r.val, by have := two_mul_le_yangParamS k; have := r.isLt; omega⟩
  else ⟨r.val, by have := two_mul_le_yangParamS k; have := r.isLt; omega⟩

/-- Coordinate bijection between `Fin 3 × Bool × Fin k` and `{v // v ∈ yangAbnormalFinset k}`. -/
def yangAbnormalEquiv (k : ℕ) :
    Fin 3 × Bool × Fin k ≃ {v : Fin 3 × Fin (yangParamS k) // v ∈ yangAbnormalFinset k} where
  toFun p := ⟨(p.1, yangBoundaryCoord p.2.1 p.2.2), by
    have := two_mul_le_yangParamS k; have := p.2.2.isLt; rw [mem_yangAbnormalFinset]
    cases p.2.1 <;> simp only [yangBoundaryCoord, Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  invFun v :=
    if hlt : v.1.2.val < k then (v.1.1, false, ⟨v.1.2.val, hlt⟩)
    else (v.1.1, true, ⟨yangParamS k - 1 - v.1.2.val, by
      have := two_mul_le_yangParamS k; have := v.1.2.isLt
      have := mem_yangAbnormalFinset.mp v.2; omega⟩)
  left_inv := fun ⟨_, side, r⟩ ↦ by
    have := two_mul_le_yangParamS k; have hr := r.isLt
    cases side
    · simp only [yangBoundaryCoord, Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte, Fin.eta]
    · simp only [yangBoundaryCoord, ↓reduceIte, show ¬ (yangParamS k - 1 - r.val < k) by omega,
        ↓reduceDIte, Prod.mk.injEq, true_and]
      exact Fin.ext (by dsimp only; omega)
  right_inv := fun ⟨⟨_, i⟩, hi⟩ ↦ by
    by_cases hlt : i.val < k
    · simp only [hlt, ↓reduceDIte, yangBoundaryCoord, Bool.false_eq_true, ↓reduceIte, Fin.eta]
    · simp only [hlt, ↓reduceDIte, yangBoundaryCoord, ↓reduceIte]
      refine Subtype.ext (Prod.ext rfl (Fin.ext ?_))
      dsimp only; have := two_mul_le_yangParamS k; have := i.isLt
      have : i.val < k ∨ yangParamS k - k ≤ i.val := mem_yangAbnormalFinset.mp hi; omega

/-- The abnormal boundary `D` has cardinality `6 * k`. -/
theorem card_yangAbnormalFinset (k : ℕ) : #(yangAbnormalFinset k) = 6 * k := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (yangAbnormalEquiv k)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

/-- Subtype cardinality formulation of `card_yangAbnormalFinset`. -/
theorem card_yangAbnormalSubtype (k : ℕ) :
    Fintype.card {v : Fin 3 × Fin (yangParamS k) // v ∈ yangAbnormalFinset k} = 6 * k := by
  rw [Fintype.card_coe, card_yangAbnormalFinset]

private lemma yangV1Graph_degree_eq {k : ℕ} (hk : 1 ≤ k) (b : Fin 3) (i : Fin (yangParamS k)) :
    (yangV1Graph k).degree (b, i) =
      if b = 0 then min (k - 1) i.val + min (k - 1) (yangParamS k - 1 - i.val) + 2
      else min k i.val + min k (yangParamS k - 1 - i.val) + 1 := by
  rw [SimpleGraph.degree]
  by_cases hb : b = 0
  · subst hb
    let S0 := (Finset.univ.filter fun j : Fin (yangParamS k) ↦
      j ≠ i ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k - 1).image (fun j ↦ ((0 : Fin 3), j))
    let C0 : Finset (Fin 3 × Fin (yangParamS k)) := {(1, i), (2, i)}
    have hdisj : Disjoint S0 C0 := Finset.disjoint_left.mpr fun _ hvS hvC ↦ by
      rcases Finset.mem_image.mp hvS with ⟨_, _, rfl⟩; simp [C0] at hvC
    rw [show (yangV1Graph k).neighborFinset (0, i) = S0 ∪ C0 by
      ext ⟨b', j⟩; by_cases hb' : b' = 0
      · subst hb'
        simp only [mem_neighborFinset, yangV1Graph_adj, yangV1Adj, S0, C0, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_insert, Finset.mem_singleton, ↓reduceIte, (by decide : (0 : Fin 3) ≠ 1),
          (by decide : (0 : Fin 3) ≠ 2), false_and, or_self, or_false]
        exact ⟨fun ⟨hne, _⟩ ↦ ⟨j, ⟨hne.symm, by omega⟩, rfl⟩,
          fun ⟨_, ⟨hne, _⟩, rfl⟩ ↦ ⟨hne.symm, by omega⟩⟩
      · have hb12 : b' = 1 ∨ b' = 2 := by fin_cases b' <;> simp at hb' ⊢
        simp only [mem_neighborFinset, yangV1Graph_adj, yangV1Adj, S0, C0, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_insert, Finset.mem_singleton, Ne.symm hb', ↓reduceIte, true_or, and_true]
        refine ⟨fun hij ↦ by rcases hb12 with rfl | rfl <;> simp [hij], ?_⟩
        rintro (⟨_, _, h0b, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> [exact h0b.elim; rfl; rfl],
      Finset.card_union_of_disjoint hdisj, show #C0 = 2 by simp [C0],
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_fin_dist_le]
    simp only [↓reduceIte]
  · let Sb := (Finset.univ.filter fun j : Fin (yangParamS k) ↦
      j ≠ i ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k).image (fun j ↦ (b, j))
    let Cb : Finset (Fin 3 × Fin (yangParamS k)) := {(0, i)}
    have hdisj : Disjoint Sb Cb := Finset.disjoint_left.mpr fun _ hvS hvC ↦ by
      rcases Finset.mem_image.mp hvS with ⟨_, _, rfl⟩
      exact hb (Prod.mk.inj (Finset.mem_singleton.mp hvC)).1
    rw [show (yangV1Graph k).neighborFinset (b, i) = Sb ∪ Cb by
      ext ⟨b', j⟩; by_cases hbb' : b = b'
      · subst hbb'
        simp only [mem_neighborFinset, yangV1Graph_adj, yangV1Adj, Sb, Cb, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_singleton, ↓reduceIte, hb, false_and, or_false]
        exact ⟨fun ⟨hne, hd⟩ ↦ ⟨j, ⟨hne.symm, hd⟩, rfl⟩,
          fun ⟨_, ⟨hne, hd⟩, rfl⟩ ↦ ⟨hne.symm, hd⟩⟩
      · simp only [mem_neighborFinset, yangV1Graph_adj, yangV1Adj, Sb, Cb, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
          Finset.mem_singleton, hbb', ↓reduceIte, hb, false_or, false_and]
        exact ⟨fun ⟨hij, hb'0⟩ ↦ Or.inr ⟨hb'0, hij.symm⟩,
          by rintro (⟨_, _, h⟩ | ⟨hb'0, hij⟩) <;> [exact h.elim; exact ⟨hij.symm, hb'0⟩]⟩,
      Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_fin_dist_le]
    simp only [hb, ↓reduceIte]

private lemma yangV1Graph_degree_interior_zero {k : ℕ} (hk : 1 ≤ k) {i : Fin (yangParamS k)}
    (hi : k ≤ i.val ∧ i.val < yangParamS k - k) : (yangV1Graph k).degree (0, i) = 2 * k := by
  rw [yangV1Graph_degree_eq hk 0 i]; simp only [↓reduceIte]; omega

private lemma yangV1Graph_degree_interior_ne_zero {k : ℕ} (hk : 1 ≤ k) {b : Fin 3} (hb : b ≠ 0)
    {i : Fin (yangParamS k)} (hi : k ≤ i.val ∧ i.val < yangParamS k - k) :
    (yangV1Graph k).degree (b, i) = 2 * k + 1 := by
  rw [yangV1Graph_degree_eq hk b i]; simp only [hb, ↓reduceIte]; omega

/-- For `1 ≤ k` and abnormal coordinate `p`, `(yangAbnormalEquiv k p).1` has degree
`k + 1 + p.2.2.val` in `yangV1Graph k`. -/
theorem yangV1Graph_degree_abnormal {k : ℕ} (hk : 1 ≤ k) (p : Fin 3 × Bool × Fin k) :
    (yangV1Graph k).degree (yangAbnormalEquiv k p).1 = k + 1 + p.2.2.val := by
  rcases p with ⟨b, side, r⟩; have := two_mul_lt_yangParamS hk; have := r.isLt
  rw [show (yangAbnormalEquiv k (b, side, r)).1 = (b, yangBoundaryCoord side r) from rfl,
    yangV1Graph_degree_eq hk b (yangBoundaryCoord side r)]
  cases side <;> split_ifs <;> simp only [yangBoundaryCoord, ↓reduceIte, Bool.false_eq_true] <;>
    omega

/-- Total degree deficit over `D = yangAbnormalFinset k` equals `Fintype.card (YangV2 k)`
(`= yangV2Card k = 3 * k * (k + 1)`). -/
theorem sum_deficit_yangAbnormalFinset {k : ℕ} (hk : 1 ≤ k) :
    ∑ v ∈ yangAbnormalFinset k, (2 * k + 1 - (yangV1Graph k).degree v) = Fintype.card (YangV2 k) ∧
    ∑ v ∈ yangAbnormalFinset k, (2 * k + 1 - (yangV1Graph k).degree v) = yangV2Card k := by
  have hsum : ∑ v ∈ yangAbnormalFinset k, (2 * k + 1 - (yangV1Graph k).degree v) = yangV2Card k :=
    by
    rw [← Finset.sum_coe_sort (yangAbnormalFinset k),
      ← Equiv.sum_comp (yangAbnormalEquiv k) fun v ↦ 2 * k + 1 - (yangV1Graph k).degree v.1]
    simp_rw [show ∀ p : Fin 3 × Bool × Fin k,
        2 * k + 1 - (yangV1Graph k).degree (yangAbnormalEquiv k p).1 = k - p.2.2.val from fun p ↦
      by rw [yangV1Graph_degree_abnormal hk p]; have := p.2.2.isLt; omega]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    rw [two_mul_sum_fin_sub, yangV2Card_def, Nat.mul_assoc]
  exact ⟨hsum.trans (card_yangV2 k).symm, hsum⟩

/-! ### Pendant Map $E_2$, Balancing Map $\phi$ ($E_3$), `yangOddGraph`, and Regularity -/

/-- Unique neighbor in `D ⊆ V₁` attached to an auxiliary vertex `w : YangV2 k` via edge set `E₂`. -/
def yangBoundaryOfV2 {k : ℕ} (w : YangV2 k) : Fin 3 × Fin (yangParamS k) :=
  (yangAbnormalEquiv k (w.1, w.2.1, w.2.2.1)).1

/-- Every `w : YangV2 k` maps via `yangBoundaryOfV2` into `yangAbnormalFinset k`. -/
theorem yangBoundaryOfV2_mem_abnormal {k : ℕ} (w : YangV2 k) :
    yangBoundaryOfV2 w ∈ yangAbnormalFinset k :=
  (yangAbnormalEquiv k (w.1, w.2.1, w.2.2.1)).2

/-- Each abnormal vertex `v ∈ yangAbnormalFinset k` has `2 * k + 1 - (yangV1Graph k).degree v`
distinct pendant neighbors in `YangV2 k`. -/
theorem card_yangBoundaryOfV2_fiber {k : ℕ} (hk : 1 ≤ k) {v : Fin 3 × Fin (yangParamS k)}
    (hv : v ∈ yangAbnormalFinset k) :
    #(Finset.univ.filter fun w : YangV2 k ↦ yangBoundaryOfV2 w = v) =
      2 * k + 1 - (yangV1Graph k).degree v := by
  let p := (yangAbnormalEquiv k).symm ⟨v, hv⟩
  have hpv : (yangAbnormalEquiv k p).1 = v :=
    congrArg Subtype.val ((yangAbnormalEquiv k).apply_symm_apply ⟨v, hv⟩)
  have hdeg : 2 * k + 1 - (yangV1Graph k).degree v = k - p.2.2.val := by
    rw [← hpv, yangV1Graph_degree_abnormal hk p]; have := p.2.2.isLt; omega
  rw [hdeg, ← Fintype.card_fin (k - p.2.2.val), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun slot _ ↦ ((p.1, p.2.1, ⟨p.2.2, slot⟩) : YangV2 k))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩)
    (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)
    (fun ⟨b, side, ⟨r, slot⟩⟩ hw ↦ ?_)
  have hpeq : (b, side, r) = p := (yangAbnormalEquiv k).injective
    ((Subtype.ext (Finset.mem_filter.mp hw).2).trans
      ((yangAbnormalEquiv k).apply_symm_apply _).symm)
  obtain ⟨rfl, rfl, rfl⟩ : b = p.1 ∧ side = p.2.1 ∧ r = p.2.2 :=
    ⟨congrArg Prod.fst hpeq, congrArg (Prod.fst ∘ Prod.snd) hpeq,
      congrArg (Prod.snd ∘ Prod.snd) hpeq⟩
  exact ⟨slot, Finset.mem_univ _, rfl⟩

/-- Balancing map `ϕ : {i | k ≤ i < s - k} → YangV2 k` grouping consecutive blocks of `2 * k`
interior `A`-indices onto each vertex of `YangV2 k`. -/
noncomputable def yangPhi {k : ℕ} (i : Fin (yangParamS k))
    (hi : k ≤ i.val ∧ i.val < yangParamS k - k) : YangV2 k :=
  yangV2Equiv k ⟨(i.val - k) / (2 * k), by
    have := yangParamS_def k; exact Nat.div_lt_of_lt_mul (by omega)⟩

/-- Definitional expansion of `yangPhi`. -/
theorem yangPhi_def {k : ℕ} (i : Fin (yangParamS k))
    (hi : k ≤ i.val ∧ i.val < yangParamS k - k) :
    yangPhi i hi = yangV2Equiv k ⟨(i.val - k) / (2 * k), by
      have := yangParamS_def k; exact Nat.div_lt_of_lt_mul (by omega)⟩ := by rfl

/-- For `1 ≤ k`, every `w : YangV2 k` has preimage of exact cardinality `2 * k` under `yangPhi`. -/
theorem card_yangPhi_preimage {k : ℕ} (hk : 1 ≤ k) (w : YangV2 k) :
    #(Finset.univ.filter fun i : Fin (yangParamS k) ↦
      ∃ hi : k ≤ i.val ∧ i.val < yangParamS k - k, yangPhi i hi = w) = 2 * k := by
  let m : Fin (yangV2Card k) := (yangV2Equiv k).symm w
  have hm := m.isLt; have hs := yangParamS_def k
  have hlt_bound : ∀ q : Fin (2 * k), 2 * k * m.val + q.val < 2 * k * yangV2Card k := fun q ↦ by
    have := q.isLt
    calc 2 * k * m.val + q.val < 2 * k * m.val + 2 * k := by omega
      _ = 2 * k * (m.val + 1) := by ring
      _ ≤ 2 * k * yangV2Card k := Nat.mul_le_mul_left _ hm
  rw [← Fintype.card_fin (2 * k), ← Finset.card_univ]; symm
  refine Finset.card_bij (fun q _ ↦ ⟨k + 2 * k * m.val + q.val, by have := hlt_bound q; omega⟩)
    (fun q _ ↦ ?_)
    (fun _ _ _ _ h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
    (fun i hi_mem ↦ ?_)
  · have hq := q.isLt; have hqb := hlt_bound q
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by dsimp only; omega⟩,
      ?_⟩
    rw [yangPhi_def, ← (yangV2Equiv k).eq_symm_apply]; apply Fin.ext; dsimp only
    rw [show k + 2 * k * m.val + q.val - k = q.val + 2 * k * m.val by omega,
      Nat.add_mul_div_left q.val m.val (by omega), Nat.div_eq_of_lt hq, zero_add]
  · obtain ⟨_, hphi⟩ := (Finset.mem_filter.mp hi_mem).2
    rw [yangPhi_def, ← (yangV2Equiv k).eq_symm_apply] at hphi
    have hm_eq : (i.val - k) / (2 * k) = m.val := congrArg Fin.val hphi
    refine ⟨⟨(i.val - k) % (2 * k), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only; have hmod := Nat.div_add_mod (i.val - k) (2 * k); rw [hm_eq] at hmod; omega

/-- Full adjacency relation `E₁ ∪ E₂ ∪ E₃` on `YangOddVertex k`. -/
def yangOddAdj (k : ℕ) (x y : YangOddVertex k) : Prop :=
  match x, y with
  | .inl u, .inl v => (yangV1Graph k).Adj u v
  | .inl u, .inr w =>
      yangBoundaryOfV2 w = u ∨
        (u.1 = 0 ∧ ∃ hi : k ≤ u.2.val ∧ u.2.val < yangParamS k - k, yangPhi u.2 hi = w)
  | .inr w, .inl u =>
      yangBoundaryOfV2 w = u ∨
        (u.1 = 0 ∧ ∃ hi : k ≤ u.2.val ∧ u.2.val < yangParamS k - k, yangPhi u.2 hi = w)
  | .inr _, .inr _ => False

/-- Explicit `(2 * k + 1)`-regular graph `G` on `YangOddVertex k` from Section 3. -/
def yangOddGraph (k : ℕ) : SimpleGraph (YangOddVertex k) where
  Adj := yangOddAdj k
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨fun x h ↦ by cases x <;> [exact (yangV1Graph k).loopless.irrefl _ h; exact h]⟩

/-- Definitional expansion of `yangOddGraph`. -/
theorem yangOddGraph_def (k : ℕ) : (yangOddGraph k).Adj = yangOddAdj k := by rfl

@[simp, grind =] theorem yangOddGraph_adj_inl_inl {k : ℕ} {u v : Fin 3 × Fin (yangParamS k)} :
    (yangOddGraph k).Adj (.inl u) (.inl v) ↔ (yangV1Graph k).Adj u v := by rfl

@[simp, grind =] theorem yangOddGraph_adj_inl_inr {k : ℕ}
    {u : Fin 3 × Fin (yangParamS k)} {w : YangV2 k} :
    (yangOddGraph k).Adj (.inl u) (.inr w) ↔
      yangBoundaryOfV2 w = u ∨
        (u.1 = 0 ∧ ∃ hi : k ≤ u.2.val ∧ u.2.val < yangParamS k - k, yangPhi u.2 hi = w) := by rfl

@[simp, grind =] theorem yangOddGraph_adj_inr_inl {k : ℕ}
    {w : YangV2 k} {u : Fin 3 × Fin (yangParamS k)} :
    (yangOddGraph k).Adj (.inr w) (.inl u) ↔
      yangBoundaryOfV2 w = u ∨
        (u.1 = 0 ∧ ∃ hi : k ≤ u.2.val ∧ u.2.val < yangParamS k - k, yangPhi u.2 hi = w) := by rfl

@[simp] theorem yangOddGraph_adj_inr_inr {k : ℕ} {w₁ w₂ : YangV2 k} :
    ¬ (yangOddGraph k).Adj (.inr w₁) (.inr w₂) := by intro h; exact h

/-- Decidable adjacency instance on `yangOddGraph k`. -/
noncomputable instance instDecidableAdjYangOddGraph (k : ℕ) : DecidableRel (yangOddGraph k).Adj :=
  Classical.decRel _

/-- The auxiliary vertex subset `V₂ = Set.range Sum.inr` is an independent set in
`yangOddGraph k`. -/
theorem yangOddGraph_isIndepSet_V2 (k : ℕ) : (yangOddGraph k).IsIndepSet (Set.range Sum.inr) := by
  rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _ hadj; exact hadj

/-- For `1 ≤ k`, `yangOddGraph k` is `(2 * k + 1)`-regular. -/
theorem yangOddGraph_isRegularOfDegree {k : ℕ} (hk : 1 ≤ k) :
    (yangOddGraph k).IsRegularOfDegree (2 * k + 1) := by
  intro x; rw [SimpleGraph.degree]
  cases x with
  | inr w =>
    let B : Finset (YangOddVertex k) := {.inl (yangBoundaryOfV2 w)}
    let P := (Finset.univ.filter fun i : Fin (yangParamS k) ↦
      ∃ hi : k ≤ i.val ∧ i.val < yangParamS k - k, yangPhi i hi = w).image
      (fun i ↦ (.inl (0, i) : YangOddVertex k))
    have hdisj : Disjoint B P := Finset.disjoint_left.mpr fun z hzB hzP ↦ by
      rw [Finset.mem_singleton] at hzB; subst hzB
      rcases Finset.mem_image.mp hzP with ⟨i, hi_mem, heq⟩
      obtain ⟨hi, _⟩ := (Finset.mem_filter.mp hi_mem).2
      have hmem := yangBoundaryOfV2_mem_abnormal w
      rw [(Sum.inl.inj heq).symm, mem_yangAbnormalFinset] at hmem; dsimp only at hmem; omega
    have heq : (yangOddGraph k).neighborFinset (.inr w) = B ∪ P := by
      ext y; cases y with
      | inl u =>
        simp only [mem_neighborFinset, yangOddGraph_adj_inr_inl, B, P, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Sum.inl.injEq]
        exact ⟨by rintro (h | ⟨hu0, hi, hp⟩) <;>
            [exact Or.inl h.symm; exact Or.inr ⟨u.2, ⟨hi, hp⟩, Prod.ext hu0.symm rfl⟩],
          by rintro (h | ⟨_, ⟨hi, hp⟩, rfl⟩) <;> [exact Or.inl h.symm; exact Or.inr ⟨rfl, hi, hp⟩]⟩
      | inr _ => simp [B, P]
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2),
      card_yangPhi_preimage hk w]; omega
  | inl u =>
    let N1 : Finset (YangOddVertex k) := ((yangV1Graph k).neighborFinset u).image Sum.inl
    let N2 := (Finset.univ.filter fun w : YangV2 k ↦
      (yangOddGraph k).Adj (.inl u) (.inr w)).image (Sum.inr : YangV2 k → YangOddVertex k)
    have hdisj : Disjoint N1 N2 := Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, ⟨⟩⟩
    rw [show (yangOddGraph k).neighborFinset (.inl u) = N1 ∪ N2 by ext y; cases y <;> simp [N1, N2],
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
    change (yangV1Graph k).degree u +
      #(Finset.univ.filter fun w : YangV2 k ↦ (yangOddGraph k).Adj (.inl u) (.inr w)) = 2 * k + 1
    by_cases huD : u ∈ yangAbnormalFinset k
    · have hnot_int : ¬ (k ≤ u.2.val ∧ u.2.val < yangParamS k - k) := by
        have := mem_yangAbnormalFinset.mp huD; omega
      rw [show (Finset.univ.filter fun w : YangV2 k ↦ (yangOddGraph k).Adj (.inl u) (.inr w)) =
          Finset.univ.filter fun w : YangV2 k ↦ yangBoundaryOfV2 w = u by ext; simp [hnot_int],
        card_yangBoundaryOfV2_fiber hk huD]
      obtain ⟨p, hp⟩ := (yangAbnormalEquiv k).surjective ⟨u, huD⟩
      have hpu : (yangAbnormalEquiv k p).1 = u := congrArg Subtype.val hp
      rw [← hpu, yangV1Graph_degree_abnormal hk p]; have := p.2.2.isLt; omega
    · have hint : k ≤ u.2.val ∧ u.2.val < yangParamS k - k := by
        rw [mem_yangAbnormalFinset] at huD; omega
      have hnot_bd : ∀ w : YangV2 k, yangBoundaryOfV2 w ≠ u := fun w hw ↦
        huD (hw ▸ yangBoundaryOfV2_mem_abnormal w)
      by_cases hu0 : u.1 = 0
      · have hu_eq : u = (0, u.2) := Prod.ext hu0 rfl
        rw [show (Finset.univ.filter fun w : YangV2 k ↦
            (yangOddGraph k).Adj (.inl u) (.inr w)) = {yangPhi u.2 hint} by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, yangOddGraph_adj_inl_inr,
            hnot_bd w, hu0, false_or, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hint, h.symm⟩⟩,
          Finset.card_singleton, hu_eq, yangV1Graph_degree_interior_zero hk hint]
      · rw [show (Finset.univ.filter fun w : YangV2 k ↦
            (yangOddGraph k).Adj (.inl u) (.inr w)) = ∅ by ext w; simp [hnot_bd w, hu0],
          Finset.card_empty, add_zero, show u = (u.1, u.2) from rfl,
          yangV1Graph_degree_interior_ne_zero hk hu0 hint]

/-! ### Deletion Order, Greedy `DeleteSave` Schedule, Lemmas 1–3, and Upper Bound -/

/-- Explicit vertex deletion order `a₀, b₀, c₀, a₁, b₁, c₁, …, a_{s-1}, b_{s-1}, c_{s-1}, V₂`. -/
noncomputable def yangDeletionOrder (k : ℕ) :
    Fin (3 * yangParamS k + yangV2Card k) ≃ YangOddVertex k where
  toFun t := if ht : t.val < 3 * yangParamS k then
      .inl (⟨t.val % 3, Nat.mod_lt _ (by omega)⟩, ⟨t.val / 3, by omega⟩)
    else .inr (yangV2Equiv k ⟨t.val - 3 * yangParamS k, by have := t.isLt; omega⟩)
  invFun
    | .inl (b, i) => ⟨3 * i.val + b.val, by have := b.isLt; have := i.isLt; omega⟩
    | .inr w => ⟨3 * yangParamS k + ((yangV2Equiv k).symm w).val,
        by have := ((yangV2Equiv k).symm w).isLt; omega⟩
  left_inv t := by
    by_cases ht : t.val < 3 * yangParamS k <;>
      simp only [ht, ↓reduceDIte, Equiv.symm_apply_apply] <;> ext <;> dsimp only <;> omega
  right_inv
    | .inl (b, i) => by
      have := b.isLt; have := i.isLt
      simp only [show 3 * i.val + b.val < 3 * yangParamS k by omega, ↓reduceDIte, Sum.inl.injEq,
        Prod.mk.injEq]
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
    | .inr w => by
      simp only [show ¬ (3 * yangParamS k + ((yangV2Equiv k).symm w).val < 3 * yangParamS k)
        by omega, ↓reduceDIte, Sum.inr.injEq]
      rw [show (⟨3 * yangParamS k + ((yangV2Equiv k).symm w).val - 3 * yangParamS k,
          by have := ((yangV2Equiv k).symm w).isLt; omega⟩ : Fin (yangV2Card k)) =
          (yangV2Equiv k).symm w from Fin.ext (by dsimp only; omega)]
      exact (yangV2Equiv k).apply_symm_apply w

@[simp, grind =] theorem yangDeletionOrder_symm_inl_val {k : ℕ} (b : Fin 3)
    (i : Fin (yangParamS k)) : ((yangDeletionOrder k).symm (.inl (b, i))).val = 3 * i.val + b.val :=
  by rfl

@[simp, grind =] theorem yangDeletionOrder_symm_inr_val {k : ℕ} (w : YangV2 k) :
    ((yangDeletionOrder k).symm (.inr w)).val =
      3 * yangParamS k + ((yangV2Equiv k).symm w).val := by rfl

private lemma yangDeletionOrder_apply_of_lt {k : ℕ} {t : Fin (3 * yangParamS k + yangV2Card k)}
    (ht : t.val < 3 * yangParamS k) : yangDeletionOrder k t =
      .inl (⟨t.val % 3, Nat.mod_lt _ (by omega)⟩, ⟨t.val / 3, by omega⟩) := by
  unfold yangDeletionOrder; simp [ht]

private lemma yangDeletionOrder_apply_of_ge {k : ℕ} {t : Fin (3 * yangParamS k + yangV2Card k)}
    (ht : 3 * yangParamS k ≤ t.val) : yangDeletionOrder k t =
      .inr (yangV2Equiv k ⟨t.val - 3 * yangParamS k, by have := t.isLt; omega⟩) := by
  unfold yangDeletionOrder; simp [show ¬ t.val < 3 * yangParamS k by omega]

private def extendBefore {n : ℕ} (t : Fin n) (prev : ∀ r : Fin n, r < t → Option (Fin n))
    (r : Fin n) : Option (Fin n) := if h : r < t then prev r h else none

private lemma weakStepVal_congr_lt {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) (ord : Fin n ≃ V) (s₁ s₂ : Fin n → Option (Fin n)) (t : Fin n)
    (h : ∀ r : Fin n, r < t → s₁ r = s₂ r) (j : Fin n) :
    G.weakStepVal f ord s₁ t j = G.weakStepVal f ord s₂ t j := by
  rw [weakStepVal_def, weakStepVal_def]; congr 2; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hrt ↦ and_congr_right fun _ ↦ by rw [h r hrt]

/-- Greedy `DeleteSave` schedule along `yangDeletionOrder k` starting from `fun _ ↦ k + 1`: at each
interior `A`-step `t` (`t.val = 3 * i` with `k ≤ i < yangParamS k - k`), save `ϕ(aᵢ) ∈ V₂` when its
residual threshold is `≤ 1`, and use plain `Delete` (`none`) otherwise. -/
noncomputable def yangSaveTarget (k : ℕ) (t : Fin (3 * yangParamS k + yangV2Card k)) :
    Option (Fin (3 * yangParamS k + yangV2Card k)) :=
  if ht : t.val < 3 * yangParamS k ∧ t.val % 3 = 0 ∧
      k ≤ t.val / 3 ∧ t.val / 3 < yangParamS k - k then
    let wIdx := (yangDeletionOrder k).symm
      (.inr (yangPhi ⟨t.val / 3, by omega⟩ ⟨ht.2.2.1, ht.2.2.2⟩))
    if (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k)
        (extendBefore t fun r _ ↦ yangSaveTarget k r) t wIdx ≤ 1 then some wIdx else none
  else none
termination_by t.val
decreasing_by exact ‹r < t›

/-- Step characterization of `yangSaveTarget` via `weakStepVal`. -/
theorem yangSaveTarget_def (k : ℕ) (t : Fin (3 * yangParamS k + yangV2Card k)) :
    yangSaveTarget k t =
      if ht : t.val < 3 * yangParamS k ∧ t.val % 3 = 0 ∧
          k ≤ t.val / 3 ∧ t.val / 3 < yangParamS k - k then
        let wIdx := (yangDeletionOrder k).symm
          (.inr (yangPhi ⟨t.val / 3, by omega⟩ ⟨ht.2.2.1, ht.2.2.2⟩))
        if (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k)
            (yangSaveTarget k) t wIdx ≤ 1 then some wIdx else none
      else none := by
  conv_lhs => rw [yangSaveTarget]
  split_ifs with ht <;> [skip; rfl]
  dsimp only; rw [weakStepVal_congr_lt (yangOddGraph k) (fun _ ↦ k + 1) (yangDeletionOrder k)
    (extendBefore t fun r _ ↦ yangSaveTarget k r) (yangSaveTarget k) t
    (fun r hr ↦ by simp only [extendBefore, hr, ↓reduceDIte])]

private lemma yangSaveTarget_eq_some_iff {k : ℕ} {t wIdx : Fin (3 * yangParamS k + yangV2Card k)} :
    yangSaveTarget k t = some wIdx ↔
      ∃ ht : t.val < 3 * yangParamS k ∧ t.val % 3 = 0 ∧
          k ≤ t.val / 3 ∧ t.val / 3 < yangParamS k - k,
        wIdx = (yangDeletionOrder k).symm
          (.inr (yangPhi ⟨t.val / 3, by omega⟩ ⟨ht.2.2.1, ht.2.2.2⟩)) ∧
        (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k)
          (yangSaveTarget k) t wIdx ≤ 1 := by
  rw [yangSaveTarget_def]
  by_cases ht : t.val < 3 * yangParamS k ∧ t.val % 3 = 0 ∧
      k ≤ t.val / 3 ∧ t.val / 3 < yangParamS k - k
  · conv_lhs => simp only [ht, and_self, ↓reduceDIte]
    split_ifs with hle
    · refine ⟨fun h ↦ ?_, fun ⟨_, hw, _⟩ ↦ congrArg some hw.symm⟩
      have hw := (Option.some.inj h).symm; exact ⟨ht, hw, hw ▸ hle⟩
    · refine ⟨fun h ↦ ?_, fun ⟨_, hw, hle'⟩ ↦ (hle (hw ▸ hle')).elim⟩; cases h
  · conv_lhs => simp only [ht, ↓reduceDIte]
    refine ⟨fun h ↦ ?_, fun ⟨ht', _⟩ ↦ (ht ht').elim⟩; cases h

private lemma yangSaveTarget_ne_some_of_lt_V1 {k : ℕ} (r : Fin (3 * yangParamS k + yangV2Card k))
    {j : Fin (3 * yangParamS k + yangV2Card k)} (hj : j.val < 3 * yangParamS k) :
    yangSaveTarget k r ≠ some j := fun hs ↦ by
  obtain ⟨_, rfl, _⟩ := yangSaveTarget_eq_some_iff.mp hs
  rw [yangDeletionOrder_symm_inr_val] at hj; omega

private lemma card_earlierNeighborFinset_inl_zero {k : ℕ} (hk : 1 ≤ k) (i : Fin (yangParamS k)) :
    #((yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k)
      ((yangDeletionOrder k).symm (.inl (0, i)))) = min (k - 1) i.val := by
  let j0 := (yangDeletionOrder k).symm (.inl (0, i))
  have hj0_val : j0.val = 3 * i.val := by simp [j0]
  have hmem_imp : ∀ {r}, r ∈ (yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k) j0 →
      r.val % 3 = 0 ∧ r.val / 3 < i.val ∧
        Int.natAbs ((i.val : ℤ) - (r.val / 3 : ℤ)) ≤ k - 1 := fun {r} hr ↦ by
    obtain ⟨hrlt, hadj⟩ := mem_earlierNeighborFinset.mp hr
    rw [Fin.lt_def, hj0_val] at hrlt
    rw [yangDeletionOrder_apply_of_lt (by have := i.isLt; omega),
      (yangDeletionOrder k).apply_symm_apply, yangOddGraph_adj_inl_inl, yangV1Graph_adj,
      yangV1Adj] at hadj; dsimp only at hadj
    split_ifs at hadj with hb0
    · exact ⟨congrArg Fin.val hb0, by omega, by omega⟩
    · exfalso; have h1 := congrArg Fin.val hadj.1; dsimp only at h1; omega
  rw [← card_fin_lt_dist_le (k - 1) i]
  refine Finset.card_bij
    (fun r hr ↦ ⟨r.val / 3, (hmem_imp hr).2.1.trans i.isLt⟩)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (hmem_imp hr).2.1,
      (hmem_imp hr).2.2⟩)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      have hdiv : r₁.val / 3 = r₂.val / 3 := congrArg Fin.val h
      have hm1 := (hmem_imp hr₁).1; have hm2 := (hmem_imp hr₂).1
      exact Fin.ext (by omega))
    (fun idx hidx ↦ ?_)
  obtain ⟨hlt, _⟩ := (Finset.mem_filter.mp hidx).2; rw [Fin.lt_def] at hlt
  let r := (yangDeletionOrder k).symm (.inl (0, idx))
  refine ⟨r, mem_earlierNeighborFinset.mpr ⟨by rw [Fin.lt_def, hj0_val]; simp [r]; omega, ?_⟩,
    Fin.ext (by simp [r])⟩
  rw [(yangDeletionOrder k).apply_symm_apply, (yangDeletionOrder k).apply_symm_apply,
    yangOddGraph_adj_inl_inl, yangV1Graph_adj, yangV1Adj]
  simp only [↓reduceIte]; exact ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, by omega⟩

/-- Every vertex `j` in `V₁` (`j.val < 3 * yangParamS k`) has at most `k + 1` earlier neighbors
under `yangDeletionOrder k`. -/
theorem yangOddGraph_V1_earlier_neighbors_le (k : ℕ)
    {j : Fin (3 * yangParamS k + yangV2Card k)} (hj : j.val < 3 * yangParamS k) :
    #((yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k) j) ≤ k + 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [yangParamS, yangV2Card] at hj
  obtain ⟨⟨b, i⟩, hord_j⟩ : ∃ u, yangDeletionOrder k j = .inl u :=
    ⟨_, yangDeletionOrder_apply_of_lt hj⟩
  rw [((yangDeletionOrder k).symm_apply_eq.mpr hord_j.symm).symm]
  by_cases hb0 : b = 0
  · subst hb0
    exact (card_earlierNeighborFinset_inl_zero (Nat.pos_of_ne_zero hk0) i).trans_le (by omega)
  · let A0 : Finset (Fin (3 * yangParamS k + yangV2Card k)) :=
      {(yangDeletionOrder k).symm (.inl (0, i))}
    let Sprev := (Finset.univ.filter fun idx : Fin (yangParamS k) ↦
      idx < i ∧ Int.natAbs ((i.val : ℤ) - (idx.val : ℤ)) ≤ k).image
      (fun idx ↦ (yangDeletionOrder k).symm (.inl (b, idx)))
    have hsub : (yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k)
        ((yangDeletionOrder k).symm (.inl (b, i))) ⊆ A0 ∪ Sprev := fun r hr ↦ by
      obtain ⟨hrlt, hadj⟩ := mem_earlierNeighborFinset.mp hr
      rw [Fin.lt_def, yangDeletionOrder_symm_inl_val] at hrlt
      obtain ⟨⟨b', idx⟩, hrx⟩ : ∃ u, yangDeletionOrder k r = .inl u :=
        ⟨_, yangDeletionOrder_apply_of_lt (by have := b.isLt; have := i.isLt; omega)⟩
      have hr_symm : r = (yangDeletionOrder k).symm (.inl (b', idx)) :=
        ((yangDeletionOrder k).symm_apply_eq.mpr hrx.symm).symm
      rw [hrx, (yangDeletionOrder k).apply_symm_apply, yangOddGraph_adj_inl_inl,
        yangV1Graph_adj, yangV1Adj] at hadj; dsimp only at hadj
      rw [hr_symm, yangDeletionOrder_symm_inl_val] at hrlt
      simp only [A0, Sprev, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hbb' : b' = b
      · subst hbb'; simp only [↓reduceIte, hb0] at hadj
        exact Or.inr ⟨idx, ⟨Fin.lt_def.mpr (by omega), by omega⟩, hr_symm.symm⟩
      · simp only [hbb', ↓reduceIte, hb0, or_false] at hadj
        exact Or.inl (by rw [hr_symm, hadj.2, hadj.1])
    refine ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans ?_
    rw [Finset.card_singleton, Finset.card_image_of_injective _
      (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj ((yangDeletionOrder k).symm.injective h))).2),
      card_fin_lt_dist_le]; omega

/-- At the deletion step `j` of any vertex in `V₁`, no `ℕ`-underflow occurs: the residual value
`weakStepVal` plus `#earlierNeighborFinset` equals `k + 1` (witnessing signed `f(v) ≥ 0`). -/
theorem yangOddGraph_V1_stepVal_add_earlier_eq (k : ℕ)
    {j : Fin (3 * yangParamS k + yangV2Card k)} (hj : j.val < 3 * yangParamS k) :
    (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k) (yangSaveTarget k) j j +
      #((yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k) j) = k + 1 := by
  rw [weakStepVal_def, show (Finset.univ.filter fun r ↦ r < j ∧
      (yangOddGraph k).Adj (yangDeletionOrder k r) (yangDeletionOrder k j) ∧
      yangSaveTarget k r ≠ some j) =
      (yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k) j by
    ext r; simp [yangSaveTarget_ne_some_of_lt_V1 r hj]]
  have := yangOddGraph_V1_earlier_neighbors_le k hj; omega

/-- For any earlier neighbor `t < j` of a vertex `j` in `V₁`, `1 ≤ weakStepVal` right before `t`. -/
theorem yangOddGraph_V1_stepVal_pos_of_lt (k : ℕ)
    {t j : Fin (3 * yangParamS k + yangV2Card k)} (htj : t < j) (hj : j.val < 3 * yangParamS k)
    (hadj : (yangOddGraph k).Adj (yangDeletionOrder k t) (yangDeletionOrder k j)) :
    1 ≤ (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k)
      (yangSaveTarget k) t j := by
  rw [weakStepVal_def]
  let S := Finset.univ.filter fun r ↦ r < t ∧
    (yangOddGraph k).Adj (yangDeletionOrder k r) (yangDeletionOrder k j) ∧
    yangSaveTarget k r ≠ some j
  have hsub : insert t S ⊆ (yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k) j :=
    fun r hr ↦ (Finset.mem_insert.mp hr).elim
      (fun h ↦ h ▸ mem_earlierNeighborFinset.mpr ⟨htj, hadj⟩) fun hrS ↦
        mem_earlierNeighborFinset.mpr
          ⟨(Finset.mem_filter.mp hrS).2.1.trans htj, (Finset.mem_filter.mp hrS).2.2.1⟩
  have hcard : #S + 1 ≤ k + 1 := calc
    #S + 1 = #(insert t S) := (Finset.card_insert_of_notMem fun htS ↦
      lt_irrefl t (Finset.mem_filter.mp htS).2.1).symm
    _ ≤ #((yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k) j) :=
      Finset.card_le_card hsub
    _ ≤ k + 1 := yangOddGraph_V1_earlier_neighbors_le k hj
  change 1 ≤ (k + 1) - #S; omega

/-- At the deletion step of every interior `A`-vertex `(0, i)` (`k ≤ i.val < yangParamS k - k`),
the residual function value `weakStepVal` equals `2`. -/
theorem yangOddGraph_interior_A_stepVal_eq_two {k : ℕ} (hk : 1 ≤ k) {i : Fin (yangParamS k)}
    (hi : k ≤ i.val ∧ i.val < yangParamS k - k) :
    let t := (yangDeletionOrder k).symm (.inl (0, i))
    (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k) (yangSaveTarget k) t t = 2 :=
  by
  intro t
  have hsum := yangOddGraph_V1_stepVal_add_earlier_eq k
    (j := t) (by dsimp only [t]; rw [yangDeletionOrder_symm_inl_val]; have := i.isLt; omega)
  have hearlier : #((yangOddGraph k).earlierNeighborFinset (yangDeletionOrder k) t) = k - 1 := by
    dsimp only [t]; rw [card_earlierNeighborFinset_inl_zero hk i]; omega
  omega

private noncomputable def unsavedEarlierV2 {k : ℕ} (w : YangV2 k) (bound : ℕ) :
    Finset (Fin (3 * yangParamS k + yangV2Card k)) :=
  Finset.univ.filter fun r ↦ r.val < bound ∧
    (yangOddGraph k).Adj (yangDeletionOrder k r) (.inr w) ∧
      yangSaveTarget k r ≠ some ((yangDeletionOrder k).symm (.inr w))

private lemma card_unsavedEarlierV2_eq_filter {k : ℕ} (w : YangV2 k)
    (t : Fin (3 * yangParamS k + yangV2Card k)) :
    #(Finset.univ.filter fun r ↦ r < t ∧ (yangOddGraph k).Adj (yangDeletionOrder k r)
        (yangDeletionOrder k ((yangDeletionOrder k).symm (.inr w))) ∧
        yangSaveTarget k r ≠ some ((yangDeletionOrder k).symm (.inr w))) =
      #(unsavedEarlierV2 w t.val) := by congr 1; ext r; simp [unsavedEarlierV2]

private lemma card_unsavedEarlierV2_le_succ_max {k : ℕ} (w : YangV2 k) {bound : ℕ}
    (hne : (unsavedEarlierV2 w bound).Nonempty) :
    #(unsavedEarlierV2 w bound) ≤
      #(unsavedEarlierV2 w ((unsavedEarlierV2 w bound).max' hne).val) + 1 := by
  set m := (unsavedEarlierV2 w bound).max' hne
  have hm_mem : m ∈ unsavedEarlierV2 w bound := Finset.max'_mem _ hne
  have hsub : (unsavedEarlierV2 w bound).erase m ⊆ unsavedEarlierV2 w m.val := fun r hr ↦ by
    obtain ⟨hrm, hr_mem⟩ := Finset.mem_erase.mp hr
    obtain ⟨_, hradj, hruns⟩ := (Finset.mem_filter.mp hr_mem).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.lt_def.mp (lt_of_le_of_ne (Finset.le_max' _ r hr_mem) hrm), hradj, hruns⟩
  have := Finset.card_erase_of_mem hm_mem; have := Finset.card_le_card hsub
  have := Finset.Nonempty.card_pos hne; omega

private lemma unsavedEarlierV2_interior_step_bound {k : ℕ} (w : YangV2 k)
    {m : Fin (3 * yangParamS k + yangV2Card k)}
    (hadj : (yangOddGraph k).Adj (yangDeletionOrder k m) (.inr w))
    (hne_bd : m ≠ (yangDeletionOrder k).symm (.inl (yangBoundaryOfV2 w)))
    (hunsaved : yangSaveTarget k m ≠ some ((yangDeletionOrder k).symm (.inr w))) :
    #(unsavedEarlierV2 w m.val) + 1 ≤ k := by
  have hm_lt : m.val < 3 * yangParamS k := by
    by_contra hge; rw [yangDeletionOrder_apply_of_ge (by omega)] at hadj
    exact yangOddGraph_adj_inr_inr hadj
  rw [yangDeletionOrder_apply_of_lt hm_lt, yangOddGraph_adj_inl_inr] at hadj; dsimp only at hadj
  rcases hadj with hbd | ⟨hm0, hi, hphi⟩
  · exfalso; apply hne_bd; apply (yangDeletionOrder k).injective
    rw [(yangDeletionOrder k).apply_symm_apply, yangDeletionOrder_apply_of_lt hm_lt, hbd]
  · have ht : m.val < 3 * yangParamS k ∧ m.val % 3 = 0 ∧
        k ≤ m.val / 3 ∧ m.val / 3 < yangParamS k - k := ⟨hm_lt, congrArg Fin.val hm0, hi.1, hi.2⟩
    have hsave := yangSaveTarget_def k m; simp only [ht, and_self, ↓reduceDIte] at hsave
    rw [show (yangDeletionOrder k).symm
          (.inr (yangPhi ⟨m.val / 3, by omega⟩ ⟨ht.2.2.1, ht.2.2.2⟩)) =
        (yangDeletionOrder k).symm (.inr w) by congr 2] at hsave
    split_ifs at hsave with hle
    · exact absurd hsave hunsaved
    · rw [weakStepVal_def, card_unsavedEarlierV2_eq_filter] at hle
      change ¬ (k + 1 - #(unsavedEarlierV2 w m.val) ≤ 1) at hle; omega

private lemma card_unsavedEarlierV2_le_k_of_notMem_bd {k : ℕ} (w : YangV2 k) {bound : ℕ}
    (hnotMem : (yangDeletionOrder k).symm (.inl (yangBoundaryOfV2 w)) ∉
      unsavedEarlierV2 w bound) : #(unsavedEarlierV2 w bound) ≤ k := by
  by_cases hne : (unsavedEarlierV2 w bound).Nonempty
  · have hstep := card_unsavedEarlierV2_le_succ_max w hne
    set m := (unsavedEarlierV2 w bound).max' hne
    have hm_mem : m ∈ unsavedEarlierV2 w bound := Finset.max'_mem _ hne
    obtain ⟨_, hadj, hunsaved⟩ := (Finset.mem_filter.mp hm_mem).2
    have := unsavedEarlierV2_interior_step_bound w hadj (fun heq ↦ hnotMem (heq ▸ hm_mem)) hunsaved
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_unsavedEarlierV2_le_k_of_adj_unsaved {k : ℕ} (w : YangV2 k)
    {i : Fin (3 * yangParamS k + yangV2Card k)}
    (hadj : (yangOddGraph k).Adj (yangDeletionOrder k i) (.inr w))
    (hunsaved : yangSaveTarget k i ≠ some ((yangDeletionOrder k).symm (.inr w))) :
    #(unsavedEarlierV2 w i.val) ≤ k := by
  set tD := (yangDeletionOrder k).symm (.inl (yangBoundaryOfV2 w))
  by_cases hitD : i = tD
  · subst hitD
    exact card_unsavedEarlierV2_le_k_of_notMem_bd w
      (fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2.1)
  · have := unsavedEarlierV2_interior_step_bound w hadj hitD hunsaved; omega

/-- For every `w : YangV2 k` and step bound `bound : ℕ`, at most `k + 1` earlier neighbors of `w`
are deleted without saving `w`. -/
theorem yangOddGraph_V2_unsaved_earlier_le {k : ℕ} (w : YangV2 k) (bound : ℕ) :
    #(Finset.univ.filter fun r : Fin (3 * yangParamS k + yangV2Card k) ↦
        r.val < bound ∧ (yangOddGraph k).Adj (yangDeletionOrder k r) (.inr w) ∧
          yangSaveTarget k r ≠ some ((yangDeletionOrder k).symm (.inr w))) ≤ k + 1 := by
  change #(unsavedEarlierV2 w bound) ≤ k + 1
  by_cases hne : (unsavedEarlierV2 w bound).Nonempty
  · have hstep := card_unsavedEarlierV2_le_succ_max w hne
    set m := (unsavedEarlierV2 w bound).max' hne
    have hm_mem : m ∈ unsavedEarlierV2 w bound := Finset.max'_mem _ hne
    obtain ⟨_, hadj, hunsaved⟩ := (Finset.mem_filter.mp hm_mem).2
    have := card_unsavedEarlierV2_le_k_of_adj_unsaved w hadj hunsaved; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Exact non-underflow identity for `w ∈ V₂` at every step `t`: `weakStepVal` plus the count of
unsaved earlier neighbors equals `k + 1` (witnessing signed `f(w) ≥ 0`). -/
theorem yangOddGraph_V2_stepVal_add_unsaved_eq {k : ℕ} (w : YangV2 k)
    (t : Fin (3 * yangParamS k + yangV2Card k)) :
    let wIdx := (yangDeletionOrder k).symm (.inr w)
    (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k) (yangSaveTarget k) t wIdx +
      #(Finset.univ.filter fun r ↦
        r < t ∧ (yangOddGraph k).Adj (yangDeletionOrder k r) (.inr w) ∧
          yangSaveTarget k r ≠ some wIdx) = k + 1 := by
  intro wIdx; rw [weakStepVal_def, card_unsavedEarlierV2_eq_filter]
  rw [show (Finset.univ.filter fun r ↦ r < t ∧
      (yangOddGraph k).Adj (yangDeletionOrder k r) (.inr w) ∧ yangSaveTarget k r ≠ some wIdx) =
      unsavedEarlierV2 w t.val by ext r; simp [unsavedEarlierV2, wIdx]]
  have hle : #(unsavedEarlierV2 w t.val) ≤ k + 1 := yangOddGraph_V2_unsaved_earlier_le w t.val
  change (k + 1 - #(unsavedEarlierV2 w t.val)) + #(unsavedEarlierV2 w t.val) = k + 1; omega

/-- Throughout and immediately after all interior `A`-steps (`t.val ≤ 3 * (yangParamS k - k)`),
every `w : YangV2 k` retains residual value `1 ≤ weakStepVal`. -/
theorem yangOddGraph_V2_stepVal_pos_after_interior {k : ℕ} (hk : 1 ≤ k) (w : YangV2 k)
    {t : Fin (3 * yangParamS k + yangV2Card k)} (ht : t.val ≤ 3 * (yangParamS k - k)) :
    1 ≤ (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k) (yangSaveTarget k) t
      ((yangDeletionOrder k).symm (.inr w)) := by
  rw [weakStepVal_def, card_unsavedEarlierV2_eq_filter]
  set tD := (yangDeletionOrder k).symm (.inl (yangBoundaryOfV2 w))
  suffices hle : #(unsavedEarlierV2 w t.val) ≤ k by
    change 1 ≤ k + 1 - #(unsavedEarlierV2 w t.val); omega
  by_cases hmem : tD ∈ unsavedEarlierV2 w t.val
  · have htD_lt : tD.val < t.val := (Finset.mem_filter.mp hmem).2.1
    have hbd_mem := mem_yangAbnormalFinset.mp (yangBoundaryOfV2_mem_abnormal w)
    have htD_val : tD.val = 3 * (yangBoundaryOfV2 w).2.val + (yangBoundaryOfV2 w).1.val :=
      yangDeletionOrder_symm_inl_val _ _
    have htD_lt_3k : tD.val < 3 * k := by
      have := (yangBoundaryOfV2 w).1.isLt; rcases hbd_mem with h | h <;> omega
    have hne : (unsavedEarlierV2 w t.val).Nonempty := ⟨tD, hmem⟩
    have hstep := card_unsavedEarlierV2_le_succ_max w hne
    set m := (unsavedEarlierV2 w t.val).max' hne
    have hm_mem : m ∈ unsavedEarlierV2 w t.val := Finset.max'_mem _ hne
    by_cases hmtD : m = tD
    · rw [hmtD] at hstep
      have hempty : unsavedEarlierV2 w tD.val = ∅ := by
        ext r; simp only [unsavedEarlierV2, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]; intro hrlt hradj _
        have hr_v1 : r.val < 3 * yangParamS k := by have := two_mul_lt_yangParamS hk; omega
        rw [yangDeletionOrder_apply_of_lt hr_v1, yangOddGraph_adj_inl_inr] at hradj
        rcases hradj with hbd | ⟨_, hi, _⟩
        · have hr_eq : r = tD := (yangDeletionOrder k).injective
            (by rw [(yangDeletionOrder k).apply_symm_apply,
              yangDeletionOrder_apply_of_lt hr_v1, hbd])
          rw [hr_eq] at hrlt; omega
        · dsimp only at hi; omega
      rw [hempty, Finset.card_empty] at hstep; omega
    · obtain ⟨_, hadj, hunsaved⟩ := (Finset.mem_filter.mp hm_mem).2
      have := unsavedEarlierV2_interior_step_bound w hadj hmtD hunsaved; omega
  · exact card_unsavedEarlierV2_le_k_of_notMem_bd w hmem

private lemma yangOddGraph_stepVal_pos_of_lt_unsaved {k : ℕ}
    {i j : Fin (3 * yangParamS k + yangV2Card k)} (hij : i < j)
    (hadj : (yangOddGraph k).Adj (yangDeletionOrder k i) (yangDeletionOrder k j))
    (hunsaved : yangSaveTarget k i ≠ some j) :
    1 ≤ (yangOddGraph k).weakStepVal (fun _ ↦ k + 1) (yangDeletionOrder k)
      (yangSaveTarget k) i j := by
  by_cases hj : j.val < 3 * yangParamS k
  · exact yangOddGraph_V1_stepVal_pos_of_lt k hij hj hadj
  · obtain ⟨w, hw⟩ : ∃ w : YangV2 k, yangDeletionOrder k j = .inr w :=
      ⟨_, yangDeletionOrder_apply_of_ge (by omega)⟩
    have hj_eq : j = (yangDeletionOrder k).symm (.inr w) :=
      ((yangDeletionOrder k).symm_apply_eq.mpr hw.symm).symm
    rw [hj_eq] at hunsaved ⊢; rw [hw] at hadj
    rw [weakStepVal_def, card_unsavedEarlierV2_eq_filter]
    have := card_unsavedEarlierV2_le_k_of_adj_unsaved w hadj hunsaved
    change 1 ≤ k + 1 - #(unsavedEarlierV2 w i.val); omega

/-- For `1 ≤ k`, `(yangDeletionOrder k, yangSaveTarget k)` is a legal weak removal schedule on
`yangOddGraph k` for `fun _ ↦ k + 1`. -/
theorem yangOddGraph_isWeakRemovalSchedule {k : ℕ} (hk : 1 ≤ k) :
    (yangOddGraph k).IsWeakRemovalSchedule (fun _ ↦ k + 1)
      (yangDeletionOrder k) (yangSaveTarget k) := by
  rw [isWeakRemovalSchedule_def]; intro i
  cases hs : yangSaveTarget k i with
  | none =>
    exact fun j hij hadj ↦ yangOddGraph_stepVal_pos_of_lt_unsaved hij hadj (by rw [hs]; simp)
  | some wIdx =>
    obtain ⟨ht, hwIdx_eq, hle1⟩ := yangSaveTarget_eq_some_iff.mp hs
    let idx : Fin (yangParamS k) := ⟨i.val / 3, by omega⟩
    have hidx : k ≤ idx.val ∧ idx.val < yangParamS k - k := ⟨ht.2.2.1, ht.2.2.2⟩
    have hi_eq : i = (yangDeletionOrder k).symm (.inl (0, idx)) := (yangDeletionOrder k).injective
      (by rw [(yangDeletionOrder k).apply_symm_apply, yangDeletionOrder_apply_of_lt ht.1]
          exact congrArg Sum.inl (Prod.ext (Fin.ext ht.2.1) rfl))
    refine ⟨by rw [Fin.lt_def, hwIdx_eq, yangDeletionOrder_symm_inr_val]; omega, ?_, ?_,
      fun j hij hjne hadj ↦ yangOddGraph_stepVal_pos_of_lt_unsaved hij hadj
        (by rw [hs]; exact fun h ↦ hjne (Option.some.inj h).symm)⟩
    · rw [hi_eq, hwIdx_eq, (yangDeletionOrder k).apply_symm_apply,
        (yangDeletionOrder k).apply_symm_apply, yangOddGraph_adj_inl_inr]
      exact Or.inr ⟨rfl, hidx, rfl⟩
    · have hi2 := yangOddGraph_interior_A_stepVal_eq_two hk hidx
      dsimp only at hi2; rw [← hi_eq] at hi2; omega

/-- For `1 ≤ k`, `yangOddGraph k` is weakly `(k + 1)`-degenerate. -/
theorem yangOddGraph_isWeaklyDegenerate {k : ℕ} (hk : 1 ≤ k) :
    (yangOddGraph k).IsWeaklyDegenerate (k + 1) := by
  rw [isWeaklyDegenerate_iff, isWeaklyFDegenerate_iff_exists_equiv_fin_weakRemovalSchedule]
  exact ⟨_, yangDeletionOrder k, yangSaveTarget k, yangOddGraph_isWeakRemovalSchedule hk⟩

/-- For `1 ≤ k`, `(yangOddGraph k).weakDegeneracy ≤ k + 1`. -/
theorem yangOddGraph_weakDegeneracy_le {k : ℕ} (hk : 1 ≤ k) :
    (yangOddGraph k).weakDegeneracy ≤ k + 1 :=
  (yangOddGraph_isWeaklyDegenerate hk).weakDegeneracy_le

/-- For every `k : ℕ`, there exists a nonempty finite `(2 * k + 1)`-regular simple graph of weak
degeneracy at most `k + 1`. -/
theorem exists_odd_regular_weakDegeneracy_le (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Nonempty V ∧ G.IsRegularOfDegree (2 * k + 1) ∧ G.weakDegeneracy ≤ k + 1 := by
  by_cases hk : 1 ≤ k
  · exact ⟨YangOddVertex k, inferInstance, inferInstance, yangOddGraph k, inferInstance,
      yangOddGraph_nonempty hk, yangOddGraph_isRegularOfDegree hk,
      yangOddGraph_weakDegeneracy_le hk⟩
  · obtain rfl : k = 0 := by omega
    refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance, inferInstance,
      fun v ↦ by fin_cases v <;> decide, ?_⟩
    rw [weakDegeneracy_top_of_finite]; simp

end Papers.arxiv_2309_12670
