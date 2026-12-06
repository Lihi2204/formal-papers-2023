module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.SpectralRadius
public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.MatchingEnumeration.MatchingEnergy

import Papers.arxiv_2301_01708.PathEnergyAndCoulson
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Gutman's Lower Tree Adjacency Energy Ordering and the $n = 8$ Cospectral Witness

This module formalizes under standard Lean axioms the lower adjacency-energy ordering for finite
trees, the characteristic polynomial and closed-form adjacency energy of $T_{n,4}^{0, n - 5}$
(`endStarTree 4 0 (n - 5)`), the unconditional sharp bound among trees of diameter at least $4$,
and the order-$8$ cospectrality counterexample used in Sections 2 and 5 of Iswar Mahato and
M. Rajesh Kannan, *Extremal problems for the eccentricity matrices of complements of trees*
(`arXiv:2301.01708v1`):

1. **Exact matching polynomials, characteristic polynomials, and adjacency energies of
   $T_{n,3}^{a,b}$ and $T_{n,4}^{0, n - 5}$**: bridge-join derivations of the biquadratic
   characteristic polynomials of `treeT3 a b` and `endStarTree 4 0 b`, exact `k`-edge matching
   counts for all `k : ℕ`, closed-form adjacency energies including
   `(endStarTree 4 0 (n - 5)).energy = √(4(n - 1) + 8√(2n - 7))` for `5 ≤ n`, and the strict
   reference-tree energy chains for `5 ≤ n` and `6 ≤ n`.
2. **Unconditional sharp bound for trees of diameter at least $4$**: for every finite tree `T` on
   `n = Fintype.card V ≥ 5` vertices with `4 ≤ T.diam`,
   `(endStarTree 4 0 (n - 5)).energy ≤ T.energy` (holds for **all** `5 ≤ n`, including `n = 8`),
   with equality if and only if `Nonempty (T ≃g endStarTree 4 0 (n - 5))`.
3. **Complete lower tree energy ordering and $n = 8$ cospectrality witness**: among finite trees
   `T` on `n = Fintype.card V ≥ 6` vertices not isomorphic to `canonicalStarGraph (n - 1)`,
   `treeT3 0 (n - 4)`, `treeT3 1 (n - 5)`, or `endStarTree 4 0 (n - 5)`, the weak bound
   `(endStarTree 4 0 (n - 5)).energy ≤ T.energy` holds for every `n ≥ 6` with equality if and only
   if `n = 8 ∧ Nonempty (T ≃g treeT3 2 2)`, the strict 5-term chain holds for every `n ≥ 6` with
   `n ≠ 8`, and `treeT3 2 2` at `n = 8` provides a genuine cospectral counterexample to the
   unqualified strict inequality.

## Main declarations

- **Reference-tree polynomials, matching counts, and closed-form energies**:
  `charpoly_adjMatrix_treeT3_eq_biquadratic`, `edgeMatchingCount_treeT3`,
  `edgeMatchingCount_treeT3_one`, `edgeMatchingCount_treeT3_two`,
  `edgeMatchingCount_treeT3_of_three_le`, `energy_treeT3`,
  `charpoly_adjMatrix_endStarTree_four_zero`, `charpoly_adjMatrix_endStarTree_four_zero_sub_five`,
  `edgeMatchingCount_endStarTree_four_zero`, `edgeMatchingCount_endStarTree_four_zero_one`,
  `edgeMatchingCount_endStarTree_four_zero_two`,
  `edgeMatchingCount_endStarTree_four_zero_of_three_le`, `energy_endStarTree_four_zero`,
  `energy_endStarTree_four_zero_sub_five`, `energy_canonicalStarGraph`,
  `energy_reference_chain_five`, `energy_reference_chain_six`.
- **Sharp diameter $\ge 4$ ordering**:
  `two_mul_card_sub_seven_le_edgeMatchingCount_two_of_four_le_diam`,
  `matchingLe_endStarTree_four_of_four_le_diam`, `matchingLt_endStarTree_four_of_four_le_diam`,
  `energy_endStarTree_four_le_of_four_le_diam`, `energy_eq_endStarTree_four_iff_of_four_le_diam`,
  `energy_endStarTree_four_lt_of_four_le_diam`.
- **Global lower tree energy ordering & $n = 8$ witness**:
  `energy_endStarTree_four_le_of_not_iso_three_smallest`,
  `energy_endStarTree_four_le_of_not_iso_four_smallest`,
  `energy_endStarTree_four_eq_iff_of_not_iso_four_smallest`,
  `energy_endStarTree_four_lt_of_ne_eight`, `lower_tree_energy_ordering_chain_of_ne_eight`,
  `counterexample_lemma_2_2_treeT3_two_two`, `exists_counterexample_lemma_2_2_cospectral_eight`,
  `exists_witness_lower_tree_energy_ordering`.

## Source correspondence

- Section 2, Lemma 2.2 (`24-12-22.tex`, lines 216–219):
  `energy_reference_chain_five`, `energy_reference_chain_six`,
  `energy_endStarTree_four_le_of_not_iso_four_smallest`,
  `energy_endStarTree_four_eq_iff_of_not_iso_four_smallest`,
  `energy_endStarTree_four_lt_of_ne_eight`, `lower_tree_energy_ordering_chain_of_ne_eight`.
- Section 5, Lemma 5.1 (`24-12-22.tex`, lines 548–598) and the diameter-$\ge 4$ step of
  Theorem 5.2 (`24-12-22.tex`, lines 609–611):
  `charpoly_adjMatrix_endStarTree_four_zero`, `energy_endStarTree_four_zero_sub_five`,
  `energy_endStarTree_four_le_of_four_le_diam`, `energy_endStarTree_four_lt_of_four_le_diam`.
-/

public section

open SimpleGraph Polynomial
open scoped Finset Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Characteristic Polynomials, Matching Counts, and Energies of Reference Trees -/

section ReferenceTrees

private lemma charpoly_adjMatrix_canonicalStarGraph_succ (m : ℕ) :
    ((canonicalStarGraph (m + 1)).adjMatrix ℝ).charpoly =
      X ^ m * (X ^ 2 - C ((m + 1 : ℕ) : ℝ)) := by
  have hcard : Fintype.card (Option (Fin (m + 1))) - 1 = m + 1 := by simp
  rw [(starGraphIsoFin (none : Option (Fin (m + 1)))).charpoly_adjMatrix_eq ℝ, hcard]
  exact charpoly_adjMatrix_starGraph_fin (Nat.succ_pos m)

private def canonicalStarInduceNeNoneIsoBot (k : ℕ) :
    (canonicalStarGraph k).induce {v : Option (Fin k) | v ≠ none} ≃g
      (⊥ : SimpleGraph (Fin k)) where
  toEquiv :=
    { toFun := fun v ↦ match hv : v.1 with | none => (v.2 hv).elim | some i => i
      invFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
      left_inv := fun ⟨v, hv⟩ ↦ by cases v with | none => exact (hv rfl).elim | some _ => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | i, hx⟩
    · exact (hx rfl).elim
    · rcases y with ⟨_ | j, hy⟩
      · exact (hy rfl).elim
      · change False ↔ (starGraph none).Adj (some i) (some j)
        simp [starGraph_adj]

private lemma charpoly_adjMatrix_induce_ne_none_canonicalStarGraph (k : ℕ) :
    (((canonicalStarGraph k).induce {v : Option (Fin k) | v ≠ none}).adjMatrix ℝ).charpoly =
      X ^ k := by
  rw [(canonicalStarInduceNeNoneIsoBot k).charpoly_adjMatrix_eq ℝ]
  have hzero : ((⊥ : SimpleGraph (Fin k)).adjMatrix ℝ) = 0 := by ext; simp [adjMatrix_apply]
  rw [hzero, Matrix.charpoly_zero, Fintype.card_fin]

private def treeT3IsoBridgeJoinStars (a b : ℕ) :
    treeT3 a b ≃g
      SimpleGraph.bridgeJoin (canonicalStarGraph (a + 1)) (canonicalStarGraph (b + 1))
        none none where
  toEquiv :=
    { toFun
        | .spine ⟨0, _⟩ => .inl (some ⟨a, Nat.lt_succ_self a⟩)
        | .spine ⟨1, _⟩ => .inl none
        | .spine ⟨2, _⟩ => .inr none
        | .spine ⟨3, _⟩ => .inr (some ⟨b, Nat.lt_succ_self b⟩)
        | .leftLeaf j => .inl (some ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        | .rightLeaf k => .inr (some ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
      invFun
        | .inl none => .spine 1
        | .inl (some j) => if hj : j.1 < a then .leftLeaf ⟨j.1, hj⟩ else .spine 0
        | .inr none => .spine 2
        | .inr (some k) => if hk : k.1 < b then .rightLeaf ⟨k.1, hk⟩ else .spine 3
      left_inv := fun u ↦ by
        cases u with
        | spine i => fin_cases i <;> simp
        | leftLeaf j => simp [j.2]
        | rightLeaf k => simp [k.2]
      right_inv := fun w ↦ by
        rcases w with (⟨⟩ | j) | (⟨⟩ | k)
        · rfl
        · by_cases hj : j.1 < a
          · simp [hj]
          · have hja : j = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext (by have := j.2; dsimp; omega)
            subst hja; simp
        · rfl
        · by_cases hk : k.1 < b
          · simp [hk]
          · have hkb : k = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by have := k.2; dsimp; omega)
            subst hkb; simp }
  map_rel_iff' {u v} := by
    cases u <;> cases v
    · rename_i i₁ i₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp [canonicalStarGraph_def, starGraph_adj, pathGraph_adj]
    · rename_i i₁ _; fin_cases i₁ <;> simp [canonicalStarGraph_def, starGraph_adj]
    · rename_i i₁ _; fin_cases i₁ <;> simp [canonicalStarGraph_def, starGraph_adj]
    · rename_i _ i₂; fin_cases i₂ <;> simp [canonicalStarGraph_def, starGraph_adj]
    · simp [canonicalStarGraph_def, starGraph_adj]
    · simp
    · rename_i _ i₂; fin_cases i₂ <;> simp [canonicalStarGraph_def, starGraph_adj]
    · simp
    · simp [canonicalStarGraph_def, starGraph_adj]

/-- Explicit biquadratic form of the adjacency characteristic polynomial of `treeT3 a b`:
`X ^ (a + b) * (X ^ 4 - C (a + b + 3) * X ^ 2 + C ((a + 1) * (b + 1)))`. -/
theorem charpoly_adjMatrix_treeT3_eq_biquadratic (a b : ℕ) :
    ((treeT3 a b).adjMatrix ℝ).charpoly =
      X ^ (a + b) * (X ^ 4 - C (a + b + 3 : ℝ) * X ^ 2 + C ((a + 1 : ℝ) * (b + 1 : ℝ))) := by
  rw [(treeT3IsoBridgeJoinStars a b).charpoly_adjMatrix_eq ℝ,
    SimpleGraph.charpoly_adjMatrix_bridgeJoin,
    charpoly_adjMatrix_canonicalStarGraph_succ a,
    charpoly_adjMatrix_canonicalStarGraph_succ b,
    charpoly_adjMatrix_induce_ne_none_canonicalStarGraph (a + 1),
    charpoly_adjMatrix_induce_ne_none_canonicalStarGraph (b + 1)]
  push_cast
  simp only [pow_add, pow_one, map_add, map_mul, map_ofNat, map_one]
  ring

private def pathGraphThreeIsoCanonicalStarTwo :
    pathGraph 3 ≃g canonicalStarGraph 2 where
  toEquiv :=
    { toFun | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => none | ⟨2, _⟩ => some 1
      invFun | none => 1 | some ⟨0, _⟩ => 0 | some ⟨1, _⟩ => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun o ↦ by
        rcases o with _ | j
        · rfl
        · fin_cases j <;> rfl }
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> simp [canonicalStarGraph_def, starGraph_adj, pathGraph_adj]

private def pathGraphThreeInduceNeTwoIso :
    (pathGraph 3).induce {v : Fin 3 | v ≠ 2} ≃g pathGraph 2 where
  toEquiv :=
    { toFun := fun v ↦ ⟨v.1.val, by
        have hlt := v.1.isLt
        have hne : v.1.val ≠ 2 := fun h ↦ v.2 (Fin.ext h)
        omega⟩
      invFun := fun i ↦ ⟨⟨i.val, by omega⟩, fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  map_rel_iff' := by simp [pathGraph_adj]

private def endStarTreeFourZeroIsoBridgeJoin (b : ℕ) :
    endStarTree 4 0 b ≃g
      SimpleGraph.bridgeJoin (pathGraph 3) (canonicalStarGraph (b + 1)) 2 none where
  toEquiv :=
    { toFun
        | .spine ⟨0, _⟩ => .inl 0
        | .spine ⟨1, _⟩ => .inl 1
        | .spine ⟨2, _⟩ => .inl 2
        | .spine ⟨3, _⟩ => .inr none
        | .spine ⟨4, _⟩ => .inr (some ⟨b, Nat.lt_succ_self b⟩)
        | .leftLeaf j => Fin.elim0 j
        | .rightLeaf k => .inr (some ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
      invFun
        | .inl ⟨0, _⟩ => .spine 0
        | .inl ⟨1, _⟩ => .spine 1
        | .inl ⟨2, _⟩ => .spine 2
        | .inr none => .spine 3
        | .inr (some k) => if hk : k.1 < b then .rightLeaf ⟨k.1, hk⟩ else .spine 4
      left_inv := fun u ↦ by
        cases u with
        | spine i => fin_cases i <;> simp
        | leftLeaf j => exact Fin.elim0 j
        | rightLeaf k => simp [k.2]
      right_inv := fun w ↦ by
        rcases w with i | (⟨⟩ | k)
        · fin_cases i <;> rfl
        · rfl
        · by_cases hk : k.1 < b
          · simp [hk]
          · have hkb : k = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by have := k.2; dsimp; omega)
            subst hkb; simp }
  map_rel_iff' {u v} := by
    cases u <;> cases v
    · rename_i i₁ i₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp [canonicalStarGraph_def, starGraph_adj, pathGraph_adj]
    · rename_i _ j; exact Fin.elim0 j
    · rename_i i₁ _; fin_cases i₁ <;> simp [canonicalStarGraph_def, starGraph_adj]
    · rename_i j _; exact Fin.elim0 j
    · rename_i j _; exact Fin.elim0 j
    · rename_i j _; exact Fin.elim0 j
    · rename_i _ i₂; fin_cases i₂ <;> simp [canonicalStarGraph_def, starGraph_adj]
    · rename_i _ j; exact Fin.elim0 j
    · simp [canonicalStarGraph_def, starGraph_adj]

/-- Exact biquadratic characteristic polynomial of the adjacency matrix of `endStarTree 4 0 b`:
`X ^ (b + 1) * (X ^ 4 - C (b + 4) * X ^ 2 + C (2 * b + 3))`. -/
theorem charpoly_adjMatrix_endStarTree_four_zero (b : ℕ) :
    ((endStarTree 4 0 b).adjMatrix ℝ).charpoly =
      X ^ (b + 1) * (X ^ 4 - C ((b + 4 : ℝ)) * X ^ 2 + C ((2 * b + 3 : ℝ))) := by
  have hp3 : ((pathGraph 3).adjMatrix ℝ).charpoly = X * (X ^ 2 - C (2 : ℝ)) := by
    rw [pathGraphThreeIsoCanonicalStarTwo.charpoly_adjMatrix_eq ℝ]
    simpa using charpoly_adjMatrix_canonicalStarGraph_succ 1
  rw [(endStarTreeFourZeroIsoBridgeJoin b).charpoly_adjMatrix_eq ℝ,
    SimpleGraph.charpoly_adjMatrix_bridgeJoin, hp3,
    charpoly_adjMatrix_canonicalStarGraph_succ b,
    pathGraphThreeInduceNeTwoIso.charpoly_adjMatrix_eq ℝ,
    SimpleGraph.charpoly_adjMatrix_pathGraph_two,
    charpoly_adjMatrix_induce_ne_none_canonicalStarGraph (b + 1)]
  push_cast
  simp only [pow_add, pow_one, map_add, map_mul, map_ofNat, map_one]
  ring

/-- Order-$n$ form of `charpoly_adjMatrix_endStarTree_four_zero` for `5 ≤ n`:
`((endStarTree 4 0 (n - 5)).adjMatrix ℝ).charpoly =
  X ^ (n - 4) * (X ^ 4 - C (n - 1) * X ^ 2 + C (2 * n - 7))`. -/
theorem charpoly_adjMatrix_endStarTree_four_zero_sub_five {n : ℕ} (hn : 5 ≤ n) :
    ((endStarTree 4 0 (n - 5)).adjMatrix ℝ).charpoly =
      X ^ (n - 4) * (X ^ 4 - C ((n : ℝ) - 1) * X ^ 2 + C (2 * (n : ℝ) - 7)) := by
  have hexp : n - 5 + 1 = n - 4 := by omega
  have hc1 : (((n - 5 : ℕ) : ℝ) + 4) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num; ring
  have hc2 : (2 * ((n - 5 : ℕ) : ℝ) + 3) = 2 * (n : ℝ) - 7 := by
    rw [Nat.cast_sub hn]; norm_num; ring
  rw [charpoly_adjMatrix_endStarTree_four_zero, hexp, hc1, hc2]

private lemma coeff_matchingPoly_sub_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : 2 * k ≤ Fintype.card V) :
    G.matchingPoly.coeff (Fintype.card V - 2 * k) =
      (-1 : ℝ) ^ k * (G.edgeMatchingCount k : ℝ) := by
  rw [G.matchingPoly_eq_sum_edgeMatchingCount, Polynomial.finsetSum_coeff]
  have hk_mem : k ∈ Finset.range (Fintype.card V / 2 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single k]
  · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
  · intro t ht hne
    have ht_le : 2 * t ≤ Fintype.card V := by rw [Finset.mem_range] at ht; omega
    have hdeg_ne : Fintype.card V - 2 * k ≠ Fintype.card V - 2 * t := by omega
    simp only [Polynomial.coeff_C_mul_X_pow, hdeg_ne, ↓reduceIte]
  · intro hnot; exact (hnot hk_mem).elim

private lemma isAcyclic_edgeMatchingCount_of_charpoly_biquadratic {V : Type*}
    [Fintype V] [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : F.IsAcyclic) {m p q : ℕ} (hcard : Fintype.card V = m + 4)
    (hchar : (F.adjMatrix ℝ).charpoly =
      X ^ m * (X ^ 4 - C (p : ℝ) * X ^ 2 + C (q : ℝ))) :
    F.edgeMatchingCount 1 = p ∧
      F.edgeMatchingCount 2 = q ∧
      ∀ k : ℕ, 3 ≤ k → F.edgeMatchingCount k = 0 := by
  have hmp : F.matchingPoly =
      X ^ (m + 4) - C (p : ℝ) * X ^ (m + 2) + C (q : ℝ) * X ^ m := by
    rw [← isAcyclic_charpoly_adjMatrix_eq_matchingPoly hF, hchar]; simp only [pow_add]; ring
  have hcoeff : ∀ k : ℕ, 2 * k ≤ m + 4 →
      (-1 : ℝ) ^ k * (F.edgeMatchingCount k : ℝ) =
        (if m + 4 - 2 * k = m + 4 then 1 else 0) -
          (if m + 4 - 2 * k = m + 2 then (p : ℝ) else 0) +
          (if m + 4 - 2 * k = m then (q : ℝ) else 0) := by
    intro k hle
    have hc := coeff_matchingPoly_sub_two_mul F (k := k) (by omega)
    rw [hcard, hmp] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow] at hc
    exact hc.symm
  have h1 : F.edgeMatchingCount 1 = p := by
    have hc := hcoeff 1 (by omega)
    rw [show m + 4 - 2 * 1 = m + 2 by omega] at hc
    have ha : ¬ m + 2 = m + 4 := by omega
    have hd : ¬ m + 2 = m := by omega
    simp only [ha, hd, ↓reduceIte, pow_one, neg_one_mul, zero_sub, add_zero, neg_inj] at hc
    exact Nat.cast_inj.mp hc
  have h2 : F.edgeMatchingCount 2 = q := by
    have hc := hcoeff 2 (by omega)
    rw [show m + 4 - 2 * 2 = m by omega] at hc
    have ha : ¬ m = m + 4 := by omega
    have hb : ¬ m = m + 2 := by omega
    simp only [ha, hb, ↓reduceIte, neg_one_sq, one_mul, sub_zero, zero_add] at hc
    exact Nat.cast_inj.mp hc
  refine ⟨h1, h2, fun k hk ↦ ?_⟩
  by_cases hle : 2 * k ≤ m + 4
  · have hc := hcoeff k hle
    have ha : ¬ m + 4 - 2 * k = m + 4 := by omega
    have hb : ¬ m + 4 - 2 * k = m + 2 := by omega
    have hd : ¬ m + 4 - 2 * k = m := by omega
    simp only [ha, hb, hd, ↓reduceIte, sub_zero, add_zero] at hc
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (pow_ne_zero k (by norm_num)))
  · exact F.edgeMatchingCount_eq_zero_of_gt (by omega)

private lemma edgeMatchingCount_treeT3_tuple (a b : ℕ) :
    (treeT3 a b).edgeMatchingCount 1 = a + b + 3 ∧
      (treeT3 a b).edgeMatchingCount 2 = (a + 1) * (b + 1) ∧
      ∀ k : ℕ, 3 ≤ k → (treeT3 a b).edgeMatchingCount k = 0 := by
  have hcard : Fintype.card (EndStarVertex 3 a b) = (a + b) + 4 := by
    rw [card_endStarVertex]; omega
  have hchar : ((treeT3 a b).adjMatrix ℝ).charpoly =
      X ^ (a + b) *
        (X ^ 4 - C ((a + b + 3 : ℕ) : ℝ) * X ^ 2 + C (((a + 1) * (b + 1) : ℕ) : ℝ)) := by
    simpa using charpoly_adjMatrix_treeT3_eq_biquadratic a b
  exact isAcyclic_edgeMatchingCount_of_charpoly_biquadratic
    (isTree_endStarTree 3 a b).isAcyclic hcard hchar

/-- Exact `1`-edge matching count of `treeT3 a b`: `a + b + 3`. -/
theorem edgeMatchingCount_treeT3_one (a b : ℕ) :
    (treeT3 a b).edgeMatchingCount 1 = a + b + 3 :=
  (edgeMatchingCount_treeT3_tuple a b).1

/-- Exact `2`-edge matching count of `treeT3 a b`: `(a + 1) * (b + 1)`. -/
theorem edgeMatchingCount_treeT3_two (a b : ℕ) :
    (treeT3 a b).edgeMatchingCount 2 = (a + 1) * (b + 1) :=
  (edgeMatchingCount_treeT3_tuple a b).2.1

/-- Every `k`-edge matching count of `treeT3 a b` with `3 ≤ k` vanishes. -/
theorem edgeMatchingCount_treeT3_of_three_le (a b : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (treeT3 a b).edgeMatchingCount k = 0 :=
  (edgeMatchingCount_treeT3_tuple a b).2.2 k hk

/-- Complete closed-form `k`-edge matching count of `treeT3 a b` for all `k : ℕ`. -/
theorem edgeMatchingCount_treeT3 (a b k : ℕ) :
    (treeT3 a b).edgeMatchingCount k =
      if k = 0 then 1
      else if k = 1 then a + b + 3
      else if k = 2 then (a + 1) * (b + 1)
      else 0 := by
  rcases k with _ | _ | _ | k
  · simp
  · simp [edgeMatchingCount_treeT3_one]
  · simp [edgeMatchingCount_treeT3_two]
  · simp [edgeMatchingCount_treeT3_of_three_le a b (by omega : 3 ≤ k + 3)]

private lemma edgeMatchingCount_endStarTree_four_zero_tuple (b : ℕ) :
    (endStarTree 4 0 b).edgeMatchingCount 1 = b + 4 ∧
      (endStarTree 4 0 b).edgeMatchingCount 2 = 2 * b + 3 ∧
      ∀ k : ℕ, 3 ≤ k → (endStarTree 4 0 b).edgeMatchingCount k = 0 := by
  have hcard : Fintype.card (EndStarVertex 4 0 b) = (b + 1) + 4 := by
    rw [card_endStarVertex]; omega
  have hchar : ((endStarTree 4 0 b).adjMatrix ℝ).charpoly =
      X ^ (b + 1) *
        (X ^ 4 - C ((b + 4 : ℕ) : ℝ) * X ^ 2 + C ((2 * b + 3 : ℕ) : ℝ)) := by
    simpa using charpoly_adjMatrix_endStarTree_four_zero b
  exact isAcyclic_edgeMatchingCount_of_charpoly_biquadratic
    (isTree_endStarTree 4 0 b).isAcyclic hcard hchar

/-- Exact `1`-edge matching count of `endStarTree 4 0 b`: `b + 4`. -/
theorem edgeMatchingCount_endStarTree_four_zero_one (b : ℕ) :
    (endStarTree 4 0 b).edgeMatchingCount 1 = b + 4 :=
  (edgeMatchingCount_endStarTree_four_zero_tuple b).1

/-- Exact `2`-edge matching count of `endStarTree 4 0 b`: `2 * b + 3`. -/
theorem edgeMatchingCount_endStarTree_four_zero_two (b : ℕ) :
    (endStarTree 4 0 b).edgeMatchingCount 2 = 2 * b + 3 :=
  (edgeMatchingCount_endStarTree_four_zero_tuple b).2.1

/-- Every `k`-edge matching count of `endStarTree 4 0 b` with `3 ≤ k` vanishes. -/
theorem edgeMatchingCount_endStarTree_four_zero_of_three_le (b : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (endStarTree 4 0 b).edgeMatchingCount k = 0 :=
  (edgeMatchingCount_endStarTree_four_zero_tuple b).2.2 k hk

/-- Complete closed-form `k`-edge matching count of `endStarTree 4 0 b` for all `k : ℕ`. -/
theorem edgeMatchingCount_endStarTree_four_zero (b k : ℕ) :
    (endStarTree 4 0 b).edgeMatchingCount k =
      if k = 0 then 1
      else if k = 1 then b + 4
      else if k = 2 then 2 * b + 3
      else 0 := by
  rcases k with _ | _ | _ | k
  · simp
  · simp [edgeMatchingCount_endStarTree_four_zero_one]
  · simp [edgeMatchingCount_endStarTree_four_zero_two]
  · simp [edgeMatchingCount_endStarTree_four_zero_of_three_le b (by omega : 3 ≤ k + 3)]

/-- Complete closed-form `k`-edge matching count of `canonicalStarGraph m` for all `k : ℕ`. -/
theorem edgeMatchingCount_canonicalStarGraph (m k : ℕ) :
    (canonicalStarGraph m).edgeMatchingCount k =
      if k = 0 then 1 else if k = 1 then m else 0 := by
  rw [canonicalStarGraph_def]
  rcases k with _ | _ | k
  · simp
  · simp [edgeMatchingCount_starGraph_one]
  · simp [edgeMatchingCount_starGraph_of_two_le _ (by omega : 2 ≤ k + 2)]

private lemma energy_of_charpoly_biquadratic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hdisc : 4 * q ≤ p ^ 2)
    (hchar : (G.adjMatrix ℝ).charpoly = X ^ m * (X ^ 4 - C p * X ^ 2 + C q)) :
    G.energy = Real.sqrt (4 * p + 8 * Real.sqrt q) := by
  set D : ℝ := Real.sqrt (p ^ 2 - 4 * q)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have hD_le : D ≤ p :=
    (Real.sqrt_le_sqrt (by linarith : p ^ 2 - 4 * q ≤ p ^ 2)).trans_eq (Real.sqrt_sq hp)
  set r₁ : ℝ := Real.sqrt ((p + D) / 2)
  set r₂ : ℝ := Real.sqrt ((p - D) / 2)
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = (p + D) / 2 := Real.sq_sqrt (by linarith)
  have hr₂_sq : r₂ ^ 2 = (p - D) / 2 := Real.sq_sqrt (by linarith)
  have hsum_sq : r₁ ^ 2 + r₂ ^ 2 = p := by rw [hr₁_sq, hr₂_sq]; ring
  have hmul_sq : r₁ ^ 2 * r₂ ^ 2 = q := by
    have hdiff : ((p + D) / 2) * ((p - D) / 2) = (p ^ 2 - D ^ 2) / 4 := by ring
    rw [hr₁_sq, hr₂_sq, hdiff, hD_sq]; ring
  have hmul_r : r₁ * r₂ = Real.sqrt q := by
    rw [← Real.sqrt_sq (mul_nonneg hr₁_nn hr₂_nn)]; congr 1; rw [mul_pow, hmul_sq]
  have hfac :
      X ^ 4 - C p * X ^ 2 + C q =
        (X - C r₁) * (X - C (-r₁)) * (X - C r₂) * (X - C (-r₂)) := by
    rw [← hsum_sq, ← hmul_sq]; simp only [map_add, map_mul, map_neg, map_pow]; ring
  have hroots :
      ((G.adjMatrix ℝ).charpoly).roots =
        Multiset.replicate m 0 + (({r₁} + {-r₁} + {r₂}) + {-r₂}) := by
    rw [hchar, hfac]
    have hx : (X ^ m : ℝ[X]) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
    have h1 : (X - C r₁ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (X - C (-r₁) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h3 : (X - C r₂ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h4 : (X - C (-r₂) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero hx (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)),
      Polynomial.roots_X_pow,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2)]
    simp only [Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  have henergy_roots : G.energy = ((((G.adjMatrix ℝ).charpoly).roots).map abs).sum := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.map_map, SimpleGraph.energy_def]; rfl
  rw [henergy_roots, hroots]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, abs_zero,
    Multiset.sum_replicate, smul_zero, zero_add, Multiset.map_singleton, Multiset.sum_singleton,
    abs_neg, abs_of_nonneg hr₁_nn, abs_of_nonneg hr₂_nn]
  have hlin : r₁ + r₁ + r₂ + r₂ = 2 * (r₁ + r₂) := by ring
  rw [hlin, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * (r₁ + r₂))]
  congr 1
  have hsq_exp : (2 * (r₁ + r₂)) ^ 2 = 4 * (r₁ ^ 2 + r₂ ^ 2) + 8 * (r₁ * r₂) := by ring
  rw [hsq_exp, hsum_sq, hmul_r]

/-- Closed-form adjacency energy of `treeT3 a b`:
`√(4 * (a + b + 3) + 8 * √((a + 1) * (b + 1)))`. -/
theorem energy_treeT3 (a b : ℕ) :
    (treeT3 a b).energy =
      Real.sqrt (4 * (a + b + 3 : ℝ) + 8 * Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ))) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine energy_of_charpoly_biquadratic (by positivity) (by positivity) ?_
    (charpoly_adjMatrix_treeT3_eq_biquadratic a b)
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

/-- Closed-form adjacency energy of `endStarTree 4 0 b`:
`√(4 * (b + 4) + 8 * √(2 * b + 3))`. -/
theorem energy_endStarTree_four_zero (b : ℕ) :
    (endStarTree 4 0 b).energy =
      Real.sqrt (4 * ((b : ℝ) + 4) + 8 * Real.sqrt (2 * (b : ℝ) + 3)) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine energy_of_charpoly_biquadratic (by positivity) (by positivity) ?_
    (charpoly_adjMatrix_endStarTree_four_zero b)
  nlinarith [sq_nonneg (b : ℝ)]

/-- Closed-form adjacency energy of $T_{n,4}^{0, n - 5}$ (`endStarTree 4 0 (n - 5)`) for all
`5 ≤ n`: `√(4 * (n - 1) + 8 * √(2 * n - 7))`. -/
theorem energy_endStarTree_four_zero_sub_five {n : ℕ} (hn : 5 ≤ n) :
    (endStarTree 4 0 (n - 5)).energy =
      Real.sqrt (4 * ((n : ℝ) - 1) + 8 * Real.sqrt (2 * (n : ℝ) - 7)) := by
  rw [energy_endStarTree_four_zero, Nat.cast_sub hn]
  congr 1
  have h1 : ((n : ℝ) - (5 : ℕ) + 4) = (n : ℝ) - 1 := by norm_num; ring
  have h2 : 2 * ((n : ℝ) - (5 : ℕ)) + 3 = 2 * (n : ℝ) - 7 := by norm_num; ring
  rw [h1, h2]

/-- Closed-form adjacency energy of `canonicalStarGraph m`: `2 * √m`. -/
theorem energy_canonicalStarGraph (m : ℕ) :
    (canonicalStarGraph m).energy = 2 * Real.sqrt (m : ℝ) := by
  rw [energy_starGraph (none : Option (Fin m))]; simp

/-- Strict adjacency-energy inequality `E(K_{1, n - 1}) < E(T_{n,3}^{0, n - 4})` for `4 ≤ n`. -/
theorem energy_canonicalStarGraph_lt_treeT3_zero {n : ℕ} (hn : 4 ≤ n) :
    (canonicalStarGraph (n - 1)).energy < (treeT3 0 (n - 4)).energy := by
  refine isAcyclic_energy_lt_of_matchingLt (SimpleGraph.isAcyclic_starGraph _)
    (isTree_endStarTree 3 0 (n - 4)).isAcyclic ⟨fun k ↦ ?_, 2, ?_⟩
  · rw [edgeMatchingCount_canonicalStarGraph, edgeMatchingCount_treeT3]; split_ifs <;> omega
  · rw [edgeMatchingCount_canonicalStarGraph, edgeMatchingCount_treeT3_two]
    simp only [Nat.reduceEqDiff, ↓reduceIte]; omega

/-- Strict adjacency-energy inequality `E(T_{n,3}^{0, n - 4}) < E(T_{n,4}^{0, n - 5})` for
`5 ≤ n`. -/
theorem energy_treeT3_zero_lt_endStarTree_four {n : ℕ} (hn : 5 ≤ n) :
    (treeT3 0 (n - 4)).energy < (endStarTree 4 0 (n - 5)).energy := by
  refine isAcyclic_energy_lt_of_matchingLt (isTree_endStarTree 3 0 (n - 4)).isAcyclic
    (isTree_endStarTree 4 0 (n - 5)).isAcyclic ⟨fun k ↦ ?_, 2, ?_⟩
  · rw [edgeMatchingCount_treeT3, edgeMatchingCount_endStarTree_four_zero]; split_ifs <;> omega
  · rw [edgeMatchingCount_treeT3_two, edgeMatchingCount_endStarTree_four_zero_two]; omega

/-- Strict adjacency-energy inequality `E(T_{n,3}^{0, n - 4}) < E(T_{n,3}^{1, n - 5})` for
`6 ≤ n`. -/
theorem energy_treeT3_zero_lt_treeT3_one {n : ℕ} (hn : 6 ≤ n) :
    (treeT3 0 (n - 4)).energy < (treeT3 1 (n - 5)).energy := by
  refine isAcyclic_energy_lt_of_matchingLt (isTree_endStarTree 3 0 (n - 4)).isAcyclic
    (isTree_endStarTree 3 1 (n - 5)).isAcyclic ⟨fun k ↦ ?_, 2, ?_⟩
  · rw [edgeMatchingCount_treeT3, edgeMatchingCount_treeT3]; split_ifs <;> omega
  · rw [edgeMatchingCount_treeT3_two, edgeMatchingCount_treeT3_two]; omega

/-- Strict adjacency-energy inequality `E(T_{n,3}^{1, n - 5}) < E(T_{n,4}^{0, n - 5})`. -/
theorem energy_treeT3_one_lt_endStarTree_four (n : ℕ) :
    (treeT3 1 (n - 5)).energy < (endStarTree 4 0 (n - 5)).energy := by
  refine isAcyclic_energy_lt_of_matchingLt (isTree_endStarTree 3 1 (n - 5)).isAcyclic
    (isTree_endStarTree 4 0 (n - 5)).isAcyclic ⟨fun k ↦ ?_, 2, ?_⟩
  · rw [edgeMatchingCount_treeT3, edgeMatchingCount_endStarTree_four_zero]; split_ifs <;> omega
  · rw [edgeMatchingCount_treeT3_two, edgeMatchingCount_endStarTree_four_zero_two]; omega

/-- Reference-tree strict adjacency-energy chain for `5 ≤ n`:
`E(K_{1, n - 1}) < E(T_{n,3}^{0, n - 4}) < E(T_{n,4}^{0, n - 5})`. -/
theorem energy_reference_chain_five {n : ℕ} (hn : 5 ≤ n) :
    (canonicalStarGraph (n - 1)).energy < (treeT3 0 (n - 4)).energy ∧
      (treeT3 0 (n - 4)).energy < (endStarTree 4 0 (n - 5)).energy :=
  ⟨energy_canonicalStarGraph_lt_treeT3_zero (by omega),
    energy_treeT3_zero_lt_endStarTree_four hn⟩

/-- Reference-tree strict adjacency-energy chain for `6 ≤ n`:
`E(K_{1, n - 1}) < E(T_{n,3}^{0, n - 4}) < E(T_{n,3}^{1, n - 5}) < E(T_{n,4}^{0, n - 5})`. -/
theorem energy_reference_chain_six {n : ℕ} (hn : 6 ≤ n) :
    (canonicalStarGraph (n - 1)).energy < (treeT3 0 (n - 4)).energy ∧
      (treeT3 0 (n - 4)).energy < (treeT3 1 (n - 5)).energy ∧
      (treeT3 1 (n - 5)).energy < (endStarTree 4 0 (n - 5)).energy :=
  ⟨energy_canonicalStarGraph_lt_treeT3_zero (by omega),
    energy_treeT3_zero_lt_treeT3_one hn,
    energy_treeT3_one_lt_endStarTree_four n⟩

end ReferenceTrees

/-! ### 2. Sharp Lower Bound Among All Trees of Diameter at Least $4$ -/

section DiamGeFourBound

private def spineEdge {V : Type*} {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) (r : Fin 4) : Sym2 V :=
  s(emb r.castSucc, emb r.succ)

private lemma spineEdge_injective {V : Type*} {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) : Function.Injective (spineEdge emb) := by
  intro r₁ r₂ h
  simp only [spineEdge, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_injective 4 (emb.injective h1)
  · have hv1 := congrArg Fin.val (emb.injective h1)
    have hv2 := congrArg Fin.val (emb.injective h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega

private lemma spineEdge_mem_edgeFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T) (r : Fin 4) :
    spineEdge emb r ∈ T.edgeFinset := by
  rw [T.mem_edgeFinset]
  change T.Adj (emb r.castSucc) (emb r.succ)
  rw [emb.map_adj_iff, pathGraph_adj]; left; simp [Fin.val_castSucc]

private def spineVerts {V : Type*} {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) : Finset V :=
  Finset.univ.map emb.toEmbedding

private lemma mem_spineVerts_iff {V : Type*} {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) {x : V} :
    x ∈ spineVerts emb ↔ ∃ i : Fin 5, emb i = x := by
  simp [spineVerts]

private lemma card_spineVerts {V : Type*} {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) : #(spineVerts emb) = 5 := by
  simp [spineVerts]

private def spineEdges {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) : Finset (Sym2 V) :=
  Finset.univ.image (spineEdge emb)

private lemma card_spineEdges {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) : #(spineEdges emb) = 4 := by
  rw [spineEdges, Finset.card_image_of_injective _ (spineEdge_injective emb)]; simp

private lemma mem_spineEdges_iff_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T) {e : Sym2 V} :
    e ∈ spineEdges emb ↔ e ∈ T.edgeFinset ∧ ∀ x ∈ e, x ∈ spineVerts emb := by
  refine ⟨fun he ↦ ?_, fun ⟨he, hmem⟩ ↦ ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp he
    refine ⟨spineEdge_mem_edgeFinset emb r, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (mem_spineVerts_iff emb).mpr ⟨r.castSucc, rfl⟩
    · exact (mem_spineVerts_iff emb).mpr ⟨r.succ, rfl⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : T.Adj a b := T.mem_edgeFinset.mp he
      obtain ⟨i, rfl⟩ := (mem_spineVerts_iff emb).mp (hmem a (Sym2.mem_mk_left a b))
      obtain ⟨j, rfl⟩ := (mem_spineVerts_iff emb).mp (hmem b (Sym2.mem_mk_right _ b))
      rw [emb.map_adj_iff, pathGraph_adj] at hab
      rcases hab with h1 | h2
      · let r : Fin 4 := ⟨i.val, by have := j.isLt; omega⟩
        have hc : r.castSucc = i := Fin.ext (by simp [r])
        have hs : r.succ = j := Fin.ext (by simp [r, h1])
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [spineEdge, hc, hs]⟩
      · let r : Fin 4 := ⟨j.val, by have := i.isLt; omega⟩
        have hc : r.castSucc = j := Fin.ext (by simp [r])
        have hs : r.succ = i := Fin.ext (by simp [r, h2])
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r,
          by simp [spineEdge, hc, hs, Sym2.eq_swap]⟩

private def offSpineEdges {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T) : Finset (Sym2 V) :=
  T.edgeFinset \ spineEdges emb

private lemma card_offSpineEdges {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 5 ≤ Fintype.card V)
    (emb : pathGraph 5 ↪g T) :
    #(offSpineEdges emb) = Fintype.card V - 5 := by
  have hsub : spineEdges emb ⊆ T.edgeFinset :=
    fun _ he ↦ ((mem_spineEdges_iff_endpoints emb).mp he).1
  rw [offSpineEdges, Finset.card_sdiff_of_subset hsub, card_spineEdges]
  have hedge := hT.card_edgeFinset; omega

private lemma offSpineEdge_exists_other {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T)
    {f : Sym2 V} (hf : f ∈ offSpineEdges emb) {i : Fin 5} (hi : emb i ∈ f) :
    ∃ w : V, w ∉ spineVerts emb ∧ T.Adj (emb i) w ∧ f = s(emb i, w) := by
  obtain ⟨hf_edge, hf_not⟩ := Finset.mem_sdiff.mp hf
  induction f using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := T.mem_edgeFinset.mp hf_edge
    rcases Sym2.mem_iff.mp hi with rfl | rfl
    · refine ⟨b, fun hb ↦ hf_not ((mem_spineEdges_iff_endpoints emb).mpr ⟨hf_edge, fun x hx ↦ ?_⟩),
        hab, rfl⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact (mem_spineVerts_iff emb).mpr ⟨i, rfl⟩
      · exact hb
    · refine ⟨a, fun ha ↦ hf_not ((mem_spineEdges_iff_endpoints emb).mpr ⟨hf_edge, fun x hx ↦ ?_⟩),
        hab.symm, Sym2.eq_swap⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact (mem_spineVerts_iff emb).mpr ⟨i, rfl⟩

private lemma offSpineEdge_spine_unique {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T)
    {f : Sym2 V} (hf : f ∈ offSpineEdges emb) {i₁ i₂ : Fin 5}
    (h₁ : emb i₁ ∈ f) (h₂ : emb i₂ ∈ f) : i₁ = i₂ := by
  obtain ⟨w, hw, -, rfl⟩ := offSpineEdge_exists_other emb hf h₁
  rcases Sym2.mem_iff.mp h₂ with h | h
  · exact (emb.injective h).symm
  · exact (hw ((mem_spineVerts_iff emb).mpr ⟨i₂, h⟩)).elim

private lemma disjoint_toFinset_mk_right {V : Type*} [DecidableEq V] (f : Sym2 V) (x y : V) :
    Disjoint f.toFinset (s(x, y).toFinset) ↔ x ∉ f ∧ y ∉ f := by
  rw [Finset.disjoint_right]
  simp only [Sym2.mem_toFinset, Sym2.mem_iff]
  exact ⟨fun h ↦ ⟨h (Or.inl rfl), h (Or.inr rfl)⟩,
    fun ⟨hx, hy⟩ _ hz ↦ hz.elim (· ▸ hx) (· ▸ hy)⟩

private lemma ne_of_disjoint_toFinset {V : Type*} [DecidableEq V] {e₁ e₂ : Sym2 V}
    (h : Disjoint e₁.toFinset e₂.toFinset) : e₁ ≠ e₂ := fun heq ↦ by
  induction e₁ using Sym2.ind with
  | _ u v =>
    exact Finset.disjoint_left.mp h
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
      (heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))

private def disjSpine {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (emb : pathGraph 5 ↪g T) (f : Sym2 V) : Finset (Fin 4) :=
  Finset.univ.filter fun r : Fin 4 ↦ Disjoint f.toFinset (spineEdge emb r).toFinset

private lemma card_disjSpine_ge_two_and_eq_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T)
    {f : Sym2 V} (hf : f ∈ offSpineEdges emb) :
    2 ≤ #(disjSpine emb f) ∧
      (#(disjSpine emb f) = 2 → ∃ i : Fin 5, (i = 1 ∨ i = 2 ∨ i = 3) ∧ emb i ∈ f) := by
  by_cases hex : ∃ i : Fin 5, emb i ∈ f
  · obtain ⟨i, hi⟩ := hex
    have hiff : ∀ j : Fin 5, emb j ∈ f ↔ j = i :=
      fun j ↦ ⟨fun hj ↦ offSpineEdge_spine_unique emb hf hj hi, fun h ↦ h ▸ hi⟩
    have hset : disjSpine emb f =
        Finset.univ.filter (fun r : Fin 4 ↦ r.castSucc ≠ i ∧ r.succ ≠ i) := by
      ext r; simp [disjSpine, spineEdge, disjoint_toFinset_mk_right, hiff]
    rw [hset]
    fin_cases i <;>
      (first
        | exact ⟨by decide, fun h ↦ absurd h (by decide)⟩
        | exact ⟨by decide, fun _ ↦ ⟨_, by decide, hi⟩⟩)
  · push Not at hex
    have hset : disjSpine emb f = Finset.univ := by
      ext r; simp [disjSpine, spineEdge, disjoint_toFinset_mk_right, hex]
    rw [hset, Finset.card_fin]; exact ⟨by omega, by omega⟩

private lemma pair_mem_edgeMatchings_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ G.edgeFinset) (h₂ : e₂ ∈ G.edgeFinset)
    (hdisj : Disjoint e₁.toFinset e₂.toFinset) :
    ({e₁, e₂} : Finset (Sym2 V)) ∈ G.edgeMatchings 2 := by
  rw [SimpleGraph.mem_edgeMatchings_iff, SimpleGraph.isEdgeMatching_iff_card]
  refine ⟨fun e he ↦ ?_, fun a ha b hb hab ↦ ?_, Finset.card_pair (ne_of_disjoint_toFinset hdisj)⟩
  · rcases Finset.mem_insert.mp he with rfl | h
    · exact G.mem_edgeFinset.mp h₁
    · rw [Finset.mem_singleton.mp h]; exact G.mem_edgeFinset.mp h₂
  · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · rw [Finset.mem_singleton.mp hb']; exact hdisj
    · rw [Finset.mem_singleton.mp ha']; exact hdisj.symm
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab
      exact (hab rfl).elim

private lemma edgeMatchingCount_two_decomp_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T) :
    3 + (∑ f ∈ offSpineEdges emb, #(disjSpine emb f)) +
        #((T.edgeMatchings 2).filter fun M ↦ M ⊆ offSpineEdges emb) ≤
      T.edgeMatchingCount 2 := by
  let p02 : Finset (Sym2 V) := {spineEdge emb 0, spineEdge emb 2}
  let p03 : Finset (Sym2 V) := {spineEdge emb 0, spineEdge emb 3}
  let p13 : Finset (Sym2 V) := {spineEdge emb 1, spineEdge emb 3}
  let A_PP : Finset (Finset (Sym2 V)) := {p02, p03, p13}
  let A_PE : Finset (Finset (Sym2 V)) :=
    ((offSpineEdges emb).sigma (disjSpine emb)).image fun p ↦ {p.1, spineEdge emb p.2}
  let A_EE : Finset (Finset (Sym2 V)) :=
    (T.edgeMatchings 2).filter fun M ↦ M ⊆ offSpineEdges emb
  have hspine_disj : ∀ {r₁ r₂ : Fin 4},
      r₁.castSucc ≠ r₂.castSucc → r₁.castSucc ≠ r₂.succ →
      r₁.succ ≠ r₂.castSucc → r₁.succ ≠ r₂.succ →
      Disjoint (spineEdge emb r₁).toFinset (spineEdge emb r₂).toFinset := by
    intro r₁ r₂ h1 h2 h3 h4
    rw [spineEdge, spineEdge, disjoint_toFinset_mk_right]
    simp only [Sym2.mem_iff, emb.injective.eq_iff]; exact ⟨by tauto, by tauto⟩
  have hPP_sub : A_PP ⊆ T.edgeMatchings 2 := by
    intro M hM
    simp only [A_PP, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;>
      exact pair_mem_edgeMatchings_two (spineEdge_mem_edgeFinset emb _)
        (spineEdge_mem_edgeFinset emb _)
        (hspine_disj (by decide) (by decide) (by decide) (by decide))
  have hpair_ne : ∀ {a b c d : Fin 4}, a ≠ c → a ≠ d →
      ({spineEdge emb a, spineEdge emb b} : Finset (Sym2 V)) ≠
        {spineEdge emb c, spineEdge emb d} := by
    intro a b c d hac had h
    have hm : spineEdge emb a ∈ ({spineEdge emb c, spineEdge emb d} : Finset (Sym2 V)) :=
      h ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, (spineEdge_injective emb).eq_iff] at hm
    exact hm.elim hac had
  have hcard_PP : #A_PP = 3 := by
    have h02_03 : p02 ≠ p03 := by
      dsimp only [p02, p03]
      rw [Finset.pair_comm (spineEdge emb 0) (spineEdge emb 2)]
      exact hpair_ne (by decide) (by decide)
    have h02_13 : p02 ≠ p13 := hpair_ne (a := 0) (b := 2) (c := 1) (d := 3) (by decide) (by decide)
    have h03_13 : p03 ≠ p13 := hpair_ne (a := 0) (b := 3) (c := 1) (d := 3) (by decide) (by decide)
    dsimp [A_PP]
    rw [Finset.card_insert_of_notMem (by simp [h02_03, h02_13]), Finset.card_pair h03_13]
  have hPE_sub : A_PE ⊆ T.edgeMatchings 2 := by
    intro M hM
    obtain ⟨⟨f, r⟩, hp, rfl⟩ := Finset.mem_image.mp hM
    obtain ⟨hf, hr⟩ := Finset.mem_sigma.mp hp
    exact pair_mem_edgeMatchings_two (Finset.mem_sdiff.mp hf).1
      (spineEdge_mem_edgeFinset emb r) (Finset.mem_filter.mp hr).2
  have hcard_PE : #A_PE = ∑ f ∈ offSpineEdges emb, #(disjSpine emb f) := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_sigma (offSpineEdges emb) (disjSpine emb)
    · rintro ⟨f₁, r₁⟩ hp₁ ⟨f₂, r₂⟩ _ heq
      dsimp only at heq
      have hf₁_not : f₁ ∉ spineEdges emb := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp₁).1).2
      have hr₁_mem : spineEdge emb r₁ ∈ spineEdges emb :=
        Finset.mem_image_of_mem _ (Finset.mem_univ r₁)
      have hr₂_mem : spineEdge emb r₂ ∈ spineEdges emb :=
        Finset.mem_image_of_mem _ (Finset.mem_univ r₂)
      have hf_eq : f₁ = f₂ := by
        have hm : f₁ ∈ ({f₂, spineEdge emb r₂} : Finset (Sym2 V)) := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with rfl | h
        · rfl
        · exact (hf₁_not (Finset.mem_singleton.mp h ▸ hr₂_mem)).elim
      subst hf_eq
      have hr_eq : r₁ = r₂ := by
        have hm : spineEdge emb r₁ ∈ ({f₁, spineEdge emb r₂} : Finset (Sym2 V)) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hm with h | h
        · exact (hf₁_not (h ▸ hr₁_mem)).elim
        · exact spineEdge_injective emb (Finset.mem_singleton.mp h)
      subst hr_eq; rfl
  have hPP_in_spine : ∀ M ∈ A_PP, M ⊆ spineEdges emb := by
    intro M hM e he
    simp only [A_PP, p02, p03, p13, Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hdisj_PP_PE : Disjoint A_PP A_PE := by
    rw [Finset.disjoint_left]; intro M hPP hPE
    obtain ⟨⟨f, _⟩, hp, rfl⟩ := Finset.mem_image.mp hPE
    exact (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).1).2
      (hPP_in_spine _ hPP (Finset.mem_insert_self _ _))
  have hdisj_PP_EE : Disjoint A_PP A_EE := by
    rw [Finset.disjoint_left]; intro M hPP hEE
    have hM2 := (SimpleGraph.mem_edgeMatchings_iff.mp (hPP_sub hPP)).2
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #M)
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hEE).2 he)).2 (hPP_in_spine M hPP he)
  have hdisj_PE_EE : Disjoint A_PE A_EE := by
    rw [Finset.disjoint_left]; intro M hPE hEE
    obtain ⟨⟨_, r⟩, _, rfl⟩ := Finset.mem_image.mp hPE
    have hr_off := (Finset.mem_filter.mp hEE).2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (Finset.mem_sdiff.mp hr_off).2 (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  rw [T.edgeMatchingCount_eq_card_edgeMatchings, ← hcard_PP, ← hcard_PE,
    ← Finset.card_union_of_disjoint hdisj_PP_PE,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_PP_EE, hdisj_PE_EE⟩)]
  exact Finset.card_le_card
    (Finset.union_subset (Finset.union_subset hPP_sub hPE_sub) (Finset.filter_subset _ _))

private lemma disjoint_offSpine_of_spine_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (emb : pathGraph 5 ↪g T)
    {f₁ f₂ : Sym2 V} (hf₁ : f₁ ∈ offSpineEdges emb) (hf₂ : f₂ ∈ offSpineEdges emb)
    {i₁ i₂ : Fin 5} (hi₁ : emb i₁ ∈ f₁) (hi₂ : emb i₂ ∈ f₂) (hne : i₁ ≠ i₂) :
    Disjoint f₁.toFinset f₂.toFinset := by
  obtain ⟨w₁, hw₁_not, hadj₁, rfl⟩ := offSpineEdge_exists_other emb hf₁ hi₁
  obtain ⟨w₂, hw₂_not, hadj₂, rfl⟩ := offSpineEdge_exists_other emb hf₂ hi₂
  rw [disjoint_toFinset_mk_right]
  simp only [Sym2.mem_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact hne (emb.injective h.symm)
    · exact hw₁_not ((mem_spineVerts_iff emb).mpr ⟨i₂, h⟩)
  · rintro (h | h)
    · exact hw₂_not ((mem_spineVerts_iff emb).mpr ⟨i₁, h.symm⟩)
    · have hadj₂' : T.Adj (emb i₂) w₁ := h ▸ hadj₂
      let q₁ : T.Walk (emb i₁) (emb i₂) := Walk.cons hadj₁ (Walk.cons hadj₂'.symm Walk.nil)
      have hq₁_path : q₁.IsPath := by
        rw [Walk.isPath_def]; simp [q₁, hadj₁.ne, emb.injective.ne hne, hadj₂'.symm.ne]
      have htreeP : (pathGraph 5).IsTree := isTree_pathGraph_add_one 4
      let q₂ : T.Walk (emb i₁) (emb i₂) := (htreeP.uniquePath i₁ i₂).map emb.toHom
      have hq₂_path : q₂.IsPath := by
        rw [Walk.isPath_def, Walk.support_map]
        exact (htreeP.uniquePath_isPath i₁ i₂).support_nodup.map emb.injective
      have heq : q₁ = q₂ := (hT.existsUnique_path (emb i₁) (emb i₂)).unique hq₁_path hq₂_path
      have hw₁_mem : w₁ ∈ q₂.support := by rw [← heq]; simp [q₁]
      rw [Walk.support_map, List.mem_map] at hw₁_mem
      obtain ⟨j, -, hj⟩ := hw₁_mem
      exact hw₁_not ((mem_spineVerts_iff emb).mpr ⟨j, hj⟩)

private lemma edgeMatchingCount_three_pos_of_adj_mid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (emb : pathGraph 5 ↪g T)
    {f : Sym2 V} (hf : f ∈ offSpineEdges emb) (hmid : emb 2 ∈ f) :
    0 < T.edgeMatchingCount 3 := by
  obtain ⟨w, hw_not, hadj, rfl⟩ := offSpineEdge_exists_other emb hf hmid
  let e₀ : Sym2 V := spineEdge emb 0
  let e₁ : Sym2 V := s(emb 2, w)
  let e₂ : Sym2 V := spineEdge emb 3
  have hw_ne : ∀ j : Fin 5, w ≠ emb j :=
    fun j h ↦ hw_not ((mem_spineVerts_iff emb).mpr ⟨j, h.symm⟩)
  have hd01 : Disjoint e₀.toFinset e₁.toFinset := by
    dsimp only [e₀, e₁]; rw [disjoint_toFinset_mk_right]
    simp only [spineEdge, Sym2.mem_iff, emb.injective.eq_iff]
    exact ⟨by decide, fun h ↦ h.elim (hw_ne _) (hw_ne _)⟩
  have hd02 : Disjoint e₀.toFinset e₂.toFinset := by
    dsimp only [e₀, e₂, spineEdge]; rw [disjoint_toFinset_mk_right]
    simp only [Sym2.mem_iff, emb.injective.eq_iff]; exact ⟨by decide, by decide⟩
  have hd12 : Disjoint e₁.toFinset e₂.toFinset := by
    dsimp only [e₁, e₂, spineEdge]; rw [disjoint_toFinset_mk_right]
    simp only [Sym2.mem_iff, emb.injective.eq_iff]
    exact ⟨fun h ↦ h.elim (by decide) fun h2 ↦ hw_ne _ h2.symm,
      fun h ↦ h.elim (by decide) fun h2 ↦ hw_ne _ h2.symm⟩
  let M : Finset (Sym2 V) := {e₀, e₁, e₂}
  have hM_card : #M = 3 := by
    dsimp [M]
    rw [Finset.card_insert_of_notMem (by simp [ne_of_disjoint_toFinset hd01,
      ne_of_disjoint_toFinset hd02]), Finset.card_pair (ne_of_disjoint_toFinset hd12)]
  have hM_mem : M ∈ T.edgeMatchings 3 := by
    rw [SimpleGraph.mem_edgeMatchings_iff, SimpleGraph.isEdgeMatching_iff_card]
    refine ⟨fun e he ↦ ?_, fun a ha b hb hab ↦ ?_, hM_card⟩
    · simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact T.mem_edgeFinset.mp (spineEdge_mem_edgeFinset emb 0)
      · exact hadj
      · exact T.mem_edgeFinset.mp (spineEdge_mem_edgeFinset emb 3)
    · simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        (first
          | exact (hab rfl).elim | exact hd01 | exact hd02 | exact hd12
          | exact hd01.symm | exact hd02.symm | exact hd12.symm)
  rw [T.edgeMatchingCount_eq_card_edgeMatchings]
  exact Finset.card_pos.mpr ⟨M, hM_mem⟩

private def pathGraphRevIso (m : ℕ) : pathGraph m ≃g pathGraph m where
  toEquiv := Fin.revPerm
  map_rel_iff' {x y} := by
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    have := x.isLt; have := y.isLt; omega

private lemma iso_endStarTree_four_zero_of_all_at_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 5 ≤ Fintype.card V)
    (emb : pathGraph 5 ↪g T) (hall : ∀ f ∈ offSpineEdges emb, emb 3 ∈ f) :
    Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5)) := by
  let n := Fintype.card V
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hadj_off_imp : ∀ {w u : V}, w ∉ spineVerts emb → T.Adj w u → u = emb 3 := by
    intro w u hw hadj
    have hmem_off : s(w, u) ∈ offSpineEdges emb := by
      refine Finset.mem_sdiff.mpr ⟨T.mem_edgeFinset.mpr hadj, fun hsp ↦ hw ?_⟩
      exact ((mem_spineEdges_iff_endpoints emb).mp hsp).2 w (Sym2.mem_mk_left w u)
    rcases Sym2.mem_iff.mp (hall _ hmem_off) with h3 | h3
    · exact (hw ((mem_spineVerts_iff emb).mpr ⟨3, h3⟩)).elim
    · exact h3.symm
  have hadj_off_iff : ∀ {w u : V}, w ∉ spineVerts emb → (T.Adj w u ↔ u = emb 3) := by
    intro w u hw
    refine ⟨hadj_off_imp hw, ?_⟩
    rintro rfl
    obtain ⟨z, hzw⟩ := exists_ne w
    obtain ⟨p⟩ := hT.connected w z
    cases p with
    | nil => exact (hzw rfl).elim
    | @cons _ v _ hwv _ => exact hadj_off_imp hw hwv ▸ hwv
  have hcardW : Fintype.card {w : V // w ∉ spineVerts emb} = n - 5 := by
    rw [Fintype.card_of_subtype (Finset.univ \ spineVerts emb) (fun w ↦ by simp),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_spineVerts]
  let eW : Fin (n - 5) ≃ {w : V // w ∉ spineVerts emb} :=
    (Fintype.equivFinOfCardEq hcardW).symm
  let f : EndStarVertex 4 0 (n - 5) → V
    | .spine i => emb i
    | .leftLeaf j => Fin.elim0 j
    | .rightLeaf k => (eW k).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y
    · exact congrArg EndStarVertex.spine (emb.injective hxy)
    · rename_i j; exact Fin.elim0 j
    · rename_i i₁ k; exact ((eW k).2 ((mem_spineVerts_iff emb).mpr ⟨i₁, hxy⟩)).elim
    · rename_i j _; exact Fin.elim0 j
    · rename_i j _; exact Fin.elim0 j
    · rename_i j _; exact Fin.elim0 j
    · rename_i k₁ i₂; exact ((eW k₁).2 ((mem_spineVerts_iff emb).mpr ⟨i₂, hxy.symm⟩)).elim
    · rename_i _ j; exact Fin.elim0 j
    · exact congrArg EndStarVertex.rightLeaf (eW.injective (Subtype.ext hxy))
  have hcard_eq : Fintype.card (EndStarVertex 4 0 (n - 5)) = Fintype.card V := by
    rw [card_endStarVertex]; omega
  have hf_surj : Function.Surjective f := fun y ↦ by
    have himg : Finset.univ.image f = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Finset.card_univ,
          hcard_eq])
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ y)
    exact ⟨x, hx⟩
  let iso : endStarTree 4 0 (n - 5) ≃g T :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := by
        intro u v
        change T.Adj (f u) (f v) ↔ (endStarTree 4 0 (n - 5)).Adj u v
        cases u <;> cases v
        · rw [emb.map_adj_iff, endStarTree_adj_spine_spine]
        · rename_i _ j; exact Fin.elim0 j
        · rename_i i₁ k; dsimp [f]
          rw [T.adj_comm, hadj_off_iff (eW k).2, emb.injective.eq_iff,
            endStarTree_adj_spine_rightLeaf]; rfl
        · rename_i j _; exact Fin.elim0 j
        · rename_i j _; exact Fin.elim0 j
        · rename_i j _; exact Fin.elim0 j
        · rename_i k i₂; dsimp [f]
          rw [hadj_off_iff (eW k).2, emb.injective.eq_iff, endStarTree_adj_rightLeaf_spine]; rfl
        · rename_i _ j; exact Fin.elim0 j
        · rename_i k k'; dsimp [f]; rw [hadj_off_iff (eW k).2]
          simp only [not_endStarTree_adj_rightLeaf_rightLeaf, iff_false]
          exact fun h ↦ (eW k').2 ((mem_spineVerts_iff emb).mpr ⟨3, h.symm⟩) }
  exact ⟨iso.symm⟩

/-- Every finite tree `T` on `n ≥ 5` vertices with `4 ≤ T.diam` has at least `2 * n - 7`
two-edge matchings. -/
theorem two_mul_card_sub_seven_le_edgeMatchingCount_two_of_four_le_diam
    {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) (hd : 4 ≤ T.diam) :
    2 * Fintype.card V - 7 ≤ T.edgeMatchingCount 2 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨u₀, v₀, huv₀⟩ := T.exists_dist_eq_diam
  obtain ⟨emb⟩ := hT.exists_embedding_pathGraph_of_le_dist (u := u₀) (v := v₀) (k := 4) (by omega)
  have hsum_ge : 2 * (Fintype.card V - 5) ≤ ∑ f ∈ offSpineEdges emb, #(disjSpine emb f) := by
    calc
      2 * (Fintype.card V - 5)
          = ∑ _f ∈ offSpineEdges emb, 2 := by
              rw [Finset.sum_const, card_offSpineEdges hT hV emb, smul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ offSpineEdges emb, #(disjSpine emb f) :=
            Finset.sum_le_sum fun f hf ↦ (card_disjSpine_ge_two_and_eq_two_iff emb hf).1
  have hdecomp := edgeMatchingCount_two_decomp_le emb
  omega

private lemma iso_endStarTree_four_zero_of_edgeMatchingCount_eq
    {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) (hd : 4 ≤ T.diam)
    (hm2 : T.edgeMatchingCount 2 = 2 * Fintype.card V - 7)
    (hm3 : T.edgeMatchingCount 3 = 0) :
    Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5)) := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨u₀, v₀, huv₀⟩ := T.exists_dist_eq_diam
  obtain ⟨emb⟩ := hT.exists_embedding_pathGraph_of_le_dist (u := u₀) (v := v₀) (k := 4) (by omega)
  have hconst : ∑ _f ∈ offSpineEdges emb, 2 = 2 * (Fintype.card V - 5) := by
    rw [Finset.sum_const, card_offSpineEdges hT hV emb, smul_eq_mul, mul_comm]
  have hsum_ge : 2 * (Fintype.card V - 5) ≤ ∑ f ∈ offSpineEdges emb, #(disjSpine emb f) :=
    hconst ▸ Finset.sum_le_sum fun f hf ↦ (card_disjSpine_ge_two_and_eq_two_iff emb hf).1
  have hdecomp := edgeMatchingCount_two_decomp_le emb
  have hsum_eq : ∑ f ∈ offSpineEdges emb, #(disjSpine emb f) = ∑ _f ∈ offSpineEdges emb, 2 := by
    omega
  have hAEE_zero : #((T.edgeMatchings 2).filter fun M ↦ M ⊆ offSpineEdges emb) = 0 := by omega
  have hall_two : ∀ f ∈ offSpineEdges emb, #(disjSpine emb f) = 2 := fun f hf ↦
    ((Finset.sum_eq_sum_iff_of_le fun g hg ↦
      (card_disjSpine_ge_two_and_eq_two_iff emb hg).1).mp hsum_eq.symm f hf).symm
  have hno_disj_off : ∀ f₁ ∈ offSpineEdges emb, ∀ f₂ ∈ offSpineEdges emb,
      ¬ Disjoint f₁.toFinset f₂.toFinset := by
    intro f₁ hf₁ f₂ hf₂ hdisj
    have hmem : ({f₁, f₂} : Finset (Sym2 V)) ∈
        (T.edgeMatchings 2).filter fun M ↦ M ⊆ offSpineEdges emb := by
      refine Finset.mem_filter.mpr ⟨pair_mem_edgeMatchings_two (Finset.mem_sdiff.mp hf₁).1
        (Finset.mem_sdiff.mp hf₂).1 hdisj, fun e he ↦ ?_⟩
      rcases Finset.mem_insert.mp he with rfl | h
      · exact hf₁
      · rw [Finset.mem_singleton.mp h]; exact hf₂
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩; omega
  by_cases hemp : (offSpineEdges emb).Nonempty
  · obtain ⟨f₀, hf₀⟩ := hemp
    obtain ⟨i₀, hi₀_cases, hi₀_mem⟩ :=
      (card_disjSpine_ge_two_and_eq_two_iff emb hf₀).2 (hall_two f₀ hf₀)
    have hi₀_ne2 : i₀ ≠ 2 := by
      rintro rfl; have := edgeMatchingCount_three_pos_of_adj_mid emb hf₀ hi₀_mem; omega
    have hall_i₀ : ∀ f ∈ offSpineEdges emb, emb i₀ ∈ f := by
      intro f hf
      obtain ⟨j, -, hj_mem⟩ := (card_disjSpine_ge_two_and_eq_two_iff emb hf).2 (hall_two f hf)
      have hji : j = i₀ := by
        by_contra hne
        exact hno_disj_off f hf f₀ hf₀
          (disjoint_offSpine_of_spine_ne hT emb hf hf₀ hj_mem hi₀_mem hne)
      exact hji ▸ hj_mem
    rcases hi₀_cases with rfl | rfl | rfl
    · let embRev : pathGraph 5 ↪g T := (pathGraphRevIso 5).toRelEmbedding.trans emb
      have hverts_eq : spineVerts embRev = spineVerts emb := by
        ext x; rw [mem_spineVerts_iff, mem_spineVerts_iff]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, hj⟩,
          fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa [embRev, pathGraphRevIso] using hj⟩⟩
      have hoff_eq : offSpineEdges embRev = offSpineEdges emb := by
        have hsp_eq : spineEdges embRev = spineEdges emb := by
          ext e; rw [mem_spineEdges_iff_endpoints, mem_spineEdges_iff_endpoints, hverts_eq]
        rw [offSpineEdges, offSpineEdges, hsp_eq]
      refine iso_endStarTree_four_zero_of_all_at_three hT hV embRev fun f hf ↦ ?_
      rw [hoff_eq] at hf
      have hrev3 : (3 : Fin 5).rev = 1 := by decide
      change emb ((3 : Fin 5).rev) ∈ f
      rw [hrev3]; exact hall_i₀ f hf
    · exact (hi₀_ne2 rfl).elim
    · exact iso_endStarTree_four_zero_of_all_at_three hT hV emb hall_i₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact iso_endStarTree_four_zero_of_all_at_three hT hV emb (by simp [hemp])

/-- Every finite tree `T` on `n ≥ 5` vertices with `4 ≤ T.diam` dominates
`endStarTree 4 0 (n - 5)` in the matching quasi-order `SimpleGraph.MatchingLe`. -/
theorem matchingLe_endStarTree_four_of_four_le_diam
    {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) (hd : 4 ≤ T.diam) :
    (endStarTree 4 0 (Fintype.card V - 5)).MatchingLe T := by
  classical
  intro k
  rcases k with _ | _ | _ | k
  · simp
  · rw [edgeMatchingCount_endStarTree_four_zero_one, T.edgeMatchingCount_one]
    have hedge := hT.card_edgeFinset; omega
  · change (endStarTree 4 0 (Fintype.card V - 5)).edgeMatchingCount 2 ≤ T.edgeMatchingCount 2
    rw [edgeMatchingCount_endStarTree_four_zero_two]
    have hm2 := two_mul_card_sub_seven_le_edgeMatchingCount_two_of_four_le_diam hT hV hd
    omega
  · rw [edgeMatchingCount_endStarTree_four_zero_of_three_le _ (by omega : 3 ≤ k + 3)]
    exact Nat.zero_le _

/-- Every finite tree `T` on `n ≥ 5` vertices with `4 ≤ T.diam` that is not isomorphic to
`endStarTree 4 0 (n - 5)` strictly dominates `endStarTree 4 0 (n - 5)` in `SimpleGraph.MatchingLt`.
-/
theorem matchingLt_endStarTree_four_of_four_le_diam
    {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) (hd : 4 ≤ T.diam)
    (hnot : ¬ Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5))) :
    (endStarTree 4 0 (Fintype.card V - 5)).MatchingLt T := by
  have hle := matchingLe_endStarTree_four_of_four_le_diam hT hV hd
  refine ⟨hle, ?_⟩
  by_contra! hall
  have hm2 : T.edgeMatchingCount 2 = 2 * Fintype.card V - 7 := by
    have hge := hle 2; have hle2 := hall 2
    rw [edgeMatchingCount_endStarTree_four_zero_two] at hge hle2; omega
  have hm3 : T.edgeMatchingCount 3 = 0 := by
    have hle3 := hall 3
    rw [edgeMatchingCount_endStarTree_four_zero_of_three_le _ le_rfl] at hle3; omega
  exact hnot (iso_endStarTree_four_zero_of_edgeMatchingCount_eq hT hV hd hm2 hm3)

/-- **Unconditional sharp lower bound on adjacency energy for trees of diameter $\ge 4$**: for
every finite tree `T` on `n = Fintype.card V ≥ 5` vertices with `4 ≤ T.diam` (valid for **all**
`5 ≤ n`, including `n = 8`), `(endStarTree 4 0 (n - 5)).energy ≤ T.energy`. -/
theorem energy_endStarTree_four_le_of_four_le_diam
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) (hd : 4 ≤ T.diam) :
    (endStarTree 4 0 (Fintype.card V - 5)).energy ≤ T.energy :=
  isAcyclic_energy_le_of_matchingLe
    (isTree_endStarTree 4 0 (Fintype.card V - 5)).isAcyclic hT.isAcyclic
    (matchingLe_endStarTree_four_of_four_le_diam hT hV hd)

/-- **Equality characterization for diameter-$\ge 4$ tree adjacency energy**: for every finite tree
`T` on `n = Fintype.card V ≥ 5` vertices with `4 ≤ T.diam`,
`T.energy = (endStarTree 4 0 (n - 5)).energy` if and only if
`Nonempty (T ≃g endStarTree 4 0 (n - 5))`. -/
theorem energy_eq_endStarTree_four_iff_of_four_le_diam
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) (hd : 4 ≤ T.diam) :
    T.energy = (endStarTree 4 0 (Fintype.card V - 5)).energy ↔
      Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.energy_eq⟩
  have hle := matchingLe_endStarTree_four_of_four_le_diam hT hV hd
  have hall := (isAcyclic_energy_eq_iff_of_matchingLe
    (isTree_endStarTree 4 0 (Fintype.card V - 5)).isAcyclic hT.isAcyclic hle).mp heq.symm
  have hm2 : T.edgeMatchingCount 2 = 2 * Fintype.card V - 7 := by
    have h2 := hall 2; rw [edgeMatchingCount_endStarTree_four_zero_two] at h2; omega
  have hm3 : T.edgeMatchingCount 3 = 0 := by
    have h3 := hall 3
    rw [edgeMatchingCount_endStarTree_four_zero_of_three_le _ le_rfl] at h3; exact h3.symm
  exact iso_endStarTree_four_zero_of_edgeMatchingCount_eq hT hV hd hm2 hm3

/-- **Strict lower bound on adjacency energy for trees of diameter $\ge 4$**: for every finite tree
`T` on `n = Fintype.card V ≥ 5` vertices with `4 ≤ T.diam` and
`¬ Nonempty (T ≃g endStarTree 4 0 (n - 5))`, `(endStarTree 4 0 (n - 5)).energy < T.energy`. -/
theorem energy_endStarTree_four_lt_of_four_le_diam
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) (hd : 4 ≤ T.diam)
    (hnot : ¬ Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5))) :
    (endStarTree 4 0 (Fintype.card V - 5)).energy < T.energy :=
  isAcyclic_energy_lt_of_matchingLt
    (isTree_endStarTree 4 0 (Fintype.card V - 5)).isAcyclic hT.isAcyclic
    (matchingLt_endStarTree_four_of_four_le_diam hT hV hd hnot)

end DiamGeFourBound

/-! ### 3. Global Lower Tree Energy Ordering and the $n = 8$ Cospectral Witness -/

section GlobalOrderingAndCounterexample

private lemma matchingLe_endStarTree_four_treeT3_of_two_le {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b + 4 = n) :
    (endStarTree 4 0 (n - 5)).MatchingLe (treeT3 a b) := by
  intro k
  rw [edgeMatchingCount_endStarTree_four_zero, edgeMatchingCount_treeT3]
  split_ifs
  · exact le_rfl
  · omega
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [show n - 5 = x + y + 3 by omega]; nlinarith
  · exact le_rfl

/-- For `2 ≤ a`, `2 ≤ b`, and `a + b + 4 = n`, `(endStarTree 4 0 (n - 5)).energy ≤
(treeT3 a b).energy`. -/
theorem energy_endStarTree_four_le_treeT3_of_two_le {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b + 4 = n) :
    (endStarTree 4 0 (n - 5)).energy ≤ (treeT3 a b).energy :=
  isAcyclic_energy_le_of_matchingLe
    (isTree_endStarTree 4 0 (n - 5)).isAcyclic
    (isTree_endStarTree 3 a b).isAcyclic
    (matchingLe_endStarTree_four_treeT3_of_two_le ha hb hab)

/-- For `9 ≤ n`, `2 ≤ a`, `a ≤ b`, and `a + b + 4 = n`,
`(endStarTree 4 0 (n - 5)).energy < (treeT3 a b).energy`. -/
theorem energy_endStarTree_four_lt_treeT3_of_nine_le {n a b : ℕ}
    (hn : 9 ≤ n) (ha : 2 ≤ a) (hle : a ≤ b) (hab : a + b + 4 = n) :
    (endStarTree 4 0 (n - 5)).energy < (treeT3 a b).energy := by
  have hb : 2 ≤ b := ha.trans hle
  refine isAcyclic_energy_lt_of_matchingLt
    (isTree_endStarTree 4 0 (n - 5)).isAcyclic
    (isTree_endStarTree 3 a b).isAcyclic
    ⟨matchingLe_endStarTree_four_treeT3_of_two_le ha hb hab, 2, ?_⟩
  rw [edgeMatchingCount_endStarTree_four_zero_two, edgeMatchingCount_treeT3_two]
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hpos : 1 ≤ x + y := by omega
  rw [show n - 5 = x + y + 3 by omega]; nlinarith

private lemma diam_three_two_le_or_four_le_diam {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 6 ≤ Fintype.card V)
    (h_star : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)))
    (h_t3_0 : ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)))
    (h_t3_1 : ¬ Nonempty (T ≃g treeT3 1 (Fintype.card V - 5))) :
    (∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ a + b + 4 = Fintype.card V ∧ Nonempty (T ≃g treeT3 a b)) ∨
      4 ≤ T.diam := by
  have hd : 3 ≤ T.diam :=
    (compl_connected_iff_three_le_diam hT (by omega)).mp
      ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr h_star)
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · left
    obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    have ha0 : a ≠ 0 := fun h0 ↦ by
      subst h0; have hb : b = Fintype.card V - 4 := by omega
      subst hb; exact h_t3_0 ⟨φ⟩
    have ha1 : a ≠ 1 := fun h1 ↦ by
      subst h1; have hb : b = Fintype.card V - 5 := by omega
      subst hb; exact h_t3_1 ⟨φ⟩
    exact ⟨a, b, by omega, hle_ab, hab, ⟨φ⟩⟩
  · exact Or.inr hd4

/-- Weak lower tree energy bound with minimal three-tree exclusion (`6 ≤ Fintype.card V`): every
finite tree `T` on `n ≥ 6` vertices not isomorphic to `canonicalStarGraph (n - 1)`,
`treeT3 0 (n - 4)`, or `treeT3 1 (n - 5)` satisfies `(endStarTree 4 0 (n - 5)).energy ≤ T.energy`.
-/
theorem energy_endStarTree_four_le_of_not_iso_three_smallest
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 6 ≤ Fintype.card V)
    (h_star : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)))
    (h_t3_0 : ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)))
    (h_t3_1 : ¬ Nonempty (T ≃g treeT3 1 (Fintype.card V - 5))) :
    (endStarTree 4 0 (Fintype.card V - 5)).energy ≤ T.energy := by
  rcases diam_three_two_le_or_four_le_diam hT hV h_star h_t3_0 h_t3_1 with
    ⟨a, b, ha2, hle_ab, hab, ⟨φ⟩⟩ | hd4
  · rw [φ.energy_eq]; exact energy_endStarTree_four_le_treeT3_of_two_le ha2 (ha2.trans hle_ab) hab
  · exact energy_endStarTree_four_le_of_four_le_diam hT (by omega) hd4

/-- **Weak lower tree adjacency energy ordering for all `6 ≤ n`**: if `T` is a finite tree on
`n = Fintype.card V ≥ 6` vertices not isomorphic to `canonicalStarGraph (n - 1)`,
`treeT3 0 (n - 4)`, `treeT3 1 (n - 5)`, or `endStarTree 4 0 (n - 5)`, then
`(endStarTree 4 0 (n - 5)).energy ≤ T.energy`. -/
theorem energy_endStarTree_four_le_of_not_iso_four_smallest
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 6 ≤ Fintype.card V)
    (h_star : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)))
    (h_t3_0 : ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)))
    (h_t3_1 : ¬ Nonempty (T ≃g treeT3 1 (Fintype.card V - 5)))
    (h_t4_0 : ¬ Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5))) :
    (endStarTree 4 0 (Fintype.card V - 5)).energy ≤ T.energy := by
  rcases diam_three_two_le_or_four_le_diam hT hV h_star h_t3_0 h_t3_1 with
    ⟨a, b, ha2, hle_ab, hab, ⟨φ⟩⟩ | hd4
  · rw [φ.energy_eq]; exact energy_endStarTree_four_le_treeT3_of_two_le ha2 (ha2.trans hle_ab) hab
  · exact (energy_endStarTree_four_lt_of_four_le_diam hT (by omega) hd4 h_t4_0).le

/-- Exact matching-count coincidence between `treeT3 2 2` and `endStarTree 4 0 3` at `n = 8`. -/
theorem edgeMatchingCount_treeT3_two_two_eq (k : ℕ) :
    (treeT3 2 2).edgeMatchingCount k = (endStarTree 4 0 3).edgeMatchingCount k := by
  rw [edgeMatchingCount_treeT3, edgeMatchingCount_endStarTree_four_zero]

/-- Cospectrality of the non-isomorphic `8`-vertex trees `treeT3 2 2` and `endStarTree 4 0 3`. -/
theorem charpoly_adjMatrix_treeT3_two_two_eq_endStarTree :
    ((treeT3 2 2).adjMatrix ℝ).charpoly = ((endStarTree 4 0 3).adjMatrix ℝ).charpoly :=
  isAcyclic_charpoly_adjMatrix_eq_of_edgeMatchingCount_eq
    (isTree_endStarTree 3 2 2).isAcyclic (isTree_endStarTree 4 0 3).isAcyclic
    (by rw [card_endStarVertex, card_endStarVertex]) edgeMatchingCount_treeT3_two_two_eq

/-- Exact closed-form adjacency energy `(endStarTree 4 0 3).energy = 2 * √13`. -/
theorem energy_endStarTree_four_zero_three :
    (endStarTree 4 0 3).energy = 2 * Real.sqrt 13 := by
  rw [energy_endStarTree_four_zero]; push_cast
  have h9 : (2 * (3 : ℝ) + 3) = (3 : ℝ) ^ 2 := by norm_num
  rw [h9, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have h52 : 4 * ((3 : ℝ) + 4) + 8 * 3 = 2 ^ 2 * (13 : ℝ) := by norm_num
  rw [h52, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact closed-form adjacency energy `(treeT3 2 2).energy = 2 * √13`. -/
theorem energy_treeT3_two_two :
    (treeT3 2 2).energy = 2 * Real.sqrt 13 := by
  rw [isAcyclic_energy_eq_of_edgeMatchingCount_eq (isTree_endStarTree 3 2 2).isAcyclic
    (isTree_endStarTree 4 0 3).isAcyclic edgeMatchingCount_treeT3_two_two_eq,
    energy_endStarTree_four_zero_three]

/-- **Exact equality characterization for Gutman's lower tree energy bound (`6 ≤ n`)**: among
finite trees `T` on `n = Fintype.card V ≥ 6` vertices not isomorphic to
`canonicalStarGraph (n - 1)`, `treeT3 0 (n - 4)`, `treeT3 1 (n - 5)`, or
`endStarTree 4 0 (n - 5)`, equality `T.energy = (endStarTree 4 0 (n - 5)).energy` holds if and
only if `Fintype.card V = 8 ∧ Nonempty (T ≃g treeT3 2 2)`. -/
theorem energy_endStarTree_four_eq_iff_of_not_iso_four_smallest
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 6 ≤ Fintype.card V)
    (h_star : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)))
    (h_t3_0 : ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)))
    (h_t3_1 : ¬ Nonempty (T ≃g treeT3 1 (Fintype.card V - 5)))
    (h_t4_0 : ¬ Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5))) :
    T.energy = (endStarTree 4 0 (Fintype.card V - 5)).energy ↔
      Fintype.card V = 8 ∧ Nonempty (T ≃g treeT3 2 2) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hc8, ⟨φ⟩⟩ ↦ ?_⟩
  · rcases diam_three_two_le_or_four_le_diam hT hV h_star h_t3_0 h_t3_1 with
      ⟨a, b, ha2, hle_ab, hab, ⟨φ⟩⟩ | hd4
    · have hcard_ge8 : 8 ≤ Fintype.card V := by omega
      rcases eq_or_lt_of_le hcard_ge8 with hc8 | hc9
      · have ha_eq : a = 2 := by omega
        have hb_eq : b = 2 := by omega
        subst ha_eq hb_eq; exact ⟨hc8.symm, ⟨φ⟩⟩
      · exfalso
        have hlt := energy_endStarTree_four_lt_treeT3_of_nine_le (by omega) ha2 hle_ab hab
        rw [φ.energy_eq] at heq; exact hlt.ne' heq
    · exfalso
      exact (energy_endStarTree_four_lt_of_four_le_diam hT (by omega) hd4 h_t4_0).ne' heq
  · rw [φ.energy_eq, hc8]
    change (treeT3 2 2).energy = (endStarTree 4 0 3).energy
    rw [energy_treeT3_two_two, energy_endStarTree_four_zero_three]

/-- **Sharp strict lower tree adjacency energy bound for all `6 ≤ n` with `n ≠ 8`**: if `T` is a
finite tree on `n = Fintype.card V ≥ 6` vertices with `n ≠ 8` that is not isomorphic to
`canonicalStarGraph (n - 1)`, `treeT3 0 (n - 4)`, `treeT3 1 (n - 5)`, or
`endStarTree 4 0 (n - 5)`, then `(endStarTree 4 0 (n - 5)).energy < T.energy`. -/
theorem energy_endStarTree_four_lt_of_ne_eight
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 6 ≤ Fintype.card V) (hne8 : Fintype.card V ≠ 8)
    (h_star : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)))
    (h_t3_0 : ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)))
    (h_t3_1 : ¬ Nonempty (T ≃g treeT3 1 (Fintype.card V - 5)))
    (h_t4_0 : ¬ Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5))) :
    (endStarTree 4 0 (Fintype.card V - 5)).energy < T.energy := by
  have hle := energy_endStarTree_four_le_of_not_iso_four_smallest hT hV h_star h_t3_0 h_t3_1 h_t4_0
  refine lt_of_le_of_ne hle fun heq ↦ hne8 ?_
  exact ((energy_endStarTree_four_eq_iff_of_not_iso_four_smallest
    hT hV h_star h_t3_0 h_t3_1 h_t4_0).mp heq.symm).1

/-- **Complete 5-term strict lower tree adjacency energy ordering for `6 ≤ n` and `n ≠ 8`**:
`E(K_{1, n - 1}) < E(T_{n,3}^{0, n - 4}) < E(T_{n,3}^{1, n - 5}) < E(T_{n,4}^{0, n - 5}) < E(T)`.
-/
theorem lower_tree_energy_ordering_chain_of_ne_eight
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : 6 ≤ Fintype.card V) (hne8 : Fintype.card V ≠ 8)
    (h_star : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)))
    (h_t3_0 : ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)))
    (h_t3_1 : ¬ Nonempty (T ≃g treeT3 1 (Fintype.card V - 5)))
    (h_t4_0 : ¬ Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5))) :
    (canonicalStarGraph (Fintype.card V - 1)).energy < (treeT3 0 (Fintype.card V - 4)).energy ∧
      (treeT3 0 (Fintype.card V - 4)).energy < (treeT3 1 (Fintype.card V - 5)).energy ∧
      (treeT3 1 (Fintype.card V - 5)).energy < (endStarTree 4 0 (Fintype.card V - 5)).energy ∧
      (endStarTree 4 0 (Fintype.card V - 5)).energy < T.energy := by
  obtain ⟨h1, h2, h3⟩ := energy_reference_chain_six hV
  exact ⟨h1, h2, h3,
    energy_endStarTree_four_lt_of_ne_eight hT hV hne8 h_star h_t3_0 h_t3_1 h_t4_0⟩

private lemma not_nonempty_iso_of_diam_ne {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hne : G.diam ≠ H.diam) : ¬ Nonempty (G ≃g H) :=
  fun ⟨φ⟩ ↦ hne (iso_diam_eq φ).symm

/-- Concrete `8`-vertex counterexample on `treeT3 2 2`: `treeT3 2 2` is a tree of order `8` with
connected complement, non-isomorphic to `canonicalStarGraph 7`, `treeT3 0 4`, `treeT3 1 3`, and
`endStarTree 4 0 3`, yet cospectral with `endStarTree 4 0 3` and of equal adjacency energy
`2 * √13`. -/
theorem counterexample_lemma_2_2_treeT3_two_two :
    Fintype.card (EndStarVertex 3 2 2) = 8 ∧
      (treeT3 2 2).IsTree ∧
      (treeT3 2 2)ᶜ.Connected ∧
      ¬ Nonempty (treeT3 2 2 ≃g canonicalStarGraph 7) ∧
      ¬ Nonempty (treeT3 2 2 ≃g treeT3 0 4) ∧
      ¬ Nonempty (treeT3 2 2 ≃g treeT3 1 3) ∧
      ¬ Nonempty (treeT3 2 2 ≃g endStarTree 4 0 3) ∧
      ((treeT3 2 2).adjMatrix ℝ).charpoly = ((endStarTree 4 0 3).adjMatrix ℝ).charpoly ∧
      (treeT3 2 2).energy = (endStarTree 4 0 3).energy ∧
      (treeT3 2 2).energy = 2 * Real.sqrt 13 ∧
      ¬ (endStarTree 4 0 3).energy < (treeT3 2 2).energy := by
  have hcard : Fintype.card (EndStarVertex 3 2 2) = 8 := by rw [card_endStarVertex]
  have htree : (treeT3 2 2).IsTree := isTree_endStarTree 3 2 2
  have hconn_c : (treeT3 2 2)ᶜ.Connected := connected_compl_endStarTree (by decide : 3 ≤ 3) 2 2
  have h_star : ¬ Nonempty (treeT3 2 2 ≃g canonicalStarGraph 7) := by
    have h := (compl_connected_iff_not_iso_starGraph htree (by rw [hcard]; decide)).mp hconn_c
    rwa [show Fintype.card (EndStarVertex 3 2 2) - 1 = 7 by rw [hcard]] at h
  have h_t3_0 : ¬ Nonempty (treeT3 2 2 ≃g treeT3 0 4) := fun h ↦ by
    have := (endStarTree_three_param_unique (by decide : 2 ≤ 2) (by decide : 0 ≤ 4) h).1; omega
  have h_t3_1 : ¬ Nonempty (treeT3 2 2 ≃g treeT3 1 3) := fun h ↦ by
    have := (endStarTree_three_param_unique (by decide : 2 ≤ 2) (by decide : 1 ≤ 3) h).1; omega
  have h_t4_0 : ¬ Nonempty (treeT3 2 2 ≃g endStarTree 4 0 3) :=
    not_nonempty_iso_of_diam_ne (by
      rw [treeT3_def, diam_endStarTree (by decide : 2 ≤ 3) 2 2,
        diam_endStarTree (by decide : 2 ≤ 4) 0 3]; decide)
  have henergy_eq : (treeT3 2 2).energy = (endStarTree 4 0 3).energy := by
    rw [energy_treeT3_two_two, energy_endStarTree_four_zero_three]
  exact ⟨hcard, htree, hconn_c, h_star, h_t3_0, h_t3_1, h_t4_0,
    charpoly_adjMatrix_treeT3_two_two_eq_endStarTree, henergy_eq, energy_treeT3_two_two,
    by rw [henergy_eq]; exact lt_irrefl _⟩

/-- Existential errata counterexample at `n = 8`: there exists an `8`-vertex tree `T` (`treeT3 2 2`)
with connected complement, non-isomorphic to all four reference trees `canonicalStarGraph (n - 1)`,
`treeT3 0 (n - 4)`, `treeT3 1 (n - 5)`, and `endStarTree 4 0 (n - 5)`, whose adjacency energy
equals `(endStarTree 4 0 (n - 5)).energy = 2 * √13` rather than exceeding it strictly. -/
theorem exists_counterexample_lemma_2_2_cospectral_eight :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      Fintype.card V = 8 ∧
        T.IsTree ∧
        Tᶜ.Connected ∧
        ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)) ∧
        ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) ∧
        ¬ Nonempty (T ≃g treeT3 1 (Fintype.card V - 5)) ∧
        ¬ Nonempty (T ≃g endStarTree 4 0 (Fintype.card V - 5)) ∧
        (T.adjMatrix ℝ).charpoly = ((endStarTree 4 0 (Fintype.card V - 5)).adjMatrix ℝ).charpoly ∧
        T.energy = (endStarTree 4 0 (Fintype.card V - 5)).energy ∧
        T.energy = 2 * Real.sqrt 13 ∧
        ¬ (endStarTree 4 0 (Fintype.card V - 5)).energy < T.energy := by
  obtain ⟨hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := counterexample_lemma_2_2_treeT3_two_two
  refine ⟨EndStarVertex 3 2 2, inferInstance, inferInstance, treeT3 2 2, inferInstance, hc, h1, h2,
    ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_⟩
  · rwa [show Fintype.card (EndStarVertex 3 2 2) - 1 = 7 by rw [hc]]
  · rwa [show Fintype.card (EndStarVertex 3 2 2) - 4 = 4 by rw [hc]]
  all_goals rwa [show Fintype.card (EndStarVertex 3 2 2) - 5 = 3 by rw [hc]]

/-- Non-vacuity witness (`pathGraph 6` on `Fin 6`) satisfying all hypotheses of
`lower_tree_energy_ordering_chain_of_ne_eight` simultaneously. -/
theorem exists_witness_lower_tree_energy_ordering :
    ∃ (T : SimpleGraph (Fin 6)) (dT : DecidableRel T.Adj),
      Fintype.card (Fin 6) ≠ 8 ∧
        T.IsTree ∧
        Tᶜ.Connected ∧
        ¬ Nonempty (T ≃g canonicalStarGraph 5) ∧
        ¬ Nonempty (T ≃g treeT3 0 2) ∧
        ¬ Nonempty (T ≃g treeT3 1 1) ∧
        ¬ Nonempty (T ≃g endStarTree 4 0 1) ∧
        (endStarTree 4 0 1).energy < @SimpleGraph.energy _ _ _ T dT := by
  let P := pathGraph 6
  have htree : P.IsTree := isTree_pathGraph_add_one 5
  have hdiamP : P.diam = 5 := diam_pathGraph 6
  have hconn_c : Pᶜ.Connected :=
    (compl_connected_iff_three_le_diam htree (by decide)).mpr (by omega)
  have h_star : ¬ Nonempty (P ≃g canonicalStarGraph 5) := by
    have h := (compl_connected_iff_not_iso_starGraph htree (by decide)).mp hconn_c
    rwa [show Fintype.card (Fin 6) - 1 = 5 by simp] at h
  have h_t3_0 : ¬ Nonempty (P ≃g treeT3 0 2) := not_nonempty_iso_of_diam_ne
    (by rw [hdiamP, treeT3_def, diam_endStarTree (by decide : 2 ≤ 3) 0 2]; decide)
  have h_t3_1 : ¬ Nonempty (P ≃g treeT3 1 1) := not_nonempty_iso_of_diam_ne
    (by rw [hdiamP, treeT3_def, diam_endStarTree (by decide : 2 ≤ 3) 1 1]; decide)
  have h_t4_0 : ¬ Nonempty (P ≃g endStarTree 4 0 1) := not_nonempty_iso_of_diam_ne
    (by rw [hdiamP, diam_endStarTree (by decide : 2 ≤ 4) 0 1]; decide)
  have hlt := energy_endStarTree_four_lt_of_ne_eight htree (by decide) (by decide)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hlt
  exact ⟨P, inferInstance, by decide, htree, hconn_c, h_star, h_t3_0, h_t3_1, h_t4_0, hlt⟩

end GlobalOrderingAndCounterexample

end Papers.arxiv_2301_01708
