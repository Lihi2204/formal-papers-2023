module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, Mark Curiel, "The tropical
   polytope is the set of all weighted tropical Fermat-Weber points", arXiv:2310.07732v1,
   https://arxiv.org/abs/2310.07732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Combinatorics.PhylogeneticTree.CladeHierarchy
public import Papers.arxiv_2310_07732.MainTheorem

import Mathlib.Analysis.Convex.Extreme

/-!
# Applications to Phylogenetics: Equidistant Tree Space and Weighted Tropical Consensus

This module formalizes Section 4 (`sec:conclusion`) of Shelby Cox and Mark Curiel, *The tropical
polytope is the set of all weighted tropical Fermat–Weber points* (`arXiv:2310.07732v1`, under
standard Lean axioms): `numLeafPairs`, `leafPairEquiv`, `vecToDissim`, `dissimToVec`,
`equidistantTreeSpaceMax`, `equidistantTreeSpace`, `minTropConv_subset_equidistantTreeSpace`,
`thm_FW_of_trees` (`thm:FW-of-trees`), `consensusTree` (`defn:consensus`),
`consensusTree_const`, `consensusTree_comp_perm`, `permTaxaTorus`, `consensusTree_permTaxa`,
`consensusTree_regular`, `torusHasRootedTriple`, `IsTropicallyConvexConsensus`,
`prop_rooted_triples` (`prop:rooted-triples`), `cor_pareto` (`cor:pareto`), and
`exists_phylogenetic_consensus_witness_fin_three`.
-/

public section

namespace Papers.arxiv_2310_07732

/-! ### 1. Leaf-pair indexing and equidistant tree spaces $\mathcal{T}'_n$ and $\mathcal{T}_n$ -/

section EquidistantTreeSpace

/-- Number of unordered leaf pairs $N = \binom{n}{2}$ on $n$ taxa. -/
abbrev numLeafPairs (n : ℕ) : ℕ := Nat.choose n 2
lemma numLeafPairs_def (n : ℕ) : numLeafPairs n = Nat.choose n 2 := by rfl
/-- For $2 \le n$, the ambient leaf-pair dimension $N = \binom{n}{2}$ is strictly positive. -/
theorem numLeafPairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < numLeafPairs n := Nat.choose_pos hn

/-- Canonical equivalence between 2-element subsets of `Fin n` and `Fin (numLeafPairs n)`. -/
noncomputable def leafPairEquiv (n : ℕ) :
    {s : Finset (Fin n) // s.card = 2} ≃ Fin (numLeafPairs n) :=
  ({ toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩,
     invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    {s : Finset (Fin n) // s.card = 2} ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard 2)).trans <|
    Fintype.equivFinOfCardEq <| by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Dissimilarity map on `Fin n` associated to `v : Fin (numLeafPairs n) → ℝ`. -/
noncomputable def vecToDissim {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) : Fin n → Fin n → ℝ :=
  fun i j ↦ if h : i = j then 0 else v (leafPairEquiv n ⟨{i, j}, Finset.card_pair h⟩)
lemma vecToDissim_def {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) : vecToDissim v = fun i j ↦
    if h : i = j then 0 else v (leafPairEquiv n ⟨{i, j}, Finset.card_pair h⟩) := by rfl
@[simp, grind =] lemma vecToDissim_self {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) (i : Fin n) :
    vecToDissim v i i = 0 := by simp [vecToDissim_def]
lemma vecToDissim_of_ne {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) {i j : Fin n} (hij : i ≠ j) :
    vecToDissim v i j = v (leafPairEquiv n ⟨{i, j}, Finset.card_pair hij⟩) := by
  simp [vecToDissim_def, hij]
lemma vecToDissim_symm {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) (i j : Fin n) :
    vecToDissim v i j = vecToDissim v j i := by
  by_cases hij : i = j; · subst hij; rfl
  rw [vecToDissim_of_ne v hij, vecToDissim_of_ne v (Ne.symm hij)]
  exact congrArg (fun s ↦ v (leafPairEquiv n s)) (Subtype.ext (Finset.pair_comm i j))
/-- Every leaf-pair vector `v` induces a symmetric zero-diagonal dissimilarity map. -/
theorem isDissimilarityMap_vecToDissim {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) :
    PhylogeneticTree.IsDissimilarityMap (vecToDissim v) :=
  PhylogeneticTree.isDissimilarityMap_iff.mpr ⟨vecToDissim_self v, vecToDissim_symm v⟩
@[simp] lemma vecToDissim_neg {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) :
    vecToDissim (-v) = -vecToDissim v := by
  ext i j; by_cases hij : i = j <;> simp [vecToDissim_def, hij]
/-- Off-diagonal entries of `vecToDissim (-v)` negate `vecToDissim v`. -/
lemma vecToDissim_neg_of_ne {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) {i j : Fin n} (hij : i ≠ j) :
    vecToDissim (-v) i j = -vecToDissim v i j := by
  rw [vecToDissim_of_ne _ hij, vecToDissim_of_ne _ hij, Pi.neg_apply]
@[simp] lemma vecToDissim_add {n : ℕ} (u v : Fin (numLeafPairs n) → ℝ) :
    vecToDissim (u + v) = vecToDissim u + vecToDissim v := by
  ext i j; by_cases hij : i = j <;> simp [vecToDissim_def, hij]
/-- Off-diagonal entries of `vecToDissim` shift by `c` under adding `c • 1`. -/
theorem vecToDissim_add_smul_one_of_ne {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) (c : ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    vecToDissim (v + c • (1 : Fin (numLeafPairs n) → ℝ)) i j = vecToDissim v i j + c := by
  rw [vecToDissim_of_ne _ hij, vecToDissim_of_ne _ hij]; simp

private lemma min'_lt_max'_of_card_two {n : ℕ} {s : Finset (Fin n)} (hs : s.card = 2)
    (hne : s.Nonempty) : s.min' hne < s.max' hne := by
  by_contra hnot
  have hcard := Finset.card_le_card (fun x hx ↦ Finset.mem_singleton.mpr <|
    le_antisymm ((Finset.le_max' s x hx).trans (not_lt.mp hnot)) (Finset.min'_le s x hx))
  rw [hs, Finset.card_singleton] at hcard; omega

/-- Leaf-pair coordinate vector `Fin (numLeafPairs n) → ℝ` extracted from `d : Fin n → Fin n → ℝ`.
-/
noncomputable def dissimToVec {n : ℕ} (d : Fin n → Fin n → ℝ) : Fin (numLeafPairs n) → ℝ :=
  fun idx ↦ let s := (leafPairEquiv n).symm idx
    d (s.1.min' (Finset.card_pos.mp (by rw [s.2]; decide)))
      (s.1.max' (Finset.card_pos.mp (by rw [s.2]; decide)))
lemma dissimToVec_def {n : ℕ} (d : Fin n → Fin n → ℝ) :
    dissimToVec d = fun idx ↦ let s := (leafPairEquiv n).symm idx
      d (s.1.min' (Finset.card_pos.mp (by rw [s.2]; decide)))
        (s.1.max' (Finset.card_pos.mp (by rw [s.2]; decide))) := by rfl
private lemma dissimToVec_leafPairEquiv_of_lt {n : ℕ} (d : Fin n → Fin n → ℝ) {i j : Fin n}
    (hij : i < j) : dissimToVec d (leafPairEquiv n ⟨{i, j}, Finset.card_pair hij.ne⟩) = d i j := by
  simp [dissimToVec_def, Finset.min'_insert, Finset.max'_insert, Finset.min'_singleton,
    Finset.max'_singleton, min_eq_left hij.le, max_eq_right hij.le]
/-- For a dissimilarity map `d`, `dissimToVec d` evaluates to `d i j` at `{i, j}` (`i ≠ j`). -/
theorem dissimToVec_leafPairEquiv {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : PhylogeneticTree.IsDissimilarityMap d) {i j : Fin n} (hij : i ≠ j) :
    dissimToVec d (leafPairEquiv n ⟨{i, j}, Finset.card_pair hij⟩) = d i j := by
  rcases hij.lt_or_gt with hlt | hgt; · exact dissimToVec_leafPairEquiv_of_lt d hlt
  have hpair : (⟨{i, j}, Finset.card_pair hij⟩ : {s : Finset (Fin n) // s.card = 2}) =
      ⟨{j, i}, Finset.card_pair hgt.ne⟩ := Subtype.ext (Finset.pair_comm i j)
  rw [hpair, dissimToVec_leafPairEquiv_of_lt d hgt, hd.symm j i]
/-- Recovering the dissimilarity map from `dissimToVec d` for any dissimilarity map `d`. -/
theorem vecToDissim_dissimToVec {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : PhylogeneticTree.IsDissimilarityMap d) : vecToDissim (dissimToVec d) = d := by
  ext i j; by_cases hij : i = j
  · subst hij; rw [vecToDissim_self, hd.diag]
  · rw [vecToDissim_of_ne _ hij, dissimToVec_leafPairEquiv hd hij]
/-- `dissimToVec` is a left inverse to `vecToDissim` on all leaf-pair vectors. -/
@[simp] theorem dissimToVec_vecToDissim {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) :
    dissimToVec (vecToDissim v) = v := by
  ext idx; simp only [dissimToVec_def]; set s := (leafPairEquiv n).symm idx
  have hne : s.1.Nonempty := Finset.card_pos.mp (by rw [s.2]; decide)
  have hlt := min'_lt_max'_of_card_two s.2 hne
  have hpair : ({s.1.min' hne, s.1.max' hne} : Finset (Fin n)) = s.1 :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨Finset.min'_mem s.1 hne,
      Finset.singleton_subset_iff.mpr (Finset.max'_mem s.1 hne)⟩)
      (by rw [s.2, Finset.card_pair hlt.ne])
  rw [vecToDissim_of_ne v hlt.ne, show (⟨{s.1.min' hne, s.1.max' hne},
    Finset.card_pair hlt.ne⟩ : {t : Finset (Fin n) // t.card = 2}) = s from Subtype.ext hpair,
    Equiv.apply_symm_apply]

/-- Shifting internal heights by `c` translates `dissimToVec Tree.treeDist` by `(2 * c) • 1`. -/
theorem dissimToVec_shiftInternalHeight {n : ℕ} {V : Type*}
    (Tree : PhylogeneticTree.EquidistantTree (Fin n) V) (c : ℝ) :
    dissimToVec (Tree.shiftInternalHeight c).treeDist =
      dissimToVec Tree.treeDist + (2 * c) • (1 : Fin (numLeafPairs n) → ℝ) := by
  have hd : (Tree.shiftInternalHeight c).treeDist =
      vecToDissim (dissimToVec Tree.treeDist + (2 * c) • (1 : Fin (numLeafPairs n) → ℝ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [(Tree.shiftInternalHeight c).treeDist_self, vecToDissim_self]
    · rw [Tree.shiftInternalHeight_treeDist_of_ne c hij, vecToDissim_add_smul_one_of_ne _ _ hij,
        vecToDissim_dissimToVec Tree.isDissimilarityMap_treeDist]
  rw [hd, dissimToVec_vecToDissim]
/-- Tropical scaling by `lam • (1 : Fin (numLeafPairs n) → ℝ)` shifts pendant leaf branch lengths
by `lam / 2`. -/
theorem dissimToVec_shiftInternalHeight_half {n : ℕ} {V : Type*}
    (Tree : PhylogeneticTree.EquidistantTree (Fin n) V) (lam : ℝ) :
    dissimToVec (Tree.shiftInternalHeight (lam / 2)).treeDist =
      dissimToVec Tree.treeDist + lam • (1 : Fin (numLeafPairs n) → ℝ) := by
  rw [dissimToVec_shiftInternalHeight, mul_div_cancel₀ _ two_ne_zero]

/-- Space $\mathcal{T}'_n \subseteq \mathbb{R}^N / \mathbb{R}\mathbf{1}_N$ of equidistant
phylogenetic tree distance vectors on $n$ leaves (`sec:conclusion`). -/
def equidistantTreeSpaceMax (n : ℕ) : Set (TropProjTorus (numLeafPairs n)) :=
  {p | ∃ (V : Type) (Tree : PhylogeneticTree.EquidistantTree (Fin n) V),
    toTropProjTorus (numLeafPairs n) (dissimToVec Tree.treeDist) = p}
lemma equidistantTreeSpaceMax_def (n : ℕ) : equidistantTreeSpaceMax n =
    {p | ∃ (V : Type) (Tree : PhylogeneticTree.EquidistantTree (Fin n) V),
      toTropProjTorus (numLeafPairs n) (dissimToVec Tree.treeDist) = p} := by rfl
lemma mem_equidistantTreeSpaceMax_iff {n : ℕ} {p : TropProjTorus (numLeafPairs n)} :
    p ∈ equidistantTreeSpaceMax n ↔
      ∃ (V : Type) (Tree : PhylogeneticTree.EquidistantTree (Fin n) V),
        toTropProjTorus (numLeafPairs n) (dissimToVec Tree.treeDist) = p := Iff.rfl

/-- Three-point ultrametric characterization of $\mathcal{T}'_n$. -/
theorem toTropProjTorus_mem_equidistantTreeSpaceMax_iff {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) :
    toTropProjTorus (numLeafPairs n) v ∈ equidistantTreeSpaceMax n ↔
      PhylogeneticTree.IsThreePointUltrametric (vecToDissim v) := by
  rw [mem_equidistantTreeSpaceMax_iff]; refine ⟨?_, fun hd ↦ ?_⟩
  · rintro ⟨V, Tree, hproj⟩; obtain ⟨c, hc⟩ := toTropProjTorus_eq_iff.mp hproj.symm
    refine PhylogeneticTree.isThreePointUltrametric_of_offDiag_eq_add
      Tree.isThreePointUltrametric_treeDist (isDissimilarityMap_vecToDissim v) c fun a b hab ↦ ?_
    rw [eq_add_of_sub_eq' hc, vecToDissim_add_smul_one_of_ne _ _ hab,
      vecToDissim_dissimToVec Tree.isDissimilarityMap_treeDist]
  · obtain ⟨V, Tree, hTree⟩ :=
      (PhylogeneticTree.isThreePointUltrametric_iff_exists_equidistantTree (vecToDissim v)).mp hd
    exact ⟨V, Tree, by rw [hTree, dissimToVec_vecToDissim]⟩

/-- Negated equidistant tree space $\mathcal{T}_n := -\mathcal{T}'_n \subseteq
\mathbb{R}^N / \mathbb{R}\mathbf{1}_N$ in the min-tropical convention. -/
def equidistantTreeSpace (n : ℕ) : Set (TropProjTorus (numLeafPairs n)) :=
  {p | -p ∈ equidistantTreeSpaceMax n}
lemma equidistantTreeSpace_def (n : ℕ) :
    equidistantTreeSpace n = {p | -p ∈ equidistantTreeSpaceMax n} := by rfl
lemma mem_equidistantTreeSpace_iff {n : ℕ} {p : TropProjTorus (numLeafPairs n)} :
    p ∈ equidistantTreeSpace n ↔ -p ∈ equidistantTreeSpaceMax n := Iff.rfl
/-- `[v] ∈ equidistantTreeSpace n` iff `vecToDissim (-v)` is a three-point ultrametric. -/
theorem toTropProjTorus_mem_equidistantTreeSpace_iff {n : ℕ} (v : Fin (numLeafPairs n) → ℝ) :
    toTropProjTorus (numLeafPairs n) v ∈ equidistantTreeSpace n ↔
      PhylogeneticTree.IsThreePointUltrametric (vecToDissim (-v)) := by
  rw [mem_equidistantTreeSpace_iff, ← map_neg, toTropProjTorus_mem_equidistantTreeSpaceMax_iff]
/-- For any equidistant tree `Tree` on `Fin n`, `-[dissimToVec Tree.treeDist]` lies in
`equidistantTreeSpace n`. -/
theorem neg_toTropProjTorus_dissimToVec_mem_equidistantTreeSpace {n : ℕ} {V : Type*}
    (Tree : PhylogeneticTree.EquidistantTree (Fin n) V) :
    -toTropProjTorus (numLeafPairs n) (dissimToVec Tree.treeDist) ∈ equidistantTreeSpace n := by
  rw [← map_neg, toTropProjTorus_mem_equidistantTreeSpace_iff, neg_neg,
    vecToDissim_dissimToVec Tree.isDissimilarityMap_treeDist]
  exact Tree.isThreePointUltrametric_treeDist
/-- Min-tropical convexity of $\mathcal{T}_n$: `minTropConv T ⊆ equidistantTreeSpace n`. -/
theorem minTropConv_subset_equidistantTreeSpace {m n : ℕ}
    {T : Fin m → TropProjTorus (numLeafPairs n)} (hT : ∀ r, T r ∈ equidistantTreeSpace n) :
    minTropConv T ⊆ equidistantTreeSpace n := by
  intro p hp; choose Trep hTrep using fun r ↦ toTropProjTorus_surjective (numLeafPairs n) (T r)
  rw [minTropConv_eq_image hTrep] at hp; obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨hm, lam, hlam⟩ := mem_minTropConvVec_iff_exists.mp hx
  rw [toTropProjTorus_mem_equidistantTreeSpace_iff]
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have heq : vecToDissim (-x) = fun i j ↦
      if i = j then 0 else -(Finset.univ.inf' hs fun r ↦ lam r + -vecToDissim (-Trep r) i j) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, vecToDissim_of_ne (-x) hij, Pi.neg_apply, hlam]
      congr 1; refine Finset.inf'_congr hs rfl fun r _ ↦ ?_
      rw [vecToDissim_of_ne (-Trep r) hij, Pi.neg_apply, neg_neg]
  rw [heq]; exact PhylogeneticTree.isThreePointUltrametric_tropMinNeg' Finset.univ hs lam
    (fun r ↦ vecToDissim (-Trep r)) fun r _ ↦
      (toTropProjTorus_mem_equidistantTreeSpace_iff (Trep r)).mp ((hTrep r).symm ▸ hT r)

end EquidistantTreeSpace

/-! ### 2. Weighted Fermat–Weber sets of equidistant trees (`thm:FW-of-trees`) -/

section FermatWeberOfTrees

/-- Continuous linear equivalence between `TropProjTorus N` and
`Convexity.zeroSumHyperplane (Fin N)` (`0 < N`). -/
noncomputable def tropProjTorusContinuousLinearEquivZeroSum {N : ℕ} (hN : 0 < N) :
    TropProjTorus N ≃L[ℝ] Convexity.zeroSumHyperplane (Fin N) where
  toLinearEquiv := tropProjTorusEquivZeroSum hN
  continuous_toFun := by
    change Continuous ⇑(tropProjTorusEquivZeroSum hN)
    rw [(isQuotientMap_quotient_mk' (s := (onesSubmodule N).quotientRel)).continuous_iff]
    exact Continuous.subtype_mk ((by fun_prop : Continuous fun x : Fin N → ℝ ↦
      x - ((∑ i, x i) / (N : ℝ)) • (1 : Fin N → ℝ)).congr fun x ↦
      (coe_tropProjTorusEquivZeroSum_mk hN x).symm) _
  continuous_invFun := by
    change Continuous ⇑(tropProjTorusEquivZeroSum hN).symm
    have hsymm : ⇑(tropProjTorusEquivZeroSum hN).symm =
        fun x : Convexity.zeroSumHyperplane (Fin N) ↦
          (Submodule.Quotient.mk (x : Fin N → ℝ) : TropProjTorus N) := funext fun x ↦
      (tropProjTorusEquivZeroSum_symm_apply hN x).trans (toTropProjTorus_apply N (x : Fin N → ℝ))
    rw [hsymm]; exact continuous_quotient_mk'.comp continuous_subtype_val

/-- For `0 < m`, `2 ≤ n`, `T` in `equidistantTreeSpace n`, and positive weights `w`,
`fermatWeberSet T w ⊆ equidistantTreeSpace n`. -/
theorem fermatWeberSet_subset_equidistantTreeSpace {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {T : Fin m → TropProjTorus (numLeafPairs n)} (hT : ∀ r, T r ∈ equidistantTreeSpace n)
    {w : Fin m → ℝ} (hw : IsPosWeights w) : fermatWeberSet T w ⊆ equidistantTreeSpace n :=
  (((thm_main hm (numLeafPairs_pos hn) T).1 w hw).1).trans
    (minTropConv_subset_equidistantTreeSpace hT)

private noncomputable def negDissimZeroSumMap (n : ℕ) :
    Convexity.zeroSumHyperplane (Fin (numLeafPairs n)) →ₗ[ℝ] (Fin n → Fin n → ℝ) :=
  -{ toFun := fun z ↦ vecToDissim (z : Fin (numLeafPairs n) → ℝ),
     map_add' := fun _ _ ↦ vecToDissim_add _ _,
     map_smul' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [vecToDissim_def, h] }
private lemma exists_offDiag_shift_of_neg_proj {n : ℕ} {V : Type*} (hn : 2 ≤ n)
    (Tree : PhylogeneticTree.EquidistantTree (Fin n) V) (p : TropProjTorus (numLeafPairs n))
    (hTree : toTropProjTorus (numLeafPairs n) (dissimToVec Tree.treeDist) = -p) :
    ∃ c : ℝ, ∀ a b : Fin n, a ≠ b → Tree.treeDist a b =
      (negDissimZeroSumMap n).toAffineMap
        (tropProjTorusEquivZeroSum (numLeafPairs_pos hn) p) a b + c := by
  have hN := numLeafPairs_pos hn
  have hproj : toTropProjTorus (numLeafPairs n) (dissimToVec Tree.treeDist) =
      toTropProjTorus (numLeafPairs n) (-((tropProjTorusEquivZeroSum hN p :
        Convexity.zeroSumHyperplane (Fin _)) : Fin (numLeafPairs n) → ℝ)) := by
    rw [hTree, map_neg, (tropProjTorusEquivZeroSum_symm_apply hN _).symm.trans
      ((tropProjTorusEquivZeroSum hN).symm_apply_apply p)]
  obtain ⟨c, hc⟩ := toTropProjTorus_eq_iff.mp hproj
  refine ⟨c, fun a b hab ↦ ?_⟩
  rw [← vecToDissim_dissimToVec Tree.isDissimilarityMap_treeDist, eq_add_of_sub_eq' hc,
    vecToDissim_add_smul_one_of_ne _ _ hab]; simp [negDissimZeroSumMap]

/-- Any two equidistant trees representing points in `intrinsicInterior ℝ (fermatWeberSet T w)`
are isomorphic as rooted leaf-labeled phylogenetic tree graphs (`thm:FW-of-trees`). -/
theorem nonempty_iso_of_mem_intrinsicInterior_fermatWeberSet {m n : ℕ} {V₁ V₂ : Type*}
    (hm : 0 < m) (hn : 2 ≤ n)
    {T : Fin m → TropProjTorus (numLeafPairs n)} (hT : ∀ r, T r ∈ equidistantTreeSpace n)
    {w : Fin m → ℝ} (hw : IsPosWeights w) {p₁ p₂ : TropProjTorus (numLeafPairs n)}
    (hp₁ : p₁ ∈ intrinsicInterior ℝ (fermatWeberSet T w))
    (hp₂ : p₂ ∈ intrinsicInterior ℝ (fermatWeberSet T w))
    (Tree₁ : PhylogeneticTree.EquidistantTree (Fin n) V₁)
    (Tree₂ : PhylogeneticTree.EquidistantTree (Fin n) V₂)
    (hTree₁ : toTropProjTorus (numLeafPairs n) (dissimToVec Tree₁.treeDist) = -p₁)
    (hTree₂ : toTropProjTorus (numLeafPairs n) (dissimToVec Tree₂.treeDist) = -p₂) :
    Nonempty (Tree₁.toGraph.Iso Tree₂.toGraph) := by
  have hN := numLeafPairs_pos hn
  have hC_conv : Convex ℝ (tropProjTorusEquivZeroSum hN '' fermatWeberSet T w) := by
    rw [image_fermatWeberSet_tropProjTorusEquivZeroSum hN T w]
    exact (isCompactPolyhedron_fermatWeberSetH0 hm hN _ hw).convex
  have himg := ((tropProjTorusContinuousLinearEquivZeroSum hN).toContinuousAffineEquiv
    |>.intrinsicInterior_image (fermatWeberSet T w)).symm
  have hultra : ∀ z ∈ tropProjTorusEquivZeroSum hN '' fermatWeberSet T w,
      PhylogeneticTree.IsThreePointUltrametric
        (fun a b ↦ if a = b then 0 else (negDissimZeroSumMap n).toAffineMap z a b) := by
    rintro _ ⟨p, hp, rfl⟩
    have hproj_p : toTropProjTorus (numLeafPairs n) ((tropProjTorusEquivZeroSum hN p :
        Convexity.zeroSumHyperplane (Fin _)) : Fin (numLeafPairs n) → ℝ) = p :=
      (tropProjTorusEquivZeroSum_symm_apply hN _).symm.trans
        ((tropProjTorusEquivZeroSum hN).symm_apply_apply p)
    have hfun : (fun a b ↦ if a = b then 0 else (negDissimZeroSumMap n).toAffineMap
        (tropProjTorusEquivZeroSum hN p) a b) =
        vecToDissim (-((tropProjTorusEquivZeroSum hN p : Convexity.zeroSumHyperplane (Fin _)) :
          Fin (numLeafPairs n) → ℝ)) := by
      ext a b; by_cases hab : a = b <;> simp [hab, negDissimZeroSumMap]
    rw [hfun, ← toTropProjTorus_mem_equidistantTreeSpace_iff, hproj_p]
    exact fermatWeberSet_subset_equidistantTreeSpace hm hn hT hw hp
  obtain ⟨c₁, hc₁⟩ := exists_offDiag_shift_of_neg_proj hn Tree₁ p₁ hTree₁
  obtain ⟨c₂, hc₂⟩ := exists_offDiag_shift_of_neg_proj hn Tree₂ p₂ hTree₂
  exact PhylogeneticTree.EquidistantTree.nonempty_iso_of_mem_intrinsicInterior_affine
    hC_conv (negDissimZeroSumMap n).toAffineMap hultra
    (himg ▸ ⟨p₁, hp₁, rfl⟩) (himg ▸ ⟨p₂, hp₂, rfl⟩) Tree₁ Tree₂ hc₁ hc₂

/-- Equidistant-tree containment and relative-interior topology constancy (`thm:FW-of-trees`). -/
theorem thm_FW_of_trees {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {T : Fin m → TropProjTorus (numLeafPairs n)} (hT : ∀ r, T r ∈ equidistantTreeSpace n)
    {w : Fin m → ℝ} (hw : IsPosWeights w) :
    fermatWeberSet T w ⊆ equidistantTreeSpace n ∧
      ∀ {V₁ V₂ : Type*} {p₁ p₂ : TropProjTorus (numLeafPairs n)},
        p₁ ∈ intrinsicInterior ℝ (fermatWeberSet T w) →
        p₂ ∈ intrinsicInterior ℝ (fermatWeberSet T w) →
        ∀ (Tree₁ : PhylogeneticTree.EquidistantTree (Fin n) V₁)
          (Tree₂ : PhylogeneticTree.EquidistantTree (Fin n) V₂),
          toTropProjTorus (numLeafPairs n) (dissimToVec Tree₁.treeDist) = -p₁ →
          toTropProjTorus (numLeafPairs n) (dissimToVec Tree₂.treeDist) = -p₂ →
          Nonempty (Tree₁.toGraph.Iso Tree₂.toGraph) :=
  ⟨fermatWeberSet_subset_equidistantTreeSpace hm hn hT hw,
    fun hp₁ hp₂ Tree₁ Tree₂ h₁ h₂ ↦
      nonempty_iso_of_mem_intrinsicInterior_fermatWeberSet hm hn hT hw hp₁ hp₂ Tree₁ Tree₂ h₁ h₂⟩

end FermatWeberOfTrees

/-! ### 3. Weighted asymmetric tropical consensus (`defn:consensus`) and regularity -/

section ConsensusAndRegularity

/-- Finite set of classical vertices of `fermatWeberSet T w` (`∅` outside `0 < m, 2 ≤ n, w > 0`). -/
noncomputable def fermatWeberVertices {m n : ℕ}
    (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ) :
    Finset (TropProjTorus (numLeafPairs n)) := by
  classical exact if h : 0 < m ∧ 2 ≤ n ∧ IsPosWeights w then
    (finite_extremePoints_fermatWeberSet h.1 (numLeafPairs_pos h.2.1) T h.2.2).toFinset else ∅
lemma fermatWeberVertices_def {m n : ℕ}
    (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ) :
    fermatWeberVertices T w = by
      classical exact if h : 0 < m ∧ 2 ≤ n ∧ IsPosWeights w then
        (finite_extremePoints_fermatWeberSet h.1 (numLeafPairs_pos h.2.1) T h.2.2).toFinset
      else ∅ := by rfl
private lemma mem_fermatWeberVertices_iff {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (T : Fin m → TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ} (hw : IsPosWeights w)
    {p : TropProjTorus (numLeafPairs n)} :
    p ∈ fermatWeberVertices T w ↔ p ∈ (fermatWeberSet T w).extremePoints ℝ := by
  classical rw [fermatWeberVertices_def]; split_ifs with h
  · exact Set.Finite.mem_toFinset _
  · exact False.elim (h ⟨hm, hn, hw⟩)
private lemma coe_fermatWeberVertices {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (T : Fin m → TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    (fermatWeberVertices T w : Set (TropProjTorus (numLeafPairs n))) =
      (fermatWeberSet T w).extremePoints ℝ := by
  ext p; exact mem_fermatWeberVertices_iff hm hn T hw
private lemma fermatWeberVertices_eq_empty_of_not {m n : ℕ}
    (T : Fin m → TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ}
    (h : ¬ (0 < m ∧ 2 ≤ n ∧ IsPosWeights w)) : fermatWeberVertices T w = ∅ := by
  classical rw [fermatWeberVertices_def]; split_ifs; rfl

/-- The **weighted asymmetric tropical consensus tree** (`defn:consensus`): the classical average
of the classical vertices (extreme points) of `fermatWeberSet T w`. -/
noncomputable def consensusTree {m n : ℕ}
    (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ) :
    TropProjTorus (numLeafPairs n) :=
  ((fermatWeberVertices T w).card : ℝ)⁻¹ • ∑ v ∈ fermatWeberVertices T w, v
lemma consensusTree_def {m n : ℕ} (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ) :
    consensusTree T w =
      ((fermatWeberVertices T w).card : ℝ)⁻¹ • ∑ v ∈ fermatWeberVertices T w, v := by rfl
/-- `consensusTree T w` equals the uniform average of any `Finset` representing the extreme points
of `fermatWeberSet T w`. -/
theorem consensusTree_eq_vertex_average {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (T : Fin m → TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ} (hw : IsPosWeights w)
    {verts : Finset (TropProjTorus (numLeafPairs n))}
    (hverts : (verts : Set (TropProjTorus (numLeafPairs n))) =
      (fermatWeberSet T w).extremePoints ℝ) :
    consensusTree T w = (verts.card : ℝ)⁻¹ • ∑ v ∈ verts, v := by
  rw [consensusTree_def, Finset.coe_inj.mp ((coe_fermatWeberVertices hm hn T hw).trans hverts.symm)]

/-- `consensusTree T w` lies in `intrinsicInterior ℝ (fermatWeberSet T w)` (`0 < m`, `2 ≤ n`). -/
theorem consensusTree_mem_intrinsicInterior_fermatWeberSet {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (T : Fin m → TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    consensusTree T w ∈ intrinsicInterior ℝ (fermatWeberSet T w) := by
  classical
  have hN := numLeafPairs_pos hn; let e := tropProjTorusEquivZeroSum hN
  let Vts := fermatWeberVertices T w; let S := Vts.image e
  have hcard : S.card = Vts.card := Finset.card_image_of_injective Vts e.injective
  have hVts_ne : Vts.Nonempty := by
    rw [← Finset.coe_nonempty, coe_fermatWeberVertices hm hn T hw]
    exact nonempty_extremePoints_fermatWeberSet hm hN T hw
  have hpos_card : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (hcard ▸ hVts_ne.card_pos)
  have hconv_eq : convexHull ℝ (S : Set (Convexity.zeroSumHyperplane (Fin (numLeafPairs n)))) =
      e '' fermatWeberSet T w := by
    have hlin := e.toLinearMap.image_convexHull (Vts : Set (TropProjTorus (numLeafPairs n)))
    simp only [LinearEquiv.coe_coe] at hlin
    rw [Finset.coe_image, ← hlin, coe_fermatWeberVertices hm hn T hw,
      convexHull_extremePoints_fermatWeberSet hm hN T hw]
  have he_mem : e (consensusTree T w) ∈
      intrinsicInterior ℝ
        (convexHull ℝ (S : Set (Convexity.zeroSumHyperplane (Fin (numLeafPairs n))))) := by
    rw [TropicalPolynomial.mem_intrinsicInterior_convexHull_finset_iff]
    refine ⟨fun _ ↦ (S.card : ℝ)⁻¹, fun _ _ ↦ inv_pos.mpr hpos_card,
      by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos_card.ne'],
      by rw [← Finset.smul_sum, Finset.sum_image fun _ _ _ _ h ↦ e.injective h, hcard,
        consensusTree_def, map_smul, map_sum]⟩
  have himg : e '' intrinsicInterior ℝ (fermatWeberSet T w) =
      intrinsicInterior ℝ (e '' fermatWeberSet T w) :=
    ((tropProjTorusContinuousLinearEquivZeroSum hN).toContinuousAffineEquiv
      |>.intrinsicInterior_image (fermatWeberSet T w)).symm
  rw [hconv_eq, ← himg] at he_mem; exact e.injective.mem_set_image.mp he_mem

/-- `consensusTree T w` belongs to `fermatWeberSet T w` (`0 < m`, `2 ≤ n`, `IsPosWeights w`). -/
theorem consensusTree_mem_fermatWeberSet {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (T : Fin m → TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    consensusTree T w ∈ fermatWeberSet T w :=
  intrinsicInterior_subset (consensusTree_mem_intrinsicInterior_fermatWeberSet hm hn T hw)
/-- `consensusTree T w` belongs to `minTropConv T` (`0 < m`, `2 ≤ n`, `IsPosWeights w`). -/
theorem consensusTree_mem_minTropConv {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (T : Fin m → TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    consensusTree T w ∈ minTropConv T :=
  ((thm_main hm (numLeafPairs_pos hn) T).1 w hw).1 (consensusTree_mem_fermatWeberSet hm hn T hw)
/-- For trees `T` in `equidistantTreeSpace n`, `consensusTree T w` lies in
`equidistantTreeSpace n` (`0 < m`, `2 ≤ n`, `IsPosWeights w`). -/
theorem consensusTree_mem_equidistantTreeSpace {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {T : Fin m → TropProjTorus (numLeafPairs n)} (hT : ∀ r, T r ∈ equidistantTreeSpace n)
    {w : Fin m → ℝ} (hw : IsPosWeights w) : consensusTree T w ∈ equidistantTreeSpace n :=
  fermatWeberSet_subset_equidistantTreeSpace hm hn hT hw
    (consensusTree_mem_fermatWeberSet hm hn T hw)

/-- For `0 < m`, `0 < N`, and positive weights `w`, the Fermat–Weber set of `fun _ ↦ t` is `{t}`. -/
theorem fermatWeberSet_const {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (t : TropProjTorus N)
    {w : Fin m → ℝ} (hw : IsPosWeights w) : fermatWeberSet (fun _ : Fin m ↦ t) w = {t} := by
  have hw_pos := isPosWeights_iff.mp hw
  ext x; rw [Set.mem_singleton_iff, mem_fermatWeberSet_iff_sum_le]; refine ⟨fun hx ↦ ?_, ?_⟩
  · have hle := hx t; simp only [asymTropDist_self, mul_zero, Finset.sum_const_zero] at hle
    have h0 : w ⟨0, hm⟩ * asymTropDist x t ≤ 0 := (Finset.single_le_sum (fun i _ ↦ mul_nonneg
      (hw_pos i).le (asymTropDist_nonneg x t)) (Finset.mem_univ (⟨0, hm⟩ : Fin m))).trans hle
    exact (asymTropDist_eq_zero_iff hN).mp <|
      le_antisymm (nonpos_of_mul_nonpos_right h0 (hw_pos ⟨0, hm⟩)) (asymTropDist_nonneg x t)
  · rintro rfl y; simp only [asymTropDist_self, mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (asymTropDist_nonneg y x)

/-- **Unanimity**: the weighted consensus of `m` copies of `t` with any positive weights `w` is
`t` (`0 < m`, `2 ≤ n`). -/
theorem consensusTree_const {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (t : TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    consensusTree (fun _ : Fin m ↦ t) w = t := by
  have hextr : (fermatWeberSet (fun _ : Fin m ↦ t) w).extremePoints ℝ = {t} := by
    rw [fermatWeberSet_const hm (numLeafPairs_pos hn) t hw, extremePoints_singleton]
  rw [consensusTree_eq_vertex_average hm hn (fun _ ↦ t) hw (verts := {t}) (by simp [hextr])]; simp

/-- **Anonymity / Input-permutation invariance**: permuting `(T_i, w_i)` leaves `consensusTree`
unchanged. -/
theorem consensusTree_comp_perm {m n : ℕ} (π : Equiv.Perm (Fin m))
    (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ) :
    consensusTree (T ∘ π) (w ∘ π) = consensusTree T w := by
  have hfw : fermatWeberSet (T ∘ π) (w ∘ π) = fermatWeberSet T w := by
    ext x; simp only [mem_fermatWeberSet_iff, fwObjective_apply, Function.comp_apply]
    have hs : ∀ y, ∑ i, w (π i) * asymTropDist y (T (π i)) = ∑ i, w i * asymTropDist y (T i) :=
      fun y ↦ Equiv.sum_comp π fun i ↦ w i * asymTropDist y (T i)
    simp only [hs]
  have hw_iff : IsPosWeights (w ∘ π) ↔ IsPosWeights w := by
    simp only [isPosWeights_iff, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (π.symm i), fun h i ↦ h (π i)⟩
  by_cases h : 0 < m ∧ 2 ≤ n ∧ IsPosWeights w
  · have h' : 0 < m ∧ 2 ≤ n ∧ IsPosWeights (w ∘ π) := ⟨h.1, h.2.1, hw_iff.mpr h.2.2⟩
    have hverts : fermatWeberVertices (T ∘ π) (w ∘ π) = fermatWeberVertices T w := by
      ext p; rw [mem_fermatWeberVertices_iff h'.1 h'.2.1 _ h'.2.2,
        mem_fermatWeberVertices_iff h.1 h.2.1 _ h.2.2, hfw]
    rw [consensusTree_def, consensusTree_def, hverts]
  · have h' : ¬ (0 < m ∧ 2 ≤ n ∧ IsPosWeights (w ∘ π)) := by rwa [hw_iff]
    rw [consensusTree_def, consensusTree_def,
      fermatWeberVertices_eq_empty_of_not (T ∘ π) h', fermatWeberVertices_eq_empty_of_not T h]

/-- Leaf-pair coordinate permutation on `Fin (numLeafPairs n)` induced by `σ : Equiv.Perm (Fin n)`.
-/
noncomputable def permLeafPairs {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (numLeafPairs n)) :=
  (leafPairEquiv n).symm.trans <|
    ({ toFun := fun s ↦ ⟨s.1.map σ.toEmbedding, by rw [Finset.card_map, s.2]⟩,
       invFun := fun s ↦ ⟨s.1.map σ.symm.toEmbedding, by rw [Finset.card_map, s.2]⟩,
       left_inv := fun s ↦ Subtype.ext <| by simp [Finset.map_map],
       right_inv := fun s ↦ Subtype.ext <| by simp [Finset.map_map] } :
      {s : Finset (Fin n) // s.card = 2} ≃ {s : Finset (Fin n) // s.card = 2}).trans
      (leafPairEquiv n)
@[simp] lemma permLeafPairs_leafPairEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i ≠ j) :
    permLeafPairs σ (leafPairEquiv n ⟨{i, j}, Finset.card_pair hij⟩) =
      leafPairEquiv n ⟨{σ i, σ j}, Finset.card_pair (σ.injective.ne hij)⟩ := by
  simp [permLeafPairs]
private lemma permLeafPairs_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permLeafPairs σ).symm = permLeafPairs σ.symm := by
  ext idx; simp [permLeafPairs]

private noncomputable def permTaxaVec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin (numLeafPairs n) → ℝ) ≃ₗ[ℝ] (Fin (numLeafPairs n) → ℝ) :=
  { toFun := fun v ↦ v ∘ (permLeafPairs σ).symm, invFun := fun v ↦ v ∘ permLeafPairs σ,
    left_inv := fun v ↦ funext fun _ ↦ by simp, right_inv := fun v ↦ funext fun _ ↦ by simp,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma vecToDissim_permTaxaVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin (numLeafPairs n) → ℝ) (a b : Fin n) :
    vecToDissim (permTaxaVec σ v) a b = vecToDissim v (σ.symm a) (σ.symm b) := by
  by_cases hab : a = b; · subst hab; simp
  have hsymm : σ.symm a ≠ σ.symm b := σ.symm.injective.ne hab
  rw [vecToDissim_of_ne _ hab, vecToDissim_of_ne _ hsymm]
  exact congrArg v (by rw [permLeafPairs_symm, permLeafPairs_leafPairEquiv σ.symm hab])
private lemma onesSubmodule_map_permTaxaVec {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (onesSubmodule (numLeafPairs n)).map (permTaxaVec σ).toLinearMap =
      onesSubmodule (numLeafPairs n) := by
  ext x; simp only [Submodule.mem_map, mem_onesSubmodule_iff, LinearEquiv.coe_coe]
  exact ⟨by rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, funext fun _ ↦ by simp [permTaxaVec]⟩,
    by rintro ⟨c, rfl⟩
       exact ⟨c • (1 : Fin (numLeafPairs n) → ℝ), ⟨c, rfl⟩,
         funext fun _ ↦ by simp [permTaxaVec]⟩⟩

/-- Induced linear equivalence on `TropProjTorus (numLeafPairs n)` from `σ : Equiv.Perm (Fin n)`. -/
noncomputable def permTaxaTorus {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TropProjTorus (numLeafPairs n) ≃ₗ[ℝ] TropProjTorus (numLeafPairs n) :=
  Submodule.Quotient.equiv (onesSubmodule (numLeafPairs n)) (onesSubmodule (numLeafPairs n))
    (permTaxaVec σ) (onesSubmodule_map_permTaxaVec σ)
@[simp] lemma permTaxaTorus_toTropProjTorus {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin (numLeafPairs n) → ℝ) :
    permTaxaTorus σ (toTropProjTorus (numLeafPairs n) v) =
      toTropProjTorus (numLeafPairs n) (v ∘ (permLeafPairs σ).symm) := by
  simp [permTaxaTorus, toTropProjTorus_apply, permTaxaVec]

private lemma asymTropDistVec_comp_perm {N : ℕ} (ρ : Equiv.Perm (Fin N)) (x y : Fin N → ℝ) :
    asymTropDistVec N (x ∘ ρ) (y ∘ ρ) = asymTropDistVec N x y := by
  by_cases hN : 0 < N
  · rw [asymTropDistVec_of_pos hN, asymTropDistVec_of_pos hN]; simp only [Function.comp_apply]
    have h0 : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hsup : (Finset.univ.sup' h0 fun i ↦ x (ρ i) - y (ρ i)) =
        Finset.univ.sup' h0 fun i ↦ x i - y i :=
      le_antisymm (Finset.sup'_le h0 _ fun i _ ↦ Finset.le_sup' (fun j ↦ x j - y j)
        (Finset.mem_univ (ρ i))) (Finset.sup'_le h0 _ fun i _ ↦ by
        simpa only [Equiv.apply_symm_apply] using
          Finset.le_sup' (fun j ↦ x (ρ j) - y (ρ j)) (Finset.mem_univ (ρ.symm i)))
    rw [hsup, Equiv.sum_comp ρ fun i ↦ y i - x i]
  · simp [asymTropDistVec_def, hN]

/-- `permTaxaTorus σ` preserves the asymmetric tropical distance `asymTropDist`. -/
@[simp] theorem asymTropDist_permTaxaTorus {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x y : TropProjTorus (numLeafPairs n)) :
    asymTropDist (permTaxaTorus σ x) (permTaxaTorus σ y) = asymTropDist x y := by
  obtain ⟨vx, rfl⟩ := toTropProjTorus_surjective (numLeafPairs n) x
  obtain ⟨vy, rfl⟩ := toTropProjTorus_surjective (numLeafPairs n) y
  rw [permTaxaTorus_toTropProjTorus, permTaxaTorus_toTropProjTorus,
    asymTropDist_toTropProjTorus, asymTropDist_toTropProjTorus]
  exact asymTropDistVec_comp_perm (permLeafPairs σ).symm vx vy

/-- `permTaxaTorus σ` preserves membership in `equidistantTreeSpace n`. -/
theorem permTaxaTorus_mem_equidistantTreeSpace_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    {p : TropProjTorus (numLeafPairs n)} :
    permTaxaTorus σ p ∈ equidistantTreeSpace n ↔ p ∈ equidistantTreeSpace n := by
  obtain ⟨v, rfl⟩ := toTropProjTorus_surjective (numLeafPairs n) p
  rw [permTaxaTorus_toTropProjTorus, toTropProjTorus_mem_equidistantTreeSpace_iff,
    toTropProjTorus_mem_equidistantTreeSpace_iff]
  change PhylogeneticTree.IsThreePointUltrametric (vecToDissim (-permTaxaVec σ v)) ↔ _
  simp only [PhylogeneticTree.isThreePointUltrametric_iff, isDissimilarityMap_vecToDissim,
    true_and]
  simp only [vecToDissim_neg, Pi.neg_apply, vecToDissim_permTaxaVec_apply]
  exact ⟨fun h i j k hij hik hjk ↦ by
      simpa using h (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hik)
        (σ.injective.ne hjk),
    fun h i j k hij hik hjk ↦ h (σ.symm i) (σ.symm j) (σ.symm k)
      (σ.symm.injective.ne hij) (σ.symm.injective.ne hik) (σ.symm.injective.ne hjk)⟩

private lemma fwObjective_permTaxaTorus {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ)
    (x : TropProjTorus (numLeafPairs n)) :
    fwObjective (fun r ↦ permTaxaTorus σ (T r)) w (permTaxaTorus σ x) = fwObjective T w x := by
  simp only [fwObjective_apply, asymTropDist_permTaxaTorus]

/-- `permTaxaTorus σ` commutes with `fermatWeberSet`. -/
theorem fermatWeberSet_permTaxaTorus {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ) :
    fermatWeberSet (fun r ↦ permTaxaTorus σ (T r)) w = permTaxaTorus σ '' fermatWeberSet T w := by
  ext p; constructor
  · intro hp; refine ⟨(permTaxaTorus σ).symm p, mem_fermatWeberSet_iff.mpr fun y ↦ ?_,
      (permTaxaTorus σ).apply_symm_apply p⟩
    have h := mem_fermatWeberSet_iff.mp hp (permTaxaTorus σ y)
    rwa [← (permTaxaTorus σ).apply_symm_apply p, fwObjective_permTaxaTorus,
      fwObjective_permTaxaTorus] at h
  · rintro ⟨x, hx, rfl⟩; refine mem_fermatWeberSet_iff.mpr fun y ↦ ?_
    simpa only [← fwObjective_permTaxaTorus σ T w, (permTaxaTorus σ).apply_symm_apply] using
      mem_fermatWeberSet_iff.mp hx ((permTaxaTorus σ).symm y)

/-- **Taxon-permutation equivariance**: permuting the taxa of every input tree by `σ` permutes the
taxa of `consensusTree` by `σ`. -/
theorem consensusTree_permTaxa {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ) :
    consensusTree (fun r ↦ permTaxaTorus σ (T r)) w = permTaxaTorus σ (consensusTree T w) := by
  classical
  by_cases h : 0 < m ∧ 2 ≤ n ∧ IsPosWeights w
  · have himg : fermatWeberVertices (fun r ↦ permTaxaTorus σ (T r)) w =
        (fermatWeberVertices T w).image (permTaxaTorus σ) := by
      apply Finset.coe_inj.mp
      rw [Finset.coe_image, coe_fermatWeberVertices h.1 h.2.1 _ h.2.2,
        coe_fermatWeberVertices h.1 h.2.1 _ h.2.2, fermatWeberSet_permTaxaTorus,
        image_extremePoints (permTaxaTorus σ)]
    rw [consensusTree_def, himg, Finset.card_image_of_injective _ (permTaxaTorus σ).injective,
      Finset.sum_image fun _ _ _ _ heq ↦ (permTaxaTorus σ).injective heq,
      consensusTree_def, map_smul, map_sum]
  · rw [consensusTree_def, consensusTree_def, fermatWeberVertices_eq_empty_of_not _ h,
      fermatWeberVertices_eq_empty_of_not _ h]
    simp

/-- Combined regularity theorem for the weighted asymmetric tropical consensus method
(`sec:conclusion`): unanimity, input-permutation invariance, and taxon-permutation equivariance. -/
theorem consensusTree_regular {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) :
    (∀ (t : TropProjTorus (numLeafPairs n)) {w : Fin m → ℝ},
      IsPosWeights w → consensusTree (fun _ : Fin m ↦ t) w = t) ∧
    (∀ (π : Equiv.Perm (Fin m)) (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ),
      consensusTree (T ∘ π) (w ∘ π) = consensusTree T w) ∧
    (∀ (σ : Equiv.Perm (Fin n)) (T : Fin m → TropProjTorus (numLeafPairs n)) (w : Fin m → ℝ),
      consensusTree (fun r ↦ permTaxaTorus σ (T r)) w =
        permTaxaTorus σ (consensusTree T w)) :=
  ⟨fun t _ hw ↦ consensusTree_const hm hn t hw, consensusTree_comp_perm, consensusTree_permTaxa⟩

end ConsensusAndRegularity

/-! ### 4. Rooted triples, `prop:rooted-triples`, `cor:pareto`, and 3-taxon witness -/

section RootedTriplesAndPareto

/-- Rooted triple predicate `ij|k` on `TropProjTorus (numLeafPairs n)` in the negated
min-tropical convention $\mathcal{T}_n = -\mathcal{T}'_n$. -/
def torusHasRootedTriple {n : ℕ} (p : TropProjTorus (numLeafPairs n)) (i j k : Fin n) : Prop :=
  ∃ v : Fin (numLeafPairs n) → ℝ, toTropProjTorus (numLeafPairs n) v = p ∧
    PhylogeneticTree.HasRootedTriple (vecToDissim (-v)) i j k
lemma torusHasRootedTriple_def {n : ℕ} (p : TropProjTorus (numLeafPairs n)) (i j k : Fin n) :
    torusHasRootedTriple p i j k = ∃ v : Fin (numLeafPairs n) → ℝ,
      toTropProjTorus (numLeafPairs n) v = p ∧
        PhylogeneticTree.HasRootedTriple (vecToDissim (-v)) i j k := by rfl

/-- Representative-independent characterization of `torusHasRootedTriple` on `[v]`. -/
@[simp, grind =] theorem torusHasRootedTriple_toTropProjTorus_iff {n : ℕ}
    (v : Fin (numLeafPairs n) → ℝ) (i j k : Fin n) :
    torusHasRootedTriple (toTropProjTorus (numLeafPairs n) v) i j k ↔
      PhylogeneticTree.HasRootedTriple (vecToDissim (-v)) i j k := by
  rw [torusHasRootedTriple_def]; refine ⟨?_, fun h ↦ ⟨v, rfl, h⟩⟩
  rintro ⟨v', hv', htr⟩; obtain ⟨c, hc⟩ := toTropProjTorus_eq_iff.mp hv'
  have hneg : (-v) = (-v') + c • (1 : Fin (numLeafPairs n) → ℝ) := by
    ext idx; have hidx := congrFun hc idx
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Pi.neg_apply, Pi.add_apply] at hidx ⊢; linarith
  exact (PhylogeneticTree.hasRootedTriple_iff_of_offDiag_eq_add c
    (fun a b hab ↦ by rw [hneg, vecToDissim_add_smul_one_of_ne _ _ hab]) i j k).mpr htr

/-- For any equidistant tree `Tree` representing `-p`, `torusHasRootedTriple p i j k` holds iff
`Tree.treeDist` displays the rooted triple `ij|k`. -/
theorem torusHasRootedTriple_iff_treeDist {n : ℕ} {V : Type*}
    {p : TropProjTorus (numLeafPairs n)} (Tree : PhylogeneticTree.EquidistantTree (Fin n) V)
    (hTree : toTropProjTorus (numLeafPairs n) (dissimToVec Tree.treeDist) = -p) (i j k : Fin n) :
    torusHasRootedTriple p i j k ↔ PhylogeneticTree.HasRootedTriple Tree.treeDist i j k := by
  have hp : p = toTropProjTorus (numLeafPairs n) (-dissimToVec Tree.treeDist) := by
    rw [map_neg, hTree, neg_neg]
  rw [hp, torusHasRootedTriple_toTropProjTorus_iff, neg_neg,
    vecToDissim_dissimToVec Tree.isDissimilarityMap_treeDist]

/-- Taxon-permutation equivariance of `torusHasRootedTriple`. -/
@[simp] theorem torusHasRootedTriple_permTaxaTorus_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : TropProjTorus (numLeafPairs n)) (i j k : Fin n) :
    torusHasRootedTriple (permTaxaTorus σ p) (σ i) (σ j) (σ k) ↔
      torusHasRootedTriple p i j k := by
  obtain ⟨v, rfl⟩ := toTropProjTorus_surjective (numLeafPairs n) p
  rw [permTaxaTorus_toTropProjTorus, torusHasRootedTriple_toTropProjTorus_iff,
    torusHasRootedTriple_toTropProjTorus_iff]
  change PhylogeneticTree.HasRootedTriple (vecToDissim (-permTaxaVec σ v)) (σ i) (σ j) (σ k) ↔ _
  simp [PhylogeneticTree.hasRootedTriple_iff, σ.injective.ne_iff, vecToDissim_permTaxaVec_apply]

/-- A consensus method `M` on `m` trees over `n` taxa (`0 < m`) is **tropically convex** if
`M T` lies in `minTropConv T` whenever all input trees `T r` lie in
`equidistantTreeSpace n`. -/
def IsTropicallyConvexConsensus {m n : ℕ}
    (M : (Fin m → TropProjTorus (numLeafPairs n)) → TropProjTorus (numLeafPairs n)) : Prop :=
  0 < m → ∀ T : Fin m → TropProjTorus (numLeafPairs n),
    (∀ r, T r ∈ equidistantTreeSpace n) → M T ∈ minTropConv T
lemma isTropicallyConvexConsensus_def {m n : ℕ}
    (M : (Fin m → TropProjTorus (numLeafPairs n)) → TropProjTorus (numLeafPairs n)) :
    IsTropicallyConvexConsensus M = (0 < m → ∀ T : Fin m → TropProjTorus (numLeafPairs n),
      (∀ r, T r ∈ equidistantTreeSpace n) → M T ∈ minTropConv T) := by rfl
@[simp, grind =] lemma isTropicallyConvexConsensus_iff {m n : ℕ}
    {M : (Fin m → TropProjTorus (numLeafPairs n)) → TropProjTorus (numLeafPairs n)} :
    IsTropicallyConvexConsensus M ↔ (0 < m → ∀ T : Fin m → TropProjTorus (numLeafPairs n),
      (∀ r, T r ∈ equidistantTreeSpace n) → M T ∈ minTropConv T) := Iff.rfl

/-- Every tropically convex consensus method is both Pareto and co-Pareto on rooted triples
(`prop:rooted-triples`, `0 < m`). -/
theorem prop_rooted_triples {m n : ℕ} (hm : 0 < m)
    {M : (Fin m → TropProjTorus (numLeafPairs n)) → TropProjTorus (numLeafPairs n)}
    (hM : IsTropicallyConvexConsensus M)
    {T : Fin m → TropProjTorus (numLeafPairs n)} (hT : ∀ r, T r ∈ equidistantTreeSpace n)
    (i j k : Fin n) :
    ((∀ r : Fin m, torusHasRootedTriple (T r) i j k) → torusHasRootedTriple (M T) i j k) ∧
      (torusHasRootedTriple (M T) i j k → ∃ r : Fin m, torusHasRootedTriple (T r) i j k) := by
  choose Trep hTrep using fun r ↦ toTropProjTorus_surjective (numLeafPairs n) (T r)
  have hMT : M T ∈ toTropProjTorus (numLeafPairs n) '' minTropConvVec Trep := by
    rw [← minTropConv_eq_image hTrep]; exact isTropicallyConvexConsensus_iff.mp hM hm T hT
  obtain ⟨x, hx, hx_proj⟩ := hMT; obtain ⟨_, lam, hlam⟩ := mem_minTropConvVec_iff_exists.mp hx
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hoff : ∀ a b : Fin n, a ≠ b → vecToDissim (-x) a b =
      Finset.univ.sup' hs (fun r ↦ (-lam r) + vecToDissim (-Trep r) a b) := fun a b hab ↦ by
    rw [vecToDissim_of_ne (-x) hab, Pi.neg_apply, hlam]
    refine le_antisymm (neg_le.mp (Finset.le_inf' hs _ fun r hr ↦ ?_))
      (Finset.sup'_le hs _ fun r hr ↦ ?_)
    · have hle := Finset.le_sup' (fun r' ↦ -lam r' + vecToDissim (-Trep r') a b) hr
      rw [vecToDissim_of_ne (-Trep r) hab, Pi.neg_apply] at hle; linarith
    · have hle := Finset.inf'_le (fun r' ↦ lam r' + Trep r'
        (leafPairEquiv n ⟨{a, b}, Finset.card_pair hab⟩)) hr
      rw [vecToDissim_of_ne (-Trep r) hab, Pi.neg_apply]; linarith
  have hultra : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      PhylogeneticTree.IsThreePointUltrametric (vecToDissim (-Trep r)) := fun r _ ↦
    (toTropProjTorus_mem_equidistantTreeSpace_iff (Trep r)).mp ((hTrep r).symm ▸ hT r)
  rw [← hx_proj, torusHasRootedTriple_toTropProjTorus_iff]
  refine ⟨fun hall ↦ PhylogeneticTree.hasRootedTriple_of_offDiag_eq_tropSup'_of_forall Finset.univ
      hs (fun r ↦ -lam r) (fun r ↦ vecToDissim (-Trep r)) hoff fun r _ ↦
      (torusHasRootedTriple_toTropProjTorus_iff (Trep r) i j k).mp ((hTrep r).symm ▸ hall r),
    fun hC ↦ ?_⟩
  obtain ⟨r, -, hr⟩ := PhylogeneticTree.exists_hasRootedTriple_of_offDiag_eq_tropSup'
    Finset.univ hs (fun r ↦ -lam r) (fun r ↦ vecToDissim (-Trep r)) hultra hoff hC
  exact ⟨r, hTrep r ▸ (torusHasRootedTriple_toTropProjTorus_iff (Trep r) i j k).mpr hr⟩

/-- `fun T ↦ consensusTree T w` is a tropically convex consensus method (`2 ≤ n`). -/
theorem isTropicallyConvexConsensus_consensusTree {m n : ℕ} (hn : 2 ≤ n)
    {w : Fin m → ℝ} (hw : IsPosWeights w) :
    IsTropicallyConvexConsensus (fun T : Fin m → TropProjTorus (numLeafPairs n) ↦
      consensusTree T w) :=
  isTropicallyConvexConsensus_iff.mpr fun hm T _ ↦ consensusTree_mem_minTropConv hm hn T hw

/-- The weighted asymmetric tropical consensus tree is a tropically convex consensus method and is
both Pareto and co-Pareto on rooted triples (`cor:pareto`). -/
theorem cor_pareto {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    IsTropicallyConvexConsensus (fun T : Fin m → TropProjTorus (numLeafPairs n) ↦
      consensusTree T w) ∧
      ∀ {T : Fin m → TropProjTorus (numLeafPairs n)},
        (∀ r, T r ∈ equidistantTreeSpace n) → ∀ i j k : Fin n,
          ((∀ r : Fin m, torusHasRootedTriple (T r) i j k) →
            torusHasRootedTriple (consensusTree T w) i j k) ∧
          (torusHasRootedTriple (consensusTree T w) i j k →
            ∃ r : Fin m, torusHasRootedTriple (T r) i j k) :=
  ⟨isTropicallyConvexConsensus_consensusTree hn hw,
    fun hT i j k ↦ prop_rooted_triples hm (isTropicallyConvexConsensus_consensusTree hn hw) hT
      i j k⟩

/-- Non-degenerate 3-taxon phylogenetic witness (`m = 2`, `n = 3`): two distinct trees in
`equidistantTreeSpace 3` and weights `w = ![1/3, 2/3]` give `consensusTree T w` in the relative
interior of `fermatWeberSet T w`, preserving `01|2` and avoiding `12|0`. -/
theorem exists_phylogenetic_consensus_witness_fin_three :
    ∃ (V₀ V₁ : Type) (_ : Fintype V₀) (_ : Fintype V₁)
      (Tree₀ : PhylogeneticTree.EquidistantTree (Fin 3) V₀)
      (Tree₁ : PhylogeneticTree.EquidistantTree (Fin 3) V₁)
      (T : Fin 2 → TropProjTorus (numLeafPairs 3)) (w : Fin 2 → ℝ),
      (∀ r, T r ∈ equidistantTreeSpace 3) ∧ T 0 ≠ T 1 ∧ IsPosWeights w ∧
      toTropProjTorus (numLeafPairs 3) (dissimToVec Tree₀.treeDist) = -T 0 ∧
      toTropProjTorus (numLeafPairs 3) (dissimToVec Tree₁.treeDist) = -T 1 ∧
      consensusTree T w ∈ intrinsicInterior ℝ (fermatWeberSet T w) ∧
      consensusTree T w ∈ equidistantTreeSpace 3 ∧
      torusHasRootedTriple (consensusTree T w) 0 1 2 ∧
      ¬ torusHasRootedTriple (consensusTree T w) 1 2 0 := by
  let d₀ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 2
  let d₁ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 4
  have hd₀ : PhylogeneticTree.IsUltrametricDissimilarity d₀ :=
    PhylogeneticTree.isUltrametricDissimilarity_iff.mpr
      ⟨PhylogeneticTree.isDissimilarityMap_iff.mpr ⟨fun i ↦ by simp [d₀],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [d₀]⟩,
       fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [d₀]⟩
  have hd₁ : PhylogeneticTree.IsUltrametricDissimilarity d₁ :=
    PhylogeneticTree.isUltrametricDissimilarity_iff.mpr
      ⟨PhylogeneticTree.isDissimilarityMap_iff.mpr ⟨fun i ↦ by simp [d₁],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [d₁]⟩,
       fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [d₁]⟩
  obtain ⟨V₀, hFV₀, Tree₀, -, hT₀_dist⟩ :=
    PhylogeneticTree.exists_equidistantTree_nonneg_of_isUltrametricDissimilarity hd₀
  obtain ⟨V₁, hFV₁, Tree₁, -, hT₁_dist⟩ :=
    PhylogeneticTree.exists_equidistantTree_nonneg_of_isUltrametricDissimilarity hd₁
  let p₀ := -toTropProjTorus (numLeafPairs 3) (dissimToVec Tree₀.treeDist)
  let p₁ := -toTropProjTorus (numLeafPairs 3) (dissimToVec Tree₁.treeDist)
  let T : Fin 2 → TropProjTorus (numLeafPairs 3) := ![p₀, p₁]
  let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  have hm : 0 < 2 := by decide
  have hn : 2 ≤ 3 := by decide
  have hw : IsPosWeights w :=
    isPosWeights_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num [w], by norm_num [w]⟩)
  have hT_mem : ∀ r, T r ∈ equidistantTreeSpace 3 := Fin.forall_fin_two.mpr
    ⟨neg_toTropProjTorus_dissimToVec_mem_equidistantTreeSpace Tree₀,
     neg_toTropProjTorus_dissimToVec_mem_equidistantTreeSpace Tree₁⟩
  have hne : T 0 ≠ T 1 := by
    intro heq
    obtain ⟨c, hc⟩ := toTropProjTorus_eq_iff.mp
      (show toTropProjTorus (numLeafPairs 3) (dissimToVec d₀) =
          toTropProjTorus (numLeafPairs 3) (dissimToVec d₁) by
        simpa [T, p₀, p₁, hT₀_dist, hT₁_dist] using neg_inj.mp heq)
    have hdiff := fun (a b : Fin 3) ↦
      congrFun (congrFun (congrArg vecToDissim (eq_add_of_sub_eq' hc)) a) b
    have h01 := hdiff 0 1; have h02 := hdiff 0 2
    rw [vecToDissim_dissimToVec hd₀.isDissimilarityMap,
      vecToDissim_add_smul_one_of_ne _ _ (by decide),
      vecToDissim_dissimToVec hd₁.isDissimilarityMap] at h01 h02
    norm_num [d₀, d₁] at h01 h02; linarith
  have htr₀ : ∀ a b c, torusHasRootedTriple (T 0) a b c ↔
      PhylogeneticTree.HasRootedTriple d₀ a b c := fun a b c ↦ by
    rw [show T 0 = p₀ from rfl, torusHasRootedTriple_iff_treeDist Tree₀ (by simp [p₀]), hT₀_dist]
  have htr₁ : ∀ a b c, torusHasRootedTriple (T 1) a b c ↔
      PhylogeneticTree.HasRootedTriple d₁ a b c := fun a b c ↦ by
    rw [show T 1 = p₁ from rfl, torusHasRootedTriple_iff_treeDist Tree₁ (by simp [p₁]), hT₁_dist]
  have h012 : ∀ r : Fin 2, torusHasRootedTriple (T r) 0 1 2 := Fin.forall_fin_two.mpr
    ⟨(htr₀ 0 1 2).mpr (PhylogeneticTree.hasRootedTriple_iff.mpr (by norm_num [d₀])),
     (htr₁ 0 1 2).mpr (PhylogeneticTree.hasRootedTriple_iff.mpr (by norm_num [d₁]))⟩
  have hnot_120 : ¬ torusHasRootedTriple (consensusTree T w) 1 2 0 := by
    intro htr; obtain ⟨r, hr⟩ := ((cor_pareto hm hn hw).2 hT_mem 1 2 0).2 htr
    rcases (Fin.exists_fin_two (p := fun r ↦ torusHasRootedTriple (T r) 1 2 0)).mp ⟨r, hr⟩ with
      hr0 | hr1
    · exact absurd ((htr₀ 1 2 0).mp hr0)
        (by rw [PhylogeneticTree.hasRootedTriple_iff]; norm_num [d₀])
    · exact absurd ((htr₁ 1 2 0).mp hr1)
        (by rw [PhylogeneticTree.hasRootedTriple_iff]; norm_num [d₁])
  exact ⟨V₀, V₁, hFV₀, hFV₁, Tree₀, Tree₁, T, w, hT_mem, hne, hw,
    by simp [T, p₀], by simp [T, p₁],
    consensusTree_mem_intrinsicInterior_fermatWeberSet hm hn T hw,
    consensusTree_mem_equidistantTreeSpace hm hn hT_mem hw,
    ((cor_pareto hm hn hw).2 hT_mem 0 1 2).1 h012, hnot_120⟩

end RootedTriplesAndPareto

end Papers.arxiv_2310_07732
