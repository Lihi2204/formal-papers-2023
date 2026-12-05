module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, "The level
   matrix of a tree and its spectrum", arXiv:2309.11194, https://arxiv.org/abs/2309.11194.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Papers.arxiv_2309_11194.Defs
public import Papers.arxiv_2309_11194.EnergyMultiplicity

import PaperLib.LinearAlgebra.Matrix.EquitablePartition
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_11194.SpectralRadiusBounds

/-!
# Concluding Spectral Properties, Algebraic Integrality, and Rank-One Products

Formalizes Section 3 of Audace A. V. Dossou-Olory, *"The level matrix of a tree and its spectrum"*
(`arXiv:2309.11194v1`), under standard Lean axioms, together with a joint benchmark on the
nine-vertex tree `fig1Tree`:

1. Every nontrivial finite rooted tree has at least two distinct nonzero level eigenvalues, and a
   rooted tree on `> 2` vertices is a central rooted star iff it has two nonzero level eigenvalues
   counted with multiplicity (with the 6-vertex counterexample without multiplicity).
2. Realizability of `√m` as a level eigenvalue (`m ≥ 1`) and `2 * k` as level energy (`k : ℕ`).
3. Algebraic integrality of all level eigenvalues and `levelEnergy G r`, plus rationality implies
   integrality for level eigenvalues.
4. Exact spectral characterization of `(List.ofFn (levelMatrix G r - α j • 1)).prod = c • x xᵀ`
   via `levelSpectrum G r \ {ρ} ⊆ Set.range α`, together with the `S_4` counterexample and sharp
   repairs of the rank-one product characterization.
5. Joint intended-domain instantiation `fig1Tree_joint_benchmark` on `(fig1Tree, 0)` (`n = 9`).

## Main declarations

- **Distinct nonzero eigenvalues & star characterization**: `two_le_ncard_levelSpectrum_sdiff_zero`,
  `two_le_ncard_levelSpectrum_sdiff_zero_of_not_isRootedPath`,
  `IsRootedStar.ncard_levelSpectrum_sdiff_zero_eq_two`,
  `card_ne_zero_levelEigenvalues_eq_two_iff_isRootedStar`, `starSubdividedSix`,
  `isTree_starSubdividedSix`, `charpoly_levelMatrix_starSubdividedSix`,
  `counterexample_section3_two_distinct_nonzero_fin6`.
- **Realizability & algebraic integrality**: `exists_rooted_tree_mem_levelSpectrum_sqrt`,
  `exists_rooted_tree_levelEnergy_eq_two_mul`, `isIntegral_mem_levelSpectrum`,
  `isIntegral_levelEnergy`, `exists_int_of_rat_mem_levelSpectrum`.
- **Rank-one matrix product characterization**: `prod_list_ofFn_sub_smul_one_eq_aeval`,
  `prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff`, `counterexample_section3_cor_starGraph_fin4`,
  `ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec`,
  `ncard_levelSpectrum_eq_iff_minimal_prod_eq_vecMulVec`,
  `ncard_levelSpectrum_eq_iff_exists_mem_prod_eq_vecMulVec`.
- **Joint benchmark on `fig1Tree`**: `isLeaf_fig1Tree_three`, `maxLevel_fig1Tree_eq`,
  `fig1Tree_joint_benchmark`.

## Source correspondence

Corresponds to `arXiv:2309.11194v1` (`main.tex`, Sect. 3,
lines 706–730):
- Distinct nonzero eigenvalues & star remark (lines 708–711):
  `two_le_ncard_levelSpectrum_sdiff_zero`,
  `two_le_ncard_levelSpectrum_sdiff_zero_of_not_isRootedPath`,
  `IsRootedStar.ncard_levelSpectrum_sdiff_zero_eq_two`,
  `card_ne_zero_levelEigenvalues_eq_two_iff_isRootedStar`,
  `starSubdividedSix`, `charpoly_levelMatrix_starSubdividedSix`,
  `counterexample_section3_two_distinct_nonzero_fin6`.
- Rank-one product Corollary & repairs (lines 716–724):
  `prod_list_ofFn_sub_smul_one_eq_aeval`, `prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff`,
  `counterexample_section3_cor_starGraph_fin4`,
  `ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec`,
  `ncard_levelSpectrum_eq_iff_minimal_prod_eq_vecMulVec`,
  `ncard_levelSpectrum_eq_iff_exists_mem_prod_eq_vecMulVec`.
- Realizability & algebraic integrality (lines 728–729):
  `exists_rooted_tree_mem_levelSpectrum_sqrt`, `exists_rooted_tree_levelEnergy_eq_two_mul`,
  `isIntegral_mem_levelSpectrum`, `isIntegral_levelEnergy`, `exists_int_of_rat_mem_levelSpectrum`.

## Formalization Notes

Two statements in Section 3 (`arXiv:2309.11194v1`) require adjustment:
1. Line 711 states that `S_n` is the only tree with two distinct nonzero level eigenvalues (citing
   `\ref{Thm:charcONE}`), which holds when counted with multiplicity
   (`card_ne_zero_levelEigenvalues_eq_two_iff_isRootedStar`); without multiplicity,
   `(starSubdividedSix, 0)` has spectrum `{4, 0, -2}`
   (`counterexample_section3_two_distinct_nonzero_fin6`).
2. Lines 717–724 (Corollary) state that the rank-one product identity for distinct
   `α_2, …, α_k < ρ_L` characterizes `(levelSpectrum G r).ncard = k` with `α_j` in the spectrum;
   without the minimality condition of Liu–Shiu (2015, Theorem 2.1), it characterizes
   `(levelSpectrum G r).ncard ≤ k` (`ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec`), as
   shown on `S_4` (`counterexample_section3_cor_starGraph_fin4`).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2309_11194

section ConcludingSpectralProperties

variable {V : Type*}

private lemma finite_levelSpectrum [Fintype V] (G : SimpleGraph V) (r : V) :
    (levelSpectrum G r).Finite := by
  classical
  rw [levelSpectrum_def]; exact (levelMatrix G r).finite_real_spectrum

/-- Every nontrivial finite rooted tree has at least two distinct nonzero level eigenvalues. -/
theorem two_le_ncard_levelSpectrum_sdiff_zero [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) : 2 ≤ (levelSpectrum G r \ {0}).ncard := by
  let ρ := levelSpectralRadius G r
  have hρ_pos := levelSpectralRadius_pos hG r
  have hρ_mem : ρ ∈ levelSpectrum G r \ {0} :=
    ⟨mem_levelSpectrum_iff_exists_levelEigenvalues.mpr
      ⟨⟨0, Fintype.card_pos⟩, (levelSpectralRadius_eq_levelEigenvalues_zero G r).symm⟩, hρ_pos.ne'⟩
  have hneg_pos : 0 < (Finset.univ.filter fun i ↦ levelEigenvalues G r i < 0).card := by
    rw [card_neg_levelEigenvalues_eq_maxLevel hG r Fintype.one_lt_card]; exact maxLevel_pos hG r
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hneg_pos
  have hμ_neg : levelEigenvalues G r i₀ < 0 := (Finset.mem_filter.mp hi₀).2
  have hμ_mem : levelEigenvalues G r i₀ ∈ levelSpectrum G r \ {0} :=
    ⟨mem_levelSpectrum_iff_exists_levelEigenvalues.mpr ⟨i₀, rfl⟩, hμ_neg.ne⟩
  have hsub : {levelEigenvalues G r i₀, ρ} ⊆ levelSpectrum G r \ {0} :=
    Set.insert_subset_iff.mpr ⟨hμ_mem, Set.singleton_subset_iff.mpr hρ_mem⟩
  simpa [Set.ncard_pair (by linarith : levelEigenvalues G r i₀ ≠ ρ)] using
    Set.ncard_le_ncard hsub (finite_levelSpectrum G r).sdiff

/-- Every non-path finite rooted tree has at least two distinct nonzero level eigenvalues. -/
theorem two_le_ncard_levelSpectrum_sdiff_zero_of_not_isRootedPath [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hnot : ¬ IsRootedPath G r) :
    2 ≤ (levelSpectrum G r \ {0}).ncard :=
  let _ : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (one_lt_card_of_not_isRootedPath r hnot)
  two_le_ncard_levelSpectrum_sdiff_zero hG r

/-- Every nontrivial central rooted star `(G, r)` has exactly `2` nonzero level eigenvalues. -/
theorem IsRootedStar.ncard_levelSpectrum_sdiff_zero_eq_two [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {r : V} (h : IsRootedStar G r) :
    (levelSpectrum G r \ {0}).ncard = 2 := by
  have hc : 0 < Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := Fintype.one_lt_card (α := V); omega))
  rw [h.levelSpectrum_sdiff_zero, Set.ncard_pair (by linarith)]

/-- For `|V| > 2`, a finite rooted tree `(G, r)` is a central rooted star iff it has exactly `2`
nonzero level eigenvalues counted with multiplicity. -/
theorem card_ne_zero_levelEigenvalues_eq_two_iff_isRootedStar [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hn : 2 < Fintype.card V) :
    (Finset.univ.filter fun i ↦ levelEigenvalues G r i ≠ 0).card = 2 ↔ IsRootedStar G r := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    (p := fun i ↦ levelEigenvalues G r i = 0)
  rw [← levelMultiplicity_def, Finset.card_univ, Fintype.card_fin] at hpart
  change levelMultiplicity G r 0 +
      (Finset.univ.filter fun i ↦ levelEigenvalues G r i ≠ 0).card = Fintype.card V at hpart
  have hiff : (Finset.univ.filter fun i ↦ levelEigenvalues G r i ≠ 0).card = 2 ↔
      levelMultiplicity G r 0 = Fintype.card V - 2 := by omega
  exact hiff.trans (levelMultiplicity_zero_eq_card_sub_two_iff_isRootedStar hG r hn)

/-- Six-vertex tree formed from a `5`-vertex star centered at `0` (leaves `1, 2, 3, 4`) by
attaching leaf `5` to vertex `4`. Rooted at `0`, its level spectrum is `{4, 0, -2}`. -/
def starSubdividedSix : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun v ↦ by fin_cases v <;> decide⟩

/-- Decidability of adjacency in `starSubdividedSix`. -/
instance instDecidableRelStarSubdividedSixAdj : DecidableRel starSubdividedSix.Adj := fun u v ↦ by
  unfold starSubdividedSix; dsimp only; exact inferInstance

private def starSubdividedSixPath : ∀ v : Fin 6, starSubdividedSix.Walk 0 v
  | ⟨0, _⟩ => .nil
  | ⟨1, _⟩ => .cons (v := 1) (by decide) .nil
  | ⟨2, _⟩ => .cons (v := 2) (by decide) .nil
  | ⟨3, _⟩ => .cons (v := 3) (by decide) .nil
  | ⟨4, _⟩ => .cons (v := 4) (by decide) .nil
  | ⟨5, _⟩ => .cons (v := 4) (by decide) (.cons (v := 5) (by decide) .nil)

private lemma starSubdividedSixPath_isPath (v : Fin 6) : (starSubdividedSixPath v).IsPath := by
  fin_cases v <;> simp [starSubdividedSixPath, SimpleGraph.Walk.isPath_def]

/-- `starSubdividedSix` is a tree. -/
theorem isTree_starSubdividedSix : starSubdividedSix.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦
    ((starSubdividedSixPath u).reachable.symm).trans (starSubdividedSixPath v).reachable⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← starSubdividedSix.edgeFinset_card]; decide

/-- Vertex levels `![0, 1, 1, 1, 1, 2]` of `(starSubdividedSix, 0)`. -/
theorem vertexLevel_starSubdividedSix_eq :
    vertexLevel starSubdividedSix 0 = ![0, 1, 1, 1, 1, 2] := by
  funext v
  rw [vertexLevel_def, ← isTree_starSubdividedSix.uniquePath_length_eq_dist 0 v,
    ← isTree_starSubdividedSix.uniquePath_eq_of_isPath (starSubdividedSixPath_isPath v)]
  fin_cases v <;> rfl

/-- Characteristic polynomial of `levelMatrix starSubdividedSix 0`: `X ^ 3 * (X - 4) * (X + 2) ^ 2`.
-/
theorem charpoly_levelMatrix_starSubdividedSix :
    (levelMatrix starSubdividedSix 0).charpoly =
      Polynomial.X ^ 3 * ((Polynomial.X - 4) * (Polynomial.X + 2) ^ 2) := by
  let p : Fin 3 → ℕ := ![1, 4, 1]
  have hp : ∀ i : Fin 3, 1 ≤ p i := fun i ↦ by fin_cases i <;> decide
  let toV : (Σ i : Fin 3, Fin (p i)) → Fin 6
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1 | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
    | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => 3 | ⟨⟨1, _⟩, ⟨3, _⟩⟩ => 4
    | ⟨⟨2, _⟩, _⟩ => 5
  let invV : Fin 6 → (Σ i : Fin 3, Fin (p i))
    | ⟨0, _⟩ => ⟨0, ⟨0, by decide⟩⟩
    | ⟨1, _⟩ => ⟨1, ⟨0, by decide⟩⟩ | ⟨2, _⟩ => ⟨1, ⟨1, by decide⟩⟩
    | ⟨3, _⟩ => ⟨1, ⟨2, by decide⟩⟩ | ⟨4, _⟩ => ⟨1, ⟨3, by decide⟩⟩
    | ⟨5, _⟩ => ⟨2, ⟨0, by decide⟩⟩
  let e : (Σ i : Fin 3, Fin (p i)) ≃ Fin 6 :=
    { toFun := toV, invFun := invV
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun v ↦ by fin_cases v <;> rfl }
  have hlvl : ∀ u : Σ i : Fin 3, Fin (p i),
      vertexLevel starSubdividedSix 0 (e u) = u.1.val := fun ⟨i, j⟩ ↦ by
    rw [vertexLevel_starSubdividedSix_eq]; fin_cases i <;> fin_cases j <;> rfl
  rw [charpoly_levelMatrix_of_levelBlocks 0 p hp e hlvl]
  let Q := Matrix.shiftedBlockEquitableQuotient p 0 0
    (Matrix.of fun i j : Fin 3 ↦ |(i.val : ℝ) - (j.val : ℝ)|)
  have hQ_eq : Q = Matrix.of ![![0, 4, 2], ![1, 0, 1], ![2, 4, 0]] := by
    ext i j
    simp only [Q, Matrix.shiftedBlockEquitableQuotient_apply, Pi.zero_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num [p]
  have hQ_cp : Q.charpoly = (Polynomial.X - 4) * (Polynomial.X + 2) ^ 2 := by
    rw [hQ_eq, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.reduceEq, ↓reduceIte,
      sub_zero, zero_sub, map_ofNat, map_zero, map_one]; ring
  rw [hQ_cp, show ∑ i : Fin 3, (p i - 1) = 3 from by decide, mul_comm]

/-- Six-vertex non-star rooted tree `(starSubdividedSix, 0)` with `levelSpectrum \ {0} = {4, -2}`
(so exactly `2` distinct nonzero level eigenvalues), neither a central rooted star nor equal to any
unrooted star graph. -/
theorem counterexample_section3_two_distinct_nonzero_fin6 :
    starSubdividedSix.IsTree ∧ (levelSpectrum starSubdividedSix 0 \ {0}).ncard = 2 ∧
      ¬ IsRootedStar starSubdividedSix 0 ∧
      ¬ ∃ c : Fin 6, starSubdividedSix = SimpleGraph.starGraph c := by
  have hs : levelSpectrum starSubdividedSix 0 \ {0} = {4, -2} := by
    ext μ; simp only [Set.mem_sdiff, Set.mem_singleton_iff, levelSpectrum_def,
      Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_levelMatrix_starSubdividedSix,
      Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_ofNat, mul_eq_zero,
      sq_eq_zero_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨(h0 | (h4 | h2)), hne0⟩
      · exact absurd (by simpa using h0) hne0
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl (by norm_num)), by norm_num⟩
      · exact ⟨Or.inr (Or.inr (by norm_num)), by norm_num⟩
  have hns : ¬ IsRootedStar starSubdividedSix 0 := fun h ↦ by
    have h5 := (isRootedStar_iff_forall_ne_vertexLevel_eq_one isTree_starSubdividedSix 0).mp h 5
      (by decide)
    rw [vertexLevel_starSubdividedSix_eq] at h5; norm_num at h5
  have hnus : ¬ ∃ c : Fin 6, starSubdividedSix = SimpleGraph.starGraph c := by
    rintro ⟨c, hc⟩
    have hadj : ∀ u v : Fin 6, starSubdividedSix.Adj u v ↔ (SimpleGraph.starGraph c).Adj u v :=
      fun u v ↦ by rw [hc]
    fin_cases c
    · exact absurd ((hadj 4 5).mp (by decide)) (by decide)
    · exact absurd ((hadj 4 5).mp (by decide)) (by decide)
    · exact absurd ((hadj 4 5).mp (by decide)) (by decide)
    · exact absurd ((hadj 4 5).mp (by decide)) (by decide)
    · exact absurd ((hadj 0 1).mp (by decide)) (by decide)
    · exact absurd ((hadj 0 1).mp (by decide)) (by decide)
  refine ⟨isTree_starSubdividedSix, ?_, hns, hnus⟩
  rw [hs, Set.ncard_pair (by norm_num)]

/-- For every positive integer `m`, `√m` belongs to the level spectrum of the central rooted star
on `m + 1` vertices. -/
theorem exists_rooted_tree_mem_levelSpectrum_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n),
      G.IsTree ∧ Real.sqrt (m : ℝ) ∈ levelSpectrum G r := by
  refine ⟨m + 1, SimpleGraph.starGraph 0, 0, SimpleGraph.isTree_starGraph 0, ?_⟩
  have : Nontrivial (Fin (m + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hmem : Real.sqrt (((Fintype.card (Fin (m + 1)) - 1 : ℕ) : ℝ)) ∈
      levelSpectrum (SimpleGraph.starGraph (0 : Fin (m + 1))) 0 \ {0} := by
    rw [(isRootedStar_starGraph (0 : Fin (m + 1))).levelSpectrum_sdiff_zero]; simp
  simpa using hmem.1

/-- Every nonnegative even integer `2 * k` equals the level energy of a finite rooted tree. -/
theorem exists_rooted_tree_levelEnergy_eq_two_mul (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n),
      0 < n ∧ G.IsTree ∧ levelEnergy G r = 2 * (k : ℝ) := by
  refine ⟨k ^ 2 + 1, SimpleGraph.starGraph 0, 0, Nat.succ_pos _, SimpleGraph.isTree_starGraph 0, ?_⟩
  rw [levelEnergy_starGraph, Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg k)]

private noncomputable def intLevelMatrix (G : SimpleGraph V) (r : V) : Matrix V V ℤ :=
  Matrix.of fun u v ↦ |(vertexLevel G r u : ℤ) - (vertexLevel G r v : ℤ)|

/-- Every level eigenvalue of a finite rooted graph is an algebraic integer. -/
theorem isIntegral_mem_levelSpectrum [Fintype V] (G : SimpleGraph V) (r : V) {μ : ℝ}
    (hμ : μ ∈ levelSpectrum G r) : IsIntegral ℤ μ := by
  classical
  have hmap : (Int.castRingHom ℝ).mapMatrix (intLevelMatrix G r) = levelMatrix G r := by
    ext u v; simp [intLevelMatrix, levelMatrix_apply]
  have hcp : (levelMatrix G r).charpoly =
      (intLevelMatrix G r).charpoly.map (Int.castRingHom ℝ) := by
    rw [← hmap]; exact (intLevelMatrix G r).charpoly_map (Int.castRingHom ℝ)
  rw [levelSpectrum_def, Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def,
    ← Polynomial.eval₂_eq_eval_map] at hμ
  exact ⟨(intLevelMatrix G r).charpoly, Matrix.charpoly_monic _, hμ⟩

/-- The level energy of any finite rooted graph is an algebraic integer. -/
theorem isIntegral_levelEnergy [Fintype V] (G : SimpleGraph V) (r : V) :
    IsIntegral ℤ (levelEnergy G r) := by
  rw [levelEnergy_def]
  refine Finset.sum_induction _ (fun y ↦ IsIntegral ℤ y) (fun _ _ ha hb ↦ ha.add hb)
    isIntegral_zero fun i _ ↦ ?_
  have hint := isIntegral_mem_levelSpectrum G r
    (mem_levelSpectrum_iff_exists_levelEigenvalues.mpr ⟨i, rfl⟩)
  rcases abs_choice (levelEigenvalues G r i) with h | h <;> rw [h]
  · exact hint
  · exact hint.neg

/-- Any rational number in `levelSpectrum G r` is an integer. -/
theorem exists_int_of_rat_mem_levelSpectrum [Fintype V] (G : SimpleGraph V) (r : V) {q : ℚ}
    (hq : (q : ℝ) ∈ levelSpectrum G r) : ∃ z : ℤ, q = z := by
  have hint_real := isIntegral_mem_levelSpectrum G r hq
  have hint_rat : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℝ)).mp (by simpa using hint_real)
  obtain ⟨z, hz⟩ := UniqueFactorizationMonoid.integer_of_integral hint_rat
  exact ⟨z, by simpa using hz.symm⟩

private lemma aeval_mulVec_of_mulVec_eq_smul [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {v : V → ℝ} {μ : ℝ} (hv : M *ᵥ v = μ • v) (P : ℝ[X]) :
    (Polynomial.aeval M P) *ᵥ v = (P.eval μ) • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k hk => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hk, smul_smul,
          mul_comm, ← pow_succ]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow n, smul_smul, mul_comm a]

/-- Equivalence between the matrix product `∏ (L - α_j I)` and polynomial evaluation
`Polynomial.aeval L (∏ (X - C (α_j)))`. -/
theorem prod_list_ofFn_sub_smul_one_eq_aeval [Fintype V] [DecidableEq V] (L : Matrix V V ℝ)
    {m : ℕ} (α : Fin m → ℝ) :
    (List.ofFn fun j : Fin m ↦ L - α j • (1 : Matrix V V ℝ)).prod =
      Polynomial.aeval L (List.ofFn fun j : Fin m ↦ Polynomial.X - Polynomial.C (α j)).prod := by
  rw [map_list_prod, List.map_ofFn]; congr 1; ext1 j; simp [Algebra.algebraMap_eq_smul_one]

/-- Exact spectral characterization of the rank-one product identity: for any nontrivial finite
rooted tree `(G, r)` and real numbers `α : Fin (k - 1) → ℝ`,
`∏ j, (levelMatrix G r - α j • 1) = (∏ j, (ρ - α j)) • vecMulVec x x` holds iff every eigenvalue of
`levelMatrix G r` other than `ρ` lies in `Set.range α`. -/
theorem prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (k : ℕ) (α : Fin (k - 1) → ℝ) :
    (List.ofFn fun j : Fin (k - 1) ↦ levelMatrix G r - α j • (1 : Matrix V V ℝ)).prod =
        (∏ j : Fin (k - 1), (levelSpectralRadius G r - α j)) •
          Matrix.vecMulVec (levelPerronVec G r) (levelPerronVec G r) ↔
      levelSpectrum G r \ {levelSpectralRadius G r} ⊆ Set.range α := by
  let L := levelMatrix G r; let hA := isHermitian_levelMatrix G r
  let ρ := levelSpectralRadius G r; let x := levelPerronVec G r
  let P : ℝ[X] := (List.ofFn fun j : Fin (k - 1) ↦ Polynomial.X - Polynomial.C (α j)).prod
  let Q : Matrix V V ℝ := Polynomial.aeval L P - (P.eval ρ) • Matrix.vecMulVec x x
  have hc_eq : P.eval ρ = ∏ j : Fin (k - 1), (ρ - α j) := by
    change Polynomial.evalRingHom ρ P = _
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn]; simp
  rw [prod_list_ofFn_sub_smul_one_eq_aeval, ← hc_eq, ← sub_eq_zero]
  have hQ_iff : Q = 0 ↔ ∀ a : V, Q *ᵥ ⇑(hA.eigenvectorBasis a) = 0 := by
    refine ⟨fun h a ↦ by simp [h], fun h ↦ ?_⟩
    have hmul : Q * (hA.eigenvectorUnitary : Matrix V V ℝ) = 0 := by
      ext i a; have hcol := congrFun (h a) i
      rw [← hA.eigenvectorUnitary_mulVec a, Matrix.mulVec_mulVec] at hcol
      simpa [Matrix.mulVec_single_one] using hcol
    calc
      Q = Q * ((hA.eigenvectorUnitary : Matrix V V ℝ) *
          ↑(star hA.eigenvectorUnitary)) := by
        rw [Unitary.coe_mul_star_self, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hmul, Matrix.zero_mul]
  have hmul_v : ∀ a : V, Q *ᵥ ⇑(hA.eigenvectorBasis a) =
      if hA.eigenvalues a = ρ then 0 else (P.eval (hA.eigenvalues a)) • ⇑(hA.eigenvectorBasis a) :=
    fun a ↦ by
      let v : V → ℝ := ⇑(hA.eigenvectorBasis a)
      have hv_aeval : (Polynomial.aeval L P) *ᵥ v = (P.eval (hA.eigenvalues a)) • v :=
        aeval_mulVec_of_mulVec_eq_smul (hA.mulVec_eigenvectorBasis a) P
      have hvecMulVec : ∀ w : V → ℝ, (Matrix.vecMulVec x x) *ᵥ w = (x ⬝ᵥ w) • x := fun w ↦ by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hv_aeval, hvecMulVec]
      split_ifs with heq
      · have hv_eig : L *ᵥ v = L.perronRoot • v := by
          rw [← levelSpectralRadius_eq_perronRoot G r]
          change L *ᵥ v = ρ • v; rw [← heq]; exact hA.mulVec_eigenvectorBasis a
        obtain ⟨t, ht⟩ :=
          Matrix.eq_smul_perronVec_of_mulVec_eq (isIrreducible_levelMatrix hG r) hv_eig
        have hdot : x ⬝ᵥ v = t := by
          rw [ht, dotProduct_smul, ← levelPerronVec_def, levelPerronVec_dotProduct_self hG r,
            smul_eq_mul, mul_one]
        rw [heq, hdot, ht, ← levelPerronVec_def]
        change Polynomial.eval ρ P • t • x - Polynomial.eval ρ P • t • x = 0
        exact sub_self _
      · have hdot0 : x ⬝ᵥ v = 0 := by
          have hsym := (isSymm_levelMatrix G r).eq
          have h1 : ρ * (x ⬝ᵥ v) = hA.eigenvalues a * (x ⬝ᵥ v) := by
            calc
              ρ * (x ⬝ᵥ v) = (ρ • x) ⬝ᵥ v := by rw [smul_dotProduct, smul_eq_mul]
              _ = (L *ᵥ x) ⬝ᵥ v := by rw [levelMatrix_mulVec_levelPerronVec hG r]
              _ = x ⬝ᵥ (Lᵀ *ᵥ v) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
              _ = x ⬝ᵥ (L *ᵥ v) := by rw [hsym]
              _ = hA.eigenvalues a * (x ⬝ᵥ v) := by
                rw [hA.mulVec_eigenvectorBasis a, dotProduct_smul, smul_eq_mul]
          exact eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr (Ne.symm heq))
            (by linarith)
        rw [hdot0, zero_smul, smul_zero, sub_zero]
  have hP_eval0 : ∀ μ : ℝ, P.eval μ = 0 ↔ μ ∈ Set.range α := fun μ ↦ by
    change Polynomial.evalRingHom μ P = 0 ↔ _
    rw [map_list_prod, List.map_ofFn, List.prod_eq_zero_iff]
    simp only [List.mem_ofFn, Function.comp_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, Set.mem_range,
      eq_comm]
  change Q = 0 ↔ _
  rw [hQ_iff, levelSpectrum_def, hA.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro h μ ⟨⟨a, ha_eq⟩, hne⟩; subst ha_eq
    have hne' : hA.eigenvalues a ≠ ρ := Set.mem_singleton_iff.not.mp hne
    have ha := h a; rw [hmul_v a, ite_eq_right (fun h0 ↦ absurd h0 hne')] at ha
    have hv_ne : (⇑(hA.eigenvectorBasis a) : V → ℝ) ≠ 0 := fun hz ↦ by
      have := hA.eigenvectorBasis.orthonormal.1 a
      have : hA.eigenvectorBasis a = 0 := by ext i; exact congrFun hz i
      simp [this] at *
    exact (hP_eval0 _).mp ((smul_eq_zero.mp ha).resolve_right hv_ne)
  · intro hsub a; rw [hmul_v a]; split_ifs with heq
    · rfl
    · rw [(hP_eval0 _).mpr (hsub ⟨⟨a, rfl⟩, heq⟩), zero_smul]

/-- On the 4-vertex central rooted star `G = starGraph 0` (`Fin 4`), `α = ![0, -√3, -1]` gives `3`
pairwise distinct reals `< √3 = levelSpectralRadius G 0` satisfying the rank-one product identity,
while `(levelSpectrum G 0).ncard ≠ 4` and `-1 ∉ levelSpectrum G 0`. -/
theorem counterexample_section3_cor_starGraph_fin4 :
    let G := SimpleGraph.starGraph (0 : Fin 4)
    let α : Fin 3 → ℝ := ![0, -Real.sqrt 3, -1]
    G.IsTree ∧ Function.Injective α ∧ (∀ j, α j < levelSpectralRadius G 0) ∧
      (List.ofFn fun j : Fin 3 ↦ levelMatrix G 0 - α j • (1 : Matrix (Fin 4) (Fin 4) ℝ)).prod =
        (∏ j : Fin 3, (levelSpectralRadius G 0 - α j)) •
          Matrix.vecMulVec (levelPerronVec G 0) (levelPerronVec G 0) ∧
      (levelSpectrum G 0).ncard ≠ 4 ∧ (-1 : ℝ) ∉ levelSpectrum G 0 := by
  let G := SimpleGraph.starGraph (0 : Fin 4)
  let α : Fin 3 → ℝ := ![0, -Real.sqrt 3, -1]
  have hst := isRootedStar_starGraph (0 : Fin 4)
  have hρ : levelSpectralRadius G 0 = Real.sqrt 3 := by
    simpa using hst.levelSpectralRadius_eq
  have hspec : levelSpectrum G 0 = {Real.sqrt 3, 0, -Real.sqrt 3} := by
    simpa using hst.levelSpectrum_eq_of_two_lt_card (by decide)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinj : Function.Injective α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp [α] at hij <;> linarith
  have hlt : ∀ j : Fin 3, α j < levelSpectralRadius G 0 := fun j ↦ by
    rw [hρ]; fin_cases j <;> dsimp [α] <;> linarith
  have hsub : levelSpectrum G 0 \ {levelSpectralRadius G 0} ⊆ Set.range α := by
    rw [hspec, hρ]
    rintro μ ⟨rfl | rfl | rfl, hne⟩
    · exact absurd rfl hne
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hncard : (levelSpectrum G 0).ncard ≠ 4 := by
    rw [hspec]
    have hle : ({Real.sqrt 3, 0, -Real.sqrt 3} : Set ℝ).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    omega
  have hnotMem : (-1 : ℝ) ∉ levelSpectrum G 0 := by
    rw [hspec]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h1 | h2 | h3) <;> linarith
  exact ⟨SimpleGraph.isTree_starGraph 0, hinj, hlt,
    (prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff (SimpleGraph.isTree_starGraph 0) 0 4 α).mpr hsub,
    hncard, hnotMem⟩

private lemma ncard_sdiff_levelSpectralRadius_add_one [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (r : V) :
    (levelSpectrum G r \ {levelSpectralRadius G r}).ncard + 1 = (levelSpectrum G r).ncard := by
  have hfin := finite_levelSpectrum G r
  have hρ_mem : levelSpectralRadius G r ∈ levelSpectrum G r :=
    mem_levelSpectrum_iff_exists_levelEigenvalues.mpr
      ⟨⟨0, Fintype.card_pos⟩, (levelSpectralRadius_eq_levelEigenvalues_zero G r).symm⟩
  rw [← Set.ncard_insert_of_notMem (a := levelSpectralRadius G r) (by simp) hfin.sdiff]
  congr 1; ext y; by_cases hy : y = levelSpectralRadius G r <;> simp [hy, hρ_mem]

/-- For any nontrivial finite rooted tree `(G, r)` and `2 ≤ k`, `(levelSpectrum G r).ncard ≤ k` iff
there exist `k - 1` pairwise distinct reals `α : Fin (k - 1) → ℝ` strictly below
`levelSpectralRadius G r` satisfying the rank-one product identity. -/
theorem ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k) :
    (levelSpectrum G r).ncard ≤ k ↔
      ∃ α : Fin (k - 1) → ℝ, Function.Injective α ∧ (∀ j, α j < levelSpectralRadius G r) ∧
        (List.ofFn fun j : Fin (k - 1) ↦ levelMatrix G r - α j • (1 : Matrix V V ℝ)).prod =
          (∏ j : Fin (k - 1), (levelSpectralRadius G r - α j)) •
            Matrix.vecMulVec (levelPerronVec G r) (levelPerronVec G r) := by
  let ρ := levelSpectralRadius G r
  have hfin := finite_levelSpectrum G r
  have hnc_diff : (levelSpectrum G r \ {ρ}).ncard + 1 = (levelSpectrum G r).ncard :=
    ncard_sdiff_levelSpectralRadius_add_one G r
  constructor
  · intro hle
    have hdiff_le : (levelSpectrum G r \ {ρ}).ncard ≤ k - 1 := by omega
    obtain ⟨S, hsub_S, hfin_S, hcard_S⟩ :
        ∃ S : Set ℝ, levelSpectrum G r \ {ρ} ⊆ S ∧ S.Finite ∧ S.ncard = k - 1 ∧ ∀ y ∈ S, y < ρ := by
      let m := (k - 1) - (levelSpectrum G r \ {ρ}).ncard
      let T : Finset ℝ := (Finset.range m).image fun t : ℕ ↦ -((t : ℝ) + 1) -
        ∑ j : Fin (Fintype.card V), |levelEigenvalues G r j|
      refine ⟨(levelSpectrum G r \ {ρ}) ∪ (T : Set ℝ), Set.subset_union_left,
        hfin.sdiff.union T.finite_toSet, ?_, fun y hy ↦ ?_⟩
      · have hdisj : Disjoint (levelSpectrum G r \ {ρ}) (T : Set ℝ) :=
          Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
            rw [Finset.mem_coe, Finset.mem_image] at hy2
            obtain ⟨t, _, ht_eq⟩ := hy2
            have hy_le : |y| ≤ levelEnergy G r := by
              obtain ⟨i, hi⟩ := mem_levelSpectrum_iff_exists_levelEigenvalues.mp hy1.1
              rw [← hi]
              exact Finset.single_le_sum (f := fun j ↦ |levelEigenvalues G r j|)
                (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
            have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
            rw [levelEnergy_def] at hy_le
            linarith [neg_le_abs y]
        rw [Set.ncard_union_eq hdisj hfin.sdiff T.finite_toSet, Set.ncard_coe_finset,
          Finset.card_image_of_injective _ (fun (a b : ℕ) h ↦
            Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))), Finset.card_range]
        omega
      · rcases hy with hy | hy
        · have hle_ρ : |y| ≤ ρ := abs_le_levelSpectralRadius_of_mem_levelSpectrum hy.1
          exact lt_of_le_of_ne ((le_abs_self y).trans hle_ρ) hy.2
        · rw [Finset.mem_coe, Finset.mem_image] at hy
          obtain ⟨t, _, rfl⟩ := hy
          have hρ_pos := levelSpectralRadius_pos hG r
          have hsum_nn : 0 ≤ ∑ j : Fin (Fintype.card V), |levelEigenvalues G r j| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          linarith
    let _ : Fintype S := hfin_S.fintype
    have hcard_eq : Fintype.card S = k - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hcard_S.1
    let e : Fin (k - 1) ≃ S := (Fintype.equivFinOfCardEq hcard_eq).symm
    let α : Fin (k - 1) → ℝ := fun j ↦ (e j).1
    have hinj : Function.Injective α := Subtype.coe_injective.comp e.injective
    have hlt : ∀ j, α j < ρ := fun j ↦ hcard_S.2 (e j).1 (e j).2
    have hsub' : levelSpectrum G r \ {ρ} ⊆ Set.range α := fun y hy ↦
      ⟨e.symm ⟨y, hsub_S hy⟩, by simp [α]⟩
    exact ⟨α, hinj, hlt,
      (prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff hG r k α).mpr hsub'⟩
  · rintro ⟨α, _, hlt, hprod⟩
    have hsub := (prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff hG r k α).mp hprod
    change levelSpectrum G r \ {ρ} ⊆ Set.range α at hsub
    have hrange_le : (Set.range α).ncard ≤ k - 1 := by
      calc
        (Set.range α).ncard = (Finset.univ.image α : Set ℝ).ncard := by simp
        _ = (Finset.univ.image α).card := Set.ncard_coe_finset _
        _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
        _ = k - 1 := by simp
    have hle := (Set.ncard_le_ncard hsub (Set.finite_range α)).trans hrange_le
    omega

/-- For any nontrivial finite rooted tree `(G, r)` and `2 ≤ k`, `(levelSpectrum G r).ncard = k` iff
`k` is the smallest integer `≥ 2` admitting `k - 1` pairwise distinct reals strictly below
`levelSpectralRadius G r` that satisfy the rank-one product identity. -/
theorem ncard_levelSpectrum_eq_iff_minimal_prod_eq_vecMulVec [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k) :
    (levelSpectrum G r).ncard = k ↔
      (∃ α : Fin (k - 1) → ℝ, Function.Injective α ∧ (∀ j, α j < levelSpectralRadius G r) ∧
        (List.ofFn fun j : Fin (k - 1) ↦ levelMatrix G r - α j • (1 : Matrix V V ℝ)).prod =
          (∏ j : Fin (k - 1), (levelSpectralRadius G r - α j)) •
            Matrix.vecMulVec (levelPerronVec G r) (levelPerronVec G r)) ∧
      ∀ m : ℕ, 2 ≤ m → m < k →
        ¬ ∃ β : Fin (m - 1) → ℝ, Function.Injective β ∧ (∀ j, β j < levelSpectralRadius G r) ∧
          (List.ofFn fun j : Fin (m - 1) ↦ levelMatrix G r - β j • (1 : Matrix V V ℝ)).prod =
            (∏ j : Fin (m - 1), (levelSpectralRadius G r - β j)) •
              Matrix.vecMulVec (levelPerronVec G r) (levelPerronVec G r) := by
  have hnc_ge2 : 2 ≤ (levelSpectrum G r).ncard :=
    (two_le_ncard_levelSpectrum_sdiff_zero hG r).trans
      (Set.ncard_le_ncard Set.sdiff_subset (finite_levelSpectrum G r))
  constructor
  · intro heq
    refine ⟨(ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec hG r hk).mp heq.le,
      fun m hm hlt hex ↦ ?_⟩
    have hm_le := (ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec hG r hm).mpr hex
    omega
  · rintro ⟨hex, hmin⟩
    have hle := (ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec hG r hk).mpr hex
    by_contra hne
    exact hmin _ hnc_ge2 (lt_of_le_of_ne hle hne)
      ((ncard_levelSpectrum_le_iff_exists_prod_eq_vecMulVec hG r hnc_ge2).mp le_rfl)

/-- For any nontrivial finite rooted tree `(G, r)` and `2 ≤ k`, `(levelSpectrum G r).ncard = k` iff
there exist `k - 1` pairwise distinct eigenvalues `α : Fin (k - 1) → ℝ` in `levelSpectrum G r`
strictly below `levelSpectralRadius G r` satisfying the rank-one product identity, in which case
`levelSpectrum G r = insert (levelSpectralRadius G r) (Set.range α)`. -/
theorem ncard_levelSpectrum_eq_iff_exists_mem_prod_eq_vecMulVec [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k) :
    (levelSpectrum G r).ncard = k ↔
      ∃ α : Fin (k - 1) → ℝ, Function.Injective α ∧ (∀ j, α j ∈ levelSpectrum G r) ∧
        (∀ j, α j < levelSpectralRadius G r) ∧
        (List.ofFn fun j : Fin (k - 1) ↦ levelMatrix G r - α j • (1 : Matrix V V ℝ)).prod =
          (∏ j : Fin (k - 1), (levelSpectralRadius G r - α j)) •
            Matrix.vecMulVec (levelPerronVec G r) (levelPerronVec G r) ∧
        levelSpectrum G r = insert (levelSpectralRadius G r) (Set.range α) := by
  let ρ := levelSpectralRadius G r
  have hfin := finite_levelSpectrum G r
  have hρ_mem : ρ ∈ levelSpectrum G r := mem_levelSpectrum_iff_exists_levelEigenvalues.mpr
    ⟨⟨0, Fintype.card_pos⟩, (levelSpectralRadius_eq_levelEigenvalues_zero G r).symm⟩
  have hnc_diff : (levelSpectrum G r \ {ρ}).ncard + 1 = (levelSpectrum G r).ncard :=
    ncard_sdiff_levelSpectralRadius_add_one G r
  constructor
  · intro heq
    have hcard : (levelSpectrum G r \ {ρ}).ncard = k - 1 := by omega
    let _ : Fintype (levelSpectrum G r \ {ρ} : Set ℝ) := hfin.sdiff.fintype
    have hcard_eq : Fintype.card (levelSpectrum G r \ {ρ} : Set ℝ) = k - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hcard
    let e : Fin (k - 1) ≃ (levelSpectrum G r \ {ρ} : Set ℝ) :=
      (Fintype.equivFinOfCardEq hcard_eq).symm
    let α : Fin (k - 1) → ℝ := fun j ↦ (e j).1
    have hinj : Function.Injective α := Subtype.coe_injective.comp e.injective
    have hmem : ∀ j, α j ∈ levelSpectrum G r := fun j ↦ (e j).2.1
    have hlt : ∀ j, α j < ρ := fun j ↦
      lt_of_le_of_ne ((le_abs_self _).trans (abs_le_levelSpectralRadius_of_mem_levelSpectrum
        (e j).2.1)) (e j).2.2
    have hrange : Set.range α = levelSpectrum G r \ {ρ} := by
      ext y; constructor
      · rintro ⟨j, rfl⟩; exact (e j).2
      · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp [α]⟩
    refine ⟨α, hinj, hmem, hlt,
      (prod_list_ofFn_sub_smul_one_eq_vecMulVec_iff hG r k α).mpr hrange.ge, ?_⟩
    rw [hrange, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hρ_mem]
  · rintro ⟨α, hinj, _, hlt, _, hspec_eq⟩
    have hρ_notMem : ρ ∉ Set.range α := fun ⟨j, hj⟩ ↦ (hlt j).ne hj
    have hrange_card : (Set.range α).ncard = k - 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hspec_eq, Set.ncard_insert_of_notMem hρ_notMem (Set.finite_range α), hrange_card]
    omega

end ConcludingSpectralProperties

section JointBenchmark

/-- Vertex `3` (`v₄`) is a leaf of the nine-vertex tree `fig1Tree` (with unique neighbor `6`). -/
theorem isLeaf_fig1Tree_three : fig1Tree.IsLeaf 3 :=
  ⟨6, by decide, fun w hw ↦ by revert hw; fin_cases w <;> decide⟩

/-- Maximum vertex level `maxLevel fig1Tree 0 = 3` of `(fig1Tree, 0)`. -/
theorem maxLevel_fig1Tree_eq : maxLevel fig1Tree 0 = 3 := by
  refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) ?_
  · rw [vertexLevel_fig1Tree_eq]; fin_cases v <;> decide
  · have h3 : vertexLevel fig1Tree 0 3 = 3 := by rw [vertexLevel_fig1Tree_eq]; rfl
    exact h3 ▸ vertexLevel_le_maxLevel fig1Tree 0 3

/-- Joint intended-domain instantiation on `(fig1Tree, 0)` (`9` vertices, neither a rooted star nor
a rooted path), simultaneously exercising the spectral radius bounds, strict extremal inequalities,
eigenvalue localizations, zero multiplicity and sign counts, leaf-deletion interlacing, level
energy identity, and non-path energy upper bound. -/
theorem fig1Tree_joint_benchmark :
    fig1Tree.IsTree ∧ ¬ IsRootedStar fig1Tree 0 ∧ ¬ IsRootedPath fig1Tree 0 ∧
      2 / 9 * levelIndex fig1Tree 0 < levelSpectralRadius fig1Tree 0 ∧
      levelSpectralRadius fig1Tree 0 ≤
        Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (levelRowSum fig1Tree 0) ∧
      Real.sqrt ((∑ i : Fin 9, secondLevelRowSum fig1Tree 0 i ^ 2) /
          (∑ j : Fin 9, levelRowSum fig1Tree 0 j ^ 2)) ≤
        levelSpectralRadius fig1Tree 0 ∧
      Real.sqrt 8 < levelSpectralRadius fig1Tree 0 ∧
      levelSpectralRadius fig1Tree 0 <
        levelSpectralRadius (SimpleGraph.pathGraph 9) ⟨0, by decide⟩ ∧
      1 / 8 * Finset.univ.sup' ⟨(0 : Fin 9), Finset.mem_univ 0⟩ (fun i ↦
          levelIndex fig1Tree 0 - levelRowSum fig1Tree 0 i +
            Real.sqrt ((levelIndex fig1Tree 0 - levelRowSum fig1Tree 0 i) ^ 2 +
              8 * levelRowSum fig1Tree 0 i ^ 2)) ≤
        levelSpectralRadius fig1Tree 0 ∧
      levelEigenvalues fig1Tree 0 ⟨0, by decide⟩ ∈
        Set.Icc (Real.sqrt (sumSqLevelDiff fig1Tree 0 / 72))
          (Real.sqrt (8 / 9 * sumSqLevelDiff fig1Tree 0)) ∧
      levelEigenvalues fig1Tree 0 ⟨8, by decide⟩ ∈
        Set.Icc (-Real.sqrt (8 / 9 * sumSqLevelDiff fig1Tree 0))
          (-Real.sqrt (sumSqLevelDiff fig1Tree 0 / 72)) ∧
      levelMultiplicity fig1Tree 0 0 = 5 ∧
      (Finset.univ.filter fun i ↦ 0 < levelEigenvalues fig1Tree 0 i).card = 1 ∧
      (Finset.univ.filter fun i ↦ levelEigenvalues fig1Tree 0 i < 0).card = 3 ∧
      (∀ μ : ℝ, |(levelMultiplicity fig1Tree 0 μ : ℤ) -
          (levelMultiplicity (deleteLeaf fig1Tree 3)
            (deleteLeafRoot 0 isLeaf_fig1Tree_three) μ : ℤ)| ≤ 1) ∧
      (levelMultiplicity fig1Tree 0 0 : ℤ) -
          (levelMultiplicity (deleteLeaf fig1Tree 3)
            (deleteLeafRoot 0 isLeaf_fig1Tree_three) 0 : ℤ) ∈ ({0, 1} : Set ℤ) ∧
      levelEnergy fig1Tree 0 = 2 * levelSpectralRadius fig1Tree 0 ∧
      2 * Real.sqrt 8 < levelEnergy fig1Tree 0 ∧
      levelEnergy fig1Tree 0 < levelEnergy (SimpleGraph.pathGraph 9) ⟨0, by decide⟩ ∧
      levelEnergy fig1Tree 0 ≤ Real.sqrt (8 * sumSqLevelDiff fig1Tree 0) := by
  have htree := isTree_fig1Tree
  have hns := not_isRootedStar_fig1Tree
  have hnp := not_isRootedPath_fig1Tree
  have hli_lt : 2 / 9 * levelIndex fig1Tree 0 < levelSpectralRadius fig1Tree 0 := by
    have hle : 2 / 9 * levelIndex fig1Tree 0 ≤ levelSpectralRadius fig1Tree 0 := by
      simpa using two_div_card_mul_levelIndex_le_levelSpectralRadius fig1Tree 0
    have hne : 2 / 9 * levelIndex fig1Tree 0 ≠ levelSpectralRadius fig1Tree 0 := fun heq ↦ by
      have hcard : Fintype.card (Fin 9) ≤ 2 :=
        (two_div_card_mul_levelIndex_eq_levelSpectralRadius_iff htree 0).mp (by simpa using heq)
      simp at hcard
    exact lt_of_le_of_ne hle hne
  have hstar_lt : Real.sqrt 8 < levelSpectralRadius fig1Tree 0 := by
    have h := levelSpectralRadius_starGraph_lt_of_not_isRootedStar htree 0 hns
    rwa [levelSpectralRadius_starGraph, Fintype.card_fin, show (9 - 1 : ℕ) = 8 from rfl,
      Nat.cast_ofNat] at h
  have hstar_en_lt : 2 * Real.sqrt 8 < levelEnergy fig1Tree 0 := by
    have h := levelEnergy_starGraph_lt_of_not_isRootedStar htree 0 hns
    rwa [levelEnergy_starGraph, Fintype.card_fin, show (9 - 1 : ℕ) = 8 from rfl,
      Nat.cast_ofNat] at h
  have hquot : 1 / 8 * Finset.univ.sup' ⟨(0 : Fin 9), Finset.mem_univ 0⟩ (fun i ↦
        levelIndex fig1Tree 0 - levelRowSum fig1Tree 0 i +
          Real.sqrt ((levelIndex fig1Tree 0 - levelRowSum fig1Tree 0 i) ^ 2 +
            8 * levelRowSum fig1Tree 0 i ^ 2)) ≤
      levelSpectralRadius fig1Tree 0 := by
    have h := sup_quotientRoot_le_levelSpectralRadius fig1Tree 0
    norm_num [Fintype.card_fin] at h
    exact h
  have hc9 : (Fintype.card (Fin 9) : ℝ) = 9 := by simp
  have h72 : ((9 : ℝ) * ((9 : ℝ) - 1)) = 72 := by norm_num
  have h89 : (((9 : ℝ) - 1) / (9 : ℝ)) = 8 / 9 := by norm_num
  have hlup0 : levelEigenvalues fig1Tree 0 ⟨0, by decide⟩ ∈
      Set.Icc (Real.sqrt (sumSqLevelDiff fig1Tree 0 / 72))
        (Real.sqrt (8 / 9 * sumSqLevelDiff fig1Tree 0)) := by
    have h := levelEigenvalues_zero_mem_Icc (by decide : 2 < Fintype.card (Fin 9)) fig1Tree 0
    rwa [hc9, h72, h89] at h
  have hlup8 : levelEigenvalues fig1Tree 0 ⟨8, by decide⟩ ∈
      Set.Icc (-Real.sqrt (8 / 9 * sumSqLevelDiff fig1Tree 0))
        (-Real.sqrt (sumSqLevelDiff fig1Tree 0 / 72)) := by
    have h := levelEigenvalues_last_mem_Icc (by decide : 2 < Fintype.card (Fin 9)) fig1Tree 0
    have hidx : (⟨Fintype.card (Fin 9) - 1, by decide⟩ : Fin (Fintype.card (Fin 9))) =
        ⟨8, by decide⟩ := rfl
    rwa [hidx, hc9, h72, h89] at h
  have hcast_ρ : ∀ (k : ℕ) (hk : k = 9) (h0 : 0 < k),
      levelSpectralRadius (SimpleGraph.pathGraph k) ⟨0, h0⟩ =
        levelSpectralRadius (SimpleGraph.pathGraph 9) ⟨0, by decide⟩ :=
    fun _ hk _ ↦ by subst hk; rfl
  have hcast_E : ∀ (k : ℕ) (hk : k = 9) (h0 : 0 < k),
      levelEnergy (SimpleGraph.pathGraph k) ⟨0, h0⟩ =
        levelEnergy (SimpleGraph.pathGraph 9) ⟨0, by decide⟩ :=
    fun _ hk _ ↦ by subst hk; rfl
  have hm0 : levelMultiplicity fig1Tree 0 0 = 5 := by
    rw [levelMultiplicity_zero_eq htree 0 (by decide), Fintype.card_fin, maxLevel_fig1Tree_eq]
  have hneg : (Finset.univ.filter fun i ↦ levelEigenvalues fig1Tree 0 i < 0).card = 3 := by
    rw [card_neg_levelEigenvalues_eq_maxLevel htree 0 (by decide), maxLevel_fig1Tree_eq]
  have hen_ub : levelEnergy fig1Tree 0 ≤ Real.sqrt (8 * sumSqLevelDiff fig1Tree 0) := by
    have h := levelEnergy_le_sqrt_card_sub_one_mul_sumSqLevelDiff_of_not_isRootedPath htree 0 hnp
    rwa [Fintype.card_fin, show ((9 - 1 : ℕ) : ℝ) = 8 by norm_num] at h
  refine ⟨htree, hns, hnp, hli_lt, levelSpectralRadius_le_sup_levelRowSum fig1Tree 0,
    sqrt_sum_sq_secondLevelRowSum_div_le_levelSpectralRadius fig1Tree 0, hstar_lt,
    (levelSpectralRadius_lt_pathGraph_of_not_isRootedPath htree 0 hnp).trans_eq
      (hcast_ρ _ (Fintype.card_fin 9) _),
    hquot, hlup0, hlup8, hm0, card_pos_levelEigenvalues_eq_one htree 0 (by decide), hneg,
    abs_levelMultiplicity_sub_deleteLeaf_le_one htree 0 isLeaf_fig1Tree_three,
    levelMultiplicity_zero_sub_deleteLeaf_mem htree 0 (by decide) isLeaf_fig1Tree_three,
    levelEnergy_eq_two_mul_levelSpectralRadius htree 0, hstar_en_lt,
    (levelEnergy_lt_pathGraph_of_not_isRootedPath htree 0 hnp).trans_eq
      (hcast_E _ (Fintype.card_fin 9) _),
    hen_ub⟩

end JointBenchmark

end Papers.arxiv_2309_11194
