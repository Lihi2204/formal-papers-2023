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

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2309_11194.Defs
public import Papers.arxiv_2309_11194.PathDistanceSpectrum

import PaperLib.Combinatorics.Caterpillar.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_11194.SpectralRadiusBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Level Eigenvalue Multiplicities, Level Energy, and Extremal Spectral Bounds

Formalizes Subsection 2.2 of Audace A. V. Dossou-Olory, *"The level matrix of a tree and its
spectrum"* (`arXiv:2309.11194v1`), under standard Lean axioms:

1. **Zero multiplicity and star characterizations**: Cauchy-interlacing bound
   `levelMultiplicity G r 0 ≤ |V| - 1 - maxLevel G r`, equality for rooted paths, central stars,
   and non-central stars `R_n`, and `levelMultiplicity G r 0 = |V| - 2 ↔ IsRootedStar G r`.
2. **Leaf deletion and exact zero multiplicity**: `(deleteLeaf G v, deleteLeafRoot r hv)`
   (including `v = r`), `|mul_T(μ) - mul_{T - v}(μ)| ≤ 1`,
   `rank (levelMatrix G r) ≤ maxLevel G r + 1`, exact zero multiplicity `|V| - 1 - maxLevel G r`,
   eigenvalue sign counts (`1` positive, `maxLevel G r` negative), and
   `mul_T(0) - mul_{T - v}(0) ∈ {0, 1}`.
3. **Level energy and upper bounds**: Lupas bounds for `∏_i (X - |λ_i|)`,
   `levelEnergy G r = 2 * levelSpectralRadius G r`, extremal minimization by `starGraph r` and
   maximization by `pathGraph |V|`, Frobenius bound `√(|V| * sumSqLevelDiff G r)`, and non-path
   refinement `√((|V| - 1) * sumSqLevelDiff G r)`.

## Main declarations

- **Zero multiplicity & star polynomials**: `levelMultiplicity_zero_le`,
  `card_pos_levelEigenvalues_eq_one_of_levelMultiplicity_zero_eq`,
  `IsRootedPath.levelMultiplicity_zero_eq`, `charpoly_levelMatrix_of_levelBlocks`,
  `charpoly_levelMatrix_of_isRootedStar`, `IsRootedStar.levelMultiplicity_zero_eq`,
  `IsNonCentralRootedStar`, `charpoly_levelMatrix_of_isNonCentralRootedStar`,
  `IsNonCentralRootedStar.levelMultiplicity_zero_eq`,
  `levelMultiplicity_zero_eq_card_sub_two_iff_isRootedStar`,
  `rootMultiplicity_zero_charpoly_eq_card_sub_two_iff`.
- **Leaf deletion & exact eigenvalue sign counts**: `deleteLeaf`, `deleteLeafRoot`,
  `isTree_deleteLeaf`, `levelMatrix_deleteLeaf_eq_submatrix`,
  `abs_levelMultiplicity_sub_deleteLeaf_le_one`, `rank_levelMatrix_le`, `levelMultiplicity_zero_eq`,
  `card_pos_levelEigenvalues_eq_one`, `card_neg_levelEigenvalues_eq_maxLevel`,
  `levelMultiplicity_zero_sub_deleteLeaf_mem`.
- **Level energy & extremal bounds**: `lupas_abs_levelEigenvalues_bounds`,
  `levelEnergy_eq_two_mul_levelSpectralRadius`, `levelEnergy_starGraph`,
  `levelEnergy_starGraph_lt_of_not_isRootedStar`, `levelEnergy_starGraph_le`,
  `levelEnergy_eq_two_mul_sqrt_card_sub_one_iff_isRootedStar`,
  `levelEnergy_lt_pathGraph_of_not_isRootedPath`, `levelEnergy_le_pathGraph`,
  `levelEnergy_eq_pathGraph_iff_isRootedPath`, `levelEnergy_le_sqrt_card_mul_sumSqLevelDiff`,
  `det_levelMatrix_eq_zero_iff_not_isRootedPath`,
  `levelEnergy_le_sqrt_card_sub_one_mul_sumSqLevelDiff_of_not_isRootedPath`.

## Source correspondence

Corresponds to `arXiv:2309.11194v1` (`main.tex`, Subsect. 2.2,
lines 544–700):
- Lupas remark for `∏_i (x - |λ_i|)` (lines 546–548): `lupas_abs_levelEigenvalues_bounds`.
- Theorem 10 (`\label{Thm:Mult0}`, 555–576): `levelMultiplicity_zero_le`,
  `card_pos_levelEigenvalues_eq_one_of_levelMultiplicity_zero_eq`,
  `IsRootedPath.levelMultiplicity_zero_eq`, `charpoly_levelMatrix_of_isRootedStar`,
  `IsRootedStar.levelMultiplicity_zero_eq`, `IsNonCentralRootedStar`,
  `charpoly_levelMatrix_of_isNonCentralRootedStar`,
  `IsNonCentralRootedStar.levelMultiplicity_zero_eq`, `levelMultiplicity_zero_eq_of_eq_starGraph`.
- Theorem 11 (`\label{Thm:charcONE}`, 582–595):
  `levelMultiplicity_zero_eq_card_sub_two_iff_isRootedStar`,
  `rootMultiplicity_zero_charpoly_eq_card_sub_two_iff`,
  `forall_isRootedStar_of_rootMultiplicity_zero_charpoly_eq`.
- Theorem 12 (`\label{Thm:DiffMult}`, 598–622): `deleteLeaf`, `deleteLeafRoot`,
  `isTree_deleteLeaf`, `levelMatrix_deleteLeaf_eq_submatrix`,
  `abs_levelMultiplicity_sub_deleteLeaf_le_one`.
- Theorem 13 (`\label{Thm:zeroMult}`, 628–646): `rank_levelMatrix_le`, `levelMultiplicity_zero_eq`,
  `card_pos_levelEigenvalues_eq_one`, `card_neg_levelEigenvalues_eq_maxLevel`,
  `levelMultiplicity_zero_sub_deleteLeaf_mem`.
- Corollary 2 (`\label{Coro:EnergySpectr}`, 650–652) & Theorem 14 (655–663):
  `levelEnergy_eq_two_mul_levelSpectralRadius`, `levelEnergy_starGraph`, `levelEnergy_le_pathGraph`,
  `levelEnergy_lt_pathGraph_of_not_isRootedPath`, `levelEnergy_eq_pathGraph_iff_isRootedPath`.
- Display (3) (`\label{Eq:better}`, 667–669) & Theorem 15 (`\label{Tm:BetterThan6}`, 672–700):
  `levelEnergy_le_sqrt_card_mul_sumSqLevelDiff`, `levelEnergy_le_sqrt_two_mul_card_mul_sum_lt`,
  `det_levelMatrix_eq_zero_iff_not_isRootedPath`,
  `levelEnergy_le_sqrt_card_sub_one_mul_sumSqLevelDiff_of_not_isRootedPath`,
  `levelEnergy_le_sqrt_two_mul_card_sub_one_mul_sum_lt_of_not_isRootedPath`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2309_11194

/-! ### 1. Geodesic-Path Interlacing, Star Spectra, and Zero-Multiplicity Bounds -/

section ZeroMultiplicityAndStars

variable {V : Type*}

private lemma isHermitian_eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (heq : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst heq; rfl

private noncomputable def geodesicPathEmb {G : SimpleGraph V} (hG : G.IsTree) (r w : V) :
    Fin (vertexLevel G r w + 1) ↪ V where
  toFun k := (hG.uniquePath r w).getVert k.val
  inj' i j hij := by
    have hlen : (hG.uniquePath r w).length = vertexLevel G r w := hG.uniquePath_length_eq_dist r w
    change (hG.uniquePath r w).getVert i.val = (hG.uniquePath r w).getVert j.val at hij
    rw [(hG.uniquePath r w).getVert_eq_support_getElem (by have := i.isLt; omega),
      (hG.uniquePath r w).getVert_eq_support_getElem (by have := j.isLt; omega)] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (hG.uniquePath_isPath r w).support_nodup).mp hij)

private lemma vertexLevel_geodesicPathEmb {G : SimpleGraph V} (hG : G.IsTree) (r w : V)
    (k : Fin (vertexLevel G r w + 1)) : vertexLevel G r (geodesicPathEmb hG r w k) = k.val := by
  have hlen : (hG.uniquePath r w).length = vertexLevel G r w := hG.uniquePath_length_eq_dist r w
  have hk : k.val ≤ (hG.uniquePath r w).length := by have := k.isLt; omega
  rw [vertexLevel_def]; change G.dist r ((hG.uniquePath r w).getVert k.val) = k.val
  rw [hG.dist_eq_length_of_isPath ((hG.uniquePath_isPath r w).take k.val),
    SimpleGraph.Walk.take_length, min_eq_left hk]

/-- In any finite rooted tree `(G, r)`, `maxLevel G r + 1 ≤ Fintype.card V`. -/
theorem maxLevel_add_one_le_card [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    maxLevel G r + 1 ≤ Fintype.card V := by
  have : Nonempty V := ⟨r⟩; obtain ⟨w, hw⟩ := exists_vertexLevel_eq_maxLevel G r
  have hle := Fintype.card_le_of_embedding (geodesicPathEmb hG r w)
  rwa [Fintype.card_fin, hw] at hle

/-- In any nontrivial finite rooted tree `(G, r)`, the smallest `maxLevel G r` level eigenvalues
(indices `|V| - maxLevel G r ≤ i.val`) are strictly negative. -/
theorem levelEigenvalues_neg_of_card_sub_maxLevel_le [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) {i : Fin (Fintype.card V)}
    (hi : Fintype.card V - maxLevel G r ≤ i.val) : levelEigenvalues G r i < 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_vertexLevel_eq_maxLevel G r
  let d := maxLevel G r
  have hd_pos := maxLevel_pos hG r; have hd_le := maxLevel_add_one_le_card hG r
  let f : Fin (d + 1) ↪ V :=
    (finCongr (by rw [hw])).toEmbedding.trans (geodesicPathEmb hG r w)
  have hsub_eq : (levelMatrix G r).submatrix f f =
      (SimpleGraph.pathGraph (d + 1)).distanceMatrix ℝ := by
    ext a b; simp [f, levelMatrix_apply, vertexLevel_geodesicPathEmb]
  let hA := isHermitian_levelMatrix G r; let hB := hA.submatrix f
  let jVal : ℕ := i.val - (Fintype.card V - (d + 1))
  let j : Fin (Fintype.card (Fin (d + 1))) := ⟨jVal, by simpa using (by omega : jVal < d + 1)⟩
  have hcast_idx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      (j.addNat (Fintype.card V - Fintype.card (Fin (d + 1)))) = i := by ext; simp [j, jVal]; omega
  have hinter : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ j :=
    hcast_idx ▸ hA.eigenvalues₀_le_eigenvalues₀_submatrix f j
  have hB_eq := isHermitian_eigenvalues₀_congr hB
    ((SimpleGraph.pathGraph (d + 1)).isHermitian_distanceMatrix ℝ) hsub_eq
  have hpath_neg := distanceMatrix_pathGraph_eigenvalues₀_neg (m := d + 1) j
    (by simpa [j] using (by omega : 1 ≤ jVal))
  rw [levelEigenvalues_def]; exact hinter.trans_lt (by simpa [hB_eq] using hpath_neg)

/-- Upper bound on the zero multiplicity of `levelMatrix G r` for a nontrivial finite rooted tree:
`levelMultiplicity G r 0 ≤ Fintype.card V - 1 - maxLevel G r`. -/
theorem levelMultiplicity_zero_le [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : levelMultiplicity G r 0 ≤ Fintype.card V - 1 - maxLevel G r := by
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ levelEigenvalues G r i = 0
  have hsub : ∀ i ∈ S, 1 ≤ i.val ∧ i.val < Fintype.card V - maxLevel G r := fun i hi ↦ by
    have h0 : levelEigenvalues G r i = 0 := (Finset.mem_filter.mp hi).2
    have hpos : 0 < levelEigenvalues G r ⟨0, Fintype.card_pos⟩ :=
      levelSpectralRadius_eq_levelEigenvalues_zero G r ▸ levelSpectralRadius_pos hG r
    have hi0 : i.val ≠ 0 := fun hval ↦ by
      have : i = ⟨0, Fintype.card_pos⟩ := Fin.ext hval; subst this; exact lt_irrefl 0 (h0 ▸ hpos)
    have hilt : i.val < Fintype.card V - maxLevel G r := by
      by_contra hge; linarith [levelEigenvalues_neg_of_card_sub_maxLevel_le hG r (not_lt.mp hge)]
    exact ⟨Nat.pos_of_ne_zero hi0, hilt⟩
  have hcard : S.card ≤ (Finset.Ico 1 (Fintype.card V - maxLevel G r)).card := by
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    exact Finset.card_le_card fun k hk ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Ico.mpr (hsub i hi)
  rw [levelMultiplicity_def]; change S.card ≤ _; rw [Nat.card_Ico] at hcard; omega

/-- If `levelMultiplicity G r 0` attains `Fintype.card V - 1 - maxLevel G r`, then `levelMatrix G r`
has exactly one strictly positive eigenvalue. -/
theorem card_pos_levelEigenvalues_eq_one_of_levelMultiplicity_zero_eq [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (heq : levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r) :
    (Finset.univ.filter fun i ↦ 0 < levelEigenvalues G r i).card = 1 := by
  have hd_le := maxLevel_add_one_le_card hG r
  let S0 := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ levelEigenvalues G r i = 0
  let Sneg := Finset.univ.filter fun i : Fin (Fintype.card V) ↦
    Fintype.card V - maxLevel G r ≤ i.val
  let Spos := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < levelEigenvalues G r i
  have hSneg_card : Sneg.card = maxLevel G r := by
    have himg : Sneg.image Fin.val =
        Finset.Ico (Fintype.card V - maxLevel G r) (Fintype.card V) := by
      ext k; simp only [Sneg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨k, h2⟩, h1, rfl⟩⟩
    rw [← Finset.card_image_of_injective Sneg Fin.val_injective, himg, Nat.card_Ico]; omega
  have hS0_card : S0.card = Fintype.card V - 1 - maxLevel G r := levelMultiplicity_def G r 0 ▸ heq
  have hdisj : Disjoint Spos (S0 ∪ Sneg) ∧ Disjoint S0 Sneg :=
    ⟨Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_left.mpr fun _ hp h0 ↦
        (Finset.mem_filter.mp hp).2.ne' (Finset.mem_filter.mp h0).2,
       Finset.disjoint_left.mpr fun _ hp hn' ↦ not_lt.mpr
        (levelEigenvalues_neg_of_card_sub_maxLevel_le hG r (Finset.mem_filter.mp hn').2).le
        (Finset.mem_filter.mp hp).2⟩,
     Finset.disjoint_left.mpr fun _ h0 hn' ↦ by
      linarith [levelEigenvalues_neg_of_card_sub_maxLevel_le hG r (Finset.mem_filter.mp hn').2,
        (Finset.mem_filter.mp h0).2]⟩
  have hunion_le := Finset.card_le_univ (Spos ∪ (S0 ∪ Sneg))
  rw [Finset.card_union_of_disjoint hdisj.1, Finset.card_union_of_disjoint hdisj.2] at hunion_le
  simp only [Fintype.card_fin] at hunion_le
  have hpos_ge : 1 ≤ Spos.card := Finset.card_pos.mpr ⟨⟨0, Fintype.card_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      levelSpectralRadius_eq_levelEigenvalues_zero G r ▸ levelSpectralRadius_pos hG r⟩⟩
  change Spos.card = 1; omega

/-- Every nontrivial finite rooted path has zero multiplicity `0 = |V| - 1 - maxLevel G r`. -/
theorem IsRootedPath.levelMultiplicity_zero_eq [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    {r : V} (h : IsRootedPath G r) : levelMultiplicity G r 0 = 0 := by
  have hle := levelMultiplicity_zero_le h.isTree r; rw [h.maxLevel_eq] at hle; omega

/-- For a nontrivial finite rooted path `(G, r)`, `levelMultiplicity G r 0` attains
`Fintype.card V - 1 - maxLevel G r`. -/
theorem IsRootedPath.levelMultiplicity_zero_eq_card_sub_one_sub_maxLevel [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {r : V} (h : IsRootedPath G r) :
    levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r := by
  rw [h.levelMultiplicity_zero_eq, h.maxLevel_eq]; omega

/-- Characteristic polynomial of `levelMatrix G r` partitioned into blocks of vertices at constant
levels `0, …, k - 1`, factoring via the equitable quotient matrix. -/
theorem charpoly_levelMatrix_of_levelBlocks [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (r : V) {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    (e : (Σ i : Fin k, Fin (p i)) ≃ V) (hlvl : ∀ u, vertexLevel G r (e u) = u.1.val) :
    (levelMatrix G r).charpoly =
      (Matrix.shiftedBlockEquitableQuotient p 0 0
          (Matrix.of fun i j : Fin k ↦ |(i.val : ℝ) - (j.val : ℝ)|)).charpoly *
        Polynomial.X ^ (∑ i : Fin k, (p i - 1)) := by
  let b : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ |(i.val : ℝ) - (j.val : ℝ)|
  have hre : (levelMatrix G r).reindex e.symm e.symm =
      Matrix.shiftedBlockEquitableMatrix p 0 0 b := by
    ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      levelMatrix_apply, hlvl, Matrix.shiftedBlockEquitableMatrix_apply, Pi.zero_apply, b,
      Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hu1 : u.1 = v.1 <;> simp [huv, hu1]
  rw [← Matrix.charpoly_reindex e.symm (levelMatrix G r), hre,
    Matrix.charpoly_shiftedBlockEquitableMatrix p hp 0 0 b]
  congr 1; simp only [Pi.zero_apply, sub_self, map_zero, sub_zero, Finset.prod_pow_eq_pow_sum]

private lemma rootMultiplicity_zero_X_pow_mul (k : ℕ) {q : ℝ[X]} (hq0 : q.eval 0 ≠ 0) :
    (Polynomial.X ^ k * q).rootMultiplicity 0 = k := by
  have hq_ne : q ≠ 0 := fun hq ↦ hq0 (by simp [hq])
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hq_ne),
    Polynomial.rootMultiplicity_eq_zero (show ¬ q.IsRoot 0 from hq0), add_zero,
    ← sub_zero (Polynomial.X : ℝ[X]), ← map_zero (Polynomial.C : ℝ →+* ℝ[X]),
    Polynomial.rootMultiplicity_X_sub_C_pow]

/-- Characteristic polynomial of the level matrix of a nontrivial central rooted star. -/
theorem charpoly_levelMatrix_of_isRootedStar [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} {r : V} (h : IsRootedStar G r) :
    (levelMatrix G r).charpoly = Polynomial.X ^ (Fintype.card V - 2) *
      (Polynomial.X ^ 2 - Polynomial.C ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let p : Fin 2 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => Fintype.card V - 1
  have hp : ∀ i : Fin 2, 1 ≤ p i := fun i ↦ by fin_cases i <;> dsimp [p] <;> omega
  let eC : {v : V // v ≠ r} ≃ Fin (Fintype.card V - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq])
  let e : (Σ i : Fin 2, Fin (p i)) ≃ V :=
    { toFun := fun | ⟨⟨0, _⟩, _⟩ => r | ⟨⟨1, _⟩, j⟩ => (eC.symm j).1
      invFun := fun v ↦ if hv : v = r then ⟨⟨0, by decide⟩, ⟨0, by dsimp [p]; omega⟩⟩
        else ⟨⟨1, by decide⟩, eC ⟨v, hv⟩⟩
      left_inv := fun ⟨i, j⟩ ↦ by
        fin_cases i
        · have hj : j = ⟨0, by dsimp [p]; omega⟩ :=
            Fin.ext (by have := j.isLt; dsimp [p] at *; omega)
          subst hj; simp
        · simp [(eC.symm j).2]
      right_inv := fun v ↦ by by_cases hv : v = r <;> simp [hv] }
  have hlvl : ∀ u : Σ i : Fin 2, Fin (p i), vertexLevel G r (e u) = u.1.val := fun ⟨i, j⟩ ↦ by
    fin_cases i
    · change vertexLevel G r r = 0; simp
    · exact (isRootedStar_iff_forall_ne_vertexLevel_eq_one h.isTree r).mp h _ (eC.symm j).2
  rw [charpoly_levelMatrix_of_levelBlocks r p hp e hlvl]
  let Q := Matrix.shiftedBlockEquitableQuotient p 0 0
    (Matrix.of fun i j : Fin 2 ↦ |(i.val : ℝ) - (j.val : ℝ)|)
  have hQ : Q = Matrix.of ![![0, ((Fintype.card V - 1 : ℕ) : ℝ)], ![1, 0]] := by
    ext i j
    simp only [Q, Matrix.shiftedBlockEquitableQuotient_apply, Pi.zero_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num [p]
  have hQ_cp : Q.charpoly = Polynomial.X ^ 2 - Polynomial.C ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [hQ, Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub, one_ne_zero,
      ↓reduceIte, zero_ne_one, neg_mul, mul_neg, neg_neg, map_zero, map_one]; ring
  rw [hQ_cp, show ∑ i : Fin 2, (p i - 1) = Fintype.card V - 2 from by
    rw [Fin.sum_univ_two]; dsimp [p]; omega, mul_comm]

/-- For a nontrivial central rooted star `(G, r)`, `levelMultiplicity G r 0 = |V| - 2`. -/
theorem IsRootedStar.levelMultiplicity_zero_eq [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {r : V} (h : IsRootedStar G r) :
    levelMultiplicity G r 0 = Fintype.card V - 2 := by
  classical
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [levelMultiplicity_eq_rootMultiplicity_charpoly, charpoly_levelMatrix_of_isRootedStar h]
  exact rootMultiplicity_zero_X_pow_mul _ (by simp [Nat.cast_eq_zero]; omega)

/-- For a nontrivial central rooted star `(G, r)`, `levelMultiplicity G r 0` attains
`Fintype.card V - 1 - maxLevel G r`. -/
theorem IsRootedStar.levelMultiplicity_zero_eq_card_sub_one_sub_maxLevel [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {r : V} (h : IsRootedStar G r) :
    levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r := by
  rw [h.levelMultiplicity_zero_eq, h.maxLevel_eq_one]; omega

/-- The nonzero eigenvalues of a nontrivial central rooted star `(G, r)` are
`{√(|V| - 1), -√(|V| - 1)}`. -/
theorem IsRootedStar.levelSpectrum_sdiff_zero [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {r : V} (h : IsRootedStar G r) :
    levelSpectrum G r \ {0} =
      {Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ), -Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ)} := by
  classical
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let c : ℝ := Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hcp : (levelMatrix G r).charpoly = Polynomial.X ^ (Fintype.card V - 2) *
      ((Polynomial.X - Polynomial.C c) * (Polynomial.X + Polynomial.C c)) := by
    rw [charpoly_levelMatrix_of_isRootedStar h]; congr 1
    rw [← Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V - 1)), map_pow]; ring
  ext μ; simp only [Set.mem_sdiff, Set.mem_singleton_iff, levelSpectrum_def,
    Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, mul_eq_zero, Set.mem_insert_iff]
  constructor
  · rintro ⟨(hpow | (hpos | hneg)), hne0⟩
    · by_cases hc2 : Fintype.card V - 2 = 0
      · simp [hc2] at hpow
      · exact absurd ((pow_eq_zero_iff hc2).mp hpow) hne0
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl (sub_self c)), hc_pos.ne'⟩
    · exact ⟨Or.inr (Or.inr (neg_add_cancel c)), neg_ne_zero.mpr hc_pos.ne'⟩

/-- For `2 < Fintype.card V`, the full level spectrum of a central rooted star `(G, r)` is
`{√(|V| - 1), 0, -√(|V| - 1)}`. -/
theorem IsRootedStar.levelSpectrum_eq_of_two_lt_card [Fintype V] {G : SimpleGraph V} {r : V}
    (h : IsRootedStar G r) (hn : 2 < Fintype.card V) :
    levelSpectrum G r =
      {Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ), 0,
        -Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ)} := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h0_mem : (0 : ℝ) ∈ levelSpectrum G r := by
    rw [mem_levelSpectrum_iff_exists_levelEigenvalues]
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun i ↦
      levelEigenvalues G r i = 0).card by
      rw [← levelMultiplicity_def, h.levelMultiplicity_zero_eq]; omega)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hs := h.levelSpectrum_sdiff_zero; ext μ; by_cases hμ0 : μ = 0
  · subst hμ0; simp [h0_mem]
  · have hiff := congrArg (fun s : Set ℝ ↦ μ ∈ s) hs
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hμ0, not_false_eq_true, and_true,
      Set.mem_insert_iff] at hiff
    rw [hiff]; simp [hμ0]

/-- A rooted graph `(G, r)` is a *non-central rooted star* if `G = SimpleGraph.starGraph c` for
some vertex `c ≠ r`. -/
def IsNonCentralRootedStar (G : SimpleGraph V) (r : V) : Prop :=
  ∃ c : V, c ≠ r ∧ G = SimpleGraph.starGraph c

/-- Definitional expansion of `IsNonCentralRootedStar`. -/
theorem isNonCentralRootedStar_def (G : SimpleGraph V) (r : V) :
    IsNonCentralRootedStar G r ↔ ∃ c : V, c ≠ r ∧ G = SimpleGraph.starGraph c := Iff.rfl

/-- Every non-central rooted star is a tree. -/
theorem IsNonCentralRootedStar.isTree {G : SimpleGraph V} {r : V}
    (h : IsNonCentralRootedStar G r) : G.IsTree := by
  obtain ⟨c, -, rfl⟩ := h; exact SimpleGraph.isTree_starGraph c

private lemma vertexLevel_starGraph_center {c r : V} (hcr : c ≠ r) :
    vertexLevel (SimpleGraph.starGraph c) r c = 1 := by
  rw [vertexLevel_def, SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
  exact ⟨hcr.symm, Or.inr rfl⟩

private lemma vertexLevel_starGraph_leaf {c r v : V} (hcr : c ≠ r) (hvr : v ≠ r) (hvc : v ≠ c) :
    vertexLevel (SimpleGraph.starGraph c) r v = 2 := by
  have htree := SimpleGraph.isTree_starGraph c
  have hnot1 : (SimpleGraph.starGraph c).dist r v ≠ 1 := by
    rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
    rintro ⟨_, h1 | h2⟩ <;> [exact hcr h1.symm; exact hvc h2]
  have hpos := vertexLevel_pos_of_ne htree hvr
  have htri := htree.connected.dist_triangle (u := r) (v := c) (w := v)
  have hrc : (SimpleGraph.starGraph c).dist r c = 1 := by
    rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]; exact ⟨hcr.symm, Or.inr rfl⟩
  have hcv : (SimpleGraph.starGraph c).dist c v = 1 := by
    rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]; exact ⟨hvc.symm, Or.inl rfl⟩
  rw [vertexLevel_def] at hpos ⊢; omega

/-- On at least `3` vertices, every non-central rooted star has `maxLevel G r = 2`. -/
theorem IsNonCentralRootedStar.maxLevel_eq_two [Fintype V] {G : SimpleGraph V} {r : V}
    (h : IsNonCentralRootedStar G r) (hn : 3 ≤ Fintype.card V) : maxLevel G r = 2 := by
  classical
  obtain ⟨c, hcr, rfl⟩ := h
  have hcard : 0 < ((Finset.univ.erase r).erase c).card := by
    have := Finset.card_erase_of_mem (Finset.mem_univ r)
    have := Finset.pred_card_le_card_erase (s := Finset.univ.erase r) (a := c)
    rw [Finset.card_univ] at *; omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard
  refine le_antisymm (Finset.sup_le fun v _ ↦ ?_) ?_
  · by_cases hvr : v = r
    · subst hvr; simp
    · by_cases hvc : v = c
      · subst hvc; rw [vertexLevel_starGraph_center hcr]; decide
      · rw [vertexLevel_starGraph_leaf hcr hvr hvc]
  · rw [← vertexLevel_starGraph_leaf hcr (Finset.mem_erase.mp (Finset.mem_erase.mp hv₀).2).1
      (Finset.mem_erase.mp hv₀).1]
    exact vertexLevel_le_maxLevel _ r v₀

/-- Characteristic polynomial of the level matrix of a non-central rooted star on `≥ 3` vertices.
-/
theorem charpoly_levelMatrix_of_isNonCentralRootedStar [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} (h : IsNonCentralRootedStar G r) (hn : 3 ≤ Fintype.card V) :
    (levelMatrix G r).charpoly = Polynomial.X ^ (Fintype.card V - 3) *
      (Polynomial.X ^ 3 + Polynomial.C (-5 * (Fintype.card V : ℝ) + 9) * Polynomial.X +
        Polynomial.C (-4 * (Fintype.card V : ℝ) + 8)) := by
  obtain ⟨c, hcr, rfl⟩ := h
  let p : Fin 3 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => Fintype.card V - 2
  have hp : ∀ i : Fin 3, 1 ≤ p i := fun i ↦ by fin_cases i <;> dsimp [p] <;> omega
  let S2 : Finset V := Finset.univ \ {r, c}
  let e2 : S2 ≃ Fin (Fintype.card V - 2) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_pair hcr.symm])
  have hne2 : ∀ j : Fin (Fintype.card V - 2), (e2.symm j).1 ≠ r ∧ (e2.symm j).1 ≠ c := fun j ↦ by
    simpa only [S2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] using (e2.symm j).2
  let e : (Σ i : Fin 3, Fin (p i)) ≃ V :=
    { toFun := fun | ⟨⟨0, _⟩, _⟩ => r | ⟨⟨1, _⟩, _⟩ => c | ⟨⟨2, _⟩, j⟩ => (e2.symm j).1
      invFun := fun v ↦
        if hv : v = r then ⟨⟨0, by decide⟩, ⟨0, by dsimp [p]; omega⟩⟩
        else if hvc : v = c then ⟨⟨1, by decide⟩, ⟨0, by dsimp [p]; omega⟩⟩
        else ⟨⟨2, by decide⟩, e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hv, hvc]⟩⟩⟩
      left_inv := fun ⟨i, j⟩ ↦ by
        fin_cases i <;> try exact (by
          have hj : j = ⟨0, by dsimp [p]; omega⟩ :=
            Fin.ext (by have := j.isLt; dsimp [p] at *; omega)
          subst hj; simp [hcr])
        · simp [(hne2 j).1, (hne2 j).2]
      right_inv := fun v ↦ by
        by_cases hv : v = r
        · simp [hv]
        · by_cases hvc : v = c <;> simp [hv, hvc, hcr] }
  have hlvl : ∀ u : Σ i : Fin 3, Fin (p i),
      vertexLevel (SimpleGraph.starGraph c) r (e u) = u.1.val := fun ⟨i, j⟩ ↦ by
    fin_cases i
    · change vertexLevel (SimpleGraph.starGraph c) r r = 0; simp
    · exact vertexLevel_starGraph_center hcr
    · exact vertexLevel_starGraph_leaf hcr (hne2 j).1 (hne2 j).2
  rw [charpoly_levelMatrix_of_levelBlocks r p hp e hlvl]
  let Q := Matrix.shiftedBlockEquitableQuotient p 0 0
    (Matrix.of fun i j : Fin 3 ↦ |(i.val : ℝ) - (j.val : ℝ)|)
  have hn_cast : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ Fintype.card V), Nat.cast_ofNat]
  have hQ_eq : Q = Matrix.of ![![0, 1, 2 * ((Fintype.card V : ℝ) - 2)],
      ![1, 0, (Fintype.card V : ℝ) - 2], ![2, 1, 0]] := by
    ext i j
    simp only [Q, Matrix.shiftedBlockEquitableQuotient_apply, Pi.zero_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num [p, hn_cast]; ring
  have hQ_cp : Q.charpoly = Polynomial.X ^ 3 +
      Polynomial.C (-5 * (Fintype.card V : ℝ) + 9) * Polynomial.X +
      Polynomial.C (-4 * (Fintype.card V : ℝ) + 8) := by
    rw [hQ_eq, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.reduceEq, ↓reduceIte,
      sub_zero, zero_sub, map_add, map_mul, map_neg, map_ofNat, map_zero, map_one]
    have hC : Polynomial.C ((Fintype.card V : ℝ) - 2) = Polynomial.C (Fintype.card V : ℝ) - 2 := by
      rw [map_sub, map_ofNat]
    rw [hC]; ring
  rw [hQ_cp, show ∑ i : Fin 3, (p i - 1) = Fintype.card V - 3 from by
    rw [Fin.sum_univ_three]; dsimp [p]; omega, mul_comm]

/-- For a non-central rooted star `(G, r)` on `≥ 3` vertices, `levelMultiplicity G r 0 = |V| - 3`.
-/
theorem IsNonCentralRootedStar.levelMultiplicity_zero_eq [Fintype V] {G : SimpleGraph V} {r : V}
    (h : IsNonCentralRootedStar G r) (hn : 3 ≤ Fintype.card V) :
    levelMultiplicity G r 0 = Fintype.card V - 3 := by
  classical
  rw [levelMultiplicity_eq_rootMultiplicity_charpoly,
    charpoly_levelMatrix_of_isNonCentralRootedStar h hn]
  exact rootMultiplicity_zero_X_pow_mul _ (by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add]
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith)

/-- For a non-central rooted star `(G, r)` on `≥ 3` vertices, `levelMultiplicity G r 0` attains
`Fintype.card V - 1 - maxLevel G r`. -/
theorem IsNonCentralRootedStar.levelMultiplicity_zero_eq_card_sub_one_sub_maxLevel [Fintype V]
    {G : SimpleGraph V} {r : V} (h : IsNonCentralRootedStar G r) (hn : 3 ≤ Fintype.card V) :
    levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r := by
  rw [h.levelMultiplicity_zero_eq hn, h.maxLevel_eq_two hn]; omega

/-- Every rooted star (central or non-central) on `1 < Fintype.card V` vertices attains equality
`levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r`. -/
theorem levelMultiplicity_zero_eq_of_eq_starGraph [Fintype V] {G : SimpleGraph V} (r : V)
    (hn : 1 < Fintype.card V) (hstar : ∃ c : V, G = SimpleGraph.starGraph c) :
    levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨c, rfl⟩ := hstar
  by_cases hcr : c = r
  · subst hcr; exact (isRootedStar_iff.mpr rfl).levelMultiplicity_zero_eq_card_sub_one_sub_maxLevel
  · rcases eq_or_lt_of_le (show 2 ≤ Fintype.card V from hn) with h2 | h3
    · have htree := SimpleGraph.isTree_starGraph c
      have hstar_r : IsRootedStar (SimpleGraph.starGraph c) r := by
        rw [isRootedStar_iff_forall_ne_vertexLevel_eq_one htree r]; intro v hv
        have := vertexLevel_pos_of_ne htree hv
        have := (vertexLevel_le_maxLevel _ r v |> Nat.succ_le_succ).trans
          ((maxLevel_add_one_le_card htree r).trans h2.symm.le)
        omega
      exact hstar_r.levelMultiplicity_zero_eq_card_sub_one_sub_maxLevel
    · exact IsNonCentralRootedStar.levelMultiplicity_zero_eq_card_sub_one_sub_maxLevel
        ⟨c, hcr, rfl⟩ h3

/-- For a finite rooted tree `(G, r)` on `|V| > 2` vertices, `levelMultiplicity G r 0 = |V| - 2`
holds if and only if `(G, r)` is a central rooted star. -/
theorem levelMultiplicity_zero_eq_card_sub_two_iff_isRootedStar [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hn : 2 < Fintype.card V) :
    levelMultiplicity G r 0 = Fintype.card V - 2 ↔ IsRootedStar G r := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun heq ↦ ?_, fun h ↦ h.levelMultiplicity_zero_eq⟩
  by_contra hns
  have hmax2 : 2 ≤ maxLevel G r := by
    by_contra hlt; exact hns ((isRootedStar_iff_maxLevel_le_one hG r).mpr (by omega))
  have := levelMultiplicity_zero_le hG r; omega

/-- Matrix characterization of central rooted stars: for `|V| > 2`, a tree level matrix `B` has
`0` as an eigenvalue of multiplicity `|V| - 2` iff `B = levelMatrix (SimpleGraph.starGraph r) r` for
some `r : V`. -/
theorem rootMultiplicity_zero_charpoly_eq_card_sub_two_iff [Fintype V] [DecidableEq V]
    (hn : 2 < Fintype.card V) {B : Matrix V V ℝ}
    (hB : ∃ (G : SimpleGraph V) (r : V), G.IsTree ∧ B = levelMatrix G r) :
    B.charpoly.rootMultiplicity 0 = Fintype.card V - 2 ↔
      ∃ r : V, B = levelMatrix (SimpleGraph.starGraph r) r := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hmult; obtain ⟨G, r, hG, rfl⟩ := hB
    rw [← levelMultiplicity_eq_rootMultiplicity_charpoly,
      levelMultiplicity_zero_eq_card_sub_two_iff_isRootedStar hG r hn, isRootedStar_iff] at hmult
    exact ⟨r, by rw [hmult]⟩
  · rintro ⟨r, rfl⟩; rw [← levelMultiplicity_eq_rootMultiplicity_charpoly]
    exact (isRootedStar_iff.mpr rfl).levelMultiplicity_zero_eq

/-- Any rooted tree `(G, r)` on `|V| > 2` vertices whose level matrix has `0`-multiplicity
`|V| - 2` must be a central rooted star. -/
theorem forall_isRootedStar_of_rootMultiplicity_zero_charpoly_eq [Fintype V] [DecidableEq V]
    (hn : 2 < Fintype.card V) {B : Matrix V V ℝ}
    (hmult : B.charpoly.rootMultiplicity 0 = Fintype.card V - 2) {G : SimpleGraph V}
    (hG : G.IsTree) {r : V} (hBG : B = levelMatrix G r) : IsRootedStar G r := by
  rw [hBG, ← levelMultiplicity_eq_rootMultiplicity_charpoly] at hmult
  exact (levelMultiplicity_zero_eq_card_sub_two_iff_isRootedStar hG r hn).mp hmult

end ZeroMultiplicityAndStars

/-! ### 2. Leaf Deletion, Multiplicity Differences, and Exact Zero Multiplicity -/

section LeafDeletionAndMultiplicity

variable {V : Type*}

/-- The vertex-deleted graph `G - v` induced on `{u : V // u ≠ v}`. -/
def deleteLeaf (G : SimpleGraph V) (v : V) : SimpleGraph {u : V // u ≠ v} :=
  G.induce {u : V | u ≠ v}

/-- Definitional expansion of `deleteLeaf`. -/
theorem deleteLeaf_def (G : SimpleGraph V) (v : V) :
    deleteLeaf G v = G.induce {u : V | u ≠ v} :=
  rfl

/-- Two vertices in `deleteLeaf G v` are adjacent iff their underlying vertices are adjacent in `G`.
-/
@[simp, grind =]
theorem deleteLeaf_adj (G : SimpleGraph V) (v : V) (a b : {u : V // u ≠ v}) :
    (deleteLeaf G v).Adj a b ↔ G.Adj a.1 b.1 :=
  Iff.rfl

/-- Canonical root for `deleteLeaf G v`: keeps `r` when `v ≠ r`, and moves the root to the
unique neighbor of `r` when `v = r`. -/
noncomputable def deleteLeafRoot {G : SimpleGraph V} (r : V) {v : V} (hv : G.IsLeaf v) :
    {u : V // u ≠ v} := by
  classical
  exact if hvr : v = r then ⟨hv.choose, (G.ne_of_adj hv.choose_spec.1).symm⟩
    else ⟨r, Ne.symm hvr⟩

/-- When `v ≠ r`, `deleteLeafRoot r hv` has underlying vertex `r`. -/
@[simp]
theorem deleteLeafRoot_val_of_ne {G : SimpleGraph V} {r v : V} (hv : G.IsLeaf v) (hvr : v ≠ r) :
    (deleteLeafRoot r hv).1 = r := by classical simp [deleteLeafRoot, hvr]

/-- When `v ≠ r`, `deleteLeafRoot r hv` equals `⟨r, Ne.symm hvr⟩`. -/
theorem deleteLeafRoot_of_ne {G : SimpleGraph V} {r v : V} (hv : G.IsLeaf v) (hvr : v ≠ r) :
    deleteLeafRoot r hv = ⟨r, Ne.symm hvr⟩ := Subtype.ext (deleteLeafRoot_val_of_ne hv hvr)

/-- When the deleted leaf is the root `r`, `r` is adjacent to `(deleteLeafRoot r hr).1`. -/
theorem adj_deleteLeafRoot_of_eq {G : SimpleGraph V} {r : V} (hr : G.IsLeaf r) :
    G.Adj r (deleteLeafRoot r hr).1 := by classical simpa [deleteLeafRoot] using hr.choose_spec.1

/-- Deleting a leaf from a tree produces a tree. -/
theorem isTree_deleteLeaf {G : SimpleGraph V} (hG : G.IsTree) {v : V} (hv : G.IsLeaf v) :
    (deleteLeaf G v).IsTree := by
  have : Nonempty {u : V // u ≠ v} := ⟨⟨hv.choose, (G.ne_of_adj hv.choose_spec.1).symm⟩⟩
  refine ⟨⟨hG.connected.preconnected.induce_of_degree_eq_one fun x hx ↦ ?_⟩, hG.isAcyclic.induce _⟩
  have hxv : x = v := by by_contra hne'; exact hx hne'
  subst hxv; exact hv.subsingleton_neighborSet

/-- Deleting a leaf `v` preserves graph distances between all remaining vertices. -/
theorem dist_deleteLeaf_eq {G : SimpleGraph V} (hG : G.IsTree) {v : V} (hv : G.IsLeaf v)
    (a b : {u : V // u ≠ v}) : (deleteLeaf G v).dist a b = G.dist a.1 b.1 := by
  have htree' := isTree_deleteLeaf hG hv; rw [deleteLeaf_def] at htree' ⊢
  let p := hG.uniquePath a.1 b.1; have hp := hG.uniquePath_isPath a.1 b.1
  have hv_notMem : v ∉ p.support := hp.isTrail.notMem_support_of_subsingleton_neighborSet
    a.2.symm b.2.symm hv.subsingleton_neighborSet
  have hw : ∀ x ∈ p.support, x ∈ ({u : V | u ≠ v} : Set V) := fun x hx hxv ↦ hv_notMem (hxv ▸ hx)
  let q₀ := p.induce {u : V | u ≠ v} hw
  let q : (G.induce {u : V | u ≠ v}).Walk a b := q₀.copy (Subtype.ext rfl) (Subtype.ext rfl)
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]; dsimp only [q]; rw [SimpleGraph.Walk.support_copy]
    refine List.Nodup.of_map (SimpleGraph.Embedding.induce (G := G) {u : V | u ≠ v}).toHom ?_
    rw [← SimpleGraph.Walk.support_map, SimpleGraph.Walk.map_induce p hw]; exact hp.support_nodup
  rw [htree'.dist_eq_length_of_isPath hq_path]; dsimp only [q]; rw [SimpleGraph.Walk.length_copy]
  have hlen : q₀.length = p.length := by
    rw [← SimpleGraph.Walk.length_map
      (SimpleGraph.Embedding.induce (G := G) {u : V | u ≠ v}).toHom q₀,
      SimpleGraph.Walk.map_induce p hw]; rfl
  rw [hlen, hG.uniquePath_length_eq_dist]

/-- If `v ≠ r`, `vertexLevel` in `deleteLeaf G v` agrees with `vertexLevel` in `G`. -/
theorem vertexLevel_deleteLeaf_of_ne {G : SimpleGraph V} (hG : G.IsTree) {r v : V}
    (hv : G.IsLeaf v) (hvr : v ≠ r) (a : {u : V // u ≠ v}) :
    vertexLevel (deleteLeaf G v) (deleteLeafRoot r hv) a = vertexLevel G r a.1 := by
  rw [vertexLevel_def, deleteLeafRoot_of_ne hv hvr, dist_deleteLeaf_eq hG hv]; rfl

/-- If the deleted leaf is the root `r`, `vertexLevel G r a.1 = 1 + vertexLevel (deleteLeaf G r)
(deleteLeafRoot r hr) a`. -/
theorem vertexLevel_deleteLeaf_of_eq {G : SimpleGraph V} (hG : G.IsTree) {r : V}
    (hr : G.IsLeaf r) (a : {u : V // u ≠ r}) :
    vertexLevel G r a.1 = 1 + vertexLevel (deleteLeaf G r) (deleteLeafRoot r hr) a := by
  let r' := deleteLeafRoot r hr; have hadj : G.Adj r r'.1 := adj_deleteLeafRoot_of_eq hr
  let p := hG.uniquePath r a.1
  have hr'_mem : r'.1 ∈ p.support :=
    (hr.eq_of_adj (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne a.2.symm)) hadj) ▸
      p.getVert_mem_support 1
  rw [vertexLevel_def, ← hG.dist_add_dist_eq_of_mem_uniquePath_support hr'_mem,
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj, vertexLevel_def, dist_deleteLeaf_eq hG hr r' a]

/-- Deleting a leaf `v` restricts `levelMatrix G r` to the principal submatrix on `{u // u ≠ v}`.
-/
theorem levelMatrix_deleteLeaf_eq_submatrix {G : SimpleGraph V} (hG : G.IsTree) (r : V) {v : V}
    (hv : G.IsLeaf v) :
    levelMatrix (deleteLeaf G v) (deleteLeafRoot r hv) =
      (levelMatrix G r).submatrix Subtype.val Subtype.val := by
  ext a b; simp only [Matrix.submatrix_apply, levelMatrix_apply]
  by_cases hvr : v = r
  · subst hvr; rw [vertexLevel_deleteLeaf_of_eq hG hv a, vertexLevel_deleteLeaf_of_eq hG hv b]
    push_cast; congr 1; ring
  · rw [vertexLevel_deleteLeaf_of_ne hG hv hvr a, vertexLevel_deleteLeaf_of_ne hG hv hvr b]

private lemma abs_card_filter_eq_sub_le_one_of_interlacing {k : ℕ}
    {a : Fin (k + 1) → ℝ} {b : Fin k → ℝ} (ha : Antitone a)
    (hlow : ∀ j : Fin k, a j.succ ≤ b j) (hup : ∀ j : Fin k, b j ≤ a j.castSucc) (μ : ℝ) :
    |((Finset.univ.filter fun i ↦ a i = μ).card : ℤ) -
        ((Finset.univ.filter fun j ↦ b j = μ).card : ℤ)| ≤ 1 := by
  let Sa := Finset.univ.filter fun i : Fin (k + 1) ↦ a i = μ
  let Sb := Finset.univ.filter fun j : Fin k ↦ b j = μ
  have hSb_le : Sb.card ≤ Sa.card + 1 := by
    by_cases hne : Sb.Nonempty
    · let j₀ := Sb.min' hne
      have hj₀ : b j₀ = μ := (Finset.mem_filter.mp (Sb.min'_mem hne)).2
      have hcard : Sb.card = (Sb.erase j₀).card + 1 :=
        (Finset.card_erase_add_one (Sb.min'_mem hne)).symm
      have hinj : (Sb.erase j₀).card ≤ Sa.card := Finset.card_le_card_of_injOn Fin.castSucc
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm
          ((ha (lt_of_le_of_ne (Finset.min'_le Sb j (Finset.mem_of_mem_erase hj))
            (Finset.mem_erase.mp hj).1.symm)).trans (hj₀ ▸ hlow j₀))
          ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2 ▸ hup j)⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hSa_le : Sa.card ≤ Sb.card + 1 := by
    by_cases hk0 : k = 0
    · subst hk0; have := Finset.card_le_univ Sa; simp at this; omega
    · by_cases hne : Sa.Nonempty
      · let i₀ := Sa.min' hne
        have hi₀ : a i₀ = μ := (Finset.mem_filter.mp (Sa.min'_mem hne)).2
        have hcard : Sa.card = (Sa.erase i₀).card + 1 :=
          (Finset.card_erase_add_one (Sa.min'_mem hne)).symm
        have hinj : (Sa.erase i₀).card ≤ Sb.card := Finset.card_le_card_of_injOn
          (fun i : Fin (k + 1) ↦ (⟨i.val - 1, by omega⟩ : Fin k))
          (fun i hi ↦ by
            have hi_mem := Finset.mem_of_mem_erase hi
            have hi_gt := lt_of_le_of_ne (Finset.min'_le Sa i hi_mem)
              (Finset.mem_erase.mp hi).1.symm
            let j' : Fin k := ⟨i.val - 1, by omega⟩
            have hsucc : j'.succ = i := Fin.ext (by simp [j']; omega)
            have hlow' : μ ≤ b j' := (Finset.mem_filter.mp hi_mem).2 ▸ hsucc ▸ hlow j'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm
              ((hup j').trans (hi₀ ▸ ha (Nat.le_sub_one_of_lt hi_gt))) hlow'⟩)
          (fun x hx y hy hxy ↦ by
            have hx_gt := lt_of_le_of_ne (Finset.min'_le Sa x (Finset.mem_of_mem_erase hx))
              (Finset.mem_erase.mp hx).1.symm
            have hy_gt := lt_of_le_of_ne (Finset.min'_le Sa y (Finset.mem_of_mem_erase hy))
              (Finset.mem_erase.mp hy).1.symm
            exact Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega))
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  change |(Sa.card : ℤ) - (Sb.card : ℤ)| ≤ 1; rw [abs_le]; omega

/-- Deleting a leaf `v` changes the multiplicity of every level eigenvalue `μ` by at most `1`. -/
theorem abs_levelMultiplicity_sub_deleteLeaf_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) {v : V} (hv : G.IsLeaf v) (μ : ℝ) :
    |(levelMultiplicity G r μ : ℤ) -
        (levelMultiplicity (deleteLeaf G v) (deleteLeafRoot r hv) μ : ℤ)| ≤ 1 := by
  let f : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
  let k := Fintype.card {u : V // u ≠ v}
  have hk_card : k + 1 = Fintype.card V := by
    dsimp [k]; rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.mpr ⟨v⟩; omega
  let hA := isHermitian_levelMatrix G r; let hB := hA.submatrix f
  let a : Fin (k + 1) → ℝ := fun i ↦ levelEigenvalues G r (Fin.cast hk_card i)
  have hB_eq := isHermitian_eigenvalues₀_congr hB
    (isHermitian_levelMatrix (deleteLeaf G v) (deleteLeafRoot r hv))
    (levelMatrix_deleteLeaf_eq_submatrix hG r hv).symm
  have hlow : ∀ j : Fin k, a j.succ ≤ levelEigenvalues (deleteLeaf G v) (deleteLeafRoot r hv) j :=
    fun j ↦ by
      have hinter := hA.eigenvalues₀_le_eigenvalues₀_submatrix f j
      have hidx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
          (j.addNat (Fintype.card V - Fintype.card {u : V // u ≠ v})) = Fin.cast hk_card j.succ :=
        Fin.ext (by change j.val + (Fintype.card V - k) = j.val + 1; omega)
      rw [hidx] at hinter; exact hinter.trans_eq (congrFun hB_eq j)
  have hup : ∀ j : Fin k,
      levelEigenvalues (deleteLeaf G v) (deleteLeafRoot r hv) j ≤ a j.castSucc := fun j ↦ by
    have hinter := hA.eigenvalues₀_submatrix_le f j
    have hidx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (j.castAdd (Fintype.card V - Fintype.card {u : V // u ≠ v})) =
        Fin.cast hk_card j.castSucc := Fin.ext (by simp)
    change levelEigenvalues (deleteLeaf G v) (deleteLeafRoot r hv) j ≤
      hA.eigenvalues₀ (Fin.cast hk_card j.castSucc)
    rw [← hidx]; exact (congrFun hB_eq j).symm.trans_le hinter
  have hcard_a : levelMultiplicity G r μ = (Finset.univ.filter fun i ↦ a i = μ).card := by
    rw [levelMultiplicity_def]; exact Finset.card_bij (fun i _ ↦ Fin.cast hk_card.symm i)
      (fun _ hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [a] using (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ (finCongr hk_card.symm).injective h)
      (fun j hj ↦ ⟨Fin.cast hk_card j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  rw [hcard_a, levelMultiplicity_def]; exact abs_card_filter_eq_sub_le_one_of_interlacing
    (fun _ _ hij ↦ levelEigenvalues_antitone G r hij) hlow hup μ

/-- Rank upper bound `rank (levelMatrix G r) ≤ maxLevel G r + 1` for every finite rooted graph.
-/
theorem rank_levelMatrix_le [Fintype V] (G : SimpleGraph V) (r : V) :
    (levelMatrix G r).rank ≤ maxLevel G r + 1 := by
  classical
  let A : Matrix V (Fin (maxLevel G r + 1)) ℝ := Matrix.of fun u k ↦
    if ⟨vertexLevel G r u, Nat.lt_succ_of_le (vertexLevel_le_maxLevel G r u)⟩ = k then 1 else 0
  let B : Matrix (Fin (maxLevel G r + 1)) V ℝ :=
    Matrix.of fun k v ↦ |(k.val : ℝ) - (vertexLevel G r v : ℝ)|
  have hmul : levelMatrix G r = A * B := by
    ext u v; simp [levelMatrix_apply, Matrix.mul_apply, A, B]
  rw [hmul]; exact (Matrix.rank_mul_le_left A B).trans
    ((Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin (maxLevel G r + 1)))

/-- Lower bound `Fintype.card V - 1 - maxLevel G r ≤ levelMultiplicity G r 0` for every finite
rooted graph. -/
theorem card_sub_one_sub_maxLevel_le_levelMultiplicity_zero [Fintype V] (G : SimpleGraph V)
    (r : V) : Fintype.card V - 1 - maxLevel G r ≤ levelMultiplicity G r 0 := by
  classical
  let hA := isHermitian_levelMatrix G r
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hcard_nz : Fintype.card {i : Fin (Fintype.card V) // levelEigenvalues G r i ≠ 0} =
      (levelMatrix G r).rank := by
    rw [hA.rank_eq_card_non_zero_eigs]
    exact Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ ↦ ⟨e i, by rwa [hA.eigenvalues_apply_equivOfCardEq i]⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, by
          change hA.eigenvalues₀ (e.symm j) ≠ 0
          rwa [← hA.eigenvalues_apply_equivOfCardEq (e.symm j), e.apply_symm_apply]⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)
        right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j) }
  have hpart : levelMultiplicity G r 0 +
      Fintype.card {i : Fin (Fintype.card V) // levelEigenvalues G r i ≠ 0} = Fintype.card V := by
    rw [levelMultiplicity_def, Fintype.card_subtype]
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Fintype.card V)))) (p := fun i ↦ levelEigenvalues G r i = 0)
  have hrank := rank_levelMatrix_le G r; omega

/-- Exact multiplicity of `0` as a level eigenvalue of any finite rooted tree on `|V| > 1`
vertices: `levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r`. -/
theorem levelMultiplicity_zero_eq [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (hn : 1 < Fintype.card V) : levelMultiplicity G r 0 = Fintype.card V - 1 - maxLevel G r :=
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  le_antisymm (levelMultiplicity_zero_le hG r)
    (card_sub_one_sub_maxLevel_le_levelMultiplicity_zero G r)

/-- Every finite rooted tree `(G, r)` on `|V| > 1` vertices has exactly one strictly positive level
eigenvalue. -/
theorem card_pos_levelEigenvalues_eq_one [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (hn : 1 < Fintype.card V) :
    (Finset.univ.filter fun i ↦ 0 < levelEigenvalues G r i).card = 1 :=
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  card_pos_levelEigenvalues_eq_one_of_levelMultiplicity_zero_eq hG r
    (levelMultiplicity_zero_eq hG r hn)

/-- Every finite rooted tree `(G, r)` on `|V| > 1` vertices has `maxLevel G r` strictly negative
level eigenvalues. -/
theorem card_neg_levelEigenvalues_eq_maxLevel [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (hn : 1 < Fintype.card V) :
    (Finset.univ.filter fun i ↦ levelEigenvalues G r i < 0).card = maxLevel G r := by
  have hd_le := maxLevel_add_one_le_card hG r
  let Spos := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < levelEigenvalues G r i
  let S0 := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ levelEigenvalues G r i = 0
  let Sneg := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ levelEigenvalues G r i < 0
  have h1 : Spos.card + (S0 ∪ Sneg).card = Fintype.card V := by
    have hp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Fintype.card V))))
      (p := fun i ↦ 0 < levelEigenvalues G r i)
    rw [Finset.card_univ, Fintype.card_fin] at hp
    have hun : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ¬ 0 < levelEigenvalues G r i) =
        S0 ∪ Sneg := by
      ext i; simp only [S0, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt, le_iff_eq_or_lt, eq_comm]
    rwa [hun] at hp
  have h2 : S0.card + Sneg.card = (S0 ∪ Sneg).card := (Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h0 hn' ↦
      (Finset.mem_filter.mp hn').2.ne (Finset.mem_filter.mp h0).2)).symm
  have hSpos : Spos.card = 1 := card_pos_levelEigenvalues_eq_one hG r hn
  have hS0 : S0.card = Fintype.card V - 1 - maxLevel G r :=
    (levelMultiplicity_def G r 0) ▸ levelMultiplicity_zero_eq hG r hn
  rw [hSpos, ← h2, hS0] at h1; change Sneg.card = maxLevel G r; omega

/-- Deleting a leaf `v` decreases `maxLevel G r` by `0` or `1`. -/
theorem maxLevel_sub_deleteLeaf_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) {v : V} (hv : G.IsLeaf v) :
    (maxLevel G r : ℤ) - (maxLevel (deleteLeaf G v) (deleteLeafRoot r hv) : ℤ) ∈
      ({0, 1} : Set ℤ) := by
  have : Nonempty V := ⟨r⟩; have : Nonempty {u : V // u ≠ v} := ⟨deleteLeafRoot r hv⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hvr : v = r
  · subst hvr; obtain ⟨w, hw⟩ := exists_vertexLevel_eq_maxLevel G v
    have hcard_sum : Fintype.card {u : V // u ≠ v} + 1 = Fintype.card V := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have := Fintype.card_pos_iff.mpr ⟨v⟩; omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
      (by have : 1 ≤ Fintype.card {u : V // u ≠ v} := Fintype.card_pos; omega)
    have hl_pos := maxLevel_pos hG v
    have hw_ne : w ≠ v := fun hwe ↦ by rw [hwe, vertexLevel_self] at hw; omega
    have h1 := vertexLevel_le_maxLevel (deleteLeaf G v) (deleteLeafRoot v hv) ⟨w, hw_ne⟩
    have h2 := vertexLevel_deleteLeaf_of_eq hG hv ⟨w, hw_ne⟩; rw [hw] at h2
    obtain ⟨u, hu⟩ := exists_vertexLevel_eq_maxLevel (deleteLeaf G v) (deleteLeafRoot v hv)
    have h3 := vertexLevel_deleteLeaf_of_eq hG hv u; rw [hu] at h3
    have h4 := vertexLevel_le_maxLevel G v u.1; exact Or.inr (by omega)
  · have hl'_le : maxLevel (deleteLeaf G v) (deleteLeafRoot r hv) ≤ maxLevel G r := by
      obtain ⟨u, hu⟩ := exists_vertexLevel_eq_maxLevel (deleteLeaf G v) (deleteLeafRoot r hv)
      rw [← hu, vertexLevel_deleteLeaf_of_ne hG hv hvr]; exact vertexLevel_le_maxLevel G r u.1
    have hl_sub : maxLevel G r ≤ maxLevel (deleteLeaf G v) (deleteLeafRoot r hv) + 1 := by
      obtain ⟨w, hw⟩ := exists_vertexLevel_eq_maxLevel G r
      by_cases hwv : w = v
      · subst w; let p := hG.uniquePath r v; let u := p.penultimate
        have hadj : G.Adj u v := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hvr))
        have hsplit := hG.dist_add_dist_eq_of_mem_uniquePath_support
          (p.getVert_mem_support (p.length - 1))
        change G.dist r u + G.dist u v = G.dist r v at hsplit
        have hduw : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have hle := vertexLevel_le_maxLevel (deleteLeaf G v) (deleteLeafRoot r hv)
          ⟨u, G.ne_of_adj hadj⟩
        rw [vertexLevel_deleteLeaf_of_ne hG hv hvr, vertexLevel_def] at hle
        change G.dist r u ≤ maxLevel (deleteLeaf G v) (deleteLeafRoot r hv) at hle
        rw [vertexLevel_def] at hw; omega
      · have hle := vertexLevel_le_maxLevel (deleteLeaf G v) (deleteLeafRoot r hv) ⟨w, hwv⟩
        rw [vertexLevel_deleteLeaf_of_ne hG hv hvr] at hle
        change vertexLevel G r w ≤ maxLevel (deleteLeaf G v) (deleteLeafRoot r hv) at hle
        rw [← hw]; omega
    omega

/-- For a finite rooted tree `(G, r)` on `|V| > 2` vertices and a leaf `v`,
`mul_T(0) - mul_{T - v}(0) ∈ {0, 1}`. -/
theorem levelMultiplicity_zero_sub_deleteLeaf_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hn : 2 < Fintype.card V) {v : V} (hv : G.IsLeaf v) :
    (levelMultiplicity G r 0 : ℤ) -
        (levelMultiplicity (deleteLeaf G v) (deleteLeafRoot r hv) 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by
  have htree' := isTree_deleteLeaf hG hv
  have hcard_sum : Fintype.card {u : V // u ≠ v} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  have hm1 := levelMultiplicity_zero_eq hG r (by omega)
  have hm2 := levelMultiplicity_zero_eq htree' (deleteLeafRoot r hv) (by omega)
  have hl1 := maxLevel_add_one_le_card hG r
  have hl2 := maxLevel_add_one_le_card htree' (deleteLeafRoot r hv)
  have hmem := maxLevel_sub_deleteLeaf_mem hG r hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢; omega

/-- For every finite rooted tree `(G, r)`, `levelEnergy G r = 2 * levelSpectralRadius G r`. -/
theorem levelEnergy_eq_two_mul_levelSpectralRadius [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : levelEnergy G r = 2 * levelSpectralRadius G r := by
  have : Nonempty V := ⟨r⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hL0 : levelMatrix G r = 0 := by
      ext u v; rw [Subsingleton.elim u v, levelMatrix_self, Matrix.zero_apply]
    have hρ0 : levelSpectralRadius G r = 0 := by
      rw [levelSpectralRadius_def, hL0, Matrix.realSpectralRadius_zero]
    have hE0 : levelEnergy G r = 0 := by
      rw [levelEnergy_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨r, fun v ↦ Subsingleton.elim v r⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi0, ← levelSpectralRadius_eq_levelEigenvalues_zero, hρ0, abs_zero]
    rw [hE0, hρ0, mul_zero]
  · rw [levelEnergy_eq_two_mul_levelSpectralRadius_iff hG]
    exact card_pos_levelEigenvalues_eq_one hG r Fintype.one_lt_card

end LeafDeletionAndMultiplicity

/-! ### 3. Extremal Trees for Level Energy and Frobenius–Cauchy–Schwarz Bounds -/

section EnergyExtremalAndBounds

variable {V : Type*}

/-- Lupas bounds applied to the absolute level eigenvalues `|λ_1|, …, |λ_n|` (the roots of
`∏ i, (X - C |levelEigenvalues G r i|)`): for `|V| > 2`, with `n = |V|` and
`z = n * sumSqLevelDiff G r - levelEnergy G r ^ 2`, we have `0 ≤ z` and `levelSpectralRadius G r`
lies in `[E_L / n + 1 / n * √(z / (n - 1)), E_L / n + 1 / n * √((n - 1) * z)]`. -/
theorem lupas_abs_levelEigenvalues_bounds [Fintype V] (G : SimpleGraph V) (r : V)
    (hn : 2 < Fintype.card V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let z : ℝ := n * sumSqLevelDiff G r - levelEnergy G r ^ 2
    0 ≤ z ∧
      levelSpectralRadius G r ∈ Set.Icc
        (levelEnergy G r / n + 1 / n * Real.sqrt (z / (n - 1)))
        (levelEnergy G r / n + 1 / n * Real.sqrt ((n - 1) * z)) := by
  have : Nonempty V := ⟨r⟩
  let f : Fin (Fintype.card V) → ℝ := fun i ↦ |levelEigenvalues G r i|
  let σ : Fin (Fintype.card V) ≃ Fin (Fintype.card V) := Tuple.sortDesc f
  let x : Fin (Fintype.card V) → ℝ := f ∘ σ
  have hx_anti : Antitone x := Tuple.antitone_sortDesc f
  have hx_sum : ∑ i, x i = levelEnergy G r := by
    rw [levelEnergy_def]; exact Fintype.sum_equiv σ x f fun _ ↦ rfl
  have hx_sq : ∑ i, x i ^ 2 = sumSqLevelDiff G r := by
    rw [Fintype.sum_equiv σ (fun i ↦ x i ^ 2) (fun i ↦ f i ^ 2) fun _ ↦ rfl]
    simp_rw [f, sq_abs]; exact sum_sq_levelEigenvalues_eq_sumSqLevelDiff G r
  have hx0 : x ⟨0, by omega⟩ = levelSpectralRadius G r := by
    refine le_antisymm (abs_levelEigenvalues_le_levelSpectralRadius G r _) ?_
    have h0 : levelSpectralRadius G r = f ⟨0, Fintype.card_pos⟩ := by
      rw [levelSpectralRadius_eq_levelEigenvalues_zero G r]
      exact (abs_of_nonneg (levelSpectralRadius_eq_levelEigenvalues_zero G r ▸
        levelSpectralRadius_nonneg G r)).symm
    rw [h0]
    simpa [x] using hx_anti (Fin.zero_le (σ.symm ⟨0, Fintype.card_pos⟩))
  obtain ⟨hz, hb0, _, _⟩ := lupas_root_bounds hn hx_anti
  simpa only [hx_sum, hx_sq, hx0] using And.intro hz hb0

/-- Any finite rooted graph `(G, r)` that is not a rooted path has at least `2` vertices. -/
theorem one_lt_card_of_not_isRootedPath [Fintype V] {G : SimpleGraph V} (r : V)
    (hnot : ¬ IsRootedPath G r) : 1 < Fintype.card V := by
  by_contra hle
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine hnot ⟨⟨e, fun {a b} ↦ ?_⟩, by have := (e r).isLt; change (e r).val = 0; omega⟩
  rw [Subsingleton.elim a b]
  exact iff_of_false ((SimpleGraph.pathGraph _).loopless.irrefl _) (G.loopless.irrefl b)

/-- Exact level energy of `(SimpleGraph.starGraph r, r)`: `2 * √(|V| - 1)`. -/
theorem levelEnergy_starGraph [Fintype V] (r : V) :
    levelEnergy (SimpleGraph.starGraph r) r = 2 * Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [levelEnergy_eq_two_mul_levelSpectralRadius (SimpleGraph.isTree_starGraph r) r,
    levelSpectralRadius_starGraph]

/-- Exact level energy of any central rooted star `(G, r)`: `2 * √(|V| - 1)`. -/
theorem IsRootedStar.levelEnergy_eq [Fintype V] {G : SimpleGraph V} {r : V}
    (h : IsRootedStar G r) : levelEnergy G r = 2 * Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [isRootedStar_iff.mp h, levelEnergy_starGraph r]

/-- Strict star minimality: if `(G, r)` is a finite rooted tree that is not a central rooted star,
then `levelEnergy (SimpleGraph.starGraph r) r < levelEnergy G r`. -/
theorem levelEnergy_starGraph_lt_of_not_isRootedStar [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hnot : ¬ IsRootedStar G r) :
    levelEnergy (SimpleGraph.starGraph r) r < levelEnergy G r := by
  rw [levelEnergy_eq_two_mul_levelSpectralRadius (SimpleGraph.isTree_starGraph r) r,
    levelEnergy_eq_two_mul_levelSpectralRadius hG r]
  exact mul_lt_mul_of_pos_left (levelSpectralRadius_starGraph_lt_of_not_isRootedStar hG r hnot)
    (by norm_num)

/-- Among all finite rooted trees on `V`, the central rooted star minimizes `levelEnergy`. -/
theorem levelEnergy_starGraph_le [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    levelEnergy (SimpleGraph.starGraph r) r ≤ levelEnergy G r := by
  by_cases hst : IsRootedStar G r
  · rw [hst.levelEnergy_eq, levelEnergy_starGraph]
  · exact (levelEnergy_starGraph_lt_of_not_isRootedStar hG r hst).le

/-- Lower bound `2 * √(|V| - 1) ≤ levelEnergy G r` for every finite rooted tree `(G, r)`. -/
theorem two_mul_sqrt_card_sub_one_le_levelEnergy [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : 2 * Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) ≤ levelEnergy G r :=
  levelEnergy_starGraph r ▸ levelEnergy_starGraph_le hG r

/-- Equality characterization for the lower energy bound: `levelEnergy G r = 2 * √(|V| - 1)` iff
`(G, r)` is a central rooted star. -/
theorem levelEnergy_eq_two_mul_sqrt_card_sub_one_iff_isRootedStar [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    levelEnergy G r = 2 * Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) ↔ IsRootedStar G r := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.levelEnergy_eq⟩
  by_contra hnot
  have hlt := levelEnergy_starGraph_lt_of_not_isRootedStar hG r hnot
  rw [levelEnergy_starGraph, heq] at hlt; exact lt_irrefl _ hlt

/-- Strict path maximality: if `(G, r)` is a finite rooted tree that is not a rooted path, then
`levelEnergy G r < levelEnergy (pathGraph |V|) ⟨0, _⟩`. -/
theorem levelEnergy_lt_pathGraph_of_not_isRootedPath [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hnot : ¬ IsRootedPath G r) :
    levelEnergy G r <
      levelEnergy (SimpleGraph.pathGraph (Fintype.card V)) ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [levelEnergy_eq_two_mul_levelSpectralRadius hG r,
    levelEnergy_eq_two_mul_levelSpectralRadius
      (SimpleGraph.isTree_pathGraph.mpr hpos.ne') ⟨0, hpos⟩]
  exact mul_lt_mul_of_pos_left (levelSpectralRadius_lt_pathGraph_of_not_isRootedPath hG r hnot)
    (by norm_num)

/-- Among all finite rooted trees on `V`, `(pathGraph |V|, 0)` maximizes `levelEnergy`. -/
theorem levelEnergy_le_pathGraph [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    levelEnergy G r ≤
      levelEnergy (SimpleGraph.pathGraph (Fintype.card V)) ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := by
  by_cases hp : IsRootedPath G r
  · obtain ⟨e, he0⟩ := hp
    have her : e r = ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := Fin.ext he0
    rw [Iso.levelEnergy_eq e r, her]
  · exact (levelEnergy_lt_pathGraph_of_not_isRootedPath hG r hp).le

/-- Equality characterization for the upper path bound: `levelEnergy G r = levelEnergy (pathGraph
|V|) 0` iff `(G, r)` is a rooted path. -/
theorem levelEnergy_eq_pathGraph_iff_isRootedPath [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) :
    levelEnergy G r =
        levelEnergy (SimpleGraph.pathGraph (Fintype.card V)) ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ ↔
      IsRootedPath G r := by
  refine ⟨fun heq ↦ ?_, fun ⟨e, he0⟩ ↦ ?_⟩
  · by_contra hnot
    have hlt := levelEnergy_lt_pathGraph_of_not_isRootedPath hG r hnot
    rw [heq] at hlt; exact lt_irrefl _ hlt
  · have her : e r = ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := Fin.ext he0
    rw [Iso.levelEnergy_eq e r, her]

/-- Cauchy–Schwarz Frobenius upper bound `levelEnergy G r ≤ √(|V| * sumSqLevelDiff G r)`. -/
theorem levelEnergy_le_sqrt_card_mul_sumSqLevelDiff [Fintype V] (G : SimpleGraph V) (r : V) :
    levelEnergy G r ≤ Real.sqrt ((Fintype.card V : ℝ) * sumSqLevelDiff G r) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Fintype.card V)))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |levelEigenvalues G r i|)
  have h1 : (∑ _i : Fin (Fintype.card V), (1 : ℝ) ^ 2) = (Fintype.card V : ℝ) := by
    simp [Finset.card_univ, Fintype.card_fin]
  have h2 : (∑ i : Fin (Fintype.card V), |levelEigenvalues G r i| ^ 2) = sumSqLevelDiff G r := by
    simp_rw [sq_abs]; exact sum_sq_levelEigenvalues_eq_sumSqLevelDiff G r
  have hE : levelEnergy G r = ∑ i : Fin (Fintype.card V), 1 * |levelEigenvalues G r i| := by
    simp [levelEnergy_def]
  rw [← hE, h1, h2] at hcs; exact Real.le_sqrt_of_sq_le hcs

private lemma sumSqLevelDiff_eq_two_mul_nested_sum {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    sumSqLevelDiff G r = 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      ((vertexLevel G r i : ℝ) - (vertexLevel G r j : ℝ)) ^ 2 := by
  rw [sumSqLevelDiff_eq_two_mul_sum_lt]; congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by rw [levelMatrix_apply, sq_abs]

/-- On `Fin n`, `levelEnergy G r ≤ √(2 * n * ∑ i < j, (l(i) - l(j)) ^ 2)`. -/
theorem levelEnergy_le_sqrt_two_mul_card_mul_sum_lt {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    levelEnergy G r ≤
      Real.sqrt (2 * (n : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ((vertexLevel G r i : ℝ) - (vertexLevel G r j : ℝ)) ^ 2) := by
  have h := levelEnergy_le_sqrt_card_mul_sumSqLevelDiff G r
  rw [Fintype.card_fin, sumSqLevelDiff_eq_two_mul_nested_sum] at h
  simpa only [mul_assoc, mul_left_comm] using h

/-- For a finite rooted tree `(G, r)`, `maxLevel G r < |V| - 1` iff `(G, r)` is not a rooted path.
-/
theorem maxLevel_lt_card_sub_one_iff_not_isRootedPath [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    maxLevel G r < Fintype.card V - 1 ↔ ¬ IsRootedPath G r := by
  have hle := maxLevel_add_one_le_card hG r
  constructor
  · intro hlt hp; rw [hp.maxLevel_eq] at hlt; omega
  · intro hnot; by_contra hge
    have hmax : maxLevel G r = Fintype.card V - 1 := by omega
    have : Nonempty V := ⟨r⟩; obtain ⟨w, hw⟩ := exists_vertexLevel_eq_maxLevel G r
    let f : Fin (Fintype.card V) ↪ V := (Equiv.toEmbedding
      (finCongr (by rw [hw, hmax]; have := Fintype.card_pos (α := V); omega))).trans
        (geodesicPathEmb hG r w)
    have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
    exact hnot ((isRootedPath_iff_vertexLevel_injective hG r).mpr fun u v huv ↦ by
      obtain ⟨i, rfl⟩ := hbij.2 u; obtain ⟨j, rfl⟩ := hbij.2 v
      have hi : vertexLevel G r (f i) = i.val := by simp [f, vertexLevel_geodesicPathEmb]
      have hj : vertexLevel G r (f j) = j.val := by simp [f, vertexLevel_geodesicPathEmb]
      rw [hi, hj] at huv; exact congrArg f (Fin.ext huv))

/-- For a finite rooted tree `(G, r)` on `|V| > 1` vertices, `det (levelMatrix G r) = 0` iff
`(G, r)` is not a rooted path. -/
theorem det_levelMatrix_eq_zero_iff_not_isRootedPath [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hn : 1 < Fintype.card V) :
    (levelMatrix G r).det = 0 ↔ ¬ IsRootedPath G r := by
  have hA := isHermitian_levelMatrix G r
  rw [hA.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hex : (∃ a ∈ Finset.univ, hA.eigenvalues a = 0) ↔ 0 < levelMultiplicity G r 0 := by
    rw [levelMultiplicity_def, Finset.card_pos]
    exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨e.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [levelEigenvalues_def, ← hA.eigenvalues_apply_equivOfCardEq, e.apply_symm_apply]⟩⟩,
      fun ⟨i, hi⟩ ↦ ⟨e i, Finset.mem_univ _, by
        rw [hA.eigenvalues_apply_equivOfCardEq]; exact (Finset.mem_filter.mp hi).2⟩⟩
  rw [hex, levelMultiplicity_zero_eq hG r hn, ← maxLevel_lt_card_sub_one_iff_not_isRootedPath hG r]
  have := maxLevel_add_one_le_card hG r; omega

/-- If `(G, r)` is a finite rooted tree that is not a rooted path, then `det (levelMatrix G r) = 0`.
-/
theorem det_levelMatrix_eq_zero_of_not_isRootedPath [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hnot : ¬ IsRootedPath G r) :
    (levelMatrix G r).det = 0 :=
  (det_levelMatrix_eq_zero_iff_not_isRootedPath
    hG r (one_lt_card_of_not_isRootedPath r hnot)).mpr hnot

/-- Strengthened upper bound `levelEnergy G r ≤ √((|V| - 1) * sumSqLevelDiff G r)` for any
finite rooted tree `(G, r)` that is not a rooted path. -/
theorem levelEnergy_le_sqrt_card_sub_one_mul_sumSqLevelDiff_of_not_isRootedPath [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hnot : ¬ IsRootedPath G r) :
    levelEnergy G r ≤ Real.sqrt (((Fintype.card V - 1 : ℕ) : ℝ) * sumSqLevelDiff G r) := by
  have hn := one_lt_card_of_not_isRootedPath r hnot
  have hmul : 0 < levelMultiplicity G r 0 := by
    rw [levelMultiplicity_zero_eq hG r hn]
    have hlt := (maxLevel_lt_card_sub_one_iff_not_isRootedPath hG r).mpr hnot; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (levelMultiplicity_def G r 0 ▸ hmul)
  have hi₀_eq : levelEigenvalues G r i₀ = 0 := (Finset.mem_filter.mp hi₀).2
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
  have hS_card : S.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hE : levelEnergy G r = ∑ i ∈ S, 1 * |levelEigenvalues G r i| := by
    rw [levelEnergy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀_eq,
      abs_zero, zero_add]; simp_rw [one_mul]; rfl
  have hsq : ∑ i ∈ S, |levelEigenvalues G r i| ^ 2 = sumSqLevelDiff G r := by
    rw [← sum_sq_levelEigenvalues_eq_sumSqLevelDiff G r,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ levelEigenvalues G r i ^ 2) (Finset.mem_univ i₀),
      hi₀_eq, zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ sq_abs _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ |levelEigenvalues G r i|)
  have h1 : ∑ _i ∈ S, (1 : ℝ) ^ 2 = ((Fintype.card V - 1 : ℕ) : ℝ) := by simp [hS_card]
  rw [← hE, h1, hsq] at hcs; exact Real.le_sqrt_of_sq_le hcs

/-- Strengthened upper bound `levelEnergy G r ≤ √(2 * (n - 1) * ∑ i < j, (l(i) - l(j)) ^ 2)` for
any non-path rooted tree `(G, r)` on `Fin n`. -/
theorem levelEnergy_le_sqrt_two_mul_card_sub_one_mul_sum_lt_of_not_isRootedPath {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.IsTree) (r : Fin n) (hnot : ¬ IsRootedPath G r) :
    levelEnergy G r ≤
      Real.sqrt (2 * ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ((vertexLevel G r i : ℝ) - (vertexLevel G r j : ℝ)) ^ 2) := by
  have h := levelEnergy_le_sqrt_card_sub_one_mul_sumSqLevelDiff_of_not_isRootedPath hG r hnot
  rw [Fintype.card_fin, sumSqLevelDiff_eq_two_mul_nested_sum] at h
  simpa only [mul_assoc, mul_left_comm] using h

end EnergyExtremalAndBounds

end Papers.arxiv_2309_11194
