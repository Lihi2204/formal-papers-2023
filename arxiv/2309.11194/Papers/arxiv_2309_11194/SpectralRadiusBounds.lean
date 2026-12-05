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

public import Papers.arxiv_2309_11194.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2309_11194.PathDistanceSpectrum

/-!
# Level Spectral Radius Bounds, Extremal Trees, and Spectrum Localization

This module formalizes Subsection 2.1 (from Lemma 2 through Display (2)) of Audace A. V.
Dossou-Olory, *"The level matrix of a tree and its spectrum"* (`arXiv:2309.11194`), in Lean with
standard axioms:

1. **Level-ordered row-sum differences (Lemma 2)**: existence of a vertex ordering with
   nonincreasing levels, exact difference identity for `levelRowSum` under antitone level
   ordering, linear lower bound, and equality characterization.
2. **Row-sum and level-index spectral bounds (Theorems 2–4)**: level-index lower bound and
   maximum-row-sum upper bound with equality characterization `n ≤ 2`, Cauchy–Schwarz comparison
   and quadratic row-sum lower bound, and second-iterated row-sum lower bound with positivity
   guards on `levelRowSum` and `secondLevelRowSum`.
3. **Extremal rooted trees for `levelSpectralRadius` (Theorems 5–6)**: exact formula
   `√(n - 1)` and unique minimization by `SimpleGraph.starGraph r`, and Ruzieh–Powers hyperbolic
   formula and unique maximization by `SimpleGraph.pathGraph n` rooted at an endpoint.
4. **Quotient-matrix and dispersion bounds (Theorems 7–9 & Display (2))**: two-block quotient
   spectral-radius lower bound, eigenvalue square bound `(n - 1) / n * sumSqLevelDiff`, Lupas's
   ordered eigenvalue interval localizations for `n > 2`, and the global spectrum interval.

## Main declarations

- **Row-sum differences**: `exists_equiv_antitone_vertexLevel`, `levelRowSum_sub_levelRowSum_eq`,
  `levelRowSum_sub_levelRowSum_ge`, `levelRowSum_sub_levelRowSum_eq_iff`.
- **Level-index and row-sum bounds**: `two_div_card_mul_levelIndex_le_levelSpectralRadius`,
  `levelSpectralRadius_le_sup_levelRowSum`,
  `two_div_card_mul_levelIndex_eq_levelSpectralRadius_iff`,
  `two_div_card_mul_levelIndex_le_sqrt_mean_sq_levelRowSum`,
  `sqrt_mean_sq_levelRowSum_le_levelSpectralRadius`, `levelRowSum_pos`, `sum_levelRowSum_sq_pos`,
  `sum_secondLevelRowSum_pos`, `sqrt_sum_sq_secondLevelRowSum_div_sum_sq_levelRowSum_eq`,
  `sum_sq_secondLevelRowSum_le_sq_levelSpectralRadius_mul_sum_sq_levelRowSum`,
  `sqrt_sum_sq_secondLevelRowSum_div_le_levelSpectralRadius`.
- **Extremal trees**: `levelSpectralRadius_starGraph`, `IsRootedStar.levelSpectralRadius_eq`,
  `sqrt_card_sub_one_le_levelSpectralRadius`, `levelSpectralRadius_starGraph_le`,
  `sqrt_card_sub_one_lt_levelSpectralRadius_of_not_isRootedStar`,
  `levelSpectralRadius_starGraph_lt_of_not_isRootedStar`,
  `levelSpectralRadius_eq_sqrt_card_sub_one_iff_isRootedStar`,
  `IsRootedPath.levelSpectralRadius_eq_inv_cosh_sub_one`, `levelSpectralRadius_le_pathGraph`,
  `levelSpectralRadius_le_inv_cosh_sub_one`,
  `levelSpectralRadius_lt_pathGraph_of_not_isRootedPath`,
  `levelSpectralRadius_eq_pathGraph_iff_isRootedPath`.
- **Quotient and Lupas bounds**: `quotientRoot_le_levelSpectralRadius`,
  `sup_quotientRoot_le_levelSpectralRadius`,
  `sq_levelEigenvalues_le_card_sub_one_div_card_mul_sumSqLevelDiff`,
  `sq_le_card_sub_one_div_card_mul_sumSqLevelDiff_of_mem_levelSpectrum`,
  `levelEigenvalues_zero_mem_Icc`, `levelEigenvalues_last_mem_Icc`,
  `levelEigenvalues_mem_Icc_of_mem_Icc`, `levelSpectrum_subset_Icc`.

## Source correspondence

Corresponds to `arXiv:2309.11194v1` (`main.tex`, Subsection 2.1,
lines 231–540):
- Lemma 2 (`\label{Lem:EqLB}`, lines 231–260): `exists_equiv_antitone_vertexLevel`,
  `levelRowSum_sub_levelRowSum_eq`, `levelRowSum_sub_levelRowSum_ge`,
  `levelRowSum_sub_levelRowSum_eq_iff`.
- Theorem 2 (`\label{Thm:FirstB}`, lines 267–305):
  `two_div_card_mul_levelIndex_le_levelSpectralRadius`, `levelSpectralRadius_le_sup_levelRowSum`,
  `two_div_card_mul_levelIndex_eq_levelSpectralRadius_iff`.
- Theorem 3 (lines 308–328): `two_div_card_mul_levelIndex_le_sqrt_mean_sq_levelRowSum`,
  `sqrt_mean_sq_levelRowSum_le_levelSpectralRadius`.
- Theorem 4 (lines 337–344): `levelRowSum_pos`, `sum_levelRowSum_sq_pos`,
  `sum_secondLevelRowSum_pos`, `sqrt_sum_sq_secondLevelRowSum_div_sum_sq_levelRowSum_eq`,
  `sum_sq_secondLevelRowSum_le_sq_levelSpectralRadius_mul_sum_sq_levelRowSum`,
  `sqrt_sum_sq_secondLevelRowSum_div_le_levelSpectralRadius`.
- Theorem 5 (lines 349–364): `levelSpectralRadius_starGraph`, `IsRootedStar.levelSpectralRadius_eq`,
  `sqrt_card_sub_one_le_levelSpectralRadius`, `levelSpectralRadius_starGraph_le`,
  `sqrt_card_sub_one_lt_levelSpectralRadius_of_not_isRootedStar`,
  `levelSpectralRadius_starGraph_lt_of_not_isRootedStar`,
  `levelSpectralRadius_eq_sqrt_card_sub_one_iff_isRootedStar`.
- Theorem 6 (`\label{Thm:Pathmaxim}`, lines 387–407):
  `IsRootedPath.levelSpectralRadius_eq_inv_cosh_sub_one`, `levelSpectralRadius_le_pathGraph`,
  `levelSpectralRadius_le_inv_cosh_sub_one`,
  `levelSpectralRadius_lt_pathGraph_of_not_isRootedPath`,
  `levelSpectralRadius_eq_pathGraph_iff_isRootedPath`.
- Theorem 7 (lines 413–453): `quotientRoot_le_levelSpectralRadius`,
  `sup_quotientRoot_le_levelSpectralRadius`.
- Theorem 8 (lines 462–487): `sq_levelEigenvalues_le_card_sub_one_div_card_mul_sumSqLevelDiff`,
  `sq_le_card_sub_one_div_card_mul_sumSqLevelDiff_of_mem_levelSpectrum`.
- Theorem 9 (`\label{Thm:Lupas}`, lines 492–532) and Display (2) (`\label{Equ:Lupas}`,
  lines 536–539): `levelEigenvalues_zero_mem_Icc`, `levelEigenvalues_last_mem_Icc`,
  `levelEigenvalues_mem_Icc_of_mem_Icc`, `levelSpectrum_subset_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_11194

/-! ### 1. Level-Ordered Row-Sum Differences -/

section RowSumDifferences

variable {V : Type*}

/-- Every finite rooted graph admits a vertex enumeration in which vertex levels are nonincreasing.
-/
theorem exists_equiv_antitone_vertexLevel [Fintype V] (G : SimpleGraph V) (r : V) :
    ∃ v : Fin (Fintype.card V) ≃ V, Antitone (fun j ↦ vertexLevel G r (v j)) := by
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin (Fintype.card V) → ℕ := fun j ↦ vertexLevel G r (e₀ j)
  refine ⟨(Tuple.sortDesc f).trans e₀, fun a b hab ↦ ?_⟩
  exact Tuple.antitone_sortDesc f hab

private lemma card_Iio_fin {n : ℕ} (m : Fin n) : (Finset.Iio m).card = m.val := by
  rw [Fin.card_Iio]

private lemma card_Ioi_fin {n : ℕ} (m : Fin n) : (Finset.Ioi m).card = n - 1 - m.val := by
  rw [Fin.card_Ioi]

private lemma card_Ioo_fin {n : ℕ} {i k : Fin n} (hik : i < k) :
    (Finset.Ioo i k).card = k.val - i.val - 1 := by
  have hdisj : Disjoint (Finset.Iic i) (Finset.Ioo i k) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_Iic, Finset.mem_Ioo, Fin.le_def, Fin.lt_def] at hj₁ hj₂; omega
  have hunion : Finset.Iic i ∪ Finset.Ioo i k = Finset.Iio k := by
    ext j; simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioo, Finset.mem_Iio,
      Fin.le_def, Fin.lt_def]
    have hij : i.val < k.val := hik
    omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Fin.card_Iic, Fin.card_Iio] at hcard
  omega

private lemma levelRowSum_eq_of_antitone [Fintype V] (G : SimpleGraph V) (r : V)
    {v : Fin (Fintype.card V) ≃ V} (hv : Antitone (fun j ↦ vertexLevel G r (v j)))
    (m : Fin (Fintype.card V)) :
    levelRowSum G r (v m) =
      ((Fintype.card V : ℝ) - 2 * ((m.val : ℝ) + 1) + 1) * (vertexLevel G r (v m) : ℝ) +
        (∑ j ∈ Finset.Iio m, (vertexLevel G r (v j) : ℝ)) -
        (∑ j ∈ Finset.Ioi m, (vertexLevel G r (v j) : ℝ)) := by
  let l : Fin (Fintype.card V) → ℝ := fun j ↦ (vertexLevel G r (v j) : ℝ)
  have hl_anti : Antitone l := fun a b hab ↦ Nat.cast_le.mpr (hv hab)
  have hrow : levelRowSum G r (v m) = ∑ j : Fin (Fintype.card V), |l m - l j| := by
    rw [levelRowSum_def]
    exact (Fintype.sum_equiv v _ _ fun j ↦ by simp [levelMatrix_apply, l]).symm
  have hpt : ∀ j : Fin (Fintype.card V),
      |l m - l j| = (if j < m then l j - l m else 0) + (if m < j then l m - l j else 0) :=
    fun j ↦ by
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · have hle : l m ≤ l j := hl_anti hlt.le
        simp only [hlt, ↓reduceIte, not_lt.mpr hlt.le, add_zero]
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      · simp
      · have hle : l j ≤ l m := hl_anti hgt.le
        simp only [not_lt.mpr hgt.le, ↓reduceIte, hgt, zero_add]
        exact abs_of_nonneg (sub_nonneg.mpr hle)
  have hsum : ∑ j : Fin (Fintype.card V), |l m - l j| =
      (∑ j ∈ Finset.Iio m, (l j - l m)) + (∑ j ∈ Finset.Ioi m, (l m - l j)) := by
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter]
    congr 1 <;> refine Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hrow, hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, card_Iio_fin, card_Ioi_fin, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (by have := m.isLt; omega : m.val ≤ Fintype.card V - 1),
    Nat.cast_sub (by have := m.isLt; omega : 1 ≤ Fintype.card V), Nat.cast_one]
  dsimp only [l]; ring

/-- Exact formula for `levelRowSum G r (v i) - levelRowSum G r (v k)` when `v` orders vertices
antitonely by level and `i < k`. -/
theorem levelRowSum_sub_levelRowSum_eq [Fintype V] {G : SimpleGraph V} {r : V}
    {v : Fin (Fintype.card V) ≃ V} (hv : Antitone (fun j ↦ vertexLevel G r (v j)))
    {i k : Fin (Fintype.card V)} (hik : i < k) :
    levelRowSum G r (v i) - levelRowSum G r (v k) =
      ((Fintype.card V : ℝ) - 2 * ((i.val : ℝ) + 1)) * (vertexLevel G r (v i) : ℝ) -
        2 * (∑ j ∈ Finset.Ioo i k, (vertexLevel G r (v j) : ℝ)) -
        ((Fintype.card V : ℝ) - 2 * ((k.val : ℝ) + 1) + 2) * (vertexLevel G r (v k) : ℝ) := by
  let l : Fin (Fintype.card V) → ℝ := fun j ↦ (vertexLevel G r (v j) : ℝ)
  have hi_split : ∑ j ∈ Finset.Ioi i, l j =
      (∑ j ∈ Finset.Ioo i k, l j) + l k + (∑ j ∈ Finset.Ioi k, l j) := by
    have hIoi : Finset.Ioi i = insert k (Finset.Ioo i k ∪ Finset.Ioi k) := by
      ext j; simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo,
        Fin.lt_def]
      rw [Fin.ext_iff]; have : i.val < k.val := hik; omega
    have hk_not : k ∉ Finset.Ioo i k ∪ Finset.Ioi k := by
      simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioi, Fin.lt_def]; omega
    have hdisj : Disjoint (Finset.Ioo i k) (Finset.Ioi k) :=
      Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
        simp only [Finset.mem_Ioo, Finset.mem_Ioi, Fin.lt_def] at hj₁ hj₂; omega
    rw [hIoi, Finset.sum_insert hk_not, Finset.sum_union hdisj]; ring
  have hk_split : ∑ j ∈ Finset.Iio k, l j =
      (∑ j ∈ Finset.Iio i, l j) + l i + (∑ j ∈ Finset.Ioo i k, l j) := by
    have hIio : Finset.Iio k = insert i (Finset.Iio i ∪ Finset.Ioo i k) := by
      ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo,
        Fin.lt_def]
      rw [Fin.ext_iff]; have : i.val < k.val := hik; omega
    have hi_not : i ∉ Finset.Iio i ∪ Finset.Ioo i k := by
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioo, Fin.lt_def]; omega
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioo i k) :=
      Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
        simp only [Finset.mem_Iio, Finset.mem_Ioo, Fin.lt_def] at hj₁ hj₂; omega
    rw [hIio, Finset.sum_insert hi_not, Finset.sum_union hdisj]; ring
  rw [levelRowSum_eq_of_antitone G r hv i, levelRowSum_eq_of_antitone G r hv k]
  change _ - _ = _
  rw [show (∑ j ∈ Finset.Ioi i, (vertexLevel G r (v j) : ℝ)) = _ from hi_split,
    show (∑ j ∈ Finset.Iio k, (vertexLevel G r (v j) : ℝ)) = _ from hk_split]
  dsimp only [l]; ring

private lemma levelRowSum_sub_gap_eq [Fintype V] {G : SimpleGraph V} {r : V}
    {v : Fin (Fintype.card V) ≃ V} (hv : Antitone (fun j ↦ vertexLevel G r (v j)))
    {i k : Fin (Fintype.card V)} (hik : i < k) :
    (levelRowSum G r (v i) - levelRowSum G r (v k)) -
        ((Fintype.card V : ℝ) - 2 * ((k.val : ℝ) + 1) + 2) *
          ((vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v k) : ℝ)) =
      2 * ∑ j ∈ Finset.Ioo i k,
        ((vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v j) : ℝ)) := by
  rw [levelRowSum_sub_levelRowSum_eq hv hik, Finset.sum_sub_distrib, Finset.sum_const,
    card_Ioo_fin hik, nsmul_eq_mul,
    Nat.cast_sub (by have : i.val < k.val := hik; omega : 1 ≤ k.val - i.val),
    Nat.cast_sub (by have : i.val < k.val := hik; omega : i.val ≤ k.val), Nat.cast_one]
  ring

/-- Linear lower bound on `levelRowSum G r (v i) - levelRowSum G r (v k)` when `v` orders vertices
antitonely by level and `i < k`. -/
theorem levelRowSum_sub_levelRowSum_ge [Fintype V] {G : SimpleGraph V} {r : V}
    {v : Fin (Fintype.card V) ≃ V} (hv : Antitone (fun j ↦ vertexLevel G r (v j)))
    {i k : Fin (Fintype.card V)} (hik : i < k) :
    ((Fintype.card V : ℝ) - 2 * ((k.val : ℝ) + 1) + 2) *
        ((vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v k) : ℝ)) ≤
      levelRowSum G r (v i) - levelRowSum G r (v k) := by
  have hnonneg : 0 ≤ 2 * ∑ j ∈ Finset.Ioo i k,
      ((vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v j) : ℝ)) :=
    mul_nonneg zero_le_two <| Finset.sum_nonneg fun j hj ↦ sub_nonneg.mpr <|
      Nat.cast_le.mpr (hv (Finset.mem_Ioo.mp hj).1.le)
  linarith [levelRowSum_sub_gap_eq hv hik]

/-- Equality holds in `levelRowSum_sub_levelRowSum_ge` if and only if all vertices from index `i`
through `k - 1` share the same level as `v i`. -/
theorem levelRowSum_sub_levelRowSum_eq_iff [Fintype V] {G : SimpleGraph V} {r : V}
    {v : Fin (Fintype.card V) ≃ V} (hv : Antitone (fun j ↦ vertexLevel G r (v j)))
    {i k : Fin (Fintype.card V)} (hik : i < k) :
    levelRowSum G r (v i) - levelRowSum G r (v k) =
        ((Fintype.card V : ℝ) - 2 * ((k.val : ℝ) + 1) + 2) *
          ((vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v k) : ℝ)) ↔
      ∀ j : Fin (Fintype.card V), i ≤ j → j < k →
        vertexLevel G r (v j) = vertexLevel G r (v i) := by
  have hgap := levelRowSum_sub_gap_eq hv hik
  have hterm : ∀ j ∈ Finset.Ioo i k,
      0 ≤ (vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v j) : ℝ) := fun j hj ↦
    sub_nonneg.mpr <| Nat.cast_le.mpr (hv (Finset.mem_Ioo.mp hj).1.le)
  constructor
  · intro heq j hij hjk
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · have hsum0 : ∑ m ∈ Finset.Ioo i k,
          ((vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v m) : ℝ)) = 0 := by linarith
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 j
        (Finset.mem_Ioo.mpr ⟨hlt, hjk⟩)
      have hj_real : (vertexLevel G r (v j) : ℝ) = (vertexLevel G r (v i) : ℝ) := by linarith
      exact_mod_cast hj_real
  · intro hall
    have hsum0 : ∑ m ∈ Finset.Ioo i k,
        ((vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v m) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        obtain ⟨him, hmk⟩ := Finset.mem_Ioo.mp hm
        rw [hall m him.le hmk, sub_self]
    linarith

end RowSumDifferences

/-! ### 2. Level-Index, Row-Sum, and Quadratic Row-Sum Spectral Bounds -/

section LevelIndexAndRowSumBounds

variable {V : Type*}

/-- Lower bound relating `levelIndex G r` to `levelSpectralRadius G r`:
`(2 / |V|) * levelIndex G r ≤ levelSpectralRadius G r`. -/
theorem two_div_card_mul_levelIndex_le_levelSpectralRadius [Fintype V] (G : SimpleGraph V)
    (r : V) :
    2 / (Fintype.card V : ℝ) * levelIndex G r ≤ levelSpectralRadius G r := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩)
  let ones : V → ℝ := fun _ ↦ 1
  have hones_dot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
    simp [dotProduct, ones]
  have hquad : ones ⬝ᵥ (levelMatrix G r *ᵥ ones) = 2 * levelIndex G r := by
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, ones, levelIndex_def]
    ring
  have hray := (isHermitian_levelMatrix G r).dotProduct_mulVec_le_perronRoot_mul_dotProduct ones
  rw [← levelSpectralRadius_eq_perronRoot, hquad, hones_dot] at hray
  rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
  exact hray

/-- Upper bound on `levelSpectralRadius G r` by the maximum vertex row sum `levelRowSum G r`. -/
theorem levelSpectralRadius_le_sup_levelRowSum [Fintype V] (G : SimpleGraph V) (r : V) :
    levelSpectralRadius G r ≤ Finset.univ.sup' ⟨r, Finset.mem_univ r⟩ (levelRowSum G r) := by
  classical
  have : Nonempty V := ⟨r⟩
  let ρ := levelSpectralRadius G r
  have hmem : ρ ∈ levelSpectrum G r := by
    rw [mem_levelSpectrum_iff_exists_levelEigenvalues]
    exact ⟨⟨0, Fintype.card_pos⟩, (levelSpectralRadius_eq_levelEigenvalues_zero G r).symm⟩
  rw [levelSpectrum_def] at hmem
  obtain ⟨x, hx0, hLx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  obtain ⟨v₀, hv₀_ne⟩ := Function.ne_iff.mp hx0
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ |x j|) ⟨v₀, Finset.mem_univ v₀⟩
  have hxi₀_pos : 0 < |x i₀| :=
    lt_of_lt_of_le (abs_pos.mpr hv₀_ne) (hi₀_max v₀ (Finset.mem_univ v₀))
  have hrow : ρ * |x i₀| ≤ levelRowSum G r i₀ * |x i₀| := by
    have heq := congrFun hLx i₀
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heq
    calc ρ * |x i₀|
        ≤ |ρ| * |x i₀| := mul_le_mul_of_nonneg_right (le_abs_self ρ) (abs_nonneg _)
      _ = |ρ * x i₀| := (abs_mul ρ (x i₀)).symm
      _ = |∑ j : V, levelMatrix G r i₀ j * x j| := by rw [heq]
      _ ≤ ∑ j : V, |levelMatrix G r i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, levelMatrix G r i₀ j * |x j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (levelMatrix_nonneg G r i₀ j)]
      _ ≤ ∑ j : V, levelMatrix G r i₀ j * |x i₀| := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j))
              (levelMatrix_nonneg G r i₀ j)
      _ = levelRowSum G r i₀ * |x i₀| := by rw [← Finset.sum_mul, levelRowSum_def]
  exact (le_of_mul_le_mul_right hrow hxi₀_pos).trans
    (Finset.le_sup' (levelRowSum G r) (Finset.mem_univ i₀))

/-- Equality `(2 / |V|) * levelIndex G r = levelSpectralRadius G r` holds for a finite rooted
tree `(G, r)` if and only if `Fintype.card V ≤ 2`. -/
theorem two_div_card_mul_levelIndex_eq_levelSpectralRadius_iff [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    2 / (Fintype.card V : ℝ) * levelIndex G r = levelSpectralRadius G r ↔ Fintype.card V ≤ 2 := by
  classical
  have : Nonempty V := hG.connected.nonempty
  have hcard_pos := Fintype.card_pos (α := V)
  constructor
  · intro heq
    by_contra hlt
    have hn3 : 3 ≤ Fintype.card V := by omega
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let ones : V → ℝ := fun _ ↦ 1
    have hones_dot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [dotProduct, ones]
    have hquad : ones ⬝ᵥ (levelMatrix G r *ᵥ ones) = 2 * levelIndex G r := by
      simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, ones, levelIndex_def]; ring
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hray_eq : ones ⬝ᵥ (levelMatrix G r *ᵥ ones) =
        Matrix.perronRoot (levelMatrix G r) * (ones ⬝ᵥ ones) := by
      rw [hquad, hones_dot, ← levelSpectralRadius_eq_perronRoot, ← heq]
      field_simp [hn_ne]
    have heig : levelMatrix G r *ᵥ ones = Matrix.perronRoot (levelMatrix G r) • ones :=
      ((isHermitian_levelMatrix G r).mulVec_eq_perronRoot_smul_iff_dotProduct_mulVec_eq ones).mpr
        hray_eq
    have hrow_const : ∀ u w : V, levelRowSum G r u = levelRowSum G r w := fun u w ↦ by
      have hu := congrFun heig u
      have hw := congrFun heig w
      simp only [Matrix.mulVec, dotProduct, mul_one, ones, Pi.smul_apply, smul_eq_mul] at hu hw
      rw [levelRowSum_def, levelRowSum_def, hu, hw]
    obtain ⟨v, hv⟩ := exists_equiv_antitone_vertexLevel G r
    let n := Fintype.card V
    let last : Fin n := ⟨n - 1, by omega⟩
    have hv_last : vertexLevel G r (v last) = 0 := by
      have hle := hv (show v.symm r ≤ last from by rw [Fin.le_def]; dsimp only [last]; omega)
      dsimp only at hle
      rw [v.apply_symm_apply, vertexLevel_self] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hlast_eq_r : v last = r := (vertexLevel_eq_zero_iff hG).mp hv_last
    have hv0_pos : 0 < vertexLevel G r (v ⟨0, by omega⟩) := by
      refine vertexLevel_pos_of_ne hG fun h0 ↦ ?_
      have heq0 : (⟨0, by omega⟩ : Fin n) = last := v.injective (h0.trans hlast_eq_r.symm)
      have hval := congrArg Fin.val heq0
      dsimp only [last] at hval; omega
    have hex_jump : ∃ k : Fin n, 0 < k.val ∧
        vertexLevel G r (v k) < vertexLevel G r (v ⟨k.val - 1, by omega⟩) := by
      by_contra hno
      push Not at hno
      have hconst : ∀ m : ℕ, ∀ hm : m < n,
          vertexLevel G r (v ⟨m, hm⟩) = vertexLevel G r (v ⟨0, by omega⟩) := fun m ↦ by
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hle1 : vertexLevel G r (v ⟨m + 1, hm⟩) ≤
              vertexLevel G r (v ⟨m, by omega⟩) := hv (Fin.mk_le_mk.mpr (Nat.le_succ m))
          have hle2 := hno ⟨m + 1, hm⟩ (Nat.zero_lt_succ m)
          dsimp only at hle2
          have hge : vertexLevel G r (v ⟨m, by omega⟩) ≤
              vertexLevel G r (v ⟨m + 1, hm⟩) := by simpa using hle2
          exact (le_antisymm hle1 hge).trans (ih (by omega))
      have h0 := hconst (n - 1) (by omega)
      change vertexLevel G r (v last) = vertexLevel G r (v ⟨0, by omega⟩) at h0
      omega
    obtain ⟨k, hk_pos, hk_lt⟩ := hex_jump
    have hk_half : 2 * k.val = n := by
      let i : Fin n := ⟨k.val - 1, by omega⟩
      have hik : i < k := Fin.mk_lt_mk.mpr (by omega)
      have hdiff := levelRowSum_sub_levelRowSum_eq hv hik
      have hIoo : Finset.Ioo i k = ∅ := by
        ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        rw [Fin.lt_def, Fin.lt_def]; dsimp only [i]; omega
      rw [hrow_const (v i) (v k), sub_self, hIoo, Finset.sum_empty, mul_zero, sub_zero] at hdiff
      have hsub_ne : (vertexLevel G r (v i) : ℝ) - (vertexLevel G r (v k) : ℝ) ≠ 0 := by
        have hk_real : (vertexLevel G r (v k) : ℝ) < (vertexLevel G r (v i) : ℝ) := by
          exact_mod_cast hk_lt
        linarith
      have hcoef_eq : ((n : ℝ) - 2 * ((i.val : ℝ) + 1)) = (n : ℝ) - 2 * (k.val : ℝ) := by
        dsimp only [i]; rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring
      have hcoef2_eq : ((n : ℝ) - 2 * ((k.val : ℝ) + 1) + 2) = (n : ℝ) - 2 * (k.val : ℝ) := by
        ring
      rw [hcoef_eq, hcoef2_eq, ← mul_sub] at hdiff
      have hzero : (n : ℝ) - 2 * (k.val : ℝ) = 0 :=
        (mul_eq_zero.mp hdiff.symm).resolve_right hsub_ne
      have : (2 * k.val : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast this
    have hk_lt_last : k.val < n - 1 := by omega
    have htail : ∀ d : ℕ, ∀ hd : k.val + d < n,
        vertexLevel G r (v ⟨k.val + d, hd⟩) = vertexLevel G r (v k) := fun d ↦ by
      induction d with
      | zero => intro hd; rfl
      | succ d ih =>
        intro hd
        let m : Fin n := ⟨k.val + d + 1, hd⟩
        let m_prev : Fin n := ⟨k.val + d, by omega⟩
        have hmm : m_prev < m := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
        have hdiff := levelRowSum_sub_levelRowSum_eq hv hmm
        have hIoo : Finset.Ioo m_prev m = ∅ := by
          ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
          rw [Fin.lt_def, Fin.lt_def]; dsimp only [m_prev, m]; omega
        rw [hrow_const (v m_prev) (v m), sub_self, hIoo, Finset.sum_empty, mul_zero,
          sub_zero] at hdiff
        have hcoef1 : ((n : ℝ) - 2 * ((m_prev.val : ℝ) + 1)) = (n : ℝ) - 2 * (m.val : ℝ) := by
          dsimp only [m_prev, m]; push_cast; ring
        have hcoef2 : ((n : ℝ) - 2 * ((m.val : ℝ) + 1) + 2) = (n : ℝ) - 2 * (m.val : ℝ) := by
          ring
        rw [hcoef1, hcoef2, ← mul_sub] at hdiff
        have hcoef_ne : (n : ℝ) - 2 * (m.val : ℝ) ≠ 0 := by
          have hm_gt : k.val < m.val := by dsimp only [m]; omega
          have hm_real : (k.val : ℝ) < (m.val : ℝ) := by exact_mod_cast hm_gt
          have hn_real : (n : ℝ) = 2 * (k.val : ℝ) := by exact_mod_cast hk_half.symm
          linarith
        have hsub0 : (vertexLevel G r (v m_prev) : ℝ) - (vertexLevel G r (v m) : ℝ) = 0 :=
          (mul_eq_zero.mp hdiff.symm).resolve_left hcoef_ne
        have heq_m : vertexLevel G r (v m) = vertexLevel G r (v m_prev) := by
          exact_mod_cast (by linarith : (vertexLevel G r (v m) : ℝ) = vertexLevel G r (v m_prev))
        exact heq_m.trans (ih (by omega))
    have hvk_eq := htail (n - 1 - k.val) (by omega)
    have hidx : (⟨k.val + (n - 1 - k.val), by omega⟩ : Fin n) = last := by
      ext; dsimp only [last]; omega
    rw [hidx, hv_last] at hvk_eq
    have hvk_r : v k = r := (vertexLevel_eq_zero_iff hG).mp hvk_eq.symm
    have hkinj : k = last := v.injective (hvk_r.trans hlast_eq_r.symm)
    have hkval := congrArg Fin.val hkinj
    dsimp only [last] at hkval; omega
  · intro hcard
    rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with hc | hc
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc.le
      have hLI0 : levelIndex G r = 0 := by
        rw [levelIndex_def]
        simp [levelMatrix_apply, Subsingleton.elim _ r]
      rw [hLI0, mul_zero,
        levelSpectralRadius_eq_card_sub_one_mul_maxLevel_of_card_le_two hG r hcard, hc]
      simp
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hwr⟩ := exists_ne r
      have huniv : (Finset.univ : Finset V) = {r, w} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_pair hwr.symm, Finset.card_univ, hc])).symm
      have hw1 : vertexLevel G r w = 1 := by
        rw [vertexLevel_def, SimpleGraph.dist_eq_one_iff_adj]
        obtain ⟨p⟩ := hG.connected.preconnected r w
        cases p with
        | nil => exact absurd rfl hwr.symm
        | @cons _ z _ hadj _ =>
          rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ z) with rfl | hzw
          · exact absurd rfl hadj.ne
          · rwa [Finset.mem_singleton.mp hzw] at hadj
      have hmax : maxLevel G r = 1 := by
        refine le_antisymm (Finset.sup_le fun u _ ↦ ?_) ?_
        · rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ u) with rfl | huw
          · simp
          · rw [Finset.mem_singleton.mp huw, hw1]
        · exact hw1 ▸ vertexLevel_le_maxLevel G r w
      have hLI1 : levelIndex G r = 1 := by
        rw [levelIndex_def, huniv, Finset.sum_pair hwr.symm, Finset.sum_pair hwr.symm,
          Finset.sum_pair hwr.symm]
        simp [levelMatrix_apply, hw1]
      rw [hLI1, levelSpectralRadius_eq_card_sub_one_mul_maxLevel_of_card_le_two hG r hcard,
        hc, hmax]
      norm_num

private lemma dotProduct_mulVec_self_le_sq_levelSpectralRadius [Fintype V] (G : SimpleGraph V)
    (r : V) (x : V → ℝ) :
    (levelMatrix G r *ᵥ x) ⬝ᵥ (levelMatrix G r *ᵥ x) ≤ levelSpectralRadius G r ^ 2 * (x ⬝ᵥ x) := by
  classical
  let L := levelMatrix G r
  let hH := isHermitian_levelMatrix G r
  let b := hH.eigenvectorBasis
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let w : EuclideanSpace ℝ V := WithLp.toLp 2 (L *ᵥ x)
  have hu_dot : x ⬝ᵥ x = ∑ i : V, (b.repr u i) ^ 2 := by
    have hinner : ⟪u, u⟫ = x ⬝ᵥ x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hparseval := b.sum_sq_norm_inner_right u
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [← hinner, real_inner_self_eq_norm_sq, ← hparseval]
  have hw_dot : (L *ᵥ x) ⬝ᵥ (L *ᵥ x) = ∑ i : V, (b.repr w i) ^ 2 := by
    have hinner : ⟪w, w⟫ = (L *ᵥ x) ⬝ᵥ (L *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hparseval := b.sum_sq_norm_inner_right w
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [← hinner, real_inner_self_eq_norm_sq, ← hparseval]
  have hrepr : ∀ i : V, b.repr w i = hH.eigenvalues i * b.repr u i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    change (L *ᵥ x) ⬝ᵥ star (b i).ofLp = hH.eigenvalues i * (x ⬝ᵥ star (b i).ofLp)
    simp only [star_trivial]
    calc (L *ᵥ x) ⬝ᵥ (b i).ofLp
        = (b i).ofLp ⬝ᵥ (L *ᵥ x) := dotProduct_comm _ _
      _ = ((b i).ofLp ᵥ* L) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
      _ = (Lᵀ *ᵥ (b i).ofLp) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
      _ = (L *ᵥ (b i).ofLp) ⬝ᵥ x := by rw [(isSymm_levelMatrix G r).eq]
      _ = (hH.eigenvalues i • (b i).ofLp) ⬝ᵥ x := by rw [hH.mulVec_eigenvectorBasis i]
      _ = hH.eigenvalues i * ((b i).ofLp ⬝ᵥ x) := by rw [smul_dotProduct, smul_eq_mul]
      _ = hH.eigenvalues i * (x ⬝ᵥ (b i).ofLp) := by rw [dotProduct_comm]
  rw [hw_dot, hu_dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hrepr i, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs := hH.abs_eigenvalues_le_perronRoot i
  rw [← levelSpectralRadius_eq_perronRoot] at habs
  exact (sq_abs (hH.eigenvalues i)).symm ▸
    pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Cauchy–Schwarz comparison between the level-index lower bound and the root-mean-square
row-sum lower bound. -/
theorem two_div_card_mul_levelIndex_le_sqrt_mean_sq_levelRowSum [Fintype V]
    (G : SimpleGraph V) (r : V) :
    2 / (Fintype.card V : ℝ) * levelIndex G r ≤
      Real.sqrt (1 / (Fintype.card V : ℝ) * ∑ j : V, levelRowSum G r j ^ 2) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hLI_nn : 0 ≤ levelIndex G r := by
    rw [levelIndex_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      levelMatrix_nonneg G r _ _) zero_le_two
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := levelRowSum G r)
  rw [Finset.card_univ, ← two_mul_levelIndex_eq_sum_levelRowSum] at hcs
  have hsq_le : (2 / (Fintype.card V : ℝ) * levelIndex G r) ^ 2 ≤
      1 / (Fintype.card V : ℝ) * ∑ j : V, levelRowSum G r j ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hcs (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2)
    have hlhs : (2 * levelIndex G r) ^ 2 / (Fintype.card V : ℝ) ^ 2 =
        (2 / (Fintype.card V : ℝ) * levelIndex G r) ^ 2 := by ring
    have hrhs : (Fintype.card V : ℝ) * (∑ j : V, levelRowSum G r j ^ 2) / (Fintype.card V : ℝ) ^ 2 =
        1 / (Fintype.card V : ℝ) * ∑ j : V, levelRowSum G r j ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  calc 2 / (Fintype.card V : ℝ) * levelIndex G r
      = Real.sqrt ((2 / (Fintype.card V : ℝ) * levelIndex G r) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (1 / (Fintype.card V : ℝ) * ∑ j : V, levelRowSum G r j ^ 2) :=
          Real.sqrt_le_sqrt hsq_le

/-- Root-mean-square row-sum lower bound on `levelSpectralRadius G r`. -/
theorem sqrt_mean_sq_levelRowSum_le_levelSpectralRadius [Fintype V] (G : SimpleGraph V) (r : V) :
    Real.sqrt (1 / (Fintype.card V : ℝ) * ∑ j : V, levelRowSum G r j ^ 2) ≤
      levelSpectralRadius G r := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩)
  let ones : V → ℝ := fun _ ↦ 1
  have hdot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [dotProduct, ones]
  have hLones : (levelMatrix G r *ᵥ ones) ⬝ᵥ (levelMatrix G r *ᵥ ones) =
      ∑ j : V, levelRowSum G r j ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, mul_one, ones, levelRowSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  have hbound := dotProduct_mulVec_self_le_sq_levelSpectralRadius G r ones
  rw [hLones, hdot] at hbound
  have hdiv : 1 / (Fintype.card V : ℝ) * ∑ j : V, levelRowSum G r j ^ 2 ≤
      levelSpectralRadius G r ^ 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]; exact hbound
  calc Real.sqrt (1 / (Fintype.card V : ℝ) * ∑ j : V, levelRowSum G r j ^ 2)
      ≤ Real.sqrt (levelSpectralRadius G r ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = levelSpectralRadius G r := Real.sqrt_sq (levelSpectralRadius_nonneg G r)

/-- On any nontrivial finite rooted tree `(G, r)`, every vertex has strictly positive row sum
`levelRowSum G r u`. -/
theorem levelRowSum_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree)
    (r u : V) : 0 < levelRowSum G r u := by
  rw [levelRowSum_def]
  by_cases hur : u = r
  · subst hur
    obtain ⟨w, hwr⟩ := exists_ne u
    have hpos : 0 < levelMatrix G u u w := by
      rw [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_pos.mpr (vertexLevel_pos_of_ne hG hwr)
    exact lt_of_lt_of_le hpos <| Finset.single_le_sum
      (fun v _ ↦ levelMatrix_nonneg G u u v) (Finset.mem_univ w)
  · have hpos : 0 < levelMatrix G r u r := by
      rw [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, sub_zero,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_pos.mpr (vertexLevel_pos_of_ne hG hur)
    exact lt_of_lt_of_le hpos <| Finset.single_le_sum
      (fun v _ ↦ levelMatrix_nonneg G r u v) (Finset.mem_univ r)

/-- On any nontrivial finite rooted tree `(G, r)`, `∑ j, levelRowSum G r j ^ 2 > 0`. -/
theorem sum_levelRowSum_sq_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : 0 < ∑ j : V, levelRowSum G r j ^ 2 :=
  Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (levelRowSum_pos hG r j)) ⟨r, Finset.mem_univ r⟩

/-- On any nontrivial finite rooted tree `(G, r)`, `∑ i, secondLevelRowSum G r i > 0`. -/
theorem sum_secondLevelRowSum_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) : 0 < ∑ i : V, secondLevelRowSum G r i := by
  rw [sum_secondLevelRowSum_eq_sum_levelRowSum_sq]
  exact sum_levelRowSum_sq_pos hG r

/-- Equivalence of the two denominator forms under the square root in the second-iterated row-sum
lower bound. -/
theorem sqrt_sum_sq_secondLevelRowSum_div_sum_sq_levelRowSum_eq [Fintype V]
    (G : SimpleGraph V) (r : V) :
    Real.sqrt ((∑ i : V, secondLevelRowSum G r i ^ 2) / (∑ j : V, levelRowSum G r j ^ 2)) =
      Real.sqrt ((∑ i : V, secondLevelRowSum G r i ^ 2) / (∑ i : V, secondLevelRowSum G r i)) :=
  by rw [sum_secondLevelRowSum_eq_sum_levelRowSum_sq]

/-- Division-free second-iterated row-sum bound for `levelSpectralRadius G r`. -/
theorem sum_sq_secondLevelRowSum_le_sq_levelSpectralRadius_mul_sum_sq_levelRowSum [Fintype V]
    (G : SimpleGraph V) (r : V) :
    ∑ i : V, secondLevelRowSum G r i ^ 2 ≤
      levelSpectralRadius G r ^ 2 * ∑ j : V, levelRowSum G r j ^ 2 := by
  let x := levelRowSum G r
  have hLx : (levelMatrix G r *ᵥ x) ⬝ᵥ (levelMatrix G r *ᵥ x) =
      ∑ i : V, secondLevelRowSum G r i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, secondLevelRowSum_def, x]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hxx : x ⬝ᵥ x = ∑ j : V, levelRowSum G r j ^ 2 := by
    simp only [dotProduct, x]; exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  have hbound := dotProduct_mulVec_self_le_sq_levelSpectralRadius G r x
  rwa [hLx, hxx] at hbound

/-- Second-iterated row-sum lower bound on `levelSpectralRadius G r`. -/
theorem sqrt_sum_sq_secondLevelRowSum_div_le_levelSpectralRadius [Fintype V]
    (G : SimpleGraph V) (r : V) :
    Real.sqrt ((∑ i : V, secondLevelRowSum G r i ^ 2) / (∑ j : V, levelRowSum G r j ^ 2)) ≤
      levelSpectralRadius G r := by
  have hsum_nn : 0 ≤ ∑ j : V, levelRowSum G r j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · rw [← hzero, div_zero, Real.sqrt_zero]
    exact levelSpectralRadius_nonneg G r
  · have hdiv : (∑ i : V, secondLevelRowSum G r i ^ 2) / (∑ j : V, levelRowSum G r j ^ 2) ≤
        levelSpectralRadius G r ^ 2 :=
      (div_le_iff₀ hpos).mpr
        (sum_sq_secondLevelRowSum_le_sq_levelSpectralRadius_mul_sum_sq_levelRowSum G r)
    calc Real.sqrt ((∑ i : V, secondLevelRowSum G r i ^ 2) / (∑ j : V, levelRowSum G r j ^ 2))
        ≤ Real.sqrt (levelSpectralRadius G r ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = levelSpectralRadius G r := Real.sqrt_sq (levelSpectralRadius_nonneg G r)

end LevelIndexAndRowSumBounds

/-! ### 3. Extremal Rooted Trees for `levelSpectralRadius` -/

section ExtremalTrees

variable {V : Type*}

private lemma vertexLevel_starGraph_self (r : V) :
    vertexLevel (SimpleGraph.starGraph r) r r = 0 :=
  vertexLevel_self _ r

private lemma vertexLevel_starGraph_ne {r v : V} (hvr : v ≠ r) :
    vertexLevel (SimpleGraph.starGraph r) r v = 1 := by
  rw [vertexLevel_def, SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.starGraph_adj]
  exact ⟨Ne.symm hvr, Or.inl rfl⟩

/-- Exact level spectral radius `√(|V| - 1)` of the rooted star `SimpleGraph.starGraph r`. -/
theorem levelSpectralRadius_starGraph [Fintype V] (r : V) :
    levelSpectralRadius (SimpleGraph.starGraph r) r = Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) := by
  classical
  have : Nonempty V := ⟨r⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨r, fun v ↦ Subsingleton.elim v r⟩
    have hL0 : levelMatrix (SimpleGraph.starGraph r) r = 0 := by
      ext u v; rw [Subsingleton.elim u v, levelMatrix_self, Matrix.zero_apply]
    rw [levelSpectralRadius_def, hL0, Matrix.realSpectralRadius_zero, hc]
    simp
  · have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr hnt
    let c : ℝ := Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hc_sq : c * c = ((Fintype.card V - 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    let x : V → ℝ := fun v ↦ if v = r then c else 1
    have hx_pos : ∀ v : V, 0 < x v := fun v ↦ by
      dsimp only [x]; split_ifs <;> positivity
    have heig : levelMatrix (SimpleGraph.starGraph r) r *ᵥ x = c • x := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, levelMatrix_apply]
      by_cases hur : u = r
      · subst hur
        have hterm : ∀ v : V,
            |(vertexLevel (SimpleGraph.starGraph u) u u : ℝ) -
                (vertexLevel (SimpleGraph.starGraph u) u v : ℝ)| * x v =
              if v = u then 0 else 1 := fun v ↦ by
          by_cases hvu : v = u
          · subst hvu; simp
          · rw [vertexLevel_starGraph_self, vertexLevel_starGraph_ne hvu]
            dsimp only [x]; simp only [hvu, ↓reduceIte]; norm_num
        have hsum : (∑ v : V, if v = u then (0 : ℝ) else 1) =
            ∑ _v ∈ Finset.univ.erase u, (1 : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun v hv ↦ by
            simp only [(Finset.mem_erase.mp hv).1, ↓reduceIte]
        simp_rw [hterm]
        rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          nsmul_eq_mul, mul_one, ← hc_sq]
        dsimp only [x]; simp only [↓reduceIte]
      · have hterm : ∀ v : V,
            |(vertexLevel (SimpleGraph.starGraph r) r u : ℝ) -
                (vertexLevel (SimpleGraph.starGraph r) r v : ℝ)| * x v =
              if v = r then c else 0 := fun v ↦ by
          by_cases hvr : v = r
          · subst hvr
            rw [vertexLevel_starGraph_ne hur, vertexLevel_starGraph_self]
            dsimp only [x]; simp only [↓reduceIte]; norm_num
          · rw [vertexLevel_starGraph_ne hur, vertexLevel_starGraph_ne hvr]
            simp only [hvr, ↓reduceIte]; norm_num
        simp_rw [hterm]
        rw [Finset.sum_eq_single r (fun v _ hv ↦ by simp only [hv, ↓reduceIte]) (by simp)]
        simp only [↓reduceIte]
        dsimp only [x]; simp only [hur, ↓reduceIte, mul_one]
    rw [levelSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (levelMatrix_nonneg (SimpleGraph.starGraph r) r) hx_pos heig

/-- Every rooted star has level spectral radius `√(|V| - 1)`. -/
theorem IsRootedStar.levelSpectralRadius_eq [Fintype V] {G : SimpleGraph V} {r : V}
    (h : IsRootedStar G r) :
    levelSpectralRadius G r = Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [isRootedStar_iff.mp h, levelSpectralRadius_starGraph]

private lemma levelMatrix_starGraph_le {G : SimpleGraph V} (hG : G.IsTree) (r u v : V) :
    levelMatrix (SimpleGraph.starGraph r) r u v ≤ levelMatrix G r u v := by
  by_cases hur : u = r
  · subst hur
    by_cases hvr : v = u
    · subst hvr; simp
    · rw [levelMatrix_apply, vertexLevel_starGraph_self, vertexLevel_starGraph_ne hvr]
      rw [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _)]
      norm_num
      exact_mod_cast vertexLevel_pos_of_ne hG hvr
  · by_cases hvr : v = r
    · subst hvr
      rw [levelMatrix_apply, vertexLevel_starGraph_ne hur, vertexLevel_starGraph_self]
      rw [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, sub_zero,
        abs_of_nonneg (Nat.cast_nonneg _)]
      norm_num
      exact_mod_cast vertexLevel_pos_of_ne hG hur
    · rw [levelMatrix_apply, vertexLevel_starGraph_ne hur, vertexLevel_starGraph_ne hvr]
      norm_num

/-- Lower bound `levelSpectralRadius (SimpleGraph.starGraph r) r ≤ levelSpectralRadius G r` for
any finite rooted tree `(G, r)`. -/
theorem levelSpectralRadius_starGraph_le [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) :
    levelSpectralRadius (SimpleGraph.starGraph r) r ≤ levelSpectralRadius G r := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [levelSpectralRadius_starGraph,
      Fintype.card_eq_one_iff.mpr ⟨r, fun v ↦ Subsingleton.elim v r⟩]
    simp [levelSpectralRadius_nonneg]
  · let S := SimpleGraph.starGraph r
    have hS : S.IsTree := SimpleGraph.isTree_starGraph r
    let y := levelPerronVec S r
    have hy1 : y ⬝ᵥ y = 1 := levelPerronVec_dotProduct_self hS r
    have hy_S : y ⬝ᵥ (levelMatrix S r *ᵥ y) = levelSpectralRadius S r := by
      rw [levelMatrix_mulVec_levelPerronVec hS r, dotProduct_smul, smul_eq_mul, hy1, mul_one]
    have hle_quad : y ⬝ᵥ (levelMatrix S r *ᵥ y) ≤ y ⬝ᵥ (levelMatrix G r *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      have hyuv_nn : 0 ≤ y u * y v := mul_nonneg (levelPerronVec_pos hS r u).le
        (levelPerronVec_pos hS r v).le
      have hmul := mul_le_mul_of_nonneg_right (levelMatrix_starGraph_le hG r u v) hyuv_nn
      linarith
    have hy_G : y ⬝ᵥ (levelMatrix G r *ᵥ y) ≤ levelSpectralRadius G r := by
      have h := (isHermitian_levelMatrix G r).dotProduct_mulVec_le_perronRoot_mul_dotProduct y
      rwa [← levelSpectralRadius_eq_perronRoot, hy1, mul_one] at h
    exact hy_S.symm.trans_le (hle_quad.trans hy_G)

/-- Lower bound `√(|V| - 1) ≤ levelSpectralRadius G r` for every finite rooted tree `(G, r)`. -/
theorem sqrt_card_sub_one_le_levelSpectralRadius [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) :
    Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) ≤ levelSpectralRadius G r :=
  (levelSpectralRadius_starGraph r).symm.trans_le (levelSpectralRadius_starGraph_le hG r)

/-- Strict inequality `levelSpectralRadius (starGraph r) r < levelSpectralRadius G r` whenever
`(G, r)` is a finite rooted tree that is not a rooted star. -/
theorem levelSpectralRadius_starGraph_lt_of_not_isRootedStar [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hns : ¬ IsRootedStar G r) :
    levelSpectralRadius (SimpleGraph.starGraph r) r < levelSpectralRadius G r := by
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hns ((isRootedStar_iff_forall_ne_vertexLevel_eq_one hG r).mpr
      fun v hv ↦ absurd (Subsingleton.elim v r) hv)
  have hex : ∃ v₀ : V, v₀ ≠ r ∧ 2 ≤ vertexLevel G r v₀ := by
    by_contra hno
    push Not at hno
    apply hns
    rw [isRootedStar_iff_forall_ne_vertexLevel_eq_one hG r]
    intro v hv
    have hpos := vertexLevel_pos_of_ne hG hv
    have hlt := hno v hv
    omega
  obtain ⟨v₀, hv₀, hv₀_ge2⟩ := hex
  let S := SimpleGraph.starGraph r
  have hS : S.IsTree := SimpleGraph.isTree_starGraph r
  let y := levelPerronVec S r
  have hy1 : y ⬝ᵥ y = 1 := levelPerronVec_dotProduct_self hS r
  have hy_S : y ⬝ᵥ (levelMatrix S r *ᵥ y) = levelSpectralRadius S r := by
    rw [levelMatrix_mulVec_levelPerronVec hS r, dotProduct_smul, smul_eq_mul, hy1, mul_one]
  have hlt_quad : y ⬝ᵥ (levelMatrix S r *ᵥ y) < y ⬝ᵥ (levelMatrix G r *ᵥ y) := by
    have hdiff_pos : 0 < ∑ u : V, ∑ v : V,
        (levelMatrix G r u v - levelMatrix S r u v) * (y u * y v) := by
      have hpt_nn : ∀ u v : V,
          0 ≤ (levelMatrix G r u v - levelMatrix S r u v) * (y u * y v) := fun u v ↦
        mul_nonneg (sub_nonneg.mpr (levelMatrix_starGraph_le hG r u v))
          (mul_nonneg (levelPerronVec_pos hS r u).le (levelPerronVec_pos hS r v).le)
      have hterm_pos : 0 < (levelMatrix G r r v₀ - levelMatrix S r r v₀) * (y r * y v₀) := by
        refine mul_pos ?_ (mul_pos (levelPerronVec_pos hS r r) (levelPerronVec_pos hS r v₀))
        have hS_val : levelMatrix S r r v₀ = 1 := by
          rw [levelMatrix_apply, vertexLevel_starGraph_self, vertexLevel_starGraph_ne hv₀]
          norm_num
        have hG_val : (2 : ℝ) ≤ levelMatrix G r r v₀ := by
          rw [levelMatrix_apply, vertexLevel_self, Nat.cast_zero, zero_sub, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast hv₀_ge2
        linarith
      exact lt_of_lt_of_le hterm_pos <|
        (Finset.single_le_sum (fun v _ ↦ hpt_nn r v) (Finset.mem_univ v₀)).trans <|
          Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hpt_nn u v)
            (Finset.mem_univ r)
    have hdiff_eq : y ⬝ᵥ (levelMatrix G r *ᵥ y) - y ⬝ᵥ (levelMatrix S r *ᵥ y) =
        ∑ u : V, ∑ v : V, (levelMatrix G r u v - levelMatrix S r u v) * (y u * y v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  have hy_G : y ⬝ᵥ (levelMatrix G r *ᵥ y) ≤ levelSpectralRadius G r := by
    have h := (isHermitian_levelMatrix G r).dotProduct_mulVec_le_perronRoot_mul_dotProduct y
    rwa [← levelSpectralRadius_eq_perronRoot, hy1, mul_one] at h
  exact hy_S.symm.trans_lt (hlt_quad.trans_le hy_G)

/-- Strict inequality `√(|V| - 1) < levelSpectralRadius G r` whenever `(G, r)` is a finite rooted
tree that is not a rooted star. -/
theorem sqrt_card_sub_one_lt_levelSpectralRadius_of_not_isRootedStar [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hns : ¬ IsRootedStar G r) :
    Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) < levelSpectralRadius G r :=
  (levelSpectralRadius_starGraph r).symm.trans_lt
    (levelSpectralRadius_starGraph_lt_of_not_isRootedStar hG r hns)

/-- A finite rooted tree `(G, r)` attains the minimum level spectral radius `√(|V| - 1)` if and
only if `(G, r)` is a rooted star. -/
theorem levelSpectralRadius_eq_sqrt_card_sub_one_iff_isRootedStar [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    levelSpectralRadius G r = Real.sqrt ((Fintype.card V - 1 : ℕ) : ℝ) ↔ IsRootedStar G r := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.levelSpectralRadius_eq⟩
  by_contra hns
  exact (sqrt_card_sub_one_lt_levelSpectralRadius_of_not_isRootedStar hG r hns).ne' heq

private lemma levelSpectralRadius_le_distSpectralRadius [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    levelSpectralRadius G r ≤ distSpectralRadius G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hL0 : levelMatrix G r = 0 := by
      ext u v; rw [Subsingleton.elim u v, levelMatrix_self, Matrix.zero_apply]
    rw [levelSpectralRadius_def, hL0, Matrix.realSpectralRadius_zero]
    exact distSpectralRadius_nonneg G
  · let y := levelPerronVec G r
    have hy1 : y ⬝ᵥ y = 1 := levelPerronVec_dotProduct_self hG r
    have hy_L : y ⬝ᵥ (levelMatrix G r *ᵥ y) = levelSpectralRadius G r := by
      rw [levelMatrix_mulVec_levelPerronVec hG r, dotProduct_smul, smul_eq_mul, hy1, mul_one]
    have hle_quad : y ⬝ᵥ (levelMatrix G r *ᵥ y) ≤ y ⬝ᵥ (G.distanceMatrix ℝ *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      have hyuv_nn : 0 ≤ y u * y v := mul_nonneg (levelPerronVec_pos hG r u).le
        (levelPerronVec_pos hG r v).le
      have hmul := mul_le_mul_of_nonneg_right (levelMatrix_le_distanceMatrix hG r u v) hyuv_nn
      linarith
    have hy_D := dotProduct_distanceMatrix_mulVec_le G y
    rw [hy1, mul_one] at hy_D
    exact hy_L.symm.trans_le (hle_quad.trans hy_D)

private lemma levelSpectralRadius_lt_distSpectralRadius_of_not_isRootedPath [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (hnp : ¬ IsRootedPath G r) :
    levelSpectralRadius G r < distSpectralRadius G := by
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨r, fun v ↦ Subsingleton.elim v r⟩
    let e := Fintype.equivFin V
    have hval0 : (e r).val = 0 := by have := (e r).isLt; omega
    let iso : G ≃g SimpleGraph.pathGraph (Fintype.card V) :=
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ by
          have huv : u = v := Subsingleton.elim u v
          subst huv
          simp }
    exact hnp ⟨iso, hval0⟩
  have hne : levelMatrix G r ≠ G.distanceMatrix ℝ := by
    intro heq
    exact hnp ((levelMatrix_eq_distanceMatrix_iff_isRootedPath hG r).mp heq)
  have hex : ∃ u₀ v₀ : V, levelMatrix G r u₀ v₀ < G.distanceMatrix ℝ u₀ v₀ := by
    by_contra hno
    push Not at hno
    apply hne
    ext u v
    exact le_antisymm (levelMatrix_le_distanceMatrix hG r u v) (hno u v)
  obtain ⟨u₀, v₀, hlt⟩ := hex
  let y := levelPerronVec G r
  have hy1 : y ⬝ᵥ y = 1 := levelPerronVec_dotProduct_self hG r
  have hy_L : y ⬝ᵥ (levelMatrix G r *ᵥ y) = levelSpectralRadius G r := by
    rw [levelMatrix_mulVec_levelPerronVec hG r, dotProduct_smul, smul_eq_mul, hy1, mul_one]
  have hlt_quad : y ⬝ᵥ (levelMatrix G r *ᵥ y) < y ⬝ᵥ (G.distanceMatrix ℝ *ᵥ y) := by
    have hdiff_pos : 0 < ∑ u : V, ∑ v : V,
        (G.distanceMatrix ℝ u v - levelMatrix G r u v) * (y u * y v) := by
      have hpt_nn : ∀ u v : V,
          0 ≤ (G.distanceMatrix ℝ u v - levelMatrix G r u v) * (y u * y v) := fun u v ↦
        mul_nonneg (sub_nonneg.mpr (levelMatrix_le_distanceMatrix hG r u v))
          (mul_nonneg (levelPerronVec_pos hG r u).le (levelPerronVec_pos hG r v).le)
      have hterm_pos : 0 < (G.distanceMatrix ℝ u₀ v₀ - levelMatrix G r u₀ v₀) * (y u₀ * y v₀) :=
        mul_pos (sub_pos.mpr hlt)
          (mul_pos (levelPerronVec_pos hG r u₀) (levelPerronVec_pos hG r v₀))
      exact lt_of_lt_of_le hterm_pos <|
        (Finset.single_le_sum (fun v _ ↦ hpt_nn u₀ v) (Finset.mem_univ v₀)).trans <|
          Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hpt_nn u v)
            (Finset.mem_univ u₀)
    have hdiff_eq : y ⬝ᵥ (G.distanceMatrix ℝ *ᵥ y) - y ⬝ᵥ (levelMatrix G r *ᵥ y) =
        ∑ u : V, ∑ v : V, (G.distanceMatrix ℝ u v - levelMatrix G r u v) * (y u * y v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  have hy_D := dotProduct_distanceMatrix_mulVec_le G y
  rw [hy1, mul_one] at hy_D
  exact hy_L.symm.trans_lt (hlt_quad.trans_le hy_D)

private lemma levelSpectralRadius_pathGraph_eq_distSpectralRadius {n : ℕ} (hn : 0 < n) :
    levelSpectralRadius (SimpleGraph.pathGraph n) ⟨0, hn⟩ =
      distSpectralRadius (SimpleGraph.pathGraph n) := by
  have htree := SimpleGraph.isTree_pathGraph.mpr hn.ne'
  have hL : levelMatrix (SimpleGraph.pathGraph n) ⟨0, hn⟩ =
      (SimpleGraph.pathGraph n).distanceMatrix ℝ := by
    rw [levelMatrix_eq_distanceMatrix_iff_isRootedPath htree]
    exact isRootedPath_pathGraph_zero hn
  rw [levelSpectralRadius_def, distSpectralRadius_def, hL]

/-- Hyperbolic formula for the level spectral radius of a rooted path on `n ≥ 2` vertices. -/
theorem IsRootedPath.levelSpectralRadius_eq_inv_cosh_sub_one [Fintype V] {G : SimpleGraph V}
    {r : V} (h : IsRootedPath G r) (hn : 2 ≤ Fintype.card V) {t : ℝ} (ht : 0 < t)
    (heq : Real.tanh (t / 2) * Real.tanh ((Fintype.card V : ℝ) * t / 2) =
      1 / (Fintype.card V : ℝ)) :
    levelSpectralRadius G r = 1 / (Real.cosh t - 1) := by
  have : Nonempty V := ⟨r⟩
  obtain ⟨e, hr⟩ := h
  have hpath := distSpectralRadius_pathGraph_eq_inv_cosh_sub_one hn ht heq
  rw [← levelSpectralRadius_pathGraph_eq_distSpectralRadius (by omega : 0 < Fintype.card V)]
    at hpath
  have hr_eq : e r = ⟨0, by omega⟩ := Fin.ext hr
  rw [Iso.levelSpectralRadius_eq e r, hr_eq]
  exact hpath

/-- Upper bound `levelSpectralRadius G r ≤ levelSpectralRadius (pathGraph |V|) 0` for every
finite rooted tree `(G, r)`. -/
theorem levelSpectralRadius_le_pathGraph [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) :
    levelSpectralRadius G r ≤
      levelSpectralRadius (SimpleGraph.pathGraph (Fintype.card V))
        ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := by
  rw [levelSpectralRadius_pathGraph_eq_distSpectralRadius (Fintype.card_pos_iff.mpr ⟨r⟩)]
  exact (levelSpectralRadius_le_distSpectralRadius hG r).trans
    (distSpectralRadius_le_pathGraph_of_isTree hG)

/-- Ruzieh–Powers hyperbolic upper bound `levelSpectralRadius G r ≤ 1 / (Real.cosh t - 1)` for
every finite rooted tree `(G, r)` on `|V| ≥ 2` vertices. -/
theorem levelSpectralRadius_le_inv_cosh_sub_one [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (hn : 2 ≤ Fintype.card V) {t : ℝ} (ht : 0 < t)
    (heq : Real.tanh (t / 2) * Real.tanh ((Fintype.card V : ℝ) * t / 2) =
      1 / (Fintype.card V : ℝ)) :
    levelSpectralRadius G r ≤ 1 / (Real.cosh t - 1) := by
  have hpath := isRootedPath_pathGraph_zero (by omega : 0 < Fintype.card V)
  have hval := hpath.levelSpectralRadius_eq_inv_cosh_sub_one (by simpa using hn) ht
    (by simpa using heq)
  simpa using (levelSpectralRadius_le_pathGraph hG r).trans_eq hval

/-- Strict inequality `levelSpectralRadius G r < levelSpectralRadius (pathGraph |V|) 0` whenever
`(G, r)` is a finite rooted tree that is not a rooted path. -/
theorem levelSpectralRadius_lt_pathGraph_of_not_isRootedPath [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hnp : ¬ IsRootedPath G r) :
    levelSpectralRadius G r <
      levelSpectralRadius (SimpleGraph.pathGraph (Fintype.card V))
        ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ := by
  rw [levelSpectralRadius_pathGraph_eq_distSpectralRadius (Fintype.card_pos_iff.mpr ⟨r⟩)]
  exact (levelSpectralRadius_lt_distSpectralRadius_of_not_isRootedPath hG r hnp).trans_le
    (distSpectralRadius_le_pathGraph_of_isTree hG)

/-- A finite rooted tree `(G, r)` maximizes `levelSpectralRadius` among all rooted trees of the
same order if and only if `(G, r)` is a rooted path. -/
theorem levelSpectralRadius_eq_pathGraph_iff_isRootedPath [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    levelSpectralRadius G r =
        levelSpectralRadius (SimpleGraph.pathGraph (Fintype.card V))
          ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ ↔
      IsRootedPath G r := by
  refine ⟨fun heq ↦ ?_, fun ⟨e, hr⟩ ↦ ?_⟩
  · by_contra hnp
    exact (levelSpectralRadius_lt_pathGraph_of_not_isRootedPath hG r hnp).ne heq
  · rw [Iso.levelSpectralRadius_eq e r]
    congr 1
    exact Fin.ext hr

end ExtremalTrees

/-! ### 4. Quotient-Matrix Lower Bound and Lupas Dispersion Localizations -/

section QuotientAndLupas

variable {V : Type*}

private lemma dotProduct_twoBlock [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r i : V)
    (a b : ℝ) :
    let v : V → ℝ := fun u ↦ if u = i then a else b
    v ⬝ᵥ v = a ^ 2 + ((Fintype.card V : ℝ) - 1) * b ^ 2 ∧
      v ⬝ᵥ (levelMatrix G r *ᵥ v) =
        2 * levelRowSum G r i * a * b + 2 * (levelIndex G r - levelRowSum G r i) * b ^ 2 := by
  intro v
  have hcard : ((Finset.univ.erase i : Finset V).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  have hvv : v ⬝ᵥ v = a ^ 2 + ((Fintype.card V : ℝ) - 1) * b ^ 2 := by
    simp only [dotProduct, v]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hsum : (∑ u ∈ Finset.univ.erase i,
        (if u = i then a else b) * (if u = i then a else b)) =
        ∑ _u ∈ Finset.univ.erase i, b ^ 2 :=
      Finset.sum_congr rfl fun u hu ↦ by
        simp only [(Finset.mem_erase.mp hu).1, ↓reduceIte, sq]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, sq]; ring
  have hLrow_erase : ∑ w ∈ Finset.univ.erase i, levelMatrix G r i w = levelRowSum G r i := by
    rw [levelRowSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      levelMatrix_self, zero_add]
  have hLcol_erase : ∑ u ∈ Finset.univ.erase i, levelMatrix G r u i = levelRowSum G r i := by
    simpa only [levelMatrix_comm G r _ i] using hLrow_erase
  have hLoff : ∑ u ∈ Finset.univ.erase i, ∑ w ∈ Finset.univ.erase i, levelMatrix G r u w =
      2 * (levelIndex G r - levelRowSum G r i) := by
    have htotal : (∑ u : V, ∑ w : V, levelMatrix G r u w) = 2 * levelIndex G r := by
      rw [two_mul_levelIndex_eq_sum_levelRowSum]; rfl
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← levelRowSum_def] at htotal
    have hsplit : (∑ u ∈ Finset.univ.erase i, ∑ w : V, levelMatrix G r u w) =
        levelRowSum G r i +
          ∑ u ∈ Finset.univ.erase i, ∑ w ∈ Finset.univ.erase i, levelMatrix G r u w := by
      have h1 : ∀ u : V, (∑ w : V, levelMatrix G r u w) =
          levelMatrix G r u i + ∑ w ∈ Finset.univ.erase i, levelMatrix G r u w := fun u ↦
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      simp_rw [h1, Finset.sum_add_distrib, hLcol_erase]
    linarith
  have hvLv : v ⬝ᵥ (levelMatrix G r *ᵥ v) =
      2 * levelRowSum G r i * a * b + 2 * (levelIndex G r - levelRowSum G r i) * b ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, v]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hi_term : (∑ w : V, a * (levelMatrix G r i w * if w = i then a else b)) =
        levelRowSum G r i * a * b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), levelMatrix_self, zero_mul,
        mul_zero, zero_add]
      have hs : (∑ w ∈ Finset.univ.erase i, a * (levelMatrix G r i w * if w = i then a else b)) =
          (∑ w ∈ Finset.univ.erase i, levelMatrix G r i w) * (a * b) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun w hw ↦ by
          simp only [(Finset.mem_erase.mp hw).1, ↓reduceIte]; ring
      rw [hs, hLrow_erase, mul_assoc]
    have ho_term : (∑ u ∈ Finset.univ.erase i,
        ∑ w : V, (if u = i then a else b) * (levelMatrix G r u w * if w = i then a else b)) =
        levelRowSum G r i * a * b + 2 * (levelIndex G r - levelRowSum G r i) * b ^ 2 := by
      have hsplit : ∀ u ∈ Finset.univ.erase i,
          (∑ w : V, (if u = i then a else b) * (levelMatrix G r u w * if w = i then a else b)) =
            levelMatrix G r u i * (b * a) +
              (∑ w ∈ Finset.univ.erase i, levelMatrix G r u w) * b ^ 2 := fun u hu ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [(Finset.mem_erase.mp hu).1, ↓reduceIte]
        congr 1
        · ring
        · rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun w hw ↦ by
            simp only [(Finset.mem_erase.mp hw).1, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hLcol_erase,
        ← Finset.sum_mul, hLoff]
      ring
    rw [hi_term, ho_term]; ring
  exact ⟨hvv, hvLv⟩

/-- Pointwise two-block quotient-matrix lower bound on `levelSpectralRadius G r`. -/
theorem quotientRoot_le_levelSpectralRadius [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    (r i : V) :
    1 / ((Fintype.card V : ℝ) - 1) *
        (levelIndex G r - levelRowSum G r i +
          Real.sqrt ((levelIndex G r - levelRowSum G r i) ^ 2 +
            ((Fintype.card V : ℝ) - 1) * levelRowSum G r i ^ 2)) ≤
      levelSpectralRadius G r := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn1_pos : 0 < n - 1 := by
    have : (1 : ℝ) < n := by
      dsimp only [n]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card V)
    linarith
  let LI := levelIndex G r
  let Li := levelRowSum G r i
  let θ : ℝ := 1 / (n - 1) * (LI - Li + Real.sqrt ((LI - Li) ^ 2 + (n - 1) * Li ^ 2))
  have hLI_nn : 0 ≤ LI := by
    dsimp only [LI]; rw [levelIndex_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      levelMatrix_nonneg G r _ _) zero_le_two
  have hLi_nn : 0 ≤ Li := Finset.sum_nonneg fun _ _ ↦ levelMatrix_nonneg G r i _
  have hquad_θ : (n - 1) * θ ^ 2 - 2 * (LI - Li) * θ - Li ^ 2 = 0 := by
    have hsqrt : Real.sqrt ((LI - Li) ^ 2 + (n - 1) * Li ^ 2) = (n - 1) * θ - (LI - Li) := by
      dsimp only [θ]; field_simp [hn1_pos.ne']; ring
    have hsq := congrArg (· ^ 2) hsqrt
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hdiff : (n - 1) * ((n - 1) * θ ^ 2 - 2 * (LI - Li) * θ - Li ^ 2) = 0 := by
      linear_combination -hsq
    exact (mul_eq_zero.mp hdiff).resolve_left hn1_pos.ne'
  rcases eq_or_lt_of_le hLi_nn with hLi0 | hLi_pos
  · have hθ_eq : θ = 2 * LI / (n - 1) := by
      dsimp only [θ]; rw [← hLi0, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero,
        Real.sqrt_sq hLI_nn]
      ring
    let v : V → ℝ := fun u ↦ if u = i then 0 else 1
    obtain ⟨hvv, hvLv⟩ := dotProduct_twoBlock G r i 0 1
    change v ⬝ᵥ v = 0 ^ 2 + (n - 1) * 1 ^ 2 at hvv
    change v ⬝ᵥ (levelMatrix G r *ᵥ v) = 2 * Li * 0 * 1 + 2 * (LI - Li) * 1 ^ 2 at hvLv
    have hvv_pos : 0 < v ⬝ᵥ v := by rw [hvv]; linarith
    have hvLv_eq : v ⬝ᵥ (levelMatrix G r *ᵥ v) = θ * (v ⬝ᵥ v) := by
      rw [hvLv, hvv, ← hLi0, hθ_eq]; field_simp [hn1_pos.ne']; ring
    have hray := (isHermitian_levelMatrix G r).dotProduct_mulVec_le_perronRoot_mul_dotProduct v
    rw [← levelSpectralRadius_eq_perronRoot, hvLv_eq] at hray
    exact le_of_mul_le_mul_right hray hvv_pos
  · let v : V → ℝ := fun u ↦ if u = i then Li else θ
    obtain ⟨hvv, hvLv⟩ := dotProduct_twoBlock G r i Li θ
    change v ⬝ᵥ v = Li ^ 2 + (n - 1) * θ ^ 2 at hvv
    change v ⬝ᵥ (levelMatrix G r *ᵥ v) = 2 * Li * Li * θ + 2 * (LI - Li) * θ ^ 2 at hvLv
    have hvv_pos : 0 < v ⬝ᵥ v := by rw [hvv]; positivity
    have hvLv_eq : v ⬝ᵥ (levelMatrix G r *ᵥ v) = θ * (v ⬝ᵥ v) := by
      rw [hvLv, hvv]; linear_combination -θ * hquad_θ
    have hray := (isHermitian_levelMatrix G r).dotProduct_mulVec_le_perronRoot_mul_dotProduct v
    rw [← levelSpectralRadius_eq_perronRoot, hvLv_eq] at hray
    exact le_of_mul_le_mul_right hray hvv_pos

/-- Maximum-over-vertices quotient-matrix lower bound on `levelSpectralRadius G r`. -/
theorem sup_quotientRoot_le_levelSpectralRadius [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    (r : V) :
    1 / ((Fintype.card V : ℝ) - 1) *
        Finset.univ.sup' ⟨r, Finset.mem_univ r⟩ (fun i ↦
          levelIndex G r - levelRowSum G r i +
            Real.sqrt ((levelIndex G r - levelRowSum G r i) ^ 2 +
              ((Fintype.card V : ℝ) - 1) * levelRowSum G r i ^ 2)) ≤
      levelSpectralRadius G r := by
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [one_div, inv_mul_eq_div, div_le_iff₀' hn1_pos]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hi := quotientRoot_le_levelSpectralRadius G r i
  rw [one_div, inv_mul_eq_div, div_le_iff₀' hn1_pos] at hi
  exact hi

/-- Quadratic dispersion bound `λ_j ^ 2 ≤ ((|V| - 1) / |V|) * sumSqLevelDiff G r` for every
ordered level eigenvalue. -/
theorem sq_levelEigenvalues_le_card_sub_one_div_card_mul_sumSqLevelDiff [Fintype V]
    (G : SimpleGraph V) (r : V) (j : Fin (Fintype.card V)) :
    levelEigenvalues G r j ^ 2 ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) * sumSqLevelDiff G r := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hj_eq : levelEigenvalues G r j =
      -∑ i ∈ Finset.univ.erase j, levelEigenvalues G r i := by
    linarith [sum_levelEigenvalues G r,
      Finset.add_sum_erase Finset.univ (levelEigenvalues G r) (Finset.mem_univ j)]
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ.erase j) (f := levelEigenvalues G r)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_er : (∑ i ∈ Finset.univ.erase j, levelEigenvalues G r i ^ 2) =
      sumSqLevelDiff G r - levelEigenvalues G r j ^ 2 := by
    have ha := Finset.add_sum_erase Finset.univ (fun i ↦ levelEigenvalues G r i ^ 2)
      (Finset.mem_univ j)
    rw [sum_sq_levelEigenvalues_eq_sumSqLevelDiff] at ha
    linarith
  have hsq : levelEigenvalues G r j ^ 2 ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * (sumSqLevelDiff G r - levelEigenvalues G r j ^ 2) := by
    calc levelEigenvalues G r j ^ 2
        = (∑ i ∈ Finset.univ.erase j, levelEigenvalues G r i) ^ 2 := by rw [hj_eq, neg_sq]
      _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) *
            ∑ i ∈ Finset.univ.erase j, levelEigenvalues G r i ^ 2 := hcs
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * (sumSqLevelDiff G r - levelEigenvalues G r j ^ 2) := by
            rw [hsum_er]
  have hn1_cast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨r⟩), Nat.cast_one]
  have hmul : (Fintype.card V : ℝ) * levelEigenvalues G r j ^ 2 ≤
      ((Fintype.card V - 1 : ℕ) : ℝ) * sumSqLevelDiff G r := by
    rw [hn1_cast] at hsq ⊢; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hn_pos]
  exact hmul

/-- Quadratic dispersion bound `μ ^ 2 ≤ ((|V| - 1) / |V|) * sumSqLevelDiff G r` for every
eigenvalue `μ ∈ levelSpectrum G r`. -/
theorem sq_le_card_sub_one_div_card_mul_sumSqLevelDiff_of_mem_levelSpectrum [Fintype V]
    {G : SimpleGraph V} {r : V} {μ : ℝ} (hμ : μ ∈ levelSpectrum G r) :
    μ ^ 2 ≤ ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) * sumSqLevelDiff G r := by
  obtain ⟨j, rfl⟩ := mem_levelSpectrum_iff_exists_levelEigenvalues.mp hμ
  exact sq_levelEigenvalues_le_card_sub_one_div_card_mul_sumSqLevelDiff G r j

private lemma levelEigenvalues_lupas_yz [Fintype V] (G : SimpleGraph V) (r : V) :
    (∑ i : Fin (Fintype.card V), levelEigenvalues G r i) / (Fintype.card V : ℝ) = 0 ∧
      (Fintype.card V : ℝ) * (∑ i : Fin (Fintype.card V), levelEigenvalues G r i ^ 2) -
          (∑ i : Fin (Fintype.card V), levelEigenvalues G r i) ^ 2 =
        (Fintype.card V : ℝ) * sumSqLevelDiff G r := by
  rw [sum_levelEigenvalues, sum_sq_levelEigenvalues_eq_sumSqLevelDiff]
  simp

/-- Lupas interval localization for the largest level eigenvalue `λ₁` (`|V| > 2`). -/
theorem levelEigenvalues_zero_mem_Icc [Fintype V] (hn : 2 < Fintype.card V) (G : SimpleGraph V)
    (r : V) :
    levelEigenvalues G r ⟨0, by omega⟩ ∈
      Set.Icc
        (Real.sqrt (sumSqLevelDiff G r / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))))
        (Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * sumSqLevelDiff G r)) := by
  have hb := (lupas_root_bounds hn (levelEigenvalues_antitone G r)).2.1
  obtain ⟨hy, hz⟩ := levelEigenvalues_lupas_yz G r
  change levelEigenvalues G r ⟨0, by omega⟩ ∈ Set.Icc _ _ at hb
  rw [hy, hz, zero_add, zero_add] at hb
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hH_nn : 0 ≤ sumSqLevelDiff G r := sumSqLevelDiff_nonneg G r
  have hlo : 1 / (Fintype.card V : ℝ) *
      Real.sqrt (((Fintype.card V : ℝ) * sumSqLevelDiff G r) / ((Fintype.card V : ℝ) - 1)) =
      Real.sqrt (sumSqLevelDiff G r / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne', hn1_pos.ne']
  have hhi : 1 / (Fintype.card V : ℝ) *
      Real.sqrt (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) * sumSqLevelDiff G r)) =
      Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * sumSqLevelDiff G r) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne']
  rwa [hlo, hhi] at hb

/-- Lupas interval localization for the smallest level eigenvalue `λ_n` (`|V| > 2`). -/
theorem levelEigenvalues_last_mem_Icc [Fintype V] (hn : 2 < Fintype.card V) (G : SimpleGraph V)
    (r : V) :
    levelEigenvalues G r ⟨Fintype.card V - 1, by omega⟩ ∈
      Set.Icc
        (-Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * sumSqLevelDiff G r))
        (-Real.sqrt (sumSqLevelDiff G r /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)))) := by
  have hb := (lupas_root_bounds hn (levelEigenvalues_antitone G r)).2.2.1
  obtain ⟨hy, hz⟩ := levelEigenvalues_lupas_yz G r
  change levelEigenvalues G r ⟨Fintype.card V - 1, by omega⟩ ∈ Set.Icc _ _ at hb
  rw [hy, hz, zero_sub, zero_sub] at hb
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hH_nn : 0 ≤ sumSqLevelDiff G r := sumSqLevelDiff_nonneg G r
  have hlo : 1 / (Fintype.card V : ℝ) *
      Real.sqrt (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) * sumSqLevelDiff G r)) =
      Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * sumSqLevelDiff G r) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne']
  have hhi : 1 / (Fintype.card V : ℝ) *
      Real.sqrt (((Fintype.card V : ℝ) * sumSqLevelDiff G r) / ((Fintype.card V : ℝ) - 1)) =
      Real.sqrt (sumSqLevelDiff G r / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne', hn1_pos.ne']
  rwa [hlo, hhi] at hb

/-- Lupas interval localization for intermediate level eigenvalues `λ_j` (`2 ≤ j ≤ |V| - 1`,
`|V| > 2`). -/
theorem levelEigenvalues_mem_Icc_of_mem_Icc [Fintype V] (hn : 2 < Fintype.card V)
    (G : SimpleGraph V) (r : V) {j : ℕ} (hj : j ∈ Finset.Icc 2 (Fintype.card V - 1)) :
    levelEigenvalues G r ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩ ∈
      Set.Icc
        (-Real.sqrt ((((j : ℝ) - 1) * sumSqLevelDiff G r) /
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - (j : ℝ) + 1))))
        (Real.sqrt ((((Fintype.card V : ℝ) - (j : ℝ)) * sumSqLevelDiff G r) /
          ((j : ℝ) * (Fintype.card V : ℝ)))) := by
  have hb := lupas_root_bounds_Icc hn (levelEigenvalues_antitone G r) hj
  obtain ⟨hy, hz⟩ := levelEigenvalues_lupas_yz G r
  change levelEigenvalues G r ⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩ ∈ Set.Icc _ _ at hb
  rw [hy, hz, zero_sub, zero_add] at hb
  have hj_bds := Finset.mem_Icc.mp hj
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnj1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - (j : ℝ) + 1 := by
    have : (j : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : j ≤ Fintype.card V)
    linarith
  have hH_nn : 0 ≤ sumSqLevelDiff G r := sumSqLevelDiff_nonneg G r
  have hj1_nn : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    linarith
  have hnj_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - (j : ℝ) := by
    have : (j : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : j ≤ Fintype.card V)
    linarith
  have hlo : 1 / (Fintype.card V : ℝ) *
      Real.sqrt ((((j : ℝ) - 1) * ((Fintype.card V : ℝ) * sumSqLevelDiff G r)) /
        ((Fintype.card V : ℝ) - (j : ℝ) + 1)) =
      Real.sqrt ((((j : ℝ) - 1) * sumSqLevelDiff G r) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - (j : ℝ) + 1))) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne', hnj1_pos.ne']
  have hhi : 1 / (Fintype.card V : ℝ) *
      Real.sqrt ((((Fintype.card V : ℝ) - (j : ℝ)) * ((Fintype.card V : ℝ) * sumSqLevelDiff G r)) /
        (j : ℝ)) =
      Real.sqrt ((((Fintype.card V : ℝ) - (j : ℝ)) * sumSqLevelDiff G r) /
        ((j : ℝ) * (Fintype.card V : ℝ))) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ)),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne', hj_pos.ne']
  rwa [hlo, hhi] at hb

/-- Global dispersion interval containing `levelSpectrum G r` for every finite rooted graph
`(G, r)`. -/
theorem levelSpectrum_subset_Icc [Fintype V] (G : SimpleGraph V) (r : V) :
    levelSpectrum G r ⊆
      Set.Icc
        (-Real.sqrt
          (((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) * sumSqLevelDiff G r))
        (Real.sqrt
          (((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) * sumSqLevelDiff G r)) := by
  intro μ hμ
  have hsq := sq_le_card_sub_one_div_card_mul_sumSqLevelDiff_of_mem_levelSpectrum hμ
  have hH_nn : 0 ≤ sumSqLevelDiff G r := sumSqLevelDiff_nonneg G r
  have hB_nn :
      0 ≤ ((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) * sumSqLevelDiff G r := by
    positivity
  set B := Real.sqrt
    (((Fintype.card V - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) * sumSqLevelDiff G r)
  have hsq_B : μ ^ 2 ≤ B ^ 2 := hsq.trans_eq (Real.sq_sqrt hB_nn).symm
  exact Set.mem_Icc.mpr (abs_le_of_sq_le_sq' hsq_B (Real.sqrt_nonneg _))

end QuotientAndLupas

end Papers.arxiv_2309_11194
