module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Kristensen–Thorn–Velani Simplex Lemma

Formalization of the Simplex Lemma (Kristensen–Thorn–Velani): any convex set `E ⊆ ℝ^d` of
sufficiently small Lebesgue measure cannot contain `d + 1` affinely independent rational points
with denominators at most `Q`, so all rational points of `E` with denominator `1 ≤ q ≤ Q` lie in
a single codimension-`1` affine hyperplane.

## Main declarations

- `Papers.«arxiv-2310.01947».volume_convexHull_range_fin_succ`: exact `d`-dimensional Lebesgue
  measure `|det (v (i + 1) - v 0)| / d!` of the convex hull of `d + 1` points in `Fin d → ℝ`.
- `Papers.«arxiv-2310.01947».abs_det_rat_diff_eq`: determinant identity relating the `d × d`
  rational difference matrix to the `(d + 1) × (d + 1)` integer matrix with column `0` equal to
  the denominators `q_i` and columns `1, ..., d` equal to the numerators `p_{i, j}`.
- `Papers.«arxiv-2310.01947».simplex_lemma_strict`: strict-inequality Simplex Lemma for all
  `d ≥ 1` and `Q ≥ 1`.
- `Papers.«arxiv-2310.01947».simplex_lemma_of_two_le`: non-strict Simplex Lemma for all `d ≥ 1`
  and `Q ≥ 2`.
- `Papers.«arxiv-2310.01947».simplex_lemma_affineSpan`: set-level affine-span and codimension-`1`
  hyperplane consequence covering both the strict (`Q ≥ 1`) and non-strict (`Q ≥ 2`) regimes.
- `Papers.«arxiv-2310.01947».simplex_lemma_counterexample_Q_eq_one`: boundary counterexample at
  `Q = 1` showing that the non-strict inequality fails for `E = orthantSimplex d 1`.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`):
- `\label{simplex_lemma}` (Lemma 1): `Papers.«arxiv-2310.01947».simplex_lemma_strict`,
  `Papers.«arxiv-2310.01947».simplex_lemma_of_two_le`,
  `Papers.«arxiv-2310.01947».simplex_lemma_affineSpan`,
  `Papers.«arxiv-2310.01947».simplex_lemma_counterexample_Q_eq_one`.

## Formalization notes

In `arXiv:2310.01947v1`, Lemma 1 (`\label{simplex_lemma}`) states the non-strict bound
`λ_d(E) ≤ (d!)⁻¹ Q^{-(d + 1)}` for `Q ∈ ℕ`. At `Q = 1`, the standard unit simplex
`orthantSimplex d 1` satisfies the bound with equality yet contains `d + 1` affinely independent
integer vertices (`0` and the standard basis vectors); see
`Papers.«arxiv-2310.01947».simplex_lemma_counterexample_Q_eq_one`. The statement holds verbatim for
all `Q ≥ 2` (`Papers.«arxiv-2310.01947».simplex_lemma_of_two_le`) and with strict inequality `<`
for all `Q ≥ 1` (`Papers.«arxiv-2310.01947».simplex_lemma_strict`).
-/

@[expose] public section

namespace Papers.arxiv_2310_01947

open Finset MeasureTheory Set TauCeti
open scoped ENNReal Matrix

/-! ### 1. Volume of a Simplex from Its Vertices -/

section SimplexVolume

private theorem convexHull_range_fin_succ_eq_image_orthantSimplex {d : ℕ}
    (v : Fin (d + 1) → (Fin d → ℝ)) :
    convexHull ℝ (Set.range v) =
      (fun x ↦ v 0 + (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)ᵀ.toLin' x) ''
        orthantSimplex d 1 := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j
  have hT : ∀ (x : Fin d → ℝ) (j : Fin d),
      (Mᵀ.toLin' x) j = ∑ i : Fin d, x i * (v i.succ j - v 0 j) := by
    intro x j
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  ext y
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    let u : Fin (d + 1) → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by
      by_cases hk : k ∈ s
      · simp [u, hk, hw0 k hk]
      · simp [u, hk]
    have hu1 : ∑ k : Fin (d + 1), u k = 1 := by
      rw [← hw1, ← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [u, hk]
      · intro k _ hk; simp [u, hk]
    have haff : s.affineCombination ℝ v w = ∑ k : Fin (d + 1), u k • v k := by
      rw [Finset.affineCombination_eq_linear_combination s v w hw1,
        ← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [u, hk]
      · intro k _ hk; simp [u, hk]
    refine ⟨fun i : Fin d ↦ u i.succ, ⟨fun i ↦ hu0 i.succ, ?_⟩, ?_⟩
    · have h0 := hu0 0
      rw [Fin.sum_univ_succ] at hu1
      linarith
    · rw [haff]
      ext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
      change v 0 j + (Mᵀ.toLin' (fun i : Fin d ↦ u i.succ)) j = _
      rw [hT]
      rw [Fin.sum_univ_succ] at hu1
      have h0 : u 0 = 1 - ∑ i : Fin d, u i.succ := by linarith
      rw [h0]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
  · rintro ⟨x, ⟨hx0, hxsum⟩, rfl⟩
    let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i : Fin d, x i) x
    have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w k := fun k _ ↦
      Fin.cases (by simp only [w, Fin.cons_zero]; linarith)
        (fun i ↦ by simp only [w, Fin.cons_succ]; exact hx0 i) k
    have hw1 : ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))), w k = 1 := by
      simp [w, Fin.sum_univ_succ]
    refine ⟨Finset.univ, w, hw0, hw1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ v w hw1]
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      w, Fin.cons_zero, Fin.cons_succ]
    change _ = v 0 j + (Mᵀ.toLin' x) j
    rw [hT]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

/-- The `d`-dimensional Lebesgue measure of the convex hull of `d + 1` points `v 0, ..., v d` in
`Fin d → ℝ` equals `|det (v (i + 1) - v 0)| / d!`. -/
theorem volume_convexHull_range_fin_succ {d : ℕ} (v : Fin (d + 1) → (Fin d → ℝ)) :
    volume (convexHull ℝ (Set.range v)) =
      ENNReal.ofReal
        (|Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| / (d.factorial : ℝ)) := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j
  have himg : (fun x ↦ v 0 + Mᵀ.toLin' x) '' orthantSimplex d 1 =
      (fun x ↦ v 0 + x) '' (Mᵀ.toLin' '' orthantSimplex d 1) := by
    rw [Set.image_image]
  have htrans : volume ((fun x ↦ v 0 + x) '' (Mᵀ.toLin' '' orthantSimplex d 1)) =
      volume (Mᵀ.toLin' '' orthantSimplex d 1) := by
    have hpre : (fun x ↦ v 0 + x) '' (Mᵀ.toLin' '' orthantSimplex d 1) =
        (fun x ↦ -v 0 + x) ⁻¹' (Mᵀ.toLin' '' orthantSimplex d 1) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
        fun hy ↦ ⟨-v 0 + y, hy, by simp⟩⟩
    rw [hpre, measure_preimage_add]
  rw [convexHull_range_fin_succ_eq_image_orthantSimplex v, himg, htrans,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_transpose,
    volume_orthantSimplex d zero_le_one, one_pow, one_div,
    ← ENNReal.ofReal_mul (abs_nonneg _), div_eq_mul_inv]

end SimplexVolume

/-! ### 2. Determinant Identity for Rational Points -/

section RationalDeterminant

private theorem det_rat_diff_aux {d : ℕ} (p : Fin (d + 1) → (Fin d → ℤ))
    (q : Fin (d + 1) → ℕ) (hq : ∀ i, 0 < q i) :
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
      Matrix.of fun i j ↦ Fin.cases (q i : ℤ) (fun j' ↦ p i j') j
    Matrix.det (Matrix.of fun i j : Fin d ↦
        (p i.succ j : ℝ) / (q i.succ : ℝ) - (p 0 j : ℝ) / (q 0 : ℝ)) =
      (M.det : ℝ) / ∏ i : Fin (d + 1), (q i : ℝ) := by
  intro M
  have hq0 : ∀ i : Fin (d + 1), (q i : ℝ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hq i).ne'
  have hprod0 : (∏ i : Fin (d + 1), (q i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq0 i
  -- Matrix `A` has row `i` equal to `(1, p i 0 / q i, ..., p i (d-1) / q i)`.
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun j' ↦ (p i j' : ℝ) / (q i : ℝ)) j
  -- Factor `q i` out of each row of `M.map Int.cast` via `diagonal * A`.
  have hM_eq : M.map (Int.cast : ℤ → ℝ) = Matrix.diagonal (fun i ↦ (q i : ℝ)) * A := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, M, A, Matrix.of_apply]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [mul_div_cancel₀ _ (hq0 i)]
  have hdetM : (M.det : ℝ) = (∏ i : Fin (d + 1), (q i : ℝ)) * A.det := by
    have hmap : ((Int.castRingHom ℝ).mapMatrix M).det = (M.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [← hmap]
    change (M.map (Int.cast : ℤ → ℝ)).det = _
    rw [hM_eq, Matrix.det_mul, Matrix.det_diagonal]
  -- Row-reduce `A`: subtract row `0` from each row `i.succ` via lower-triangular `L`.
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hne : i ≠ j := hij'.ne
    have hj0 : j ≠ 0 := fun h ↦ by subst h; exact (Fin.zero_le i).not_gt hij'
    simp [L, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := L * A
  have hB_row0 : ∀ j : Fin (d + 1), B 0 j = A 0 j := by
    intro j
    simp only [B, Matrix.mul_apply, Fin.sum_univ_succ, L, Matrix.of_apply, ↓reduceIte, one_mul]
    have hrest : ∑ i : Fin d, (if (0 : Fin (d + 1)) = i.succ then (1 : ℝ)
        else if i.succ = 0 then -1 else 0) * A i.succ j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp [Fin.succ_ne_zero i, (Fin.succ_ne_zero i).symm]
    rw [hrest, add_zero]
  have hB_rowSucc : ∀ (i : Fin d) (j : Fin (d + 1)), B i.succ j = A i.succ j - A 0 j := by
    intro i j
    simp only [B, Matrix.mul_apply, Fin.sum_univ_succ, L, Matrix.of_apply,
      Fin.succ_ne_zero i, ↓reduceIte, neg_mul, one_mul]
    have hsum : ∑ k : Fin d, (if i.succ = k.succ then (1 : ℝ)
        else if k.succ = 0 then -1 else 0) * A k.succ j = A i.succ j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : i.succ ≠ k.succ := fun h ↦ hki (Fin.succ_injective _ h).symm
        simp [hne, Fin.succ_ne_zero k]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    ring
  have hdetA : A.det = B.det := by
    rw [show B = L * A from rfl, Matrix.det_mul, hL_det, one_mul]
  have hdetB : B.det = Matrix.det (Matrix.of fun i j : Fin d ↦
      (p i.succ j : ℝ) / (q i.succ : ℝ) - (p 0 j : ℝ) / (q 0 : ℝ)) := by
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin d, (-1 : ℝ) ^ (i.succ : ℕ) * B i.succ 0 *
        (B.submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hB_rowSucc i 0]
        simp [A]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hB_row0 0]
    have hA00 : A 0 0 = 1 := by simp [A]
    rw [hA00, one_mul]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply, hB_rowSucc i j.succ]
    simp [A]
  rw [hdetM, hdetA, hdetB, mul_div_cancel_left₀ _ hprod0]

/-- Absolute determinant identity for `d + 1` rational points `p i / q i` in `Fin d → ℝ`:
the determinant of the `d × d` difference matrix equals `|det M| / ∏ i, q i`, where `M` is the
`(d + 1) × (d + 1)` integer matrix with column `0` equal to `(q i : ℤ)` and columns `j.succ`
equal to `p i j`. -/
theorem abs_det_rat_diff_eq {d : ℕ} (p : Fin (d + 1) → (Fin d → ℤ))
    (q : Fin (d + 1) → ℕ) (hq : ∀ i, 0 < q i) :
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
      Matrix.of fun i j ↦ Fin.cases (q i : ℤ) (fun j' ↦ p i j') j
    |Matrix.det (Matrix.of fun i j : Fin d ↦
        (p i.succ j : ℝ) / (q i.succ : ℝ) - (p 0 j : ℝ) / (q 0 : ℝ))| =
      |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) := by
  intro M
  have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin (d + 1), (q i : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (q i)
  rw [det_rat_diff_aux p q hq, abs_div, abs_of_nonneg hprod_nn]

end RationalDeterminant

/-! ### 3. Hyperplane Containment from Vanishing Determinant -/

section HyperplaneContainment

private theorem exists_hyperplane_of_finrank_lt {d : ℕ}
    (W : Submodule ℝ (Fin d → ℝ)) (hW : Module.finrank ℝ W < d) (x₀ : Fin d → ℝ) :
    ∃ H : AffineSubspace ℝ (Fin d → ℝ),
      Module.finrank ℝ H.direction + 1 = d ∧ x₀ ∈ H ∧ W ≤ H.direction := by
  have hlt : W < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    exact hW.false
  obtain ⟨f, hf0, hWf⟩ := W.exists_le_ker_of_lt_top hlt
  have hsurj : Function.Surjective f := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (LinearMap.ext h)
    intro r
    exact ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  refine ⟨AffineSubspace.mk' x₀ (LinearMap.ker f), ?_,
    AffineSubspace.self_mem_mk' x₀ _, ?_⟩
  · rw [AffineSubspace.direction_mk']
    omega
  · rw [AffineSubspace.direction_mk']
    exact hWf

private theorem exists_hyperplane_of_det_eq_zero {d : ℕ}
    (v : Fin (d + 1) → (Fin d → ℝ))
    (hdet : Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j) = 0) :
    ∃ H : AffineSubspace ℝ (Fin d → ℝ),
      Module.finrank ℝ H.direction + 1 = d ∧ ∀ i, v i ∈ H := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j
  have hdetT : LinearMap.det Mᵀ.toLin' = 0 := by
    rw [LinearMap.det_toLin', Matrix.det_transpose]
    exact hdet
  have hrange_lt : LinearMap.range Mᵀ.toLin' < ⊤ :=
    LinearMap.range_lt_top_of_det_eq_zero hdetT
  have hfinrank_lt : Module.finrank ℝ (LinearMap.range Mᵀ.toLin') < d := by
    have hlt := Submodule.finrank_lt hrange_lt.ne
    rwa [Module.finrank_fin_fun] at hlt
  obtain ⟨H, hHdim, hv0, hle⟩ :=
    exists_hyperplane_of_finrank_lt (LinearMap.range Mᵀ.toLin') hfinrank_lt (v 0)
  refine ⟨H, hHdim, fun k ↦ ?_⟩
  refine Fin.cases hv0 (fun i ↦ ?_) k
  have hmem : v i.succ - v 0 ∈ LinearMap.range Mᵀ.toLin' := by
    refine ⟨Pi.single i (1 : ℝ), ?_⟩
    ext j
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M,
      Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
  have hdir : v i.succ -ᵥ v 0 ∈ H.direction := hle hmem
  have hvadd := AffineSubspace.vadd_mem_of_mem_direction hdir hv0
  rwa [vsub_vadd] at hvadd

end HyperplaneContainment

/-! ### 4. The Simplex Lemma -/

section SimplexLemma

/-- Strict-inequality Simplex Lemma (valid for all `d, Q : ℕ`):
if `E ⊆ ℝ^d` is convex with `volume E < (d!)⁻¹ * Q^{-(d + 1)}`, then any `d + 1` rational points
in `E` with denominators in `[1, Q]` lie in a common codimension-`1` affine hyperplane. -/
theorem simplex_lemma_strict {d Q : ℕ}
    {E : Set (Fin d → ℝ)} (hE : Convex ℝ E)
    (hvol : volume E < ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹))
    (p : Fin (d + 1) → (Fin d → ℤ)) (q : Fin (d + 1) → ℕ)
    (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Q)
    (hmem : ∀ i, (fun j ↦ (p i j : ℝ) / (q i : ℝ)) ∈ E) :
    ∃ H : AffineSubspace ℝ (Fin d → ℝ),
      Module.finrank ℝ H.direction + 1 = d ∧
        ∀ i, (fun j ↦ (p i j : ℝ) / (q i : ℝ)) ∈ H := by
  let v : Fin (d + 1) → (Fin d → ℝ) := fun i j ↦ (p i j : ℝ) / (q i : ℝ)
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.of fun i j ↦ Fin.cases (q i : ℤ) (fun j' ↦ p i j') j
  have hqpos : ∀ i, 0 < q i := fun i ↦ Nat.pos_of_ne_zero (by have := (hq i).1; omega)
  have hdet0 : Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j) = 0 := by
    by_contra hne
    have hMdet : M.det ≠ 0 := by
      intro h0
      have habs : |Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| =
          |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) := abs_det_rat_diff_eq p q hqpos
      rw [h0] at habs
      simp only [Int.cast_zero, abs_zero, zero_div, abs_eq_zero] at habs
      exact hne habs
    have hMabs : (1 : ℝ) ≤ |(M.det : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hMdet
      exact_mod_cast h1
    have hprod_le : (∏ i : Fin (d + 1), (q i : ℝ)) ≤ (Q : ℝ) ^ (d + 1) := by
      have hnat : ∏ i : Fin (d + 1), q i ≤ ∏ _i : Fin (d + 1), Q :=
        Finset.prod_le_prod fun i _ ↦ (hq i).2
      have hreal : ((∏ i : Fin (d + 1), q i : ℕ) : ℝ) ≤ ((∏ _i : Fin (d + 1), Q : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa using hreal
    have hprod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), (q i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hqpos i)
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hlow : (d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹ ≤
        |Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| / (d.factorial : ℝ) := by
      have habs : |Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| =
          |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) := abs_det_rat_diff_eq p q hqpos
      rw [habs]
      have h1 : ((Q : ℝ) ^ (d + 1))⁻¹ ≤ |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) := by
        calc ((Q : ℝ) ^ (d + 1))⁻¹
            = 1 / (Q : ℝ) ^ (d + 1) := (one_div _).symm
          _ ≤ 1 / ∏ i : Fin (d + 1), (q i : ℝ) :=
              one_div_le_one_div_of_le hprod_pos hprod_le
          _ ≤ |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) :=
              div_le_div_of_nonneg_right hMabs hprod_pos.le
      calc (d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹
          = ((Q : ℝ) ^ (d + 1))⁻¹ / (d.factorial : ℝ) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ (|(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ)) / (d.factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 hfac_pos.le
    have hsub : convexHull ℝ (Set.range v) ⊆ E :=
      convexHull_min (Set.range_subset_iff.mpr hmem) hE
    have hmeas : ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹) ≤ volume E := by
      calc ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹)
          ≤ ENNReal.ofReal
              (|Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| / (d.factorial : ℝ)) :=
            ENNReal.ofReal_le_ofReal hlow
        _ = volume (convexHull ℝ (Set.range v)) := (volume_convexHull_range_fin_succ v).symm
        _ ≤ volume E := measure_mono hsub
    exact not_lt_of_ge hmeas hvol
  exact exists_hyperplane_of_det_eq_zero v hdet0

/-- Non-strict Simplex Lemma for `Q ≥ 2` (matching Lemma 1 verbatim):
if `E ⊆ ℝ^d` is convex with `volume E ≤ (d!)⁻¹ * Q^{-(d + 1)}` and `2 ≤ Q`, then any `d + 1`
rational points in `E` with denominators in `[1, Q]` lie in a common codimension-`1` affine
hyperplane. -/
theorem simplex_lemma_of_two_le {d Q : ℕ} (hQ : 2 ≤ Q)
    {E : Set (Fin d → ℝ)} (hE : Convex ℝ E)
    (hvol : volume E ≤ ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹))
    (p : Fin (d + 1) → (Fin d → ℤ)) (q : Fin (d + 1) → ℕ)
    (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Q)
    (hmem : ∀ i, (fun j ↦ (p i j : ℝ) / (q i : ℝ)) ∈ E) :
    ∃ H : AffineSubspace ℝ (Fin d → ℝ),
      Module.finrank ℝ H.direction + 1 = d ∧
        ∀ i, (fun j ↦ (p i j : ℝ) / (q i : ℝ)) ∈ H := by
  let v : Fin (d + 1) → (Fin d → ℝ) := fun i j ↦ (p i j : ℝ) / (q i : ℝ)
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.of fun i j ↦ Fin.cases (q i : ℤ) (fun j' ↦ p i j') j
  have hqpos : ∀ i, 0 < q i := fun i ↦ Nat.pos_of_ne_zero (by have := (hq i).1; omega)
  have hdet0 : Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j) = 0 := by
    by_contra hne
    have hMdet : M.det ≠ 0 := by
      intro h0
      have habs : |Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| =
          |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) := abs_det_rat_diff_eq p q hqpos
      rw [h0] at habs
      simp only [Int.cast_zero, abs_zero, zero_div, abs_eq_zero] at habs
      exact hne habs
    have hprod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), (q i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hqpos i)
    have hQpos : (0 : ℝ) < (Q : ℝ) ^ (d + 1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hstrict : ((Q : ℝ) ^ (d + 1))⁻¹ < |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) := by
      by_cases hall : ∀ i, q i = Q
      · -- Column 0 of `M` is `Q • (1, ..., 1)`, so `(Q : ℤ) ∣ M.det` and hence `Q ≤ |M.det|`.
        let M' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
          Matrix.of fun i j ↦ Fin.cases (1 : ℤ) (fun j' ↦ p i j') j
        have hM_upd : M = M'.updateCol 0 ((Q : ℤ) • (fun _ : Fin (d + 1) ↦ (1 : ℤ))) := by
          ext i j
          refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [M, M', hall i]
          · simp [M, M', Fin.succ_ne_zero j']
        have hdvd : (Q : ℤ) ∣ M.det := by
          refine ⟨(M'.updateCol 0 (fun _ ↦ 1)).det, ?_⟩
          rw [hM_upd, Matrix.det_updateCol_smul]
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k ≠ 0 := fun h ↦ hMdet (by rw [h, mul_zero] at hk; exact hk)
        have hQ_le_abs : (Q : ℝ) ≤ |(M.det : ℝ)| := by
          have h1 : (Q : ℤ) ≤ |M.det| := by
            rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
            exact le_mul_of_one_le_right (Nat.cast_nonneg Q) (Int.one_le_abs hk0)
          exact_mod_cast h1
        have hprod_eq : (∏ i : Fin (d + 1), (q i : ℝ)) = (Q : ℝ) ^ (d + 1) := by
          simp [hall]
        have h1_lt_Q : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
        rw [hprod_eq, ← one_div]
        exact div_lt_div_of_pos_right (h1_lt_Q.trans_le hQ_le_abs) hQpos
      · -- Some `q i₀ < Q`, so `∏ q i < Q^{d + 1}` while `1 ≤ |M.det|`.
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hi₀_lt : q i₀ < Q := lt_of_le_of_ne (hq i₀).2 hi₀
        have hprod_lt : (∏ i : Fin (d + 1), (q i : ℝ)) < (Q : ℝ) ^ (d + 1) := by
          have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, (q i : ℝ) :=
            Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hqpos i)
          have hrest_le : ∏ i ∈ Finset.univ.erase i₀, (q i : ℝ) ≤
              ∏ _i ∈ Finset.univ.erase i₀, (Q : ℝ) := by
            have hnat : ∏ i ∈ Finset.univ.erase i₀, q i ≤ ∏ _i ∈ Finset.univ.erase i₀, Q :=
              Finset.prod_le_prod fun i _ ↦ (hq i).2
            exact_mod_cast hnat
          have hmul : (q i₀ : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (q i : ℝ) <
              (Q : ℝ) * ∏ _i ∈ Finset.univ.erase i₀, (Q : ℝ) := by
            calc (q i₀ : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (q i : ℝ)
                < (Q : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (q i : ℝ) :=
                  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi₀_lt) hrest_pos
              _ ≤ (Q : ℝ) * ∏ _i ∈ Finset.univ.erase i₀, (Q : ℝ) :=
                  mul_le_mul_of_nonneg_left hrest_le (Nat.cast_nonneg Q)
          rw [Finset.mul_prod_erase Finset.univ (fun i ↦ (q i : ℝ)) (Finset.mem_univ i₀),
            Finset.mul_prod_erase Finset.univ (fun _ ↦ (Q : ℝ)) (Finset.mem_univ i₀)] at hmul
          simpa using hmul
        have hMabs : (1 : ℝ) ≤ |(M.det : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |M.det| := Int.one_le_abs hMdet
          exact_mod_cast h1
        calc ((Q : ℝ) ^ (d + 1))⁻¹
            = 1 / (Q : ℝ) ^ (d + 1) := (one_div _).symm
          _ < 1 / ∏ i : Fin (d + 1), (q i : ℝ) :=
              one_div_lt_one_div_of_lt hprod_pos hprod_lt
          _ ≤ |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) :=
              div_le_div_of_nonneg_right hMabs hprod_pos.le
    have hvol_lt : (d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹ <
        |Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| / (d.factorial : ℝ) := by
      have habs : |Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| =
          |(M.det : ℝ)| / ∏ i : Fin (d + 1), (q i : ℝ) := abs_det_rat_diff_eq p q hqpos
      rw [habs, mul_comm, ← div_eq_mul_inv]
      exact div_lt_div_of_pos_right hstrict hfac_pos
    have hsub : convexHull ℝ (Set.range v) ⊆ E :=
      convexHull_min (Set.range_subset_iff.mpr hmem) hE
    have hmeas_lt : ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹) < volume E := by
      calc ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹)
          < ENNReal.ofReal
              (|Matrix.det (Matrix.of fun i j : Fin d ↦ v i.succ j - v 0 j)| / (d.factorial : ℝ)) :=
            ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hvol_lt) |>.mpr hvol_lt
        _ = volume (convexHull ℝ (Set.range v)) := (volume_convexHull_range_fin_succ v).symm
        _ ≤ volume E := measure_mono hsub
    exact not_lt_of_ge hvol hmeas_lt
  exact exists_hyperplane_of_det_eq_zero v hdet0

/-- Set-level Simplex Lemma: all rational points in a convex set `E ⊆ ℝ^d` with denominator
`1 ≤ q ≤ Q` span a proper affine subspace of direction dimension `< d`, and hence lie in a single
codimension-`1` affine hyperplane, provided either `volume E < (d!)⁻¹ Q^{-(d + 1)}` (for `Q ≥ 1`)
or `2 ≤ Q` and `volume E ≤ (d!)⁻¹ Q^{-(d + 1)}`. -/
theorem simplex_lemma_affineSpan {d Q : ℕ} (hd : 1 ≤ d)
    {E : Set (Fin d → ℝ)} (hE : Convex ℝ E)
    (hvol : volume E < ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹) ∨
      (2 ≤ Q ∧ volume E ≤ ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((Q : ℝ) ^ (d + 1))⁻¹))) :
    let S : Set (Fin d → ℝ) :=
      {x ∈ E | ∃ (p : Fin d → ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ x = fun j ↦ (p j : ℝ) / (q : ℝ)}
    affineSpan ℝ S ≠ ⊤ ∧ Module.finrank ℝ (affineSpan ℝ S).direction < d ∧
      ∃ H : AffineSubspace ℝ (Fin d → ℝ),
        Module.finrank ℝ H.direction + 1 = d ∧ S ⊆ (H : Set (Fin d → ℝ)) := by
  intro S
  have hfinrank_lt : Module.finrank ℝ (affineSpan ℝ S).direction < d := by
    have hle : Module.finrank ℝ (affineSpan ℝ S).direction ≤ d := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (affineSpan ℝ S).direction
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, AffineSubspace.span_empty, AffineSubspace.direction_bot, finrank_bot] at heq
      omega
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have htop : (affineSpan ℝ S).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using heq)
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hx₀] at htop
    obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
      exists_linearIndependent ℝ ((· -ᵥ x₀) '' S)
    have hb_top : Submodule.span ℝ b = ⊤ := hb_span.trans htop
    have hfin_b : Finite b := hb_li.finite
    let : Fintype b := Fintype.ofFinite b
    have hcard : Fintype.card b = d := by
      have h1 := finrank_span_eq_card hb_li
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_top, finrank_top,
        Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin d ≃ b := (Fintype.equivFinOfCardEq hcard).symm
    have hvec_mem : ∀ i : Fin d, ∃ y ∈ S, y - x₀ = (e i : Fin d → ℝ) := fun i ↦ by
      have hmem := hb_sub (e i).2
      rcases hmem with ⟨y, hyS, hy⟩
      exact ⟨y, hyS, hy⟩
    choose y hyS hy_eq using hvec_mem
    let v : Fin (d + 1) → (Fin d → ℝ) := Fin.cons x₀ y
    have hvS : ∀ k : Fin (d + 1), v k ∈ S := Fin.cases hx₀ hyS
    choose p q hq1 hq2 hv_eq using fun k ↦ (hvS k).2
    have hv_memE : ∀ k, (fun j ↦ (p k j : ℝ) / (q k : ℝ)) ∈ E := fun k ↦ by
      rw [← hv_eq k]; exact (hvS k).1
    have hH : ∃ H : AffineSubspace ℝ (Fin d → ℝ),
        Module.finrank ℝ H.direction + 1 = d ∧
          ∀ k, (fun j ↦ (p k j : ℝ) / (q k : ℝ)) ∈ H := by
      rcases hvol with hlt | ⟨hQ2, hle'⟩
      · exact simplex_lemma_strict hE hlt p q (fun k ↦ ⟨hq1 k, hq2 k⟩) hv_memE
      · exact simplex_lemma_of_two_le hQ2 hE hle' p q (fun k ↦ ⟨hq1 k, hq2 k⟩) hv_memE
    obtain ⟨H, hHdim, hvH⟩ := hH
    have hvH' : ∀ k, v k ∈ H := fun k ↦ by rw [hv_eq k]; exact hvH k
    have hspan_le :
        Submodule.span ℝ (Set.range fun i : Fin d ↦ (e i : Fin d → ℝ)) ≤ H.direction := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [← hy_eq i]
      exact AffineSubspace.vsub_mem_direction (hvH' i.succ) (hvH' 0)
    have hrange_eq : (Set.range fun i : Fin d ↦ (e i : Fin d → ℝ)) = (b : Set (Fin d → ℝ)) := by
      ext z
      simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
    rw [hrange_eq, hb_top] at hspan_le
    have hHtop : H.direction = ⊤ := top_le_iff.mp hspan_le
    rw [hHtop, finrank_top, Module.finrank_fin_fun] at hHdim
    omega
  have hne_top : affineSpan ℝ S ≠ ⊤ := fun htop ↦ by
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hfinrank_lt
    exact hfinrank_lt.false
  refine ⟨hne_top, hfinrank_lt, ?_⟩
  rcases S.eq_empty_or_nonempty with hS_empty | ⟨x₀, hx₀⟩
  · have hbot_lt : Module.finrank ℝ (⊥ : Submodule ℝ (Fin d → ℝ)) < d := by
      rw [finrank_bot]; omega
    obtain ⟨H, hHdim, -, -⟩ := exists_hyperplane_of_finrank_lt ⊥ hbot_lt 0
    exact ⟨H, hHdim, by rw [hS_empty]; exact Set.empty_subset _⟩
  · obtain ⟨H, hHdim, hx₀H, hdir_le⟩ :=
      exists_hyperplane_of_finrank_lt (affineSpan ℝ S).direction hfinrank_lt x₀
    refine ⟨H, hHdim, fun x hxS ↦ ?_⟩
    have hsub : x -ᵥ x₀ ∈ (affineSpan ℝ S).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hxS) (subset_affineSpan ℝ S hx₀)
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction (hdir_le hsub) hx₀H
    rwa [vsub_vadd] at hvadd

/-- Boundary counterexample at `Q = 1`: for every `d : ℕ`, `orthantSimplex d 1` is convex, has
exact volume `(d!)⁻¹ * 1^{-(d + 1)}`, and contains `d + 1` integer vertices (`0` and the standard
basis vectors) such that no proper affine subspace `H ≠ ⊤` of `Fin d → ℝ` (and in particular no
codimension-`1` affine hyperplane) contains all `d + 1` of them. -/
theorem simplex_lemma_counterexample_Q_eq_one (d : ℕ) :
    Convex ℝ (orthantSimplex d 1) ∧
    volume (orthantSimplex d 1) = ENNReal.ofReal ((d.factorial : ℝ)⁻¹ * ((1 : ℝ) ^ (d + 1))⁻¹) ∧
    ∃ (p : Fin (d + 1) → (Fin d → ℤ)) (q : Fin (d + 1) → ℕ),
      (∀ i, 1 ≤ q i ∧ q i ≤ 1) ∧
      (∀ i, (fun j ↦ (p i j : ℝ) / (q i : ℝ)) ∈ orthantSimplex d 1) ∧
      (∀ H : AffineSubspace ℝ (Fin d → ℝ), H ≠ ⊤ →
        ¬ ∀ i, (fun j ↦ (p i j : ℝ) / (q i : ℝ)) ∈ H) ∧
      ¬ ∃ H : AffineSubspace ℝ (Fin d → ℝ),
        Module.finrank ℝ H.direction + 1 = d ∧
          ∀ i, (fun j ↦ (p i j : ℝ) / (q i : ℝ)) ∈ H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orthantSimplex_one_eq_coordinateSimplex d]
    exact convex_coordinateSimplex (Fin d)
  · rw [volume_orthantSimplex d zero_le_one]
    simp [one_div]
  · refine ⟨fun k ↦ Fin.cases 0 (fun i ↦ Pi.single i (1 : ℤ)) k, fun _ ↦ 1,
      fun _ ↦ ⟨le_rfl, le_rfl⟩, fun k ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun i ↦ ?_) k
      · simp
      · simp only [Fin.cases_succ, Nat.cast_one, div_one, mem_orthantSimplex_iff]
        refine ⟨fun j ↦ ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        · have hsingle : (fun j : Fin d ↦ ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℝ)) =
              Pi.single i (1 : ℝ) := by
            ext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Pi.single_eq_of_ne hj]
          rw [hsingle]
          simp [Pi.single_apply]
    · have htop_of_mem : ∀ H : AffineSubspace ℝ (Fin d → ℝ),
          (∀ i, (fun j ↦ ((Fin.cases 0 (fun i ↦ Pi.single i (1 : ℤ)) i : Fin d → ℤ) j : ℝ) /
            ((1 : ℕ) : ℝ)) ∈ H) → H = ⊤ := fun H hH ↦ by
        have h0H : (0 : Fin d → ℝ) ∈ H := by
          have h0' := hH 0
          have hzero : (fun j : Fin d ↦
              ((Fin.cases 0 (fun i ↦ Pi.single i (1 : ℤ)) (0 : Fin (d + 1)) : Fin d → ℤ) j : ℝ) /
                ((1 : ℕ) : ℝ)) = (0 : Fin d → ℝ) := by
            ext j; simp
          rwa [hzero] at h0'
        have hbasis : ∀ i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ H.direction := fun i ↦ by
          have hiH := hH i.succ
          have hsingle : (fun j : Fin d ↦ ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℝ) / (1 : ℝ)) =
              Pi.single i (1 : ℝ) := by
            ext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [Pi.single_eq_of_ne hj]
          simp only [Fin.cases_succ, Nat.cast_one] at hiH
          rw [hsingle] at hiH
          simpa using AffineSubspace.vsub_mem_direction hiH h0H
        have hdir_top : H.direction = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hx : x = ∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
            ext j
            simp [Finset.sum_apply, Pi.single_apply]
          rw [hx]
          exact Submodule.sum_mem H.direction fun i _ ↦ H.direction.smul_mem (x i) (hbasis i)
        ext x
        simp only [AffineSubspace.mem_top, iff_true]
        have hx : x -ᵥ 0 ∈ H.direction := by rw [hdir_top]; trivial
        simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0H
      refine ⟨fun H hne hH ↦ hne (htop_of_mem H hH), ?_⟩
      rintro ⟨H, hHdim, hH⟩
      have hHtop := htop_of_mem H hH
      rw [hHtop, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hHdim
      omega

end SimplexLemma

end Papers.arxiv_2310_01947
