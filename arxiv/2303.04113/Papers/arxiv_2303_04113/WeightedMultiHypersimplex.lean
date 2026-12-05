module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113 (2023-03-07 preprint), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import Papers.arxiv_2303_04113.Panhandle
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Weighted Multi-Hypersimplices and Iterated-Derivative Ehrhart Formula

This module defines weighted multi-hypersimplices `LatticePolytope.weightedMultiHypersimplex` in
`\mathbb{R}^n` with block sizes `a : Fin r → ℕ` and upper bounds `c : Fin r → ℕ`, establishes
convexity, boundedness, nonemptiness, the panhandle specialization `(1, ..., 1, 2)` coinciding with
`(Matroid.panhandleMatroid k (n - 2) n).basePolytope` for `c = (1, ..., 1)`, the integer
lattice-point count characterization, and McGinnis's iterated-derivative polynomial product
formula for `\mathrm{ehr}(\Delta_{k, a, c}, t)`.

## Main declarations

- `LatticePolytope.blockSum`, `LatticePolytope.weightedMultiHypersimplex`,
  `LatticePolytope.convex_weightedMultiHypersimplex`,
  `LatticePolytope.isBounded_weightedMultiHypersimplex`,
  `LatticePolytope.weightedMultiHypersimplex_nonempty`:
  definition and basic convex/geometric properties of `\Delta_{k, a, c}`.
- `LatticePolytope.panhandleBlockSizes`, `LatticePolytope.sum_panhandleBlockSizes`,
  `LatticePolytope.weightedMultiHypersimplex_panhandleBlockSizes_eq`,
  `LatticePolytope.weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope`,
  `LatticePolytope.affineDim_weightedMultiHypersimplex_panhandleBlockSizes_one`,
  `LatticePolytope.affineDim_weightedMultiHypersimplex_panhandleBlockSizes_one_sub_one`:
  panhandle block sizes `(1, ..., 1, 2)` and identification with panhandle base polytopes.
- `LatticePolytope.ehrCount_weightedMultiHypersimplex_zero`,
  `LatticePolytope.ehrCount_weightedMultiHypersimplex_eq_ncard_int`,
  `LatticePolytope.ehrCount_weightedMultiHypersimplex_eq_coeff_prod`,
  `LatticePolytope.ehrCount_weightedMultiHypersimplex_eq_coeff_prod_deriv`:
  integer lattice-point count, polynomial product coefficient formula, and iterated-derivative
  formula for `\mathrm{ehr}(\Delta_{k, a, c}, t)`.

## Source correspondence

In `main.tex`:

- Section 1 (`lines 133–159`): `LatticePolytope.weightedMultiHypersimplex_panhandleBlockSizes_eq`,
  `LatticePolytope.weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope`.
- Section 3 (`lines 309–324`): `LatticePolytope.blockSum`,
  `LatticePolytope.weightedMultiHypersimplex`,
  `LatticePolytope.ehrCount_weightedMultiHypersimplex_eq_ncard_int`,
  `LatticePolytope.ehrCount_weightedMultiHypersimplex_eq_coeff_prod`.
- `\label{thm:PolyFormula}` (`lines 325–330`):
  `LatticePolytope.ehrCount_weightedMultiHypersimplex_eq_coeff_prod_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Set Function Polynomial LatticePolytope
open scoped Pointwise

namespace LatticePolytope

section WeightedMultiHypersimplex

/-- Sum of coordinates of `x : Fin n → ℝ` in the `i`-th contiguous block determined by block sizes
`a : Fin r → ℕ`, covering indices `j` with
`(∑ u with u < i, a u) ≤ j.val < (∑ u with u < i, a u) + a i`. -/
def blockSum {r n : ℕ} (a : Fin r → ℕ) (x : Fin n → ℝ) (i : Fin r) : ℝ :=
  ∑ j : Fin n with (∑ u : Fin r with u < i, a u) ≤ j.val ∧
    j.val < (∑ u : Fin r with u < i, a u) + a i, x j

/-- Definitional unfolding of `LatticePolytope.blockSum`. -/
theorem blockSum_def {r n : ℕ} (a : Fin r → ℕ) (x : Fin n → ℝ) (i : Fin r) :
    blockSum a x i =
      ∑ j : Fin n with (∑ u : Fin r with u < i, a u) ≤ j.val ∧
        j.val < (∑ u : Fin r with u < i, a u) + a i, x j := rfl

private lemma blockSum_add {r n : ℕ} (a : Fin r → ℕ) (x y : Fin n → ℝ) (i : Fin r) :
    blockSum a (x + y) i = blockSum a x i + blockSum a y i := by
  simp [blockSum_def, Finset.sum_add_distrib]

private lemma blockSum_smul {r n : ℕ} (a : Fin r → ℕ) (s : ℝ) (x : Fin n → ℝ) (i : Fin r) :
    blockSum a (s • x) i = s * blockSum a x i := by
  simp [blockSum_def, ← Finset.mul_sum]

/-- **Weighted multi-hypersimplex** `\Delta_{k, a, c}` in `\mathbb{R}^n` of total coordinate sum
`k`, block sizes `a : Fin r → ℕ`, and block upper bounds `c : Fin r → ℕ`. -/
def weightedMultiHypersimplex (k : ℕ) {r n : ℕ} (a c : Fin r → ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j : Fin n, x j = (k : ℝ) ∧
    ∀ i : Fin r, blockSum a x i ≤ (c i : ℝ)}

/-- Definitional unfolding of `LatticePolytope.weightedMultiHypersimplex`. -/
theorem weightedMultiHypersimplex_def (k : ℕ) {r n : ℕ} (a c : Fin r → ℕ) :
    weightedMultiHypersimplex (n := n) k a c =
      {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        ∑ j : Fin n, x j = (k : ℝ) ∧ ∀ i : Fin r, blockSum a x i ≤ (c i : ℝ)} := rfl

@[simp, grind =]
theorem mem_weightedMultiHypersimplex_iff {k r n : ℕ} {a c : Fin r → ℕ} {x : Fin n → ℝ} :
    x ∈ weightedMultiHypersimplex k a c ↔
      (∀ j, 0 ≤ x j) ∧ ∑ j : Fin n, x j = (k : ℝ) ∧
        ∀ i : Fin r, blockSum a x i ≤ (c i : ℝ) := Iff.rfl

/-- Every weighted multi-hypersimplex is convex over `ℝ`. -/
theorem convex_weightedMultiHypersimplex (k : ℕ) {r n : ℕ} (a c : Fin r → ℕ) :
    Convex ℝ (weightedMultiHypersimplex (n := n) k a c) := by
  intro x hx y hy u v hu hv huv
  rw [mem_weightedMultiHypersimplex_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg hu (hx.1 j)) (mul_nonneg hv (hy.1 j)), ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.1, hy.2.1]
    linarith [show u * (k : ℝ) + v * (k : ℝ) = (k : ℝ) by rw [← add_mul, huv, one_mul]]
  · rw [blockSum_add, blockSum_smul, blockSum_smul]
    have h1 := mul_le_mul_of_nonneg_left (hx.2.2 i) hu
    have h2 := mul_le_mul_of_nonneg_left (hy.2.2 i) hv
    linarith [show u * (c i : ℝ) + v * (c i : ℝ) = (c i : ℝ) by rw [← add_mul, huv, one_mul]]

/-- Every weighted multi-hypersimplex is bounded in `Fin n → ℝ`. -/
theorem isBounded_weightedMultiHypersimplex (k : ℕ) {r n : ℕ} (a c : Fin r → ℕ) :
    Bornology.IsBounded (weightedMultiHypersimplex (n := n) k a c) :=
  (Bornology.isBounded_pi.mpr (Or.inr fun _ ↦ Metric.isBounded_Icc (0 : ℝ) (k : ℝ))).subset
    fun _ hx j _ ↦ ⟨hx.1 j,
      (Finset.single_le_sum (fun u _ ↦ hx.1 u) (Finset.mem_univ j)).trans_eq hx.2.1⟩

/-- Block-size tuple `(1, ..., 1, 2)` of length `n - 1` associated to panhandle multi-hypersimplices
in `ℝ^n`. -/
def panhandleBlockSizes (n : ℕ) : Fin (n - 1) → ℕ :=
  fun i ↦ if i.val + 1 < n - 1 then 1 else 2

/-- Definitional unfolding of `LatticePolytope.panhandleBlockSizes`. -/
theorem panhandleBlockSizes_def (n : ℕ) :
    panhandleBlockSizes n = fun i ↦ if i.val + 1 < n - 1 then 1 else 2 := rfl

lemma panhandleBlockSizes_of_lt {n : ℕ} {i : Fin (n - 1)} (hi : i.val + 1 < n - 1) :
    panhandleBlockSizes n i = 1 := ite_eq_left hi

lemma panhandleBlockSizes_of_not_lt {n : ℕ} {i : Fin (n - 1)} (hi : ¬ i.val + 1 < n - 1) :
    panhandleBlockSizes n i = 2 := ite_eq_right hi

/-- Every entry of `LatticePolytope.panhandleBlockSizes n` is at least `1`. -/
theorem one_le_panhandleBlockSizes (n : ℕ) (i : Fin (n - 1)) :
    1 ≤ panhandleBlockSizes n i := by
  by_cases hi : i.val + 1 < n - 1 <;> simp [panhandleBlockSizes_def, hi]

/-- For `2 ≤ n`, the entries of `LatticePolytope.panhandleBlockSizes n` sum to `n`. -/
@[simp]
theorem sum_panhandleBlockSizes {n : ℕ} (hn : 2 ≤ n) :
    ∑ i : Fin (n - 1), panhandleBlockSizes n i = n := by
  let lastIdx : Fin (n - 1) := ⟨n - 2, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
  have hlast : panhandleBlockSizes n lastIdx = 2 :=
    panhandleBlockSizes_of_not_lt (by dsimp only [lastIdx]; omega)
  have hrest : ∀ i ∈ Finset.univ.erase lastIdx, panhandleBlockSizes n i = 1 := fun i hi ↦ by
    have hne : i.val ≠ n - 2 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
    have := i.isLt; exact panhandleBlockSizes_of_lt (by omega)
  rw [hlast, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_fin]
  simp only [smul_eq_mul, mul_one]; omega

private lemma sum_lt_panhandleBlockSizes {n : ℕ} (i : Fin (n - 1)) :
    ∑ u : Fin (n - 1) with u < i, panhandleBlockSizes n u = i.val := by
  have hones : ∀ u ∈ Finset.univ.filter (fun u : Fin (n - 1) ↦ u < i),
      panhandleBlockSizes n u = 1 := fun u hu ↦ by
    have hlt : u.val < i.val := Fin.lt_def.mp (Finset.mem_filter.mp hu).2
    have := i.isLt; exact panhandleBlockSizes_of_lt (by omega)
  rw [Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul, mul_one]
  exact Finset.card_bij (fun u _ ↦ u.val)
    (fun u hu ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hu).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)
    |>.trans (Finset.card_range _)

private lemma blockSum_panhandleBlockSizes_of_lt {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    {i : Fin (n - 1)} (hi : i.val + 1 < n - 1) :
    blockSum (panhandleBlockSizes n) x i = x ⟨i.val, by omega⟩ := by
  rw [blockSum_def, sum_lt_panhandleBlockSizes i, panhandleBlockSizes_of_lt hi,
    show (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < i.val + 1) =
      {⟨i.val, by omega⟩} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega, Finset.sum_singleton]

private lemma blockSum_panhandleBlockSizes_last {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    blockSum (panhandleBlockSizes n) x ⟨n - 2, by omega⟩ =
      x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ := by
  let lastIdx : Fin (n - 1) := ⟨n - 2, by omega⟩
  let e₁ : Fin n := ⟨n - 2, by omega⟩; let e₂ : Fin n := ⟨n - 1, by omega⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ by have := congr_arg Fin.val h; dsimp only [e₁, e₂] at this; omega
  change blockSum (panhandleBlockSizes n) x lastIdx = x e₁ + x e₂
  rw [blockSum_def, sum_lt_panhandleBlockSizes lastIdx,
    panhandleBlockSizes_of_not_lt (by dsimp only [lastIdx]; omega),
    show (Finset.univ.filter fun j : Fin n ↦ lastIdx.val ≤ j.val ∧ j.val < lastIdx.val + 2) =
      {e₁, e₂} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, lastIdx, e₁, e₂]; have := j.isLt; omega,
    Finset.sum_pair he12]

/-- Explicit coordinate description of `\Delta_{k, (1^{(n-2)}, 2), c}` for `2 ≤ n`. -/
theorem weightedMultiHypersimplex_panhandleBlockSizes_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (c : Fin (n - 1) → ℕ) :
    weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) c =
      {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (∀ i : Fin (n - 2), x ⟨i.val, by omega⟩ ≤ (c ⟨i.val, by omega⟩ : ℝ)) ∧
        x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ ≤ (c ⟨n - 2, by omega⟩ : ℝ) ∧
        ∑ j : Fin n, x j = (k : ℝ)} := by
  ext x; simp only [mem_weightedMultiHypersimplex_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hsum, hblk⟩; refine ⟨h0, fun i ↦ ?_, ?_, hsum⟩
    · have hi : (⟨i.val, by omega⟩ : Fin (n - 1)).val + 1 < n - 1 := by
        have := i.isLt; dsimp only; omega
      simpa [blockSum_panhandleBlockSizes_of_lt hn x hi] using hblk ⟨i.val, by omega⟩
    · simpa [blockSum_panhandleBlockSizes_last hn x] using hblk ⟨n - 2, by omega⟩
  · rintro ⟨h0, hinit, hlast, hsum⟩; refine ⟨h0, hsum, fun i ↦ ?_⟩
    by_cases hi : i.val + 1 < n - 1
    · rw [blockSum_panhandleBlockSizes_of_lt hn x hi]; exact hinit ⟨i.val, by omega⟩
    · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [hi_eq, blockSum_panhandleBlockSizes_last hn x]; exact hlast

/-- When `c = (1, ..., 1)`, `2 ≤ n`, and `k ≤ n - 1`, the weighted multi-hypersimplex
`\Delta_{k, (1^{(n-2)}, 2), (1, ..., 1)}` coincides with the base polytope of the panhandle matroid
`Matroid.panhandleMatroid k (n - 2) n`. -/
theorem weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope
    {k n : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) (fun _ ↦ 1) =
      (Matroid.panhandleMatroid k (n - 2) n).basePolytope := by
  rw [weightedMultiHypersimplex_panhandleBlockSizes_eq hn k (fun _ ↦ 1),
    Matroid.basePolytope_panhandleMatroid (by omega) (by omega)]
  let e₁ : Fin n := ⟨n - 2, by omega⟩; let e₂ : Fin n := ⟨n - 1, by omega⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ by have := congr_arg Fin.val h; dsimp only [e₁, e₂] at this; omega
  have hfilter_ge : (Finset.univ.filter fun i : Fin n ↦ n - 2 ≤ i.val) = {e₁, e₂} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, e₁, e₂]; have := i.isLt; omega
  ext x; simp only [Set.mem_ofPred_eq, Nat.cast_one, hfilter_ge, Finset.sum_pair he12]
  constructor
  · rintro ⟨h0, hinit, hpair, hsum⟩; refine ⟨h0, fun j ↦ ?_, hsum, hpair⟩
    by_cases hj : j.val < n - 2
    · exact hinit ⟨j.val, hj⟩
    · have h01 : 0 ≤ x e₁ := h0 e₁; have h02 : 0 ≤ x e₂ := h0 e₂; have hp : x e₁ + x e₂ ≤ 1 := hpair
      rcases (by have := j.isLt; simp only [Fin.ext_iff, e₁, e₂]; omega :
        j = e₁ ∨ j = e₂) with rfl | rfl <;> linarith
  · rintro ⟨h0, h1, hsum, hpair⟩; exact ⟨h0, fun i ↦ h1 ⟨i.val, by omega⟩, hpair, hsum⟩

/-- For `3 ≤ n` and `1 ≤ k ≤ n - 2`, `\Delta_{k, (1^{(n-2)}, 2), (1, ..., 1)}` has affine dimension
`n - 1`. -/
theorem affineDim_weightedMultiHypersimplex_panhandleBlockSizes_one
    {k n : ℕ} (hn : 3 ≤ n) (hk_pos : 1 ≤ k) (hk : k ≤ n - 2) :
    affineDim (weightedMultiHypersimplex (n := n) k (panhandleBlockSizes n) (fun _ ↦ 1)) =
      n - 1 := by
  rw [weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope (by omega) (by omega),
    ← Matroid.basePolytopeDim_eq_affineDim]
  exact Matroid.basePolytopeDim_panhandleMatroid_sub_two hn hk_pos hk

/-- At `k = n - 1` (`2 ≤ n`), `\Delta_{n - 1, (1^{(n-2)}, 2), (1, ..., 1)}` has affine dimension
`1`. -/
theorem affineDim_weightedMultiHypersimplex_panhandleBlockSizes_one_sub_one
    {n : ℕ} (hn : 2 ≤ n) :
    affineDim (weightedMultiHypersimplex (n := n) (n - 1) (panhandleBlockSizes n) (fun _ ↦ 1)) =
      1 := by
  rw [weightedMultiHypersimplex_panhandleBlockSizes_one_eq_basePolytope hn le_rfl,
    ← Matroid.basePolytopeDim_eq_affineDim]
  exact Matroid.basePolytopeDim_panhandleMatroid_sub_one_sub_two hn

end WeightedMultiHypersimplex

section PolyFormula

private lemma blockOffset_add_le {r n : ℕ} {a : Fin r → ℕ} (ha_sum : ∑ i : Fin r, a i = n)
    (i : Fin r) : (∑ u : Fin r with u < i, a u) + a i ≤ n := by
  have hdj : Disjoint (Finset.univ.filter fun u : Fin r ↦ u < i) {i} :=
    Finset.disjoint_singleton_right.mpr (by simp)
  rw [← Finset.sum_singleton (f := a) (a := i), ← Finset.sum_union hdj, ← ha_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma blockOffset_add_le_of_lt {r : ℕ} (a : Fin r → ℕ) {i₁ i₂ : Fin r}
    (h12 : i₁ < i₂) :
    (∑ u : Fin r with u < i₁, a u) + a i₁ ≤ ∑ u : Fin r with u < i₂, a u := by
  have hdj : Disjoint (Finset.univ.filter fun u : Fin r ↦ u < i₁) {i₁} :=
    Finset.disjoint_singleton_right.mpr (by simp)
  rw [← Finset.sum_singleton (f := a) (a := i₁), ← Finset.sum_union hdj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  rcases Finset.mem_union.mp hu with hlt | heq
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hlt).2.trans h12⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, Finset.mem_singleton.mp heq ▸ h12⟩

private def blockSigmaToFin {r n : ℕ} {a : Fin r → ℕ} (ha_sum : ∑ i : Fin r, a i = n)
    (p : Σ i : Fin r, Fin (a i)) : Fin n :=
  ⟨(∑ u : Fin r with u < p.1, a u) + p.2.val,
    lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (blockOffset_add_le ha_sum p.1)⟩

private lemma blockSigmaToFin_injective {r n : ℕ} {a : Fin r → ℕ}
    (ha_sum : ∑ i : Fin r, a i = n) : Injective (blockSigmaToFin ha_sum) := by
  rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ heq
  have hval := congr_arg Fin.val heq; dsimp only [blockSigmaToFin] at hval
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := blockOffset_add_le_of_lt a hlt; have := v₁.isLt; omega
  · have hv₁ := v₁.isLt; have hv₂ := v₂.isLt
    have hveq : v₁.val = v₂.val := Nat.add_left_cancel hval
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hveq))
  · have := blockOffset_add_le_of_lt a hgt; have := v₂.isLt; omega

private noncomputable def blockSigmaEquiv {r n : ℕ} {a : Fin r → ℕ}
    (ha_sum : ∑ i : Fin r, a i = n) : (Σ i : Fin r, Fin (a i)) ≃ Fin n :=
  Equiv.ofBijective (blockSigmaToFin ha_sum)
    ((Fintype.bijective_iff_injective_and_card (blockSigmaToFin ha_sum)).mpr
      ⟨blockSigmaToFin_injective ha_sum, by simp [ha_sum]⟩)

private lemma sum_block_eq_sum_fin {M : Type*} [AddCommMonoid M] {r n : ℕ} {a : Fin r → ℕ}
    (ha_sum : ∑ i : Fin r, a i = n) (f : Fin n → M) (i : Fin r) :
    (∑ j : Fin n with (∑ u : Fin r with u < i, a u) ≤ j.val ∧
      j.val < (∑ u : Fin r with u < i, a u) + a i, f j) =
      ∑ v : Fin (a i), f (blockSigmaToFin ha_sum ⟨i, v⟩) := by
  symm
  refine Finset.sum_bij (fun v _ ↦ blockSigmaToFin ha_sum ⟨i, v⟩)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [blockSigmaToFin]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left v.isLt _⟩⟩)
    (fun v₁ _ v₂ _ h ↦ Fin.ext (by
      have hv := congr_arg Fin.val h; dsimp only [blockSigmaToFin] at hv; omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨⟨j.val - ∑ u : Fin r with u < i, a u, by omega⟩, Finset.mem_univ _,
    Fin.ext (by dsimp only [blockSigmaToFin]; omega)⟩

private lemma sum_univ_eq_sum_blocks {M : Type*} [AddCommMonoid M] {r n : ℕ} {a : Fin r → ℕ}
    (ha_sum : ∑ i : Fin r, a i = n) (f : Fin n → M) :
    ∑ j : Fin n, f j = ∑ i : Fin r, ∑ v : Fin (a i), f (blockSigmaToFin ha_sum ⟨i, v⟩) := by
  rw [← Equiv.sum_comp (blockSigmaEquiv ha_sum) f, Fintype.sum_sigma]; rfl

/-- Whenever `∑ i, a i = n`, `∀ i, 1 ≤ a i`, and `k ≤ ∑ i, c i`, the weighted multi-hypersimplex
`LatticePolytope.weightedMultiHypersimplex k a c` is nonempty. -/
theorem weightedMultiHypersimplex_nonempty {k r n : ℕ} {a c : Fin r → ℕ}
    (ha_sum : ∑ i : Fin r, a i = n) (ha_pos : ∀ i : Fin r, 1 ≤ a i)
    (hk : k ≤ ∑ i : Fin r, c i) :
    (weightedMultiHypersimplex (n := n) k a c).Nonempty := by
  classical
  rcases Nat.eq_zero_or_pos (∑ i : Fin r, c i) with hC0 | hCpos
  · have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, mem_weightedMultiHypersimplex_iff.mpr
      ⟨fun _ ↦ le_rfl, by simp, fun i ↦ by simp [blockSum_def]⟩⟩
  · let e := blockSigmaEquiv ha_sum
    let Ctot : ℝ := (∑ i : Fin r, c i : ℕ)
    have hCtot_pos : 0 < Ctot := Nat.cast_pos.mpr hCpos
    let g : (Σ i : Fin r, Fin (a i)) → ℝ := fun p ↦
      if p.2.val = 0 then (k : ℝ) * (c p.1 : ℝ) / Ctot else 0
    have hblk : ∀ i : Fin r,
        ∑ v : Fin (a i), (g ∘ e.symm) (blockSigmaToFin ha_sum ⟨i, v⟩) =
          (k : ℝ) * (c i : ℝ) / Ctot := fun i ↦ by
      let hv0 : Fin (a i) := ⟨0, ha_pos i⟩
      rw [Finset.sum_eq_single hv0]
      · have he : e.symm (blockSigmaToFin ha_sum ⟨i, hv0⟩) = ⟨i, hv0⟩ :=
          e.symm_apply_apply ⟨i, hv0⟩
        change g (e.symm (blockSigmaToFin ha_sum ⟨i, hv0⟩)) = _; rw [he]; simp [g, hv0]
      · intro v _ hne
        have he : e.symm (blockSigmaToFin ha_sum ⟨i, v⟩) = ⟨i, v⟩ :=
          e.symm_apply_apply ⟨i, v⟩
        have hv_ne : v.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        change g (e.symm (blockSigmaToFin ha_sum ⟨i, v⟩)) = 0; rw [he]; simp [g, hv_ne]
      · exact fun h ↦ absurd (Finset.mem_univ hv0) h
    refine ⟨g ∘ e.symm, mem_weightedMultiHypersimplex_iff.mpr ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩⟩
    · dsimp only [g, Function.comp_apply]; split_ifs <;> positivity
    · rw [sum_univ_eq_sum_blocks ha_sum]
      simp_rw [hblk, ← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum]
      exact mul_div_cancel_right₀ (k : ℝ) hCtot_pos.ne'
    · rw [blockSum_def, sum_block_eq_sum_fin ha_sum, hblk i, div_le_iff₀ hCtot_pos,
        mul_comm (c i : ℝ)]
      have hhk : (k : ℝ) ≤ Ctot := by dsimp only [Ctot]; exact_mod_cast hk
      exact mul_le_mul_of_nonneg_right hhk (Nat.cast_nonneg (c i))

/-- At dilation `t = 0`, any nonempty weighted multi-hypersimplex (`∑ i, a i = n`, `∀ i, 1 ≤ a i`,
`k ≤ ∑ i, c i`) has Ehrhart count `1`. -/
theorem ehrCount_weightedMultiHypersimplex_zero {k r n : ℕ} {a c : Fin r → ℕ}
    (ha_sum : ∑ i : Fin r, a i = n) (ha_pos : ∀ i : Fin r, 1 ≤ a i)
    (hk : k ≤ ∑ i : Fin r, c i) :
    ehrCount (weightedMultiHypersimplex (n := n) k a c) 0 = 1 :=
  ehrCount_zero (weightedMultiHypersimplex_nonempty ha_sum ha_pos hk)

/-- For `1 ≤ t`, `LatticePolytope.ehrCount (weightedMultiHypersimplex k a c) t` counts nonnegative
integer vectors `z : Fin n → ℤ` summing to `k * t` whose `i`-th block sum is at most `c i * t`. -/
theorem ehrCount_weightedMultiHypersimplex_eq_ncard_int
    {k r n t : ℕ} {a c : Fin r → ℕ} (ht : 1 ≤ t) :
    ehrCount (weightedMultiHypersimplex (n := n) k a c) t =
      Set.ncard {z : Fin n → ℤ | (∀ j, 0 ≤ z j) ∧ ∑ j : Fin n, z j = ((k * t : ℕ) : ℤ) ∧
        ∀ i : Fin r,
          (∑ j : Fin n with (∑ u : Fin r with u < i, a u) ≤ j.val ∧
            j.val < (∑ u : Fin r with u < i, a u) + a i, z j) ≤ ((c i * t : ℕ) : ℤ)} := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [ehrCount_def, latticeSet_def]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set, mem_weightedMultiHypersimplex_iff, blockSum_def]
  constructor
  · rintro ⟨x, ⟨hx0, hxsum, hxblk⟩, htx⟩
    have hzx : ∀ j, (z j : ℝ) = (t : ℝ) * x j := fun j ↦ (congr_fun htx j).symm
    refine ⟨fun j ↦ by exact_mod_cast (hzx j ▸ mul_nonneg ht_pos.le (hx0 j)), ?_, fun i ↦ ?_⟩
    · exact_mod_cast (show ((∑ j : Fin n, z j : ℤ) : ℝ) = (((k * t : ℕ) : ℤ) : ℝ) by
        push_cast; simp only [hzx, ← Finset.mul_sum, hxsum]; ring)
    · exact_mod_cast (show ((∑ j : Fin n with (∑ u : Fin r with u < i, a u) ≤ j.val ∧
          j.val < (∑ u : Fin r with u < i, a u) + a i, z j : ℤ) : ℝ) ≤
          (((c i * t : ℕ) : ℤ) : ℝ) by
        push_cast; simp only [hzx, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hxblk i) ht_pos.le).trans_eq (mul_comm _ _))
  · rintro ⟨hz0, hzsum, hzblk⟩
    refine ⟨fun j ↦ (z j : ℝ) / (t : ℝ),
      ⟨fun j ↦ div_nonneg (by exact_mod_cast hz0 j) ht_pos.le, ?_, fun i ↦ ?_⟩,
      funext fun j ↦ by simp [mul_div_cancel₀ _ ht_pos.ne']⟩
    · rw [← Finset.sum_div, ← Int.cast_sum, hzsum]; push_cast
      exact mul_div_cancel_right₀ _ ht_pos.ne'
    · rw [← Finset.sum_div, div_le_iff₀ ht_pos, ← Int.cast_sum]; exact_mod_cast hzblk i

private def tupleSumFinset (m u : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (u + 1)).filter fun w ↦ ∑ v : Fin m, w v = u

private lemma mem_tupleSumFinset_iff {m u : ℕ} {w : Fin m → ℕ} :
    w ∈ tupleSumFinset m u ↔ ∑ v : Fin m, w v = u := by
  simp only [tupleSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum v
  have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (w x)) (Finset.mem_univ v)
  omega

private lemma sum_range_add_choose (d : ℕ) :
    ∀ u : ℕ, (∑ j ∈ Finset.range (u + 1), (j + d).choose d) = (u + (d + 1)).choose (d + 1)
  | 0 => by simp
  | u + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose d u,
      show u + 1 + (d + 1) = (u + 1 + d) + 1 by omega, Nat.choose_succ_succ,
      show u + 1 + d = u + (d + 1) by omega, add_comm]

private lemma card_tupleSumFinset_succ :
    ∀ (d u : ℕ), (tupleSumFinset (d + 1) u).card = (u + d).choose d
  | 0, u => by
    have heq : tupleSumFinset 1 u = {fun _ ↦ u} := by
      ext w; rw [mem_tupleSumFinset_iff, Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ h, fun h ↦ congr_fun h 0⟩
    simp [heq]
  | d + 1, u => by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun (w : Fin (d + 2) → ℕ) ↦ w 0)
      (t := Finset.range (u + 1)) (fun w hw ↦ Finset.mem_range.mpr (by
        have h := mem_tupleSumFinset_iff.mp hw
        have h0 := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (w x))
          (Finset.mem_univ (0 : Fin (d + 2)))
        change w 0 < u + 1
        rw [h] at h0; omega))]
    have hfib : ∀ j ∈ Finset.range (u + 1),
        ((tupleSumFinset (d + 2) u).filter (fun w ↦ w 0 = j)).card =
          (tupleSumFinset (d + 1) (u - j)).card := fun j hj ↦
      Finset.card_bij (fun w _ ↦ Fin.tail w)
        (fun w hw ↦ mem_tupleSumFinset_iff.mpr (by
          obtain ⟨hwm, hw0⟩ := Finset.mem_filter.mp hw
          have hsum := mem_tupleSumFinset_iff.mp hwm; rw [Fin.sum_univ_succ] at hsum
          change ∑ i : Fin (d + 1), w i.succ = u - j; omega))
        (fun w₁ hw₁ w₂ hw₂ htail ↦ by
          have h1 := (Finset.mem_filter.mp hw₁).2; have h2 := (Finset.mem_filter.mp hw₂).2
          rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h1, h2, htail])
        (fun w' hw' ↦ by
          let w : Fin (d + 2) → ℕ := Fin.cons j w'
          refine ⟨w, Finset.mem_filter.mpr ⟨mem_tupleSumFinset_iff.mpr (by
            have hsum := mem_tupleSumFinset_iff.mp hw'; have hj_lt := Finset.mem_range.mp hj
            rw [Fin.sum_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ]; omega),
            Fin.cons_zero (α := fun _ ↦ ℕ) j w'⟩, Fin.tail_cons (α := fun _ ↦ ℕ) j w'⟩)
    rw [Finset.sum_congr rfl hfib]; simp_rw [card_tupleSumFinset_succ d]
    have hrefl := Finset.sum_range_reflect (fun j ↦ (j + d).choose d) (u + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl, sum_range_add_choose d u]

private lemma coeff_prod_fin :
    ∀ (r : ℕ) (b : Fin r → ℕ) (f : Fin r → ℕ → ℕ) (N : ℕ),
      (∏ i : Fin r, ∑ j ∈ Finset.range (b i + 1),
        Polynomial.C (f i j) * (Polynomial.X : Polynomial ℕ) ^ j).coeff N =
        ∑ u ∈ (Fintype.piFinset fun i : Fin r ↦ Finset.range (b i + 1)) with
          ∑ i : Fin r, u i = N, ∏ i : Fin r, f i (u i)
  | 0, b, f, N => by
    rw [Finset.univ_eq_empty, Finset.prod_empty,
      show (Fintype.piFinset fun i : Fin 0 ↦ Finset.range (b i + 1)) = {Fin.elim0} by
        ext u; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun _ ↦ _root_.funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩]
    by_cases hN : N = 0
    · subst hN; simp
    · rw [Polynomial.coeff_one, ite_eq_right hN]
      symm; refine Finset.sum_eq_zero fun u hu ↦ ?_
      exfalso
      have hu' := (Finset.mem_filter.mp hu).2
      simp only [Finset.sum_empty] at hu'
      exact hN hu'.symm
  | r + 1, b, f, N => by
    rw [Fin.prod_univ_succ, Finset.sum_mul, Polynomial.finsetSum_coeff]
    simp_rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have ih : ∀ k, (∏ i : Fin r, ∑ j ∈ Finset.range ((Fin.tail b) i + 1),
        Polynomial.C (f i.succ j) * (Polynomial.X : Polynomial ℕ) ^ j).coeff k =
        ∑ u ∈ (Fintype.piFinset fun i : Fin r ↦ Finset.range ((Fin.tail b) i + 1)) with
          ∑ i : Fin r, u i = k, ∏ i : Fin r, f i.succ (u i) :=
      fun k ↦ coeff_prod_fin r (Fin.tail b) (fun i ↦ f i.succ) k
    have hcoeff_eq : ∀ x,
        f 0 x * (if x ≤ N then (∏ i : Fin r, ∑ j ∈ Finset.range (b i.succ + 1),
            Polynomial.C (f i.succ j) * (Polynomial.X : Polynomial ℕ) ^ j).coeff (N - x)
          else 0) =
        if x ≤ N then
          f 0 x * ∑ u ∈ (Fintype.piFinset fun i : Fin r ↦ Finset.range ((Fin.tail b) i + 1)) with
            ∑ i : Fin r, u i = N - x, ∏ i : Fin r, f i.succ (u i)
        else 0 := fun x ↦ by
      by_cases hxN : x ≤ N
      · simp only [hxN, ↓reduceIte, ← ih (N - x)]; rfl
      · simp [hxN]
    rw [Finset.sum_congr rfl fun x _ ↦ hcoeff_eq x]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u ↦ u 0) (t := Finset.range (b 0 + 1))
      (fun u hu ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) 0)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hjN : j ≤ N
    · rw [ite_eq_left hjN, Finset.mul_sum]
      refine Finset.sum_bij (fun u _ ↦ Fin.tail u)
        (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ hEq ↦ ?_) (fun v hv ↦ ?_) (fun u hu ↦ ?_)
      · have hpi' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hsum' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hu0' : u 0 = j := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Fintype.mem_piFinset.mp hpi' i.succ, ?_⟩
        rw [Fin.sum_univ_succ, hu0'] at hsum'; change ∑ i : Fin r, u i.succ = N - j; omega
      · have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2
        rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, h1, h2, hEq]
      · have hv_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
        have hv_sum := (Finset.mem_filter.mp hv).2
        let u : Fin (r + 1) → ℕ := Fin.cons j v
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr (Fin.cases hj hv_pi), by
            rw [Fin.sum_univ_succ]; simp only [u, Fin.cons_zero, Fin.cons_succ, hv_sum]; omega⟩,
          Fin.cons_zero (α := fun _ ↦ ℕ) j v⟩, Fin.tail_cons (α := fun _ ↦ ℕ) j v⟩
      · have hu0 : u 0 = j := (Finset.mem_filter.mp hu).2
        rw [Fin.prod_univ_succ, hu0]; rfl
    · rw [ite_eq_right hjN]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hsum' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hu0' : u 0 = j := (Finset.mem_filter.mp hu).2
      rw [Fin.sum_univ_succ, hu0'] at hsum'; omega

/-- Polynomial product coefficient formula for the Ehrhart counting function of a weighted
multi-hypersimplex `\Delta_{k, a, c}` when `∑ i, a i = n`, `∀ i, 1 ≤ a i`, and `1 ≤ t`. -/
theorem ehrCount_weightedMultiHypersimplex_eq_coeff_prod
    {k r n t : ℕ} {a c : Fin r → ℕ} (ha_sum : ∑ i : Fin r, a i = n)
    (ha_pos : ∀ i : Fin r, 1 ≤ a i) (ht : 1 ≤ t) :
    ehrCount (weightedMultiHypersimplex (n := n) k a c) t =
      (∏ i : Fin r, ∑ j ∈ Finset.range (c i * t + 1),
        Polynomial.C ((j + a i - 1).choose (a i - 1)) *
          (Polynomial.X : Polynomial ℕ) ^ j).coeff (k * t) := by
  classical
  rw [ehrCount_weightedMultiHypersimplex_eq_ncard_int ht, coeff_prod_fin]
  let S_int : Set (Fin n → ℤ) :=
    {z | (∀ j, 0 ≤ z j) ∧ ∑ j : Fin n, z j = ((k * t : ℕ) : ℤ) ∧
      ∀ i : Fin r,
        (∑ j : Fin n with (∑ u : Fin r with u < i, a u) ≤ j.val ∧
          j.val < (∑ u : Fin r with u < i, a u) + a i, z j) ≤ ((c i * t : ℕ) : ℤ)}
  let U_fin : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun i : Fin r ↦ Finset.range (c i * t + 1)).filter
      fun u ↦ ∑ i : Fin r, u i = k * t
  let G_type := Σ u : U_fin, ∀ i : Fin r, {w : Fin (a i) → ℕ // w ∈ tupleSumFinset (a i) (u.1 i)}
  let e := blockSigmaEquiv ha_sum
  have hbij : S_int ≃ G_type :=
    { toFun := fun z ↦ by
        let w : ∀ i : Fin r, Fin (a i) → ℕ := fun i v ↦
          (z.1 (blockSigmaToFin ha_sum ⟨i, v⟩)).toNat
        have hw_cast : ∀ (i : Fin r) (v : Fin (a i)),
            ((w i v : ℕ) : ℤ) = z.1 (blockSigmaToFin ha_sum ⟨i, v⟩) := fun i v ↦
          Int.toNat_of_nonneg (z.2.1 _)
        let u : Fin r → ℕ := fun i ↦ ∑ v : Fin (a i), w i v
        have hu_mem : u ∈ U_fin := by
          refine Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, ?_⟩
          · have hblk := z.2.2.2 i; rw [sum_block_eq_sum_fin ha_sum] at hblk
            have hcast : ((u i : ℕ) : ℤ) ≤ ((c i * t : ℕ) : ℤ) := by
              simpa [u, Nat.cast_sum, hw_cast] using hblk
            have hle : u i ≤ c i * t := Int.ofNat_le.mp hcast; omega
          · have htot := z.2.2.1; rw [sum_univ_eq_sum_blocks ha_sum] at htot
            have hcast : ((∑ i : Fin r, u i : ℕ) : ℤ) = ((k * t : ℕ) : ℤ) := by
              simpa [u, Nat.cast_sum, hw_cast] using htot
            exact Int.ofNat_inj.mp hcast
        exact ⟨⟨u, hu_mem⟩, fun i ↦ ⟨w i, mem_tupleSumFinset_iff.mpr rfl⟩⟩
      invFun := fun g ↦ by
        let fn : (Σ i : Fin r, Fin (a i)) → ℤ := fun p ↦ ((g.2 p.1).1 p.2 : ℤ)
        refine ⟨fn ∘ e.symm, fun j ↦ Nat.cast_nonneg _, ?_, fun i ↦ ?_⟩
        · rw [sum_univ_eq_sum_blocks ha_sum]
          have h1 : ∀ (i : Fin r) (v : Fin (a i)),
              (fn ∘ e.symm) (blockSigmaToFin ha_sum ⟨i, v⟩) = ((g.2 i).1 v : ℤ) := fun i v ↦ by
            have he : e.symm (blockSigmaToFin ha_sum ⟨i, v⟩) = ⟨i, v⟩ := e.symm_apply_apply ⟨i, v⟩
            change fn (e.symm (blockSigmaToFin ha_sum ⟨i, v⟩)) = _; rw [he]
          simp_rw [h1, ← Nat.cast_sum, mem_tupleSumFinset_iff.mp (g.2 _).2]
          change ((∑ i : Fin r, g.1.1 i : ℕ) : ℤ) = ((k * t : ℕ) : ℤ)
          rw [(Finset.mem_filter.mp g.1.2).2]
        · rw [sum_block_eq_sum_fin ha_sum]
          have h1 : ∀ v : Fin (a i),
              (fn ∘ e.symm) (blockSigmaToFin ha_sum ⟨i, v⟩) = ((g.2 i).1 v : ℤ) := fun v ↦ by
            have he : e.symm (blockSigmaToFin ha_sum ⟨i, v⟩) = ⟨i, v⟩ := e.symm_apply_apply ⟨i, v⟩
            change fn (e.symm (blockSigmaToFin ha_sum ⟨i, v⟩)) = _; rw [he]
          simp_rw [h1, ← Nat.cast_sum, mem_tupleSumFinset_iff.mp (g.2 i).2]
          have hlt :=
            Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp g.1.2).1) i)
          exact Int.ofNat_le.mpr (by omega)
      left_inv := fun z ↦ Subtype.ext <| funext fun j ↦ by
        obtain ⟨⟨i, v⟩, hp⟩ : ∃ p, blockSigmaToFin ha_sum p = j :=
          ⟨e.symm j, e.apply_symm_apply j⟩
        subst hp
        have he : e.symm (blockSigmaToFin ha_sum ⟨i, v⟩) = ⟨i, v⟩ := e.symm_apply_apply ⟨i, v⟩
        change (((z.1 (blockSigmaToFin ha_sum (e.symm (blockSigmaToFin ha_sum ⟨i, v⟩)))).toNat :
            ℕ) : ℤ) = _
        rw [he]; exact Int.toNat_of_nonneg (z.2.1 _)
      right_inv := fun g ↦ by
        rcases g with ⟨⟨u, hu⟩, w⟩
        have hu_eq : (fun i ↦ ∑ v : Fin (a i), (w i).1 v) = u :=
          funext fun i ↦ mem_tupleSumFinset_iff.mp (w i).2
        have h1 : ∀ (i : Fin r) (v : Fin (a i)),
            (((w (e.symm (blockSigmaToFin ha_sum ⟨i, v⟩)).1).1
              (e.symm (blockSigmaToFin ha_sum ⟨i, v⟩)).2 : ℤ)).toNat = (w i).1 v := fun i v ↦ by
          have he : e.symm (blockSigmaToFin ha_sum ⟨i, v⟩) = ⟨i, v⟩ := e.symm_apply_apply ⟨i, v⟩
          rw [he]; exact Int.toNat_natCast _
        refine Sigma.ext (Subtype.ext (by
          ext i; dsimp only
          simp_rw [Function.comp_apply, h1]; exact congr_fun hu_eq i)) ?_
        refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
        subst hi
        refine (Subtype.heq_iff_coe_eq fun x ↦ by
          simp only [mem_tupleSumFinset_iff]
          change ∑ v, x v = ∑ v : Fin (a i₁),
            (((w (e.symm (blockSigmaToFin ha_sum ⟨i₁, v⟩)).1).1
              (e.symm (blockSigmaToFin ha_sum ⟨i₁, v⟩)).2 : ℤ)).toNat ↔
            ∑ v, x v = u i₁
          rw [Finset.sum_congr rfl fun v _ ↦ h1 i₁ v, congr_fun hu_eq i₁]).mpr ?_
        funext v; exact h1 i₁ v }
  change Set.ncard S_int = ∑ u ∈ U_fin, ∏ i : Fin r, (u i + a i - 1).choose (a i - 1)
  rw [← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort U_fin (fun u ↦ Fintype.card (∀ i : Fin r,
      {w : Fin (a i) → ℕ // w ∈ tupleSumFinset (a i) (u i)}))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_coe]
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := ha_pos i; omega : a i ≠ 0)
  rw [hd, card_tupleSumFinset_succ d (u i), show u i + d.succ - 1 = u i + d by omega,
    show d.succ - 1 = d by rfl]

private lemma one_sub_X_pow_eq_geom_mul (R : Type*) [CommRing R] (m : ℕ) :
    (1 - (Polynomial.X : R[X]) ^ m) =
      (∑ j ∈ Finset.range m, (Polynomial.X : R[X]) ^ j) * (1 - Polynomial.X) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ← ih]; ring

private lemma one_sub_X_pow_div_one_sub_X (m : ℕ) :
    ((1 - Polynomial.X ^ m : ℚ[X]) / (1 - Polynomial.X)) =
      ∑ j ∈ Finset.range m, (Polynomial.X : ℚ[X]) ^ j := by
  have hne : (1 - Polynomial.X : ℚ[X]) ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun p : ℚ[X] ↦ p.coeff 1) h
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_zero] at hc
    norm_num at hc
  rw [one_sub_X_pow_eq_geom_mul ℚ m, mul_div_cancel_right₀ _ hne]

private lemma iterate_derivative_add {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (p q : R[X]),
      Polynomial.derivative^[d] (p + q) =
        Polynomial.derivative^[d] p + Polynomial.derivative^[d] q
  | 0, _, _ => rfl
  | d + 1, p, q => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', iterate_derivative_add d p q, Polynomial.derivative_add]

private lemma iterate_derivative_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) (d : ℕ) :
    Polynomial.derivative^[d] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[d] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_derivative_add, ih]

private lemma inv_factorial_mul_iterate_derivative_geom (d M : ℕ) :
    Polynomial.C ((d.factorial : ℚ)⁻¹) *
      (Polynomial.derivative^[d]
        ((1 - Polynomial.X ^ (M + (d + 1)) : ℚ[X]) / (1 - Polynomial.X))) =
      ∑ j ∈ Finset.range (M + 1),
        Polynomial.C (((j + d).choose d : ℕ) : ℚ) * (Polynomial.X : ℚ[X]) ^ j := by
  rw [one_sub_X_pow_div_one_sub_X, show M + (d + 1) = d + (M + 1) by omega, Finset.sum_range_add,
    iterate_derivative_add, iterate_derivative_sum, iterate_derivative_sum]
  have hlow : ∑ x ∈ Finset.range d,
      Polynomial.derivative^[d] ((Polynomial.X : ℚ[X]) ^ x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Polynomial.iterate_derivative_X_pow_eq_C_mul,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx), Nat.cast_zero, map_zero,
        zero_mul]
  rw [hlow, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, show d + j - d = j by omega, ← mul_assoc,
    ← Polynomial.C_mul, show d + j = j + d by omega]
  congr 2
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]

/-- **Iterated-derivative polynomial formula for weighted multi-hypersimplices**: for
`∑ i, a i = n`, `∀ i, 1 ≤ a i`, and `1 ≤ t`, the Ehrhart count of
`LatticePolytope.weightedMultiHypersimplex k a c` at `t` equals the `X^(k * t)` coefficient in
`ℚ[X]` of `∏ i, ((a i - 1)!)⁻¹ * D^(a i - 1) ((1 - X^(c i * t + a i)) / (1 - X))`. -/
theorem ehrCount_weightedMultiHypersimplex_eq_coeff_prod_deriv
    {k r n t : ℕ} {a c : Fin r → ℕ} (ha_sum : ∑ i : Fin r, a i = n)
    (ha_pos : ∀ i : Fin r, 1 ≤ a i) (ht : 1 ≤ t) :
    (ehrCount (weightedMultiHypersimplex (n := n) k a c) t : ℚ) =
      (∏ i : Fin r, Polynomial.C ((a i - 1).factorial : ℚ)⁻¹ *
        (Polynomial.derivative^[a i - 1]
          ((1 - Polynomial.X ^ (c i * t + a i)) / (1 - Polynomial.X)))).coeff (k * t) := by
  rw [ehrCount_weightedMultiHypersimplex_eq_coeff_prod ha_sum ha_pos ht]
  have hcast :
      (((∏ i : Fin r, ∑ j ∈ Finset.range (c i * t + 1),
          Polynomial.C ((j + a i - 1).choose (a i - 1)) *
            (Polynomial.X : Polynomial ℕ) ^ j).coeff (k * t) : ℕ) : ℚ) =
        (Polynomial.map (Nat.castRingHom ℚ)
          (∏ i : Fin r, ∑ j ∈ Finset.range (c i * t + 1),
            Polynomial.C ((j + a i - 1).choose (a i - 1)) *
              (Polynomial.X : Polynomial ℕ) ^ j)).coeff (k * t) := by
    rw [Polynomial.coeff_map]; rfl
  have hprod :
      Polynomial.map (Nat.castRingHom ℚ)
        (∏ i : Fin r, ∑ j ∈ Finset.range (c i * t + 1),
          Polynomial.C ((j + a i - 1).choose (a i - 1)) * (Polynomial.X : Polynomial ℕ) ^ j) =
      ∏ i : Fin r, Polynomial.map (Nat.castRingHom ℚ)
        (∑ j ∈ Finset.range (c i * t + 1),
          Polynomial.C ((j + a i - 1).choose (a i - 1)) * (Polynomial.X : Polynomial ℕ) ^ j) :=
    Polynomial.map_prod (Nat.castRingHom ℚ) _ Finset.univ
  rw [hcast, hprod]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by have := ha_pos i; omega : a i ≠ 0)
  rw [hd, show d.succ - 1 = d by rfl, inv_factorial_mul_iterate_derivative_geom d (c i * t),
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [show j + d.succ - 1 = j + d by omega]

end PolyFormula

end LatticePolytope

end Papers.arxiv_2303_04113
