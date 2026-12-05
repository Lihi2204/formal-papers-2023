module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPhi.OneNorm

import TauCeti.Analysis.Convex.Combination

/-!
# Crosspolytopes and Zero-Sum Hyperplane Sections

This module formalizes the unit crosspolytope $\mathcal{P}_N$ and its zero-sum hyperplane section
$\mathcal{P}'_N$ from `arXiv:2306.02132v1` (Section III.A and Appendix A) using `Matrix.vecNormL1`.

## Main declarations

- `vecNormL1_real_eq`, `vecNormL1_prod_eq`, `vecNormL1_prod_left`, `vecNormL1_prod_right`,
  `sum_sq_le_sq_vecNormL1`: real and product helpers for `Matrix.vecNormL1`.
- `crosspolytope`, `signVectors`, `crosspolytopeVertices`, `ncard_signVectors`,
  `crosspolytope_eq_iInter_signHalfspaces`, `crosspolytope_eq_convexHull`,
  `isPolytope_crosspolytope`, `extremePoints_crosspolytope`: unit crosspolytope, sign halfspaces,
  convex-hull identity, polytopality, and signed standard basis extreme points.
- `sub_eq_one_and_eq_zero_off_pair`, `zeroSumHyperplane`, `zeroSumCrosspolytope`, `diffHalfVec`,
  `diffHalfVertices`, `ncard_diffHalfVertices`, `even_ncard_diffHalfVertices`,
  `zeroSumCrosspolytope_eq_convexHull`, `isPolytope_zeroSumCrosspolytope`,
  `extremePoints_zeroSumCrosspolytope`: zero-sum section $\mathcal{P}'_N$ and vertices
  $\mathcal{V}$.

## Source correspondence

Source: `P2a.tex` (`arXiv:2306.02132v1`): `\label{S31}`, `\label{appendix1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02132

open Finset Function Set Convex Matrix PaperLib.Matrix
open scoped Pointwise

/-! ### Real and product-index helpers for `Matrix.vecNormL1` -/

section VecNormL1Helpers

/-- Expansion of `Matrix.vecNormL1` for real vectors as $\sum_i |x_i|$. -/
theorem vecNormL1_real_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) : vecNormL1 x = ∑ i, |x i| := by
  simp [vecNormL1_def]

/-- Double-sum expansion of `Matrix.vecNormL1` on $\iota \times \kappa$. -/
theorem vecNormL1_prod_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι × κ → ℝ) :
    vecNormL1 x = ∑ i : ι, ∑ j : κ, |x (i, j)| := by rw [vecNormL1_real_eq, Fintype.sum_prod_type]

/-- Decomposition of `Matrix.vecNormL1` on $\iota \times \kappa$ by first coordinate. -/
theorem vecNormL1_prod_left {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι × κ → ℝ) :
    vecNormL1 x = ∑ i : ι, vecNormL1 (fun j ↦ x (i, j)) := by
  simp_rw [vecNormL1_real_eq, Fintype.sum_prod_type]

/-- Decomposition of `Matrix.vecNormL1` on $\iota \times \kappa$ by second coordinate. -/
theorem vecNormL1_prod_right {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι × κ → ℝ) :
    vecNormL1 x = ∑ j : κ, vecNormL1 (fun i ↦ x (i, j)) := by
  simp_rw [vecNormL1_real_eq, Fintype.sum_prod_type_right]

/-- The sum of squared coordinates is bounded above by the square of `Matrix.vecNormL1`. -/
theorem sum_sq_le_sq_vecNormL1 {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, (x i) ^ 2) ≤ (vecNormL1 x) ^ 2 := by
  rw [vecNormL1_real_eq, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sq_abs, sq, Finset.mul_sum]
  exact Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
    (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

end VecNormL1Helpers

/-! ### Unit crosspolytope, sign halfspaces, and signed basis extreme points -/

section Crosspolytope

/-- The unit crosspolytope $\{x \mid \|x\|_1 \le 1\}$ in $\mathbb{R}^\iota$. -/
@[expose] def crosspolytope (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | vecNormL1 x ≤ 1}

/-- Definitional unfolding of `crosspolytope`. -/
theorem crosspolytope_def (ι : Type*) [Fintype ι] : crosspolytope ι = {x | vecNormL1 x ≤ 1} := rfl

@[simp, grind =] theorem mem_crosspolytope_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ crosspolytope ι ↔ vecNormL1 x ≤ 1 := Iff.rfl

/-- The unit crosspolytope is convex. -/
theorem convex_crosspolytope (ι : Type*) [Fintype ι] : Convex ℝ (crosspolytope ι) := by
  intro x hx y hy a b ha hb hab; rw [mem_crosspolytope_iff] at hx hy ⊢
  calc vecNormL1 (a • x + b • y) ≤ vecNormL1 (a • x) + vecNormL1 (b • y) := vecNormL1_add_le _ _
    _ = a * vecNormL1 x + b * vecNormL1 y := by
        rw [vecNormL1_smul, vecNormL1_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- The origin belongs to the unit crosspolytope. -/
theorem zero_mem_crosspolytope (ι : Type*) [Fintype ι] : (0 : ι → ℝ) ∈ crosspolytope ι := by simp

/-- The unit crosspolytope is symmetric under negation. -/
theorem neg_mem_crosspolytope {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ∈ crosspolytope ι) :
    -x ∈ crosspolytope ι := by simpa using hx

/-- Membership in `crosspolytope ι` is invariant under negation. -/
theorem neg_mem_crosspolytope_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    -x ∈ crosspolytope ι ↔ x ∈ crosspolytope ι := by simp

/-- The set of sign vectors $\{a \mid \forall i,\; a_i = 1 \vee a_i = -1\}$. -/
@[expose] def signVectors (ι : Type*) : Set (ι → ℝ) := {a | ∀ i, a i = 1 ∨ a i = -1}

/-- Definitional unfolding of `signVectors`. -/
theorem signVectors_def (ι : Type*) : signVectors ι = {a | ∀ i, a i = 1 ∨ a i = -1} := rfl

@[simp, grind =] theorem mem_signVectors_iff {ι : Type*} {a : ι → ℝ} :
    a ∈ signVectors ι ↔ ∀ i, a i = 1 ∨ a i = -1 := Iff.rfl

/-- The all-ones vector belongs to `signVectors ι`. -/
theorem ones_mem_signVectors (ι : Type*) : (1 : ι → ℝ) ∈ signVectors ι := fun _ ↦ Or.inl rfl

/-- `signVectors ι` is closed under negation. -/
theorem neg_mem_signVectors {ι : Type*} {a : ι → ℝ} (ha : a ∈ signVectors ι) :
    -a ∈ signVectors ι := fun i ↦ by rcases ha i with h | h <;> simp [h]

private lemma abs_apply_eq_one_of_mem_signVectors {ι : Type*} {a : ι → ℝ}
    (ha : a ∈ signVectors ι) (i : ι) : |a i| = 1 := by rcases ha i with h | h <;> simp [h]

/-- For a finite index type $\iota$, there are $2^{|\iota|}$ sign vectors in `signVectors ι`. -/
theorem ncard_signVectors (ι : Type*) [Fintype ι] :
    (signVectors ι).ncard = 2 ^ Fintype.card ι := by
  classical
  let e : (ι → Bool) ≃ signVectors ι :=
    { toFun := fun b ↦ ⟨fun i ↦ if b i then 1 else -1, fun i ↦ by dsimp; split_ifs <;> simp⟩
      invFun := fun a i ↦ decide (a.1 i = 1)
      left_inv := fun b ↦ by ext i; cases hbi : b i <;> norm_num [hbi]
      right_inv := fun a ↦ by ext i; rcases a.2 i with hi | hi <;> norm_num [hi] }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool]

/-- Halfspace intersection characterization of the unit crosspolytope. -/
theorem crosspolytope_eq_iInter_signHalfspaces (ι : Type*) [Fintype ι] :
    crosspolytope ι = ⋂ a ∈ signVectors ι, {x | a ⬝ᵥ x ∈ Set.Icc (-1 : ℝ) 1} := by
  classical
  ext x
  simp only [mem_crosspolytope_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro hx a ha; refine abs_le.mp ?_
    calc |a ⬝ᵥ x| ≤ ∑ i, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |x i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_apply_eq_one_of_mem_signVectors ha i, one_mul]
      _ = vecNormL1 x := (vecNormL1_real_eq x).symm
      _ ≤ 1 := hx
  · intro hx
    let a : ι → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
    have ha : a ∈ signVectors ι := fun i ↦ by dsimp [a]; split_ifs <;> simp
    have hax : a ⬝ᵥ x = vecNormL1 x := by
      rw [vecNormL1_real_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [a]; split_ifs with hxi
        · simp [abs_of_nonneg hxi]
        · simp [abs_of_neg (not_le.mp hxi)]
    linarith [(hx a ha).2]

/-- The set of signed standard basis vectors $\bigcup_{i : \iota} \{e_i, -e_i\}$. -/
@[expose] def crosspolytopeVertices (ι : Type*) [DecidableEq ι] : Set (ι → ℝ) :=
  ⋃ i : ι, {Pi.single i (1 : ℝ), -Pi.single i (1 : ℝ)}

/-- Definitional unfolding of `crosspolytopeVertices`. -/
theorem crosspolytopeVertices_def (ι : Type*) [DecidableEq ι] :
    crosspolytopeVertices ι = ⋃ i : ι, {Pi.single i (1 : ℝ), -Pi.single i (1 : ℝ)} := rfl

@[simp, grind =] theorem mem_crosspolytopeVertices_iff {ι : Type*} [DecidableEq ι] {x : ι → ℝ} :
    x ∈ crosspolytopeVertices ι ↔ ∃ i : ι, x = Pi.single i 1 ∨ x = -Pi.single i 1 := by
  simp [crosspolytopeVertices]

/-- Every positive basis vector $e_i$ belongs to `crosspolytopeVertices ι`. -/
theorem single_one_mem_crosspolytopeVertices {ι : Type*} [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ crosspolytopeVertices ι :=
  Set.mem_iUnion.mpr ⟨i, by simp⟩

/-- Every negative basis vector $-e_i$ belongs to `crosspolytopeVertices ι`. -/
theorem neg_single_one_mem_crosspolytopeVertices {ι : Type*} [DecidableEq ι] (i : ι) :
    -Pi.single i (1 : ℝ) ∈ crosspolytopeVertices ι :=
  Set.mem_iUnion.mpr ⟨i, by simp⟩

/-- `crosspolytopeVertices ι` is symmetric under negation. -/
theorem neg_mem_crosspolytopeVertices {ι : Type*} [DecidableEq ι] {x : ι → ℝ}
    (hx : x ∈ crosspolytopeVertices ι) : -x ∈ crosspolytopeVertices ι := by
  rcases mem_crosspolytopeVertices_iff.mp hx with ⟨i, rfl | rfl⟩
  · exact neg_single_one_mem_crosspolytopeVertices i
  · simpa using single_one_mem_crosspolytopeVertices i

/-- Every signed basis vertex lies in the unit crosspolytope. -/
theorem crosspolytopeVertices_subset_crosspolytope {ι : Type*} [Fintype ι] [DecidableEq ι] :
    crosspolytopeVertices ι ⊆ crosspolytope ι := by
  rintro x hx; rcases mem_crosspolytopeVertices_iff.mp hx with ⟨i, rfl | rfl⟩ <;> simp

/-- For a nonempty finite index type $\iota$, the unit crosspolytope equals the convex hull of its
signed standard basis vectors $\{\pm e_i\}$. -/
theorem crosspolytope_eq_convexHull (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    crosspolytope ι = convexHull ℝ (crosspolytopeVertices ι) := by
  refine Subset.antisymm ?_
    (convexHull_min crosspolytopeVertices_subset_crosspolytope (convex_crosspolytope ι))
  set S : Set (ι → ℝ) := convexHull ℝ (crosspolytopeVertices ι)
  have hconv : Convex ℝ S := convex_convexHull ℝ _; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : (0 : ι → ℝ) ∈ S := by
    have hmid := hconv (subset_convexHull ℝ _ (single_one_mem_crosspolytopeVertices i₀))
      (subset_convexHull ℝ _ (neg_single_one_mem_crosspolytopeVertices i₀))
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa [← smul_add] using hmid
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    have hsub : -crosspolytopeVertices ι ⊆ S := fun y hy ↦
      subset_convexHull ℝ _ (by simpa using neg_mem_crosspolytopeVertices (Set.mem_neg.mp hy))
    have hconv_neg : Convex ℝ (-S) := by
      simpa [Set.image_neg_eq_neg] using hconv.is_linear_image IsLinearMap.isLinearMap_neg
    exact Set.mem_neg.mp (convexHull_min (by simpa [Set.neg_subset] using hsub) hconv_neg hx)
  have hsub := hconv.weighted_crosspolytope_subset h0 hneg (Pi.basisFun ℝ ι)
    (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) fun i ↦ by
      rw [one_smul, Pi.basisFun_apply]
      exact subset_convexHull ℝ _ (single_one_mem_crosspolytopeVertices i)
  exact fun x hx ↦ hsub (by simpa [vecNormL1_real_eq] using mem_crosspolytope_iff.mp hx)

/-- The unit crosspolytope in $\mathbb{R}^\iota$ is a convex polytope. -/
theorem isPolytope_crosspolytope (ι : Type*) [Fintype ι] : IsPolytope (crosspolytope ι) := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have heq : crosspolytope ι = {0} := by ext x; simp [Subsingleton.elim x 0]
    exact heq ▸ isPolytope_singleton 0
  · let V : Finset (ι → ℝ) :=
      Finset.univ.biUnion fun i ↦ {Pi.single i (1 : ℝ), -Pi.single i (1 : ℝ)}
    have hV : (V : Set (ι → ℝ)) = crosspolytopeVertices ι := by
      ext x; simp [V, crosspolytopeVertices]
    exact ⟨V, by rw [hV, crosspolytope_eq_convexHull]⟩

private lemma single_mem_extremePoints_crosspolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {c : ℝ} (hc : |c| = 1) : Pi.single i c ∈ (crosspolytope ι).extremePoints ℝ := by
  have hc_sq : c * c = 1 := by have h := congrArg (· ^ 2) hc; rwa [sq_abs, one_pow, sq] at h
  refine mem_extremePoints_iff_left.mpr ⟨by simp [hc], fun x hx y hy hseg ↦ ?_⟩
  rw [mem_crosspolytope_iff, vecNormL1_real_eq] at hx hy; obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hcomb_i : a * x i + b * y i = c := by
    simpa [Pi.add_apply, Pi.smul_apply] using congrFun hcomb i
  have hcx : c * x i ≤ |x i| := (le_abs_self _).trans_eq (by rw [abs_mul, hc, one_mul])
  have hcy : c * y i ≤ |y i| := (le_abs_self _).trans_eq (by rw [abs_mul, hc, one_mul])
  have hxi_le : |x i| ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)).trans hx
  have hyi_le : |y i| ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)).trans hy
  have hmul_c : a * (c * x i) + b * (c * y i) = 1 := by
    calc a * (c * x i) + b * (c * y i) = c * (a * x i + b * y i) := by ring
      _ = c * c := by rw [hcomb_i]
      _ = 1 := hc_sq
  have hcx_eq : c * x i = 1 := by nlinarith
  have hxi_eq : x i = c := by linear_combination -x i * hc_sq + c * hcx_eq
  have herase : ∑ j ∈ Finset.univ.erase i, |x j| = 0 := by
    have hsplit := Finset.sum_erase_add (s := Finset.univ) (f := fun j ↦ |x j|) (Finset.mem_univ i)
    have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j| :=
      Finset.sum_nonneg fun k _ ↦ abs_nonneg (x k)
    linarith
  ext j; rcases eq_or_ne j i with rfl | hji
  · simp [hxi_eq]
  · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg (x k))).mp herase j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    simp [hji, abs_eq_zero.mp hj0]

/-- For a nonempty finite index type $\iota$, the extreme points of the unit crosspolytope are
precisely the signed standard basis vectors $\{\pm e_i\}$. -/
theorem extremePoints_crosspolytope (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (crosspolytope ι).extremePoints ℝ = crosspolytopeVertices ι := by
  refine Subset.antisymm (crosspolytope_eq_convexHull ι ▸ extremePoints_convexHull_subset) ?_
  intro v hv; rcases mem_crosspolytopeVertices_iff.mp hv with ⟨i, rfl | rfl⟩
  · exact single_mem_extremePoints_crosspolytope i (by norm_num)
  · rw [← Pi.single_neg]; exact single_mem_extremePoints_crosspolytope i (by norm_num)

end Crosspolytope

/-! ### Zero-sum hyperplane section $\mathcal{P}'_N$ and half-difference extreme points -/

section ZeroSumCrosspolytope

/-- Extreme-point saturation lemma for a pair of distinct coordinates. -/
theorem sub_eq_one_and_eq_zero_off_pair {α : Type*} [Fintype α]
    {u v : α} (huv : u ≠ v) {x y : α → ℝ} (hx : vecNormL1 x ≤ 1) (hy : vecNormL1 y ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : a * (x u - x v) + b * (y u - y v) = 1) :
    x u - x v = 1 ∧ ∀ w : α, w ≠ u → w ≠ v → x w = 0 := by
  classical
  rw [vecNormL1_real_eq] at hx hy
  have hpair_le : ∀ z : α → ℝ, |z u| + |z v| ≤ ∑ w, |z w| := fun z ↦ by
    rw [← Finset.sum_pair (f := fun w ↦ |z w|) huv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  have hx_pair : |x u| + |x v| ≤ 1 := (hpair_le x).trans hx
  have hy_pair : |y u| + |y v| ≤ 1 := (hpair_le y).trans hy
  have hx_sub : x u - x v ≤ |x u| + |x v| := by linarith [le_abs_self (x u), neg_le_abs (x v)]
  have hy_sub : y u - y v ≤ |y u| + |y v| := by linarith [le_abs_self (y u), neg_le_abs (y v)]
  have hx_diff : x u - x v = 1 := by nlinarith
  have hsdiff : ∑ w ∈ Finset.univ \ ({u, v} : Finset α), |x w| = 0 := by
    have hsplit := Finset.sum_sdiff (s₁ := ({u, v} : Finset α)) (s₂ := Finset.univ)
      (f := fun w ↦ |x w|) (Finset.subset_univ _)
    have hnonneg : 0 ≤ ∑ w ∈ Finset.univ \ ({u, v} : Finset α), |x w| :=
      Finset.sum_nonneg fun k _ ↦ abs_nonneg (x k)
    rw [Finset.sum_pair huv] at hsplit; linarith [hpair_le x]
  refine ⟨hx_diff, fun w hwu hwv ↦ abs_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (x k)).mp hsdiff w ?_⟩
  simp [hwu, hwv]

/-- The zero-sum hyperplane $\{x \mid \mathbf{1} \cdot x = 0\}$ in $\mathbb{R}^\iota$. -/
@[expose] def zeroSumHyperplane (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (1 : ι → ℝ) ⬝ᵥ x = 0}

/-- Definitional unfolding of `zeroSumHyperplane`. -/
theorem zeroSumHyperplane_def (ι : Type*) [Fintype ι] :
    zeroSumHyperplane ι = {x | (1 : ι → ℝ) ⬝ᵥ x = 0} := rfl

@[simp, grind =] theorem mem_zeroSumHyperplane_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ zeroSumHyperplane ι ↔ ∑ i, x i = 0 := by simp [zeroSumHyperplane, dotProduct]

/-- The zero-sum hyperplane is convex. -/
theorem convex_zeroSumHyperplane (ι : Type*) [Fintype ι] : Convex ℝ (zeroSumHyperplane ι) := by
  intro x hx y hy a b _ _ _; rw [mem_zeroSumHyperplane_iff] at hx hy ⊢
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy]

/-- The zero-sum crosspolytope section $\mathcal{P}'_\iota = \mathcal{P}_\iota \cap \mathcal{H}$. -/
@[expose] def zeroSumCrosspolytope (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  crosspolytope ι ∩ zeroSumHyperplane ι

/-- Definitional unfolding of `zeroSumCrosspolytope`. -/
theorem zeroSumCrosspolytope_def (ι : Type*) [Fintype ι] :
    zeroSumCrosspolytope ι = crosspolytope ι ∩ zeroSumHyperplane ι := rfl

@[simp, grind =] theorem mem_zeroSumCrosspolytope_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    x ∈ zeroSumCrosspolytope ι ↔ vecNormL1 x ≤ 1 ∧ ∑ i, x i = 0 := by simp [zeroSumCrosspolytope]

/-- The zero-sum crosspolytope section is convex. -/
theorem convex_zeroSumCrosspolytope (ι : Type*) [Fintype ι] : Convex ℝ (zeroSumCrosspolytope ι) :=
  (convex_crosspolytope ι).inter (convex_zeroSumHyperplane ι)

/-- The origin belongs to `zeroSumCrosspolytope ι`. -/
theorem zero_mem_zeroSumCrosspolytope (ι : Type*) [Fintype ι] :
    (0 : ι → ℝ) ∈ zeroSumCrosspolytope ι := by simp

/-- `zeroSumCrosspolytope ι` is symmetric under negation. -/
theorem neg_mem_zeroSumCrosspolytope {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ zeroSumCrosspolytope ι) : -x ∈ zeroSumCrosspolytope ι := by
  obtain ⟨h1, h2⟩ := mem_zeroSumCrosspolytope_iff.mp hx
  exact mem_zeroSumCrosspolytope_iff.mpr ⟨by simpa using h1, by simp [h2]⟩

/-- The half-difference vector $\frac{1}{2}(e_p - e_q)$ in $\mathbb{R}^\iota$. -/
@[expose] noncomputable def diffHalfVec {ι : Type*} [DecidableEq ι] (p q : ι) : ι → ℝ :=
  (2 : ℝ)⁻¹ • (Pi.single p (1 : ℝ) - Pi.single q (1 : ℝ))

/-- Definitional unfolding of `diffHalfVec`. -/
theorem diffHalfVec_def {ι : Type*} [DecidableEq ι] (p q : ι) :
    diffHalfVec p q = (2 : ℝ)⁻¹ • (Pi.single p (1 : ℝ) - Pi.single q (1 : ℝ)) := rfl

@[simp, grind =] theorem diffHalfVec_self {ι : Type*} [DecidableEq ι] (p : ι) :
    diffHalfVec p p = 0 := by simp [diffHalfVec]

/-- Antipodal symmetry of half-difference vectors. -/
@[simp, grind =] theorem neg_diffHalfVec {ι : Type*} [DecidableEq ι] (p q : ι) :
    -diffHalfVec p q = diffHalfVec q p := by simp [diffHalfVec, smul_sub]

/-- Coordinate evaluation of `diffHalfVec`. -/
theorem diffHalfVec_apply {ι : Type*} [DecidableEq ι] (p q i : ι) :
    diffHalfVec p q i = 2⁻¹ * ((if i = p then 1 else 0) - (if i = q then 1 else 0)) := by
  simp [diffHalfVec, Pi.single_apply]

@[simp, grind =] theorem sum_diffHalfVec {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) :
    ∑ i, diffHalfVec p q i = 0 := by simp [diffHalfVec, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- For distinct indices $p \ne q$, `diffHalfVec p q` has unit $\ell_1$ norm. -/
theorem vecNormL1_diffHalfVec_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι}
    (hpq : p ≠ q) : vecNormL1 (diffHalfVec p q) = 1 := by
  rw [vecNormL1_real_eq, ← Finset.sum_sdiff (s₁ := ({p, q} : Finset ι)) (Finset.subset_univ _)]
  have hzero : ∑ i ∈ Finset.univ \ ({p, q} : Finset ι), |diffHalfVec p q i| = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [diffHalfVec_apply, hi.2.1, hi.2.2]
  rw [hzero, zero_add, Finset.sum_pair hpq]; simp [diffHalfVec_apply, hpq, hpq.symm]; norm_num

/-- Every half-difference vector `diffHalfVec p q` belongs to `zeroSumCrosspolytope ι`. -/
theorem diffHalfVec_mem_zeroSumCrosspolytope {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) :
    diffHalfVec p q ∈ zeroSumCrosspolytope ι := by
  rcases eq_or_ne p q with rfl | hpq
  · simp
  · exact mem_zeroSumCrosspolytope_iff.mpr ⟨(vecNormL1_diffHalfVec_of_ne hpq).le,
    sum_diffHalfVec p q⟩

/-- Off-diagonal injectivity of `diffHalfVec`. -/
theorem diffHalfVec_injOn_offDiag {ι : Type*} [DecidableEq ι] {p₁ q₁ p₂ q₂ : ι}
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) :
    diffHalfVec p₁ q₁ = diffHalfVec p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ by rw [hp, hq]⟩
  have hp : p₁ = p₂ := by
    by_contra hp_ne; have hp₁ := congrFun h p₁
    simp only [diffHalfVec_apply, ↓reduceIte, h₁, hp_ne] at hp₁; split_ifs at hp₁ <;> linarith
  subst hp; refine ⟨rfl, ?_⟩
  by_contra hq_ne; have hq₁ := congrFun h q₁
  simp only [diffHalfVec_apply, h₁.symm, ↓reduceIte, hq_ne] at hq₁; linarith

/-- The set of half-difference vertices
$\mathcal{V} = \{\frac{1}{2}(e_p - e_q) \mid p, q \in \iota,\; p \ne q\}$. -/
@[expose] def diffHalfVertices (ι : Type*) [DecidableEq ι] : Set (ι → ℝ) :=
  {v | ∃ p q : ι, p ≠ q ∧ v = diffHalfVec p q}

/-- Definitional unfolding of `diffHalfVertices`. -/
theorem diffHalfVertices_def (ι : Type*) [DecidableEq ι] :
    diffHalfVertices ι = {v | ∃ p q : ι, p ≠ q ∧ v = diffHalfVec p q} := rfl

@[simp, grind =] theorem mem_diffHalfVertices_iff {ι : Type*} [DecidableEq ι] {v : ι → ℝ} :
    v ∈ diffHalfVertices ι ↔ ∃ p q : ι, p ≠ q ∧ v = diffHalfVec p q := Iff.rfl

/-- For distinct indices $p \ne q$, `diffHalfVec p q` belongs to `diffHalfVertices ι`. -/
theorem diffHalfVec_mem_diffHalfVertices {ι : Type*} [DecidableEq ι] {p q : ι} (hpq : p ≠ q) :
    diffHalfVec p q ∈ diffHalfVertices ι := ⟨p, q, hpq, rfl⟩

/-- Antipodal symmetry of `diffHalfVertices ι`. -/
theorem neg_mem_diffHalfVertices {ι : Type*} [DecidableEq ι] {v : ι → ℝ}
    (hv : v ∈ diffHalfVertices ι) : -v ∈ diffHalfVertices ι := by
  obtain ⟨p, q, hpq, rfl⟩ := hv; exact ⟨q, p, hpq.symm, neg_diffHalfVec p q⟩

/-- Membership in `diffHalfVertices ι` is invariant under negation. -/
theorem neg_mem_diffHalfVertices_iff {ι : Type*} [DecidableEq ι] {v : ι → ℝ} :
    -v ∈ diffHalfVertices ι ↔ v ∈ diffHalfVertices ι :=
  ⟨fun h ↦ by simpa using neg_mem_diffHalfVertices h, neg_mem_diffHalfVertices⟩

/-- Every half-difference vertex lies in `zeroSumCrosspolytope ι`. -/
theorem diffHalfVertices_subset_zeroSumCrosspolytope {ι : Type*} [Fintype ι] [DecidableEq ι] :
    diffHalfVertices ι ⊆ zeroSumCrosspolytope ι := by
  rintro _ ⟨p, q, -, rfl⟩; exact diffHalfVec_mem_zeroSumCrosspolytope p q

private lemma coe_image_offDiag_diffHalfVec (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((Finset.univ.offDiag.image fun pq : ι × ι ↦ diffHalfVec pq.1 pq.2) : Set (ι → ℝ)) =
      diffHalfVertices ι := by ext v; simp [diffHalfVertices, Prod.exists, eq_comm]

/-- The vertex set `diffHalfVertices ι` has cardinality $|\iota|(|\iota| - 1)$. -/
theorem ncard_diffHalfVertices (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (diffHalfVertices ι).ncard = Fintype.card ι * (Fintype.card ι - 1) := by
  rw [← coe_image_offDiag_diffHalfVec, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  · intro a ha b hb hab
    obtain ⟨h1, h2⟩ := (diffHalfVec_injOn_offDiag (Finset.mem_offDiag.mp ha).2.2
      (Finset.mem_offDiag.mp hb).2.2).mp hab
    exact Prod.ext h1 h2

/-- The cardinality of `diffHalfVertices ι` is always even. -/
theorem even_ncard_diffHalfVertices (ι : Type*) [Finite ι] [DecidableEq ι] :
    Even (diffHalfVertices ι).ncard := by
  cases nonempty_fintype ι; rw [ncard_diffHalfVertices]
  rcases Nat.even_or_odd (Fintype.card ι) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (Fintype.card ι - 1), by rw [hk]; ring⟩
  · exact ⟨(2 * k + 1) * k, by rw [hk]; simp; ring⟩

private lemma posNegPart_decomp {ι : Type*} (x : ι → ℝ) :
    (∀ i, 0 ≤ max (x i) 0) ∧ (∀ i, 0 ≤ max (-x i) 0) ∧
      (∀ i, max (x i) 0 - max (-x i) 0 = x i) ∧
      (∀ i, max (x i) 0 + max (-x i) 0 = |x i|) ∧
      (∀ i, max (x i) 0 * max (-x i) 0 = 0) := by
  refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  · rcases le_total 0 (x i) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    · rw [max_eq_right h, zero_mul]

private lemma sum_offDiag_eq_univ {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (f : ι × ι → α) (hf : ∀ i : ι, f (i, i) = 0) :
    (∑ pq ∈ Finset.univ.offDiag, f pq) = ∑ pq : ι × ι, f pq := by
  classical
  exact Finset.sum_subset (Finset.subset_univ _) fun pq _ hpq ↦ by
    have heq : pq.1 = pq.2 := by simpa [Finset.mem_offDiag] using hpq
    cases pq with | mk p q => simp only at heq; subst heq; exact hf p

/-- On any finite index type $\iota$ with at least two elements, the zero-sum crosspolytope section
equals the convex hull of the half-difference vertices $\mathcal{V}$. -/
theorem zeroSumCrosspolytope_eq_convexHull (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    zeroSumCrosspolytope ι = convexHull ℝ (diffHalfVertices ι) := by
  refine Subset.antisymm ?_
    (convexHull_min diffHalfVertices_subset_zeroSumCrosspolytope (convex_zeroSumCrosspolytope ι))
  set C : Set (ι → ℝ) := convexHull ℝ (diffHalfVertices ι)
  have hconv : Convex ℝ C := convex_convexHull ℝ _; obtain ⟨p₀, q₀, hpq₀⟩ := exists_pair_ne ι
  have h0 : (0 : ι → ℝ) ∈ C := by
    have hmid := hconv (subset_convexHull ℝ _ (diffHalfVec_mem_diffHalfVertices hpq₀))
      (subset_convexHull ℝ _ (diffHalfVec_mem_diffHalfVertices hpq₀.symm))
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rwa [← neg_diffHalfVec p₀ q₀, smul_neg, add_neg_cancel] at hmid
  intro x hx; obtain ⟨hx_norm, hx_sum⟩ := mem_zeroSumCrosspolytope_iff.mp hx
  let xPos : ι → ℝ := fun i ↦ max (x i) 0
  let xNeg : ι → ℝ := fun i ↦ max (-x i) 0
  obtain ⟨hPos_nonneg, hNeg_nonneg, hsub_eq, hadd_eq, hmul_zero⟩ := posNegPart_decomp x
  set s : ℝ := ∑ i, xPos i
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hPos_nonneg i
  have hs_neg : ∑ i, xNeg i = s := by
    have h1 : ∑ i, (xPos i - xNeg i) = 0 := by
      simpa only [xPos, xNeg, hsub_eq] using hx_sum
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h1; exact h1.symm
  have h2s_le : 2 * s ≤ 1 := by
    have h1 : ∑ i, (xPos i + xNeg i) ≤ 1 := by
      simpa only [xPos, xNeg, hadd_eq, vecNormL1_real_eq] using hx_norm
    rw [Finset.sum_add_distrib, hs_neg] at h1; linarith
  rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
  · have hx_zero : x = 0 := by
      ext i
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hPos_nonneg j).mp hs0.symm i
        (Finset.mem_univ i)
      have hn0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hNeg_nonneg j).mp
        (hs_neg.trans hs0.symm) i (Finset.mem_univ i)
      simp only [Pi.zero_apply]; linarith [hsub_eq i]
    rwa [hx_zero]
  · let T : Finset (ι × ι) := Finset.univ.offDiag
    let w : ι × ι → ℝ := fun pq ↦ 2 * xPos pq.1 * xNeg pq.2 / s
    let z : ι × ι → (ι → ℝ) := fun pq ↦ diffHalfVec pq.1 pq.2
    have hw_nonneg : ∀ pq ∈ T, 0 ≤ w pq := fun pq _ ↦
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hPos_nonneg pq.1))
        (hNeg_nonneg pq.2)) hs_pos.le
    have hw_sum : ∑ pq ∈ T, w pq ≤ 1 := by
      rw [sum_offDiag_eq_univ w fun p ↦ by simp [w, xPos, xNeg, mul_assoc, hmul_zero p],
        Fintype.sum_prod_type]
      have hfactor : ∀ p : ι, ∑ q : ι, w (p, q) = 2 * xPos p * (∑ q : ι, xNeg q) / s := fun p ↦ by
        simp only [w, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hfactor, hs_neg, mul_div_cancel_right₀ _ hs_pos.ne', ← Finset.mul_sum]; exact h2s_le
    have hz_mem : ∀ pq ∈ T, z pq ∈ C := fun pq hpq ↦
      subset_convexHull ℝ _ (diffHalfVec_mem_diffHalfVertices (Finset.mem_offDiag.mp hpq).2.2)
    have hcomb_eq : ∑ pq ∈ T, w pq • z pq = x := by
      rw [sum_offDiag_eq_univ (fun pq ↦ w pq • z pq) fun p ↦ by simp [z], Fintype.sum_prod_type]
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, z, diffHalfVec_apply]
      have hterm : ∀ p q : ι,
          2 * xPos p * xNeg q / s * (2⁻¹ * ((if i = p then 1 else 0) - (if i = q then 1 else 0))) =
            (if i = p then xPos p * xNeg q / s else 0) -
              (if i = q then xPos p * xNeg q / s else 0) := fun p q ↦ by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hleft : ∑ p : ι, ∑ q : ι, (if i = p then xPos p * xNeg q / s else 0) = xPos i := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hs_neg]
          exact mul_inv_cancel_right₀ hs_pos.ne' (xPos i)
        · intro p _ hpi; simp [hpi.symm]
        · simp
      have hright : ∑ p : ι, ∑ q : ι, (if i = q then xPos p * xNeg q / s else 0) = xNeg i := by
        rw [Finset.sum_comm, Finset.sum_eq_single i]
        · simp only [↓reduceIte, div_eq_mul_inv]
          have hpull : ∑ p : ι, xPos p * xNeg i * s⁻¹ = s * (xNeg i * s⁻¹) := by
            simp_rw [mul_assoc, ← Finset.sum_mul]; rfl
          rw [hpull, mul_comm s, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
        · intro q _ hqi; simp [hqi.symm]
        · simp
      rw [hleft, hright, hsub_eq]
    rw [← hcomb_eq]; exact hconv.sum_mem_of_zero_mem h0 hw_nonneg hw_sum hz_mem

/-- The zero-sum crosspolytope section in $\mathbb{R}^\iota$ is a convex polytope. -/
theorem isPolytope_zeroSumCrosspolytope (ι : Type*) [Fintype ι] :
    IsPolytope (zeroSumCrosspolytope ι) := by
  classical
  rcases subsingleton_or_nontrivial ι with hSub | hNontriv
  · have heq : zeroSumCrosspolytope ι = {0} := by
      ext x; simp only [mem_zeroSumCrosspolytope_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun hx ↦ by simp [hx]⟩; ext i
      have hsingle : ∑ j : ι, x j = x i :=
        Finset.sum_eq_single i (fun j _ hji ↦ False.elim (hji (Subsingleton.elim j i))) (by simp)
      simp only [Pi.zero_apply]; linarith
    exact heq ▸ isPolytope_singleton 0
  · exact ⟨Finset.univ.offDiag.image fun pq : ι × ι ↦ diffHalfVec pq.1 pq.2,
      by rw [coe_image_offDiag_diffHalfVec, zeroSumCrosspolytope_eq_convexHull]⟩

/-- On any finite index type $\iota$ with at least two elements, the extreme points of the zero-sum
crosspolytope section $\mathcal{P}'_\iota$ are precisely the half-difference vertices
$\mathcal{V} = \{\frac{1}{2}(e_p - e_q) \mid p \ne q\}$. -/
theorem extremePoints_zeroSumCrosspolytope (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    (zeroSumCrosspolytope ι).extremePoints ℝ = diffHalfVertices ι := by
  refine Subset.antisymm (zeroSumCrosspolytope_eq_convexHull ι ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨p, q, hpq, rfl⟩
  refine mem_extremePoints_iff_left.mpr ⟨diffHalfVec_mem_zeroSumCrosspolytope p q, ?_⟩
  intro x hx y hy hseg; obtain ⟨hx_norm, hx_sum⟩ := mem_zeroSumCrosspolytope_iff.mp hx
  obtain ⟨hy_norm, -⟩ := mem_zeroSumCrosspolytope_iff.mp hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hcomb_pq : a * (x p - x q) + b * (y p - y q) = 1 := by
    have hp := congrFun hcomb p; have hq := congrFun hcomb q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diffHalfVec_apply, ↓reduceIte,
      hpq, hpq.symm] at hp hq; linarith
  obtain ⟨hx_diff, hx_zero⟩ :=
    sub_eq_one_and_eq_zero_off_pair hpq hx_norm hy_norm ha hb hab hcomb_pq
  have hx_add : x p + x q = 0 := by
    have hsdiff := Finset.sum_sdiff (s₁ := ({p, q} : Finset ι)) (s₂ := Finset.univ) (f := x)
      (Finset.subset_univ _)
    have hrest : ∑ i ∈ Finset.univ \ ({p, q} : Finset ι), x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hx_zero i hi.2.1 hi.2.2
    rw [Finset.sum_pair hpq, hrest, zero_add] at hsdiff; linarith
  ext i; rcases eq_or_ne i p with rfl | hip
  · simp [diffHalfVec_apply, hpq]; linarith
  · rcases eq_or_ne i q with rfl | hiq
    · simp [diffHalfVec_apply, hpq.symm]; linarith
    · simp [diffHalfVec_apply, hip, hiq, hx_zero i hip hiq]

end ZeroSumCrosspolytope

end Papers.arxiv_2306_02132
