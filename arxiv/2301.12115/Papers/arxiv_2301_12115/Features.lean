module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2301_12115.CircleGeometry
public import Papers.arxiv_2301_12115.PointProcess
public import PaperLib.Probability.PointProcess.EuclideanPointConfig

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Point Process Features for Circular Disk Packing

This module formalizes Section 2.2 of Hegland, Burden, and Stachurski (`arXiv:2301.12115v2`),
developing permutation-invariant polynomial features of the Rényi parking configuration on `[a, b]`
evaluated on unit-circle disk centres `circleVec y = Q(y) (1, 0)ᵀ`.

## Main declarations

* `Papers.arxiv_2301_12115.finsetCircleVecSum`,
  `Papers.arxiv_2301_12115.finsetCirclePairCosSum`: permutation-invariant first- and
  second-degree circular features on arbitrary finite sets `s : Finset ℝ`, together with the
  deterministic quadratic expansion `norm_finsetCircleVecSum_sq` and split-union decomposition
  `finsetCirclePairCosSum_insert_union`.
* `Papers.arxiv_2301_12115.renyiVectorSum`, `Papers.arxiv_2301_12115.renyiVectorSumCond`,
  `Papers.arxiv_2301_12115.circleCenterOfMass`: the vector-valued feature `F(a, b)`, its
  conditioned version `F(a, b ∣ Y₁ = y)`, and the centre of mass
  `((1, 0)ᵀ + F(1, 6)) / (1 + K(1, 6))`.
* `Papers.arxiv_2301_12115.renyiVectorSumCond_splitting`: conditional splitting identity
  `F(a, b ∣ Y₁ = y) = F_L + F_R + v(y)`, where `F_L` and `F_R` are the left and right
  conditional vector sums (independent copies of `F(a, y)` and `F(y + 1, b)`).
* `Papers.arxiv_2301_12115.renyiVectorSum_add_const`,
  `Papers.arxiv_2301_12115.renyiVectorSum_add_right`: translational covariance
  `F(a + t, b + t) = Q(t) F(a, b)`.
* `Papers.arxiv_2301_12115.circleRot_one_renyiVectorSum_zero_five_mirrorSample_zero`,
  `Papers.arxiv_2301_12115.circleRot_one_renyiVectorSum_zero_five_mirrorSample_one`: almost-sure
  coordinate reflection symmetries of `Q(1) F(0, 5)` under `renyiMirrorSample`.
* `Papers.arxiv_2301_12115.renyiNormSq`, `Papers.arxiv_2301_12115.renyiPairCosSum`,
  `Papers.arxiv_2301_12115.renyiPairCosSumCond`: second-degree features `L²(a, b) = ‖F(a, b)‖²`
  and `E₂(a, b) = ∑_{Yᵢ < Yⱼ} v(Yᵢ)ᵀ v(Yⱼ)`.
* `Papers.arxiv_2301_12115.renyiPairCosSumCond_splitting`: Proposition 1 splitting identity for
  `E₂(a, b ∣ Y₁ = y)`.
* `Papers.arxiv_2301_12115.renyiNormSq_eq_count_add_two_mul_pairCosSum`: Proposition 2 quadratic
  identity `L²(a, b) = K(a, b) + 2 E₂(a, b)`.

## Source correspondence

* `main.tex` (arXiv:2301.12115v2, Section 2.2, lines 183–235):
  - Permutation invariance of circular features (lines 183–187):
    `finsetCircleVecSum_comp_equiv`, `finsetCirclePairCosSum_comp_equiv`.
  - Vector sum `F(a, b)` and centre of mass (Equation (5), lines 188–190):
    `finsetCircleVecSum`, `renyiVectorSum`, `circleCenterOfMass`.
  - Splitting of `F(a, b)` (Equation (6), lines 191–194):
    `renyiVectorSumCond`, `renyiVectorSumCond_splitting`.
  - Translation law `F(a + t, b + t) = Q(t) F(a, b)` (Equation (7), lines 195–196):
    `renyiVectorSum_add_const`, `renyiVectorSum_add_right`.
  - Second-degree features `L²(a, b)` and `E₂(a, b)` (Equations (8)–(9),
    lines 197–206): `renyiNormSq`, `finsetCirclePairCosSum`, `renyiPairCosSum`,
    `renyiPairCosSum_eq_sum_cos`, `renyiPairCosSum_add_const`, `renyiPairCosSum_add_right`.
  - Proposition 1 (Equation (10), lines 208–220):
    `renyiPairCosSumCond`, `renyiPairCosSumCond_splitting`.
  - Proposition 2 (lines 224–235):
    `norm_finsetCircleVecSum_sq`, `renyiNormSq_eq_count_add_two_mul_pairCosSum`.
* `main.tex` (Section 5, lines 376–383): almost-sure mirror reflection symmetry
  of `Q(1) F(0, 5)` (`circleRot_one_renyiVectorSum_zero_five_mirrorSample_zero`,
  `circleRot_one_renyiVectorSum_zero_five_mirrorSample_one`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12115

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Finite-Set Circular Features and Deterministic Identities -/

/-- Sum `∑ y ∈ s, v(y)` of unit-circle disk-centre vectors over a finite configuration `s`. -/
noncomputable def finsetCircleVecSum (s : Finset ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ y ∈ s, circleVec y

/-- Definitional unfolding of `finsetCircleVecSum`. -/
theorem finsetCircleVecSum_def (s : Finset ℝ) :
    finsetCircleVecSum s = ∑ y ∈ s, circleVec y := (rfl)

@[simp, grind =]
theorem finsetCircleVecSum_empty : finsetCircleVecSum ∅ = 0 := by
  simp [finsetCircleVecSum_def]

@[simp, grind =]
theorem finsetCircleVecSum_singleton (y : ℝ) : finsetCircleVecSum {y} = circleVec y := by
  simp [finsetCircleVecSum_def]

/-- Insertion formula for `finsetCircleVecSum`. -/
theorem finsetCircleVecSum_insert {y : ℝ} {s : Finset ℝ} (hy : y ∉ s) :
    finsetCircleVecSum (insert y s) = circleVec y + finsetCircleVecSum s := by
  rw [finsetCircleVecSum_def, Finset.sum_insert hy, finsetCircleVecSum_def]

/-- Additivity of `finsetCircleVecSum` over disjoint finite sets. -/
theorem finsetCircleVecSum_union {s₁ s₂ : Finset ℝ} (hdisj : Disjoint s₁ s₂) :
    finsetCircleVecSum (s₁ ∪ s₂) = finsetCircleVecSum s₁ + finsetCircleVecSum s₂ := by
  rw [finsetCircleVecSum_def, Finset.sum_union hdisj, finsetCircleVecSum_def,
    finsetCircleVecSum_def]

/-- Norm upper bound `‖finsetCircleVecSum s‖ ≤ s.card`. -/
theorem norm_finsetCircleVecSum_le (s : Finset ℝ) :
    ‖finsetCircleVecSum s‖ ≤ (s.card : ℝ) := by
  rw [finsetCircleVecSum_def]
  calc
    ‖∑ y ∈ s, circleVec y‖ ≤ ∑ y ∈ s, ‖circleVec y‖ := norm_sum_le s circleVec
    _ = ∑ _y ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun y _ ↦ norm_circleVec y
    _ = (s.card : ℝ) := by simp

/-- Indexing formula for `finsetCircleVecSum` on an injectively indexed tuple `Y : Fin n → ℝ`. -/
theorem finsetCircleVecSum_image {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) :
    finsetCircleVecSum (Finset.univ.image Y) = ∑ i : Fin n, circleVec (Y i) := by
  rw [finsetCircleVecSum_def, Finset.sum_image fun _ _ _ _ h ↦ hY h]

/-- Permutation invariance of the indexed vector sum `∑ i, circleVec (Y i)`. -/
theorem finsetCircleVecSum_comp_equiv {n : ℕ} (Y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, circleVec (Y (σ i))) = ∑ i : Fin n, circleVec (Y i) :=
  Equiv.sum_comp σ fun i ↦ circleVec (Y i)

/-- Translational covariance of `finsetCircleVecSum` under shifting every point by `t`. -/
theorem finsetCircleVecSum_add_const (s : Finset ℝ) (t : ℝ) :
    finsetCircleVecSum (s.map ⟨fun y ↦ t + y, add_right_injective t⟩) =
      circleRot t (finsetCircleVecSum s) := by
  rw [finsetCircleVecSum_def, Finset.sum_map, finsetCircleVecSum_def, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [circleRot_circleVec, add_comm t y]

/-- Second-degree pairwise inner-product feature `∑_{y₁ < y₂} v(y₁)ᵀ v(y₂)` on `s : Finset ℝ`. -/
noncomputable def finsetCirclePairCosSum (s : Finset ℝ) : ℝ :=
  ∑ p ∈ s.offDiag with p.1 < p.2, inner ℝ (circleVec p.1) (circleVec p.2)

/-- Definitional unfolding of `finsetCirclePairCosSum`. -/
theorem finsetCirclePairCosSum_def (s : Finset ℝ) :
    finsetCirclePairCosSum s =
      ∑ p ∈ s.offDiag with p.1 < p.2, inner ℝ (circleVec p.1) (circleVec p.2) := (rfl)

/-- Trigonometric expansion `∑_{y₁ < y₂} cos(π (y₁ - y₂) / 3)` of `finsetCirclePairCosSum`. -/
theorem finsetCirclePairCosSum_eq_sum_cos (s : Finset ℝ) :
    finsetCirclePairCosSum s =
      ∑ p ∈ s.offDiag with p.1 < p.2, Real.cos (Real.pi * (p.1 - p.2) / 3) := by
  rw [finsetCirclePairCosSum_def]
  exact Finset.sum_congr rfl fun p _ ↦ inner_circleVec p.1 p.2

/-- Iterated sum representation `∑ y₁ ∈ s, ∑ y₂ ∈ s with y₁ < y₂, ⟪v(y₁), v(y₂)⟫`. -/
theorem finsetCirclePairCosSum_eq_double_sum (s : Finset ℝ) :
    finsetCirclePairCosSum s =
      ∑ y₁ ∈ s, ∑ y₂ ∈ s with y₁ < y₂, inner ℝ (circleVec y₁) (circleVec y₂) := by
  have hfilt : s.offDiag.filter (fun p : ℝ × ℝ ↦ p.1 < p.2) =
      (s ×ˢ s).filter (fun p : ℝ × ℝ ↦ p.1 < p.2) := by
    ext ⟨y₁, y₂⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    exact ⟨fun ⟨⟨h1, h2, _⟩, hlt⟩ ↦ ⟨⟨h1, h2⟩, hlt⟩,
      fun ⟨⟨h1, h2⟩, hlt⟩ ↦ ⟨⟨h1, h2, hlt.ne⟩, hlt⟩⟩
  rw [finsetCirclePairCosSum_def, hfilt, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Finset.sum_filter]

@[simp, grind =]
theorem finsetCirclePairCosSum_empty : finsetCirclePairCosSum ∅ = 0 := by
  simp [finsetCirclePairCosSum_def]

@[simp, grind =]
theorem finsetCirclePairCosSum_singleton (y : ℝ) : finsetCirclePairCosSum {y} = 0 := by
  simp [finsetCirclePairCosSum_def]

/-- Upper bound `|finsetCirclePairCosSum s| ≤ (s.card : ℝ) ^ 2`. -/
theorem abs_finsetCirclePairCosSum_le (s : Finset ℝ) :
    |finsetCirclePairCosSum s| ≤ (s.card : ℝ) ^ 2 := by
  rw [finsetCirclePairCosSum_eq_double_sum]
  calc
    |∑ y₁ ∈ s, ∑ y₂ ∈ s with y₁ < y₂, inner ℝ (circleVec y₁) (circleVec y₂)| ≤
        ∑ y₁ ∈ s, |∑ y₂ ∈ s with y₁ < y₂, inner ℝ (circleVec y₁) (circleVec y₂)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y₁ ∈ s, ∑ y₂ ∈ s with y₁ < y₂, |inner ℝ (circleVec y₁) (circleVec y₂)| :=
      Finset.sum_le_sum fun y₁ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y₁ ∈ s, ∑ _y₂ ∈ s with y₁ < _y₂, (1 : ℝ) := by
      refine Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum fun y₂ _ ↦ ?_
      have h := abs_real_inner_le_norm (circleVec y₁) (circleVec y₂)
      rwa [norm_circleVec, norm_circleVec, mul_one] at h
    _ ≤ ∑ _y₁ ∈ s, ∑ _y₂ ∈ s, (1 : ℝ) := by
      refine Finset.sum_le_sum fun y₁ _ ↦ ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ zero_le_one
    _ = (s.card : ℝ) ^ 2 := by simp [sq]

/-- Indexing formula for `finsetCirclePairCosSum` on an injectively indexed tuple `Y : Fin n → ℝ`.
-/
theorem finsetCirclePairCosSum_image {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) :
    finsetCirclePairCosSum (Finset.univ.image Y) =
      ∑ i : Fin n, ∑ j : Fin n with Y i < Y j, inner ℝ (circleVec (Y i)) (circleVec (Y j)) := by
  rw [finsetCirclePairCosSum_eq_double_sum, Finset.sum_image fun _ _ _ _ h ↦ hY h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_image fun _ _ _ _ h ↦ hY h, Finset.sum_filter]

/-- Permutation invariance of the ordered-pair inner-product sum. -/
theorem finsetCirclePairCosSum_comp_equiv {n : ℕ} (Y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n with Y (σ i) < Y (σ j),
        inner ℝ (circleVec (Y (σ i))) (circleVec (Y (σ j)))) =
      ∑ i : Fin n, ∑ j : Fin n with Y i < Y j, inner ℝ (circleVec (Y i)) (circleVec (Y j)) := by
  simp_rw [Finset.sum_filter]
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        if Y (σ i) < Y (σ j) then inner ℝ (circleVec (Y (σ i))) (circleVec (Y (σ j))) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if Y (σ i) < Y j then inner ℝ (circleVec (Y (σ i))) (circleVec (Y j)) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ fun j ↦
        if Y (σ i) < Y j then inner ℝ (circleVec (Y (σ i))) (circleVec (Y j)) else 0
    _ = ∑ i : Fin n, ∑ j : Fin n,
        if Y i < Y j then inner ℝ (circleVec (Y i)) (circleVec (Y j)) else 0 :=
      Equiv.sum_comp σ fun i ↦ ∑ j : Fin n,
        if Y i < Y j then inner ℝ (circleVec (Y i)) (circleVec (Y j)) else 0

/-- Translational invariance of `finsetCirclePairCosSum` under shifting every point by `t`. -/
theorem finsetCirclePairCosSum_add_const (s : Finset ℝ) (t : ℝ) :
    finsetCirclePairCosSum (s.map ⟨fun y ↦ t + y, add_right_injective t⟩) =
      finsetCirclePairCosSum s := by
  rw [finsetCirclePairCosSum_eq_double_sum, finsetCirclePairCosSum_eq_double_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  simp only [add_lt_add_iff_left]
  by_cases hlt : y₁ < y₂
  · simp only [hlt, ↓reduceIte, inner_circleVec]
    congr 2
    ring
  · simp [hlt]

private lemma sum_product_eq_diag_add_offDiag (s : Finset ℝ) (f : ℝ × ℝ → ℝ) :
    (∑ p ∈ s ×ˢ s, f p) = (∑ y ∈ s, f (y, y)) + ∑ p ∈ s.offDiag, f p := by
  have hsplit : (∑ p ∈ s ×ˢ s, f p) =
      (∑ p ∈ s ×ˢ s, if p.1 = p.2 then f p else 0) +
        ∑ p ∈ s ×ˢ s, if p.1 ≠ p.2 then f p else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : p.1 = p.2 <;> simp [h]
  have hdiag : (∑ p ∈ s ×ˢ s, if p.1 = p.2 then f p else 0) = ∑ y ∈ s, f (y, y) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp [hy]
  have hoff : (∑ p ∈ s ×ˢ s, if p.1 ≠ p.2 then f p else 0) = ∑ p ∈ s.offDiag, f p := by
    rw [← Finset.sum_filter]
    congr 1
    ext ⟨a, b⟩
    simp [and_assoc]
  rw [hsplit, hdiag, hoff]

/-- Deterministic quadratic expansion `‖∑_{y ∈ s} v(y)‖² = |s| + 2 ∑_{y₁ < y₂} v(y₁)ᵀ v(y₂)`. -/
theorem norm_finsetCircleVecSum_sq (s : Finset ℝ) :
    ‖finsetCircleVecSum s‖ ^ 2 = (s.card : ℝ) + 2 * finsetCirclePairCosSum s := by
  rw [← real_inner_self_eq_norm_sq, finsetCircleVecSum_def, sum_inner]
  have hprod : (∑ y ∈ s, inner ℝ (circleVec y) (∑ z ∈ s, circleVec z)) =
      ∑ p ∈ s ×ˢ s, inner ℝ (circleVec p.1) (circleVec p.2) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun y _ ↦ inner_sum s circleVec (circleVec y)
  rw [hprod, sum_product_eq_diag_add_offDiag]
  have hdiag : (∑ y ∈ s, inner ℝ (circleVec y) (circleVec y)) = (s.card : ℝ) := by
    simp
  have hoff_split : (∑ p ∈ s.offDiag, inner ℝ (circleVec p.1) (circleVec p.2)) =
      (∑ p ∈ s.offDiag with p.1 < p.2, inner ℝ (circleVec p.1) (circleVec p.2)) +
        ∑ p ∈ s.offDiag with ¬ p.1 < p.2, inner ℝ (circleVec p.1) (circleVec p.2) :=
    (Finset.sum_filter_add_sum_filter_not s.offDiag (fun p : ℝ × ℝ ↦ p.1 < p.2) _).symm
  let swapEmb : ℝ × ℝ ↪ ℝ × ℝ := ⟨Prod.swap, Prod.swap_injective⟩
  have hswap_map : (s.offDiag.filter (fun p : ℝ × ℝ ↦ p.1 < p.2)).map swapEmb =
      s.offDiag.filter (fun p : ℝ × ℝ ↦ ¬ p.1 < p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_offDiag, swapEmb,
      Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨⟨hx, hy, _⟩, hxy⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx, hxy.ne'⟩, not_lt.mpr hxy.le⟩
    · rintro ⟨⟨ha, hb, hab⟩, hnot⟩
      exact ⟨b, a, ⟨⟨hb, ha, hab.symm⟩, lt_of_le_of_ne (not_lt.mp hnot) hab.symm⟩, rfl, rfl⟩
  have hswap_sum : (∑ p ∈ s.offDiag with ¬ p.1 < p.2, inner ℝ (circleVec p.1) (circleVec p.2)) =
      finsetCirclePairCosSum s := by
    rw [← hswap_map, Finset.sum_map, finsetCirclePairCosSum_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact real_inner_comm (circleVec p.1) (circleVec p.2)
  rw [hdiag, hoff_split, ← finsetCirclePairCosSum_def, hswap_sum]
  ring

/-- Splitting decomposition of `finsetCirclePairCosSum` on `insert y (s₁ ∪ s₂)`
when `s₁ < y < s₂`. -/
theorem finsetCirclePairCosSum_insert_union {s₁ s₂ : Finset ℝ} {y : ℝ}
    (h₁ : ∀ x ∈ s₁, x < y) (h₂ : ∀ z ∈ s₂, y < z) :
    finsetCirclePairCosSum (insert y (s₁ ∪ s₂)) =
      finsetCirclePairCosSum s₁ + finsetCirclePairCosSum s₂ +
        inner ℝ (finsetCircleVecSum s₁) (finsetCircleVecSum s₂) +
        inner ℝ (circleVec y) (finsetCircleVecSum s₁ + finsetCircleVecSum s₂) := by
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    ((h₁ x hx₁).trans (h₂ x hx₂)).false
  have hy_notMem : y ∉ s₁ ∪ s₂ := by
    rw [Finset.mem_union, not_or]
    exact ⟨fun hy₁ ↦ (h₁ y hy₁).false, fun hy₂ ↦ (h₂ y hy₂).false⟩
  rw [finsetCirclePairCosSum_eq_double_sum, Finset.sum_insert hy_notMem, Finset.sum_union hdisj]
  have hy_term : (∑ v ∈ insert y (s₁ ∪ s₂) with y < v, inner ℝ (circleVec y) (circleVec v)) =
      inner ℝ (circleVec y) (finsetCircleVecSum s₂) := by
    have hfilt : (insert y (s₁ ∪ s₂)).filter (fun v ↦ y < v) = s₂ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      refine ⟨?_, fun hv ↦ ⟨Or.inr (Or.inr hv), h₂ v hv⟩⟩
      rintro ⟨hmem, hlt⟩
      rcases hmem with rfl | hv₁ | hv₂
      · exact (lt_irrefl _ hlt).elim
      · exact ((h₁ v hv₁).trans hlt).false.elim
      · exact hv₂
    rw [hfilt, finsetCircleVecSum_def, inner_sum]
  have hs₁_term : (∑ x ∈ s₁, ∑ v ∈ insert y (s₁ ∪ s₂) with x < v,
        inner ℝ (circleVec x) (circleVec v)) =
      inner ℝ (finsetCircleVecSum s₁) (circleVec y) + finsetCirclePairCosSum s₁ +
        inner ℝ (finsetCircleVecSum s₁) (finsetCircleVecSum s₂) := by
    have hinner : ∀ x ∈ s₁,
        (∑ v ∈ insert y (s₁ ∪ s₂) with x < v, inner ℝ (circleVec x) (circleVec v)) =
          inner ℝ (circleVec x) (circleVec y) +
            (∑ u ∈ s₁ with x < u, inner ℝ (circleVec x) (circleVec u)) +
            ∑ z ∈ s₂, inner ℝ (circleVec x) (circleVec z) := by
      intro x hx
      have hfilt : (insert y (s₁ ∪ s₂)).filter (fun v ↦ x < v) =
          insert y (s₁.filter (fun u ↦ x < u) ∪ s₂) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hv₁ | hv₂, hlt⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hv₁, hlt⟩)
          · exact Or.inr (Or.inr hv₂)
        · rintro (rfl | ⟨hv₁, hlt⟩ | hv₂)
          · exact ⟨Or.inl rfl, h₁ x hx⟩
          · exact ⟨Or.inr (Or.inl hv₁), hlt⟩
          · exact ⟨Or.inr (Or.inr hv₂), (h₁ x hx).trans (h₂ v hv₂)⟩
      have hdisj_x : Disjoint (s₁.filter (fun u ↦ x < u)) s₂ :=
        hdisj.mono_left (Finset.filter_subset _ _)
      have hy_notMem_x : y ∉ s₁.filter (fun u ↦ x < u) ∪ s₂ := by
        rw [Finset.mem_union, Finset.mem_filter, not_or]
        exact ⟨fun h ↦ (h₁ y h.1).false, fun h ↦ (h₂ y h).false⟩
      rw [hfilt, Finset.sum_insert hy_notMem_x, Finset.sum_union hdisj_x, add_assoc]
    have hcross : (∑ x ∈ s₁, ∑ z ∈ s₂, inner ℝ (circleVec x) (circleVec z)) =
        inner ℝ (finsetCircleVecSum s₁) (finsetCircleVecSum s₂) := by
      calc
        (∑ x ∈ s₁, ∑ z ∈ s₂, inner ℝ (circleVec x) (circleVec z)) =
            ∑ z ∈ s₂, ∑ x ∈ s₁, inner ℝ (circleVec x) (circleVec z) := Finset.sum_comm
        _ = ∑ z ∈ s₂, inner ℝ (finsetCircleVecSum s₁) (circleVec z) := by
          simp_rw [finsetCircleVecSum_def, ← sum_inner]
        _ = inner ℝ (finsetCircleVecSum s₁) (finsetCircleVecSum s₂) := by
          rw [finsetCircleVecSum_def, finsetCircleVecSum_def, ← inner_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      finsetCircleVecSum_def, ← sum_inner, ← finsetCircleVecSum_def,
      ← finsetCirclePairCosSum_eq_double_sum, hcross]
  have hs₂_term : (∑ z ∈ s₂, ∑ v ∈ insert y (s₁ ∪ s₂) with z < v,
        inner ℝ (circleVec z) (circleVec v)) = finsetCirclePairCosSum s₂ := by
    rw [finsetCirclePairCosSum_eq_double_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hfilt : (insert y (s₁ ∪ s₂)).filter (fun v ↦ z < v) = s₂.filter (fun v ↦ z < v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      refine ⟨?_, fun ⟨hv₂, hlt⟩ ↦ ⟨Or.inr (Or.inr hv₂), hlt⟩⟩
      rintro ⟨rfl | hv₁ | hv₂, hlt⟩
      · exact ((h₂ z hz).trans hlt).false.elim
      · exact (((h₁ v hv₁).trans (h₂ z hz)).trans hlt).false.elim
      · exact ⟨hv₂, hlt⟩
    rw [hfilt]
  rw [hy_term, hs₁_term, hs₂_term, real_inner_comm (circleVec y) (finsetCircleVecSum s₁),
    inner_add_right]
  ring

/-! ### 2. Rényi Vector Sum `F(a, b)`, Centre of Mass, Splitting, and Symmetries -/

/-- The 2-component vector-valued feature `F(a, b)(ω) = ∑_{y ∈ α(a, b)(ω)} v(y)`. -/
noncomputable def renyiVectorSum (a b : ℝ) (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ y ∈ renyiFinset a b ω, circleVec y

/-- Definitional unfolding of `renyiVectorSum` as a sum over `renyiFinset`. -/
theorem renyiVectorSum_def (a b : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSum a b ω = ∑ y ∈ renyiFinset a b ω, circleVec y := (rfl)

/-- Identification of `renyiVectorSum a b ω` with `finsetCircleVecSum (renyiFinset a b ω)`. -/
theorem renyiVectorSum_eq_finsetCircleVecSum (a b : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSum a b ω = finsetCircleVecSum (renyiFinset a b ω) := (rfl)

@[simp]
theorem renyiVectorSum_of_lt {a b : ℝ} (h : b - a < 1) (ω : ℕ → ℝ) :
    renyiVectorSum a b ω = 0 := by
  rw [renyiVectorSum_def, renyiFinset_of_lt h, Finset.sum_empty]

@[simp]
theorem renyiVectorSum_self_add_one (a : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSum a (a + 1) ω = circleVec a := by
  rw [renyiVectorSum_def, renyiFinset_self_add_one, Finset.sum_singleton]

/-- Norm upper bound `‖F(a, b)(ω)‖ ≤ K(a, b)(ω)`. -/
theorem norm_renyiVectorSum_le_count (a b : ℝ) (ω : ℕ → ℝ) :
    ‖renyiVectorSum a b ω‖ ≤ (renyiCount a b ω : ℝ) := by
  rw [renyiVectorSum_eq_finsetCircleVecSum, renyiCount_def]
  exact norm_finsetCircleVecSum_le (renyiFinset a b ω)

/-- Deterministic floor bound `‖F(a, b)(ω)‖ ≤ ⌊b - a⌋₊`. -/
theorem norm_renyiVectorSum_le_floor (a b : ℝ) (ω : ℕ → ℝ) :
    ‖renyiVectorSum a b ω‖ ≤ Nat.floor (b - a) :=
  (norm_renyiVectorSum_le_count a b ω).trans (Nat.cast_le.mpr (renyiCount_le_floor a b ω))

/-- Joint measurability of `(a, b, ω) ↦ renyiVectorSum a b ω`. -/
@[fun_prop]
theorem measurable_renyiVectorSum_uncurry :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiVectorSum p.1 p.2.1 p.2.2 :=
  measurable_sum_renyiFinset_uncurry measurable_circleVec

/-- Measurability of `renyiVectorSum a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop]
theorem measurable_renyiVectorSum (a b : ℝ) : Measurable (renyiVectorSum a b) :=
  measurable_renyiVectorSum_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Bochner integrability of `renyiVectorSum a b` under `renyiSampleMeasure`. -/
theorem integrable_renyiVectorSum (a b : ℝ) :
    Integrable (renyiVectorSum a b) renyiSampleMeasure :=
  Integrable.of_bound (measurable_renyiVectorSum a b).aestronglyMeasurable
    (Nat.floor (b - a) : ℝ) (.of_forall fun ω ↦ norm_renyiVectorSum_le_floor a b ω)

/-- Conditional vector sum `F(a, b ∣ Y₁ = y)(ω)` given `Y₁ = y`. -/
noncomputable def renyiVectorSumCond (a b y : ℝ) (ω : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  renyiVectorSum a b (renyiConditionRoot a b y ω)

/-- Definitional unfolding of `renyiVectorSumCond`. -/
theorem renyiVectorSumCond_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSumCond a b y ω = renyiVectorSum a b (renyiConditionRoot a b y ω) := (rfl)

/-- Centre of mass `((1, 0)ᵀ + F(1, 6)) / (1 + K(1, 6))` of the parked disk centres on the unit
circle, conditioned on the initial disk at `v(0) = (1, 0)ᵀ`. -/
noncomputable def circleCenterOfMass (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (1 + (renyiCount 1 6 ω : ℝ))) • (circleBaseVec + renyiVectorSum 1 6 ω)

/-- Definitional unfolding of `circleCenterOfMass`. -/
theorem circleCenterOfMass_def (ω : ℕ → ℝ) :
    circleCenterOfMass ω =
      (1 / (1 + (renyiCount 1 6 ω : ℝ))) • (circleBaseVec + renyiVectorSum 1 6 ω) := (rfl)

/-- Measurability of `circleCenterOfMass`. -/
@[fun_prop]
theorem measurable_circleCenterOfMass : Measurable circleCenterOfMass := by
  have heq : circleCenterOfMass = fun ω : ℕ → ℝ ↦
      (1 / (1 + (renyiCount 1 6 ω : ℝ))) • (circleBaseVec + renyiVectorSum 1 6 ω) := rfl
  rw [heq]
  exact ((measurable_const (a := (1 : ℝ))).div
    ((measurable_const (a := (1 : ℝ))).add
      (measurable_from_nat.comp (measurable_renyiCount 1 6)))).smul
    ((measurable_const (a := circleBaseVec)).add (measurable_renyiVectorSum 1 6))

/-- Every centre of mass `circleCenterOfMass ω` lies inside the closed unit disk `‖c‖ ≤ 1`. -/
theorem norm_circleCenterOfMass_le_one (ω : ℕ → ℝ) :
    ‖circleCenterOfMass ω‖ ≤ 1 := by
  rw [circleCenterOfMass_def, norm_smul]
  have hden : 0 < 1 + (renyiCount 1 6 ω : ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hnum : ‖circleBaseVec + renyiVectorSum 1 6 ω‖ ≤ 1 + (renyiCount 1 6 ω : ℝ) :=
    (norm_add_le _ _).trans (by
      rw [norm_circleBaseVec]
      exact add_le_add_right (norm_renyiVectorSum_le_count 1 6 ω) 1)
  calc
    1 / (1 + (renyiCount 1 6 ω : ℝ)) * ‖circleBaseVec + renyiVectorSum 1 6 ω‖ ≤
        1 / (1 + (renyiCount 1 6 ω : ℝ)) * (1 + (renyiCount 1 6 ω : ℝ)) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = 1 := one_div_mul_cancel hden.ne'

private lemma measurable_circleVec_coord (i : Fin 2) :
    Measurable fun y : ℝ ↦ circleVec y i := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, circleVec_apply_zero]
    exact Real.measurable_cos.comp ((measurable_const.mul measurable_id).div_const 3)
  · simp only [Fin.mk_one, Fin.isValue, circleVec_apply_one]
    exact Real.measurable_sin.comp ((measurable_const.mul measurable_id).div_const 3)

private lemma finset_sum_circleVec_apply (s : Finset ℝ) (i : Fin 2) :
    (∑ y ∈ s, circleVec y) i = ∑ y ∈ s, circleVec y i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, PiLp.add_apply, ih]

/-- Vector-sum functional on `PointConfig ℝ` over `[a, b]`. -/
noncomputable def pointConfigCircleVecSum (a b : ℝ) (ξ : PointConfig ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  pointConfigSum a b (fun y ↦ circleVec y 0) ξ • EuclideanSpace.single 0 (1 : ℝ) +
    pointConfigSum a b (fun y ↦ circleVec y 1) ξ • EuclideanSpace.single 1 (1 : ℝ)

@[fun_prop]
theorem measurable_pointConfigCircleVecSum (a b : ℝ) :
    Measurable (pointConfigCircleVecSum a b) := by
  have h0 : Measurable (pointConfigSum a b fun y ↦ circleVec y 0) :=
    measurable_pointConfigSum a b (measurable_circleVec_coord 0)
  have h1 : Measurable (pointConfigSum a b fun y ↦ circleVec y 1) :=
    measurable_pointConfigSum a b (measurable_circleVec_coord 1)
  exact (h0.smul measurable_const).add (h1.smul measurable_const)

theorem pointConfigCircleVecSum_ofFinset_subset {a b : ℝ} {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a (b - 1)) :
    pointConfigCircleVecSum a b (PointConfig.ofFinset S) = finsetCircleVecSum S := by
  ext i
  fin_cases i
  · simp [pointConfigCircleVecSum, pointConfigSum_ofFinset_subset _ hS, finsetCircleVecSum,
      finset_sum_circleVec_apply, EuclideanSpace.single]
  · simp [pointConfigCircleVecSum, pointConfigSum_ofFinset_subset _ hS, finsetCircleVecSum,
      finset_sum_circleVec_apply, EuclideanSpace.single]

theorem renyiVectorSum_eq_pointConfigCircleVecSum (a b : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSum a b ω = pointConfigCircleVecSum a b (renyiPointConfig a b ω) := by
  rw [renyiPointConfig_def, pointConfigCircleVecSum_ofFinset_subset (renyiFinset_subset_Icc a b ω),
    renyiVectorSum_eq_finsetCircleVecSum]

theorem renyiVectorSumCond_eq_pointConfigCircleVecSum (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSumCond a b y ω = pointConfigCircleVecSum a b (renyiPointConfigCond a b y ω) := by
  rw [renyiVectorSumCond_def, renyiPointConfigCond_def]
  exact renyiVectorSum_eq_pointConfigCircleVecSum a b _

/-- Conditional splitting `F(a, b ∣ Y₁ = y) = F_L + F_R + v(y)` for `y ∈ [a, b - 1]`. -/
theorem renyiVectorSumCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) (ω : ℕ → ℝ) :
    renyiVectorSumCond a b y ω =
      finsetCircleVecSum (renyiFinsetCondLeft a b y ω) +
        finsetCircleVecSum (renyiFinsetCondRight a b y ω) + circleVec y := by
  rw [renyiVectorSumCond_def, renyiVectorSum_eq_finsetCircleVecSum, ← renyiFinsetCond_def,
    renyiFinsetCond_splitting hy]
  have hL := (isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondLeft hy ω)
  have hR := (isValidCarSet_def _ _ _).mp (isValidCarSet_renyiFinsetCondRight hy ω)
  have hyL : y ∉ renyiFinsetCondLeft a b y ω := fun h ↦ by linarith [(hL.1 h).2]
  have hyR : y ∉ renyiFinsetCondRight a b y ω := fun h ↦ by linarith [(hR.1 h).1]
  have hdisj : Disjoint (renyiFinsetCondLeft a b y ω) (renyiFinsetCondRight a b y ω) :=
    Finset.disjoint_left.mpr fun z hzL hzR ↦ by linarith [(hL.1 hzL).2, (hR.1 hzR).1]
  rw [finsetCircleVecSum_insert (by simp [hyL, hyR]), finsetCircleVecSum_union hdisj]
  abel

/-- Translational covariance `F(a + t, b + t) = Q(t) F(a, b)` of `renyiVectorSum`. -/
theorem renyiVectorSum_add_const (a b t : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSum (a + t) (b + t) ω = circleRot t (renyiVectorSum a b ω) := by
  rw [renyiVectorSum_eq_finsetCircleVecSum, renyiVectorSum_eq_finsetCircleVecSum,
    renyiFinset_add_const, finsetCircleVecSum_add_const]

/-- Reduction `F(a, a + x) = Q(a) F(0, x)` for all `a, x : ℝ`. -/
theorem renyiVectorSum_add_right (a x : ℝ) (ω : ℕ → ℝ) :
    renyiVectorSum a (a + x) ω = circleRot a (renyiVectorSum 0 x ω) := by
  simpa [add_comm] using renyiVectorSum_add_const 0 x a ω

private lemma circleRot_sum_apply (t : ℝ) (s : Finset ℝ) (i : Fin 2) :
    (circleRot t (∑ y ∈ s, circleVec y)) i = ∑ y ∈ s, (circleRot t (circleVec y)) i := by
  rw [map_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, PiLp.add_apply, ih]

/-- Almost-sure horizontal component invariance of `Q(1) F(0, 5)` under `renyiMirrorSample`. -/
theorem circleRot_one_renyiVectorSum_zero_five_mirrorSample_zero :
    ∀ᵐ ω ∂renyiSampleMeasure,
      (circleRot 1 (renyiVectorSum 0 5 (renyiMirrorSample ω))) 0 =
        (circleRot 1 (renyiVectorSum 0 5 ω)) 0 := by
  filter_upwards [renyiFinset_mirrorSample 0 5] with ω hω
  rw [renyiVectorSum_def, renyiVectorSum_def, hω, circleRot_sum_apply, circleRot_sum_apply,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← circleRot_one_circleVec_four_sub_zero y]
  exact congrArg (fun z ↦ (circleRot 1 (circleVec z)) 0) (by change 0 + 5 - 1 - y = 4 - y; ring)

/-- Almost-sure vertical component sign-reversal of `Q(1) F(0, 5)` under `renyiMirrorSample`. -/
theorem circleRot_one_renyiVectorSum_zero_five_mirrorSample_one :
    ∀ᵐ ω ∂renyiSampleMeasure,
      (circleRot 1 (renyiVectorSum 0 5 (renyiMirrorSample ω))) 1 =
        -(circleRot 1 (renyiVectorSum 0 5 ω)) 1 := by
  filter_upwards [renyiFinset_mirrorSample 0 5] with ω hω
  rw [renyiVectorSum_def, renyiVectorSum_def, hω, circleRot_sum_apply, circleRot_sum_apply,
    Finset.sum_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← circleRot_one_circleVec_four_sub_one y]
  exact congrArg (fun z ↦ (circleRot 1 (circleVec z)) 1) (by change 0 + 5 - 1 - y = 4 - y; ring)

/-- Disintegration of `∫ ω, F(a, b)(ω)` with respect to `Y₁ ∈ [a, b - 1]`. -/
theorem integral_renyiVectorSum_eq_intervalIntegral {a b : ℝ} (hab : a + 1 < b) :
    ∫ ω, renyiVectorSum a b ω ∂renyiSampleMeasure =
      (1 / (b - 1 - a)) • ∫ y in a..(b - 1),
        ∫ ω, renyiVectorSumCond a b y ω ∂renyiSampleMeasure := by
  simp_rw [renyiVectorSum_eq_pointConfigCircleVecSum,
    renyiVectorSumCond_eq_pointConfigCircleVecSum]
  exact integral_renyiPointConfig_eq_intervalIntegral hab
    (measurable_pointConfigCircleVecSum a b) fun S hS ↦ by
      rw [pointConfigCircleVecSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1]
      exact (norm_finsetCircleVecSum_le S).trans
        (Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS))

/-! ### 3. Second-Degree Features `L²(a, b)` and `E₂(a, b)` -/

/-- Squared Euclidean norm feature `L²(a, b)(ω) = ‖F(a, b)(ω)‖²`. -/
noncomputable def renyiNormSq (a b : ℝ) (ω : ℕ → ℝ) : ℝ :=
  ‖renyiVectorSum a b ω‖ ^ 2

/-- Definitional unfolding of `renyiNormSq`. -/
theorem renyiNormSq_def (a b : ℝ) (ω : ℕ → ℝ) :
    renyiNormSq a b ω = ‖renyiVectorSum a b ω‖ ^ 2 := (rfl)

@[simp]
theorem renyiNormSq_of_lt {a b : ℝ} (h : b - a < 1) (ω : ℕ → ℝ) :
    renyiNormSq a b ω = 0 := by
  rw [renyiNormSq_def, renyiVectorSum_of_lt h, norm_zero, sq, mul_zero]

@[simp]
theorem renyiNormSq_self_add_one (a : ℝ) (ω : ℕ → ℝ) :
    renyiNormSq a (a + 1) ω = 1 := by
  rw [renyiNormSq_def, renyiVectorSum_self_add_one, norm_circleVec, one_pow]

/-- Nonnegativity of `renyiNormSq a b ω`. -/
theorem renyiNormSq_nonneg (a b : ℝ) (ω : ℕ → ℝ) : 0 ≤ renyiNormSq a b ω :=
  sq_nonneg _

/-- Deterministic floor bound `L²(a, b)(ω) ≤ ⌊b - a⌋₊²`. -/
theorem renyiNormSq_le (a b : ℝ) (ω : ℕ → ℝ) :
    renyiNormSq a b ω ≤ (Nat.floor (b - a) : ℝ) ^ 2 := by
  rw [renyiNormSq_def]
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact norm_renyiVectorSum_le_floor a b ω)

/-- Translational invariance `L²(a + t, b + t) = L²(a, b)`. -/
theorem renyiNormSq_add_const (a b t : ℝ) (ω : ℕ → ℝ) :
    renyiNormSq (a + t) (b + t) ω = renyiNormSq a b ω := by
  rw [renyiNormSq_def, renyiNormSq_def, renyiVectorSum_add_const, norm_circleRot]

/-- Reduction `L²(a, a + x) = L²(0, x)` for all `a, x : ℝ`. -/
theorem renyiNormSq_add_right (a x : ℝ) (ω : ℕ → ℝ) :
    renyiNormSq a (a + x) ω = renyiNormSq 0 x ω := by
  simpa [add_comm] using renyiNormSq_add_const 0 x a ω

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private lemma measurable_sq {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun x ↦ f x ^ 2 :=
  (continuous_pow 2).measurable.comp hf

private lemma measurable_add_apply {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ f x + g x :=
  continuous_add.measurable.comp (hf.prodMk hg)

private lemma measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (h : ∀ x, f x = g x) : Measurable g := by
  intro s hs
  have hpre : f ⁻¹' s = g ⁻¹' s := by
    ext x
    simp [h x]
  exact hpre ▸ hf hs

/-- Joint measurability of `(a, b, ω) ↦ renyiNormSq a b ω`. -/
theorem measurable_renyiNormSq_uncurry :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiNormSq p.1 p.2.1 p.2.2 :=
  measurable_of_eq
    (measurable_add_apply
      (measurable_sq (measurable_sum_renyiFinset_uncurry (measurable_circleVec_coord 0)))
      (measurable_sq (measurable_sum_renyiFinset_uncurry (measurable_circleVec_coord 1))))
    fun p ↦ by
      rw [renyiNormSq_def, norm_sq_fin_two, renyiVectorSum_def,
        finset_sum_circleVec_apply, finset_sum_circleVec_apply]

/-- Measurability of `renyiNormSq a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop]
theorem measurable_renyiNormSq (a b : ℝ) : Measurable (renyiNormSq a b) :=
  measurable_of_eq
    (measurable_renyiNormSq_uncurry.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    fun _ ↦ rfl

/-- Bochner integrability of `renyiNormSq a b` under `renyiSampleMeasure`. -/
theorem integrable_renyiNormSq (a b : ℝ) :
    Integrable (renyiNormSq a b) renyiSampleMeasure :=
  Integrable.of_bound (measurable_renyiNormSq a b).aestronglyMeasurable
    ((Nat.floor (b - a) : ℝ) ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (renyiNormSq_nonneg a b ω)]
      exact renyiNormSq_le a b ω)

/-- Expansion of `‖circleCenterOfMass ω‖²` in terms of `K(1, 6)`, `v(0)ᵀ F(1, 6)`,
and `L²(1, 6)`. -/
theorem norm_circleCenterOfMass_sq (ω : ℕ → ℝ) :
    ‖circleCenterOfMass ω‖ ^ 2 =
      (1 + 2 * inner ℝ circleBaseVec (renyiVectorSum 1 6 ω) + renyiNormSq 1 6 ω) /
        (1 + (renyiCount 1 6 ω : ℝ)) ^ 2 := by
  rw [circleCenterOfMass_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    one_div_pow, div_eq_inv_mul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, norm_circleBaseVec,
    real_inner_comm (renyiVectorSum 1 6 ω) circleBaseVec, real_inner_self_eq_norm_sq,
    ← renyiNormSq_def]
  ring

/-- Second-degree pairwise inner-product feature `E₂(a, b)(ω) = ∑_{y₁ < y₂} v(y₁)ᵀ v(y₂)`. -/
noncomputable def renyiPairCosSum (a b : ℝ) (ω : ℕ → ℝ) : ℝ :=
  finsetCirclePairCosSum (renyiFinset a b ω)

/-- Definitional unfolding of `renyiPairCosSum`. -/
theorem renyiPairCosSum_def (a b : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSum a b ω = finsetCirclePairCosSum (renyiFinset a b ω) := (rfl)

/-- Trigonometric expansion `E₂(a, b)(ω) = ∑_{y₁ < y₂} cos(π (y₁ - y₂) / 3)`. -/
theorem renyiPairCosSum_eq_sum_cos (a b : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSum a b ω =
      ∑ p ∈ (renyiFinset a b ω).offDiag with p.1 < p.2,
        Real.cos (Real.pi * (p.1 - p.2) / 3) :=
  finsetCirclePairCosSum_eq_sum_cos (renyiFinset a b ω)

@[simp]
theorem renyiPairCosSum_of_lt {a b : ℝ} (h : b - a < 1) (ω : ℕ → ℝ) :
    renyiPairCosSum a b ω = 0 := by
  rw [renyiPairCosSum_def, renyiFinset_of_lt h, finsetCirclePairCosSum_empty]

@[simp]
theorem renyiPairCosSum_self_add_one (a : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSum a (a + 1) ω = 0 := by
  rw [renyiPairCosSum_def, renyiFinset_self_add_one, finsetCirclePairCosSum_singleton]

/-- Deterministic floor bound `|E₂(a, b)(ω)| ≤ ⌊b - a⌋₊²`. -/
theorem abs_renyiPairCosSum_le (a b : ℝ) (ω : ℕ → ℝ) :
    |renyiPairCosSum a b ω| ≤ (Nat.floor (b - a) : ℝ) ^ 2 := by
  rw [renyiPairCosSum_def]
  refine (abs_finsetCirclePairCosSum_le (renyiFinset a b ω)).trans ?_
  have hle : ((renyiFinset a b ω).card : ℝ) ≤ (Nat.floor (b - a) : ℝ) :=
    Nat.cast_le.mpr (by rw [← renyiCount_def]; exact renyiCount_le_floor a b ω)
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact hle)

/-- Translational invariance `E₂(a + t, b + t) = E₂(a, b)`. -/
theorem renyiPairCosSum_add_const (a b t : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSum (a + t) (b + t) ω = renyiPairCosSum a b ω := by
  rw [renyiPairCosSum_def, renyiPairCosSum_def, renyiFinset_add_const,
    finsetCirclePairCosSum_add_const]

/-- Reduction `E₂(a, a + x) = E₂(0, x)` for all `a, x : ℝ`. -/
theorem renyiPairCosSum_add_right (a x : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSum a (a + x) ω = renyiPairCosSum 0 x ω := by
  simpa [add_comm] using renyiPairCosSum_add_const 0 x a ω

/-- **Proposition 4**: quadratic relation `L²(a, b) = K(a, b) + 2 E₂(a, b)`. -/
theorem renyiNormSq_eq_count_add_two_mul_pairCosSum (a b : ℝ) (ω : ℕ → ℝ) :
    renyiNormSq a b ω = (renyiCount a b ω : ℝ) + 2 * renyiPairCosSum a b ω := by
  rw [renyiNormSq_def, renyiVectorSum_eq_finsetCircleVecSum, norm_finsetCircleVecSum_sq,
    renyiCount_def, renyiPairCosSum_def]

/-- Joint measurability of `(a, b, ω) ↦ renyiPairCosSum a b ω`. -/
@[fun_prop]
theorem measurable_renyiPairCosSum_uncurry :
    Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiPairCosSum p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × (ℕ → ℝ) ↦ renyiPairCosSum p.1 p.2.1 p.2.2) =
      fun p ↦ (renyiNormSq p.1 p.2.1 p.2.2 - (renyiCount p.1 p.2.1 p.2.2 : ℝ)) / 2 :=
    funext fun p ↦ by
      rw [renyiNormSq_eq_count_add_two_mul_pairCosSum]
      ring
  rw [heq]
  exact (measurable_renyiNormSq_uncurry.sub
    (measurable_from_nat.comp measurable_renyiCount_uncurry)).div_const 2

/-- Measurability of `renyiPairCosSum a b` for fixed endpoints `a, b : ℝ`. -/
@[fun_prop]
theorem measurable_renyiPairCosSum (a b : ℝ) : Measurable (renyiPairCosSum a b) :=
  measurable_renyiPairCosSum_uncurry.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Bochner integrability of `renyiPairCosSum a b` under `renyiSampleMeasure`. -/
theorem integrable_renyiPairCosSum (a b : ℝ) :
    Integrable (renyiPairCosSum a b) renyiSampleMeasure :=
  Integrable.of_bound (measurable_renyiPairCosSum a b).aestronglyMeasurable
    ((Nat.floor (b - a) : ℝ) ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_renyiPairCosSum_le a b ω)

/-- Conditional second-degree feature `E₂(a, b ∣ Y₁ = y)(ω)` given `Y₁ = y`. -/
noncomputable def renyiPairCosSumCond (a b y : ℝ) (ω : ℕ → ℝ) : ℝ :=
  renyiPairCosSum a b (renyiConditionRoot a b y ω)

/-- Definitional unfolding of `renyiPairCosSumCond`. -/
theorem renyiPairCosSumCond_def (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSumCond a b y ω = renyiPairCosSum a b (renyiConditionRoot a b y ω) := (rfl)

/-- Pairwise inner-product functional `E₂` on `PointConfig ℝ` over `[a, b]`. -/
noncomputable def pointConfigPairCosSum (a b : ℝ) (ξ : PointConfig ℝ) : ℝ :=
  (‖pointConfigCircleVecSum a b ξ‖ ^ 2 - (pointConfigCount a b ξ : ℝ)) / 2

@[fun_prop]
theorem measurable_pointConfigPairCosSum (a b : ℝ) :
    Measurable (pointConfigPairCosSum a b) :=
  ((((measurable_pointConfigCircleVecSum a b).norm.pow_const 2).sub
    (measurable_from_nat.comp (measurable_pointConfigCount a b)))).div_const 2

theorem pointConfigPairCosSum_ofFinset_subset {a b : ℝ} {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc a (b - 1)) :
    pointConfigPairCosSum a b (PointConfig.ofFinset S) = finsetCirclePairCosSum S := by
  rw [pointConfigPairCosSum, pointConfigCircleVecSum_ofFinset_subset hS,
    pointConfigCount_ofFinset_subset hS, norm_finsetCircleVecSum_sq]
  ring

theorem renyiPairCosSum_eq_pointConfigPairCosSum (a b : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSum a b ω = pointConfigPairCosSum a b (renyiPointConfig a b ω) := by
  rw [renyiPointConfig_def, pointConfigPairCosSum_ofFinset_subset (renyiFinset_subset_Icc a b ω),
    renyiPairCosSum_def]

theorem renyiPairCosSumCond_eq_pointConfigPairCosSum (a b y : ℝ) (ω : ℕ → ℝ) :
    renyiPairCosSumCond a b y ω = pointConfigPairCosSum a b (renyiPointConfigCond a b y ω) := by
  rw [renyiPairCosSumCond_def, renyiPointConfigCond_def]
  exact renyiPairCosSum_eq_pointConfigPairCosSum a b _

/-- **Proposition 3**: splitting identity
`E₂(a, b ∣ Y₁ = y) = E₂(S_L) + E₂(S_R) + F(S_L)ᵀ F(S_R) + v(y)ᵀ (F(S_L) + F(S_R))`
for `y ∈ [a, b - 1]`. -/
theorem renyiPairCosSumCond_splitting {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    (ω : ℕ → ℝ) :
    renyiPairCosSumCond a b y ω =
      finsetCirclePairCosSum (renyiFinsetCondLeft a b y ω) +
        finsetCirclePairCosSum (renyiFinsetCondRight a b y ω) +
        inner ℝ (finsetCircleVecSum (renyiFinsetCondLeft a b y ω))
          (finsetCircleVecSum (renyiFinsetCondRight a b y ω)) +
        inner ℝ (circleVec y)
          (finsetCircleVecSum (renyiFinsetCondLeft a b y ω) +
            finsetCircleVecSum (renyiFinsetCondRight a b y ω)) := by
  rw [renyiPairCosSumCond_def, renyiPairCosSum_def, ← renyiFinsetCond_def,
    renyiFinsetCond_splitting hy]
  exact finsetCirclePairCosSum_insert_union
    (fun _ hx ↦ lt_of_mem_renyiFinsetCondLeft hx)
    (fun _ hz ↦ lt_of_mem_renyiFinsetCondRight hz)

/-- Disintegration of `∫ ω, E₂(a, b)(ω)` with respect to `Y₁ ∈ [a, b - 1]`. -/
theorem integral_renyiPairCosSum_eq_intervalIntegral {a b : ℝ} (hab : a + 1 < b) :
    ∫ ω, renyiPairCosSum a b ω ∂renyiSampleMeasure =
      (1 / (b - 1 - a)) • ∫ y in a..(b - 1),
        ∫ ω, renyiPairCosSumCond a b y ω ∂renyiSampleMeasure := by
  simp_rw [renyiPairCosSum_eq_pointConfigPairCosSum,
    renyiPairCosSumCond_eq_pointConfigPairCosSum]
  exact integral_renyiPointConfig_eq_intervalIntegral hab
    (measurable_pointConfigPairCosSum a b) (C := (Nat.floor (b - a) : ℝ) ^ 2) fun S hS ↦ by
      rw [pointConfigPairCosSum_ofFinset_subset ((isValidCarSet_def _ _ _).mp hS).1,
        Real.norm_eq_abs]
      refine (abs_finsetCirclePairCosSum_le S).trans ?_
      have hle : (S.card : ℝ) ≤ (Nat.floor (b - a) : ℝ) :=
        Nat.cast_le.mpr (card_le_floor_of_isValidCarSet hS)
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        exact hle)

end Papers.arxiv_2301_12115
