module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v4),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13660.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth Relaxation and Threshold Optimality on Binary Vertices

This module formalizes the smooth $1$-norm and quadratic relaxations of the Gromov--Hausdorff
matrix distortion problem, positivity of the distortion gap $\rho(X, Y)$ for metric spaces with
$|X \oplus Y| \ge 3$, and the trace-trick equivalence on binary vertices from Section 2.2 and
Appendix A of Vladyslav Oles, *Computing the Gromov--Hausdorff distance using gradient methods*
(`arXiv:2307.13660v4`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_13660.oneNormRelaxObj`: entrywise $1$-norm exponential relaxation objective
  $\|c^{\mathbf{D}(\mathbf{R})} + c^{-\mathbf{D}(\mathbf{R})}\|_1$.
- `Papers.arxiv_2307_13660.distortionGap_pos_of_three_le_card`: strict positivity
  $0 < \rho(X, Y)$ whenever $X, Y$ are finite nonempty metric spaces with $|X \oplus Y| \ge 3$.
- `Papers.arxiv_2307_13660.oneNormRelaxObj_strictMono_of_matrixDistortion_lt`,
  `Papers.arxiv_2307_13660.argmin_oneNormRelaxObj_subset_argmin_matrixDistortion`: Theorem 1.
- `Papers.arxiv_2307_13660.oneNormRelaxObj_eq_relaxObj_sub`,
  `Papers.arxiv_2307_13660.argmin_relaxObj_vertices_subset_argmin_matrixDistortion`: trace-trick
  equivalence on $\mathcal{R}$ and Corollary to Theorem 1.

## Source correspondence

In `sections/2_relaxation.tex` and `sections/A_proofs.tex`:
- Section 2.2 & Appendix A: `oneNormRelaxObj`,
  `distortionGap_pos_of_three_le_card`, `oneNormRelaxObj_strictMono_of_matrixDistortion_lt`,
  `argmin_oneNormRelaxObj_subset_argmin_matrixDistortion`, `oneNormRelaxObj_eq_relaxObj_sub`,
  `argmin_relaxObj_vertices_subset_argmin_matrixDistortion`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped Matrix

namespace Papers.arxiv_2307_13660

/-! ### Entrywise 1-Norm Relaxation and Theorem 1 -/

section OneNormRelaxation

variable {X : Type*} {Y : Type*}

/-- Entrywise $1$-norm smooth relaxation objective
$\|c^{\mathbf{D}(\mathbf{R})} + c^{-\mathbf{D}(\mathbf{R})}\|_1$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def oneNormRelaxObj (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) : ℝ :=
  entrywiseOneNorm (entrywisePow c (diffMatrix X Y R) + entrywisePow c (-diffMatrix X Y R))

/-- Definitional formula for `oneNormRelaxObj`. -/
theorem oneNormRelaxObj_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (c : ℝ)
    (R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    oneNormRelaxObj X Y c R =
      entrywiseOneNorm (entrywisePow c (diffMatrix X Y R) + entrywisePow c (-diffMatrix X Y R)) :=
  rfl

private theorem nonempty_snd_of_mem_biMappingPolytope [Fintype X] [Fintype Y] [Nonempty X]
    {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hS : S ∈ biMappingPolytope X Y) : Nonempty Y := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hsum := sum_inl_inl_eq_one_of_mem_biMappingPolytope hS x₀
  simp [Finset.univ_eq_empty] at hsum

private theorem exists_unique_one_in_row {α β : Type*} [Fintype β]
    {R : Matrix α β ℝ} (hbin : ∀ i j, R i j = 0 ∨ R i j = 1)
    (hrow : ∀ i, ∑ j, R i j = 1) (i : α) :
    ∃ j₀ : β, R i j₀ = 1 ∧ ∀ j, j ≠ j₀ → R i j = 0 := by
  have hne : ∑ j : β, R i j ≠ 0 := by rw [hrow i]; exact one_ne_zero
  obtain ⟨j₀, -, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hj₀_one : R i j₀ = 1 := (hbin i j₀).resolve_left hj₀_ne
  refine ⟨j₀, hj₀_one, fun j hj ↦ ?_⟩
  rcases hbin i j with h0 | h1
  · exact h0
  · exfalso
    have hnn : ∀ k : β, 0 ≤ R i k := fun k ↦ by
      rcases hbin i k with hk0 | hk1 <;> linarith
    have hle : R i j₀ + R i j ≤ ∑ k : β, R i k :=
      Finset.add_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j₀) (Finset.mem_univ j) hj.symm
    linarith [hrow i]

private theorem map_sum_row_of_binary_stochastic {α β : Type*} [Fintype β]
    {R : Matrix α β ℝ} (hbin : ∀ i j, R i j = 0 ∨ R i j = 1)
    (hrow : ∀ i, ∑ j, R i j = 1) (φ : ℝ → ℝ) (i : α) (f : β → ℝ) :
    φ (∑ j : β, R i j * f j) = ∑ j : β, R i j * φ (f j) := by
  classical
  obtain ⟨j₀, hj₀_one, hj₀_zero⟩ := exists_unique_one_in_row hbin hrow i
  have hsum_eq : ∀ g : β → ℝ, ∑ j : β, R i j * g j = g j₀ := fun g ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj₀_one, one_mul,
      Finset.sum_eq_zero (fun j hj ↦ by
        rw [hj₀_zero j (Finset.mem_erase.mp hj).1, zero_mul]),
      add_zero]
  rw [hsum_eq f, hsum_eq (fun j ↦ φ (f j))]

private theorem diffMatrix_diag_eq_zero [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) (i : X ⊕ Y) :
    diffMatrix X Y R i i = 0 := by
  classical
  obtain ⟨j₀, hj₀_one, hj₀_zero⟩ := exists_unique_one_in_row hR.2 hR.1.2.2.2 i
  have hrow_sum : ∀ g : Y ⊕ X → ℝ, ∑ j : Y ⊕ X, R i j * g j = g j₀ := fun g ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj₀_one, one_mul,
      Finset.sum_eq_zero (fun j hj ↦ by
        rw [hj₀_zero j (Finset.mem_erase.mp hj).1, zero_mul]),
      add_zero]
  have hmul : (R * blockU X Y * Rᵀ) i i = blockU X Y j₀ j₀ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hinner : ∀ a : Y ⊕ X, ∑ b : Y ⊕ X, R i b * blockU X Y b a = blockU X Y j₀ a := fun a ↦
      hrow_sum (fun b ↦ blockU X Y b a)
    simp_rw [hinner]
    rw [Finset.sum_congr rfl fun a _ ↦ mul_comm _ _]
    exact hrow_sum (fun a ↦ blockU X Y j₀ a)
  have hw1 : (R * blockW X Y) i i = blockW X Y j₀ i := by
    simp only [Matrix.mul_apply]; exact hrow_sum (fun b ↦ blockW X Y b i)
  have hw2 : ((blockW X Y)ᵀ * Rᵀ) i i = blockW X Y j₀ i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_congr rfl fun b _ ↦ mul_comm _ _]
    exact hrow_sum (fun b ↦ blockW X Y b i)
  simp only [diffMatrix_def, Matrix.sub_apply, Matrix.add_apply, hmul, hw1, hw2]
  rcases i with x | y <;> rcases j₀ with y' | x'
  · simp
  · have h0 := hR.1.2.1 x x'; rw [hj₀_one] at h0; norm_num at h0
  · have h0 := hR.1.2.2.1 y y'; rw [hj₀_one] at h0; norm_num at h0
  · simp

private theorem rpow_abs_add_rpow_neg_abs (c a : ℝ) :
    c ^ |a| + c ^ (-|a|) = c ^ a + c ^ (-a) := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha, neg_neg, add_comm]

private theorem two_le_rpow_add_rpow_neg {c : ℝ} (hc : 1 ≤ c) (a : ℝ) :
    2 ≤ c ^ a + c ^ (-a) := by
  have hc_pos : 0 < c := by linarith
  rw [Real.rpow_neg hc_pos.le]
  have hx : 0 < c ^ a := Real.rpow_pos_of_pos hc_pos a
  have hsq : 0 ≤ (c ^ a - 1) ^ 2 := sq_nonneg _
  have hinv : c ^ a * (c ^ a)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  nlinarith

private theorem rpow_add_rpow_neg_le_of_le {c a b : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    c ^ a + c ^ (-a) ≤ c ^ b + c ^ (-b) := by
  have hc_pos : 0 < c := by linarith
  rw [Real.rpow_neg hc_pos.le, Real.rpow_neg hc_pos.le]
  have hx1 : 1 ≤ c ^ a := Real.one_le_rpow hc ha
  have hxy : c ^ a ≤ c ^ b := Real.rpow_le_rpow_of_exponent_le hc hab
  have hx : 0 < c ^ a := by linarith
  have hy : 0 < c ^ b := by linarith
  have hprod : 1 ≤ c ^ a * c ^ b := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have hix : c ^ a * (c ^ a)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have hiy : c ^ b * (c ^ b)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  have hmul : 0 ≤ (c ^ b - c ^ a) * (c ^ a * c ^ b - 1) :=
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)
  have hident : (c ^ a * c ^ b) * ((c ^ b + (c ^ b)⁻¹) - (c ^ a + (c ^ a)⁻¹)) =
      (c ^ b - c ^ a) * (c ^ a * c ^ b - 1) := by
    calc (c ^ a * c ^ b) * ((c ^ b + (c ^ b)⁻¹) - (c ^ a + (c ^ a)⁻¹))
        = (c ^ a * c ^ b) * (c ^ b - c ^ a) + c ^ a * (c ^ b * (c ^ b)⁻¹) -
            c ^ b * (c ^ a * (c ^ a)⁻¹) := by ring
      _ = (c ^ a * c ^ b) * (c ^ b - c ^ a) + c ^ a * 1 - c ^ b * 1 := by rw [hix, hiy]
      _ = (c ^ b - c ^ a) * (c ^ a * c ^ b - 1) := by ring
  have hpos_prod : 0 < c ^ a * c ^ b := mul_pos hx hy
  have hdiff : 0 ≤ (c ^ b + (c ^ b)⁻¹) - (c ^ a + (c ^ a)⁻¹) :=
    nonneg_of_mul_nonneg_right (hident ▸ hmul) hpos_prod
  linarith

private theorem oneNormRelaxObj_eq_sum_rpow_abs [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 1 ≤ c)
    (R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    oneNormRelaxObj X Y c R =
      ∑ p : (X ⊕ Y) × (X ⊕ Y),
        (c ^ |diffMatrix X Y R p.1 p.2| + c ^ (-|diffMatrix X Y R p.1 p.2|)) := by
  rw [oneNormRelaxObj_def, entrywiseOneNorm_def, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.add_apply, Matrix.neg_apply, entrywisePow_apply]
  have hpos : 0 < c ^ diffMatrix X Y R p.1 p.2 + c ^ (-diffMatrix X Y R p.1 p.2) := by
    linarith [two_le_rpow_add_rpow_neg hc (diffMatrix X Y R p.1 p.2)]
  rw [abs_of_pos hpos, rpow_abs_add_rpow_neg_abs]

private theorem oneNormRelaxObj_lower_bound [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 1 ≤ c)
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y)
    (hdis_pos : 0 < matrixDistortion X Y R) :
    2 * (c ^ matrixDistortion X Y R + (Fintype.card (X ⊕ Y) : ℝ) ^ 2 - 2) <
      oneNormRelaxObj X Y c R := by
  classical
  have hc_pos : 0 < c := by linarith
  rw [oneNormRelaxObj_eq_sum_rpow_abs hc]
  obtain ⟨i₀, j₀, hij₀⟩ := exists_abs_apply_eq_entrywiseSupNorm (diffMatrix X Y R)
  rw [← matrixDistortion_def] at hij₀
  have hne : i₀ ≠ j₀ := by
    intro heq
    subst heq
    rw [diffMatrix_diag_eq_zero hR, abs_zero] at hij₀
    linarith
  have hp_ne : (i₀, j₀) ≠ (j₀, i₀) := fun h ↦ hne (Prod.mk.inj h).1
  have hij₀_symm : |diffMatrix X Y R j₀ i₀| = matrixDistortion X Y R := by
    rw [abs_diffMatrix_transpose hR.1 i₀ j₀, hij₀]
  let f : (X ⊕ Y) × (X ⊕ Y) → ℝ := fun p ↦
    c ^ |diffMatrix X Y R p.1 p.2| + c ^ (-|diffMatrix X Y R p.1 p.2|)
  let s₂ : Finset ((X ⊕ Y) × (X ⊕ Y)) := {(i₀, j₀), (j₀, i₀)}
  have hs₂_card : s₂.card = 2 := Finset.card_pair hp_ne
  have hs₂_sum : ∑ p ∈ s₂, f p =
      2 * (c ^ matrixDistortion X Y R + c ^ (-matrixDistortion X Y R)) := by
    rw [Finset.sum_pair hp_ne]
    simp only [f, hij₀, hij₀_symm]
    ring
  have hrest_sum : (2 : ℝ) * (((Fintype.card (X ⊕ Y) : ℝ) ^ 2) - 2) ≤
      ∑ p ∈ Finset.univ \ s₂, f p := by
    have hle : ∑ _p ∈ Finset.univ \ s₂, (2 : ℝ) ≤ ∑ p ∈ Finset.univ \ s₂, f p :=
      Finset.sum_le_sum fun p _ ↦ two_le_rpow_add_rpow_neg hc _
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_prod, hs₂_card] at hle
    have hcard_le : 2 ≤ Fintype.card (X ⊕ Y) * Fintype.card (X ⊕ Y) := by
      simpa [hs₂_card, Fintype.card_prod] using Finset.card_le_card (Finset.subset_univ s₂)
    rw [Nat.cast_sub hcard_le, Nat.cast_mul, Nat.cast_ofNat] at hle
    linarith
  have hsplit : ∑ p : (X ⊕ Y) × (X ⊕ Y), f p =
      ∑ p ∈ s₂, f p + ∑ p ∈ Finset.univ \ s₂, f p := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ s₂), add_sub_cancel]
  have hneg_pos : 0 < c ^ (-matrixDistortion X Y R) := Real.rpow_pos_of_pos hc_pos _
  linarith [hsplit, hs₂_sum, hrest_sum]

private theorem oneNormRelaxObj_upper_bound [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 1 ≤ c)
    {R' : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR' : R' ∈ biMappingVertices X Y) :
    oneNormRelaxObj X Y c R' ≤
      ((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) *
        c ^ matrixDistortion X Y R' +
      (Fintype.card (X ⊕ Y) : ℝ) ^ 2 + (Fintype.card (X ⊕ Y) : ℝ) := by
  classical
  rw [oneNormRelaxObj_eq_sum_rpow_abs hc]
  let f : (X ⊕ Y) × (X ⊕ Y) → ℝ := fun p ↦
    c ^ |diffMatrix X Y R' p.1 p.2| + c ^ (-|diffMatrix X Y R' p.1 p.2|)
  let diag : Finset ((X ⊕ Y) × (X ⊕ Y)) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hdiag_card : diag.card = Fintype.card (X ⊕ Y) := by
    have hbij : diag = Finset.univ.image (fun i : X ⊕ Y ↦ (i, i)) := by ext ⟨i, j⟩; simp [diag]
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hdiag_sum : ∑ p ∈ diag, f p = 2 * (Fintype.card (X ⊕ Y) : ℝ) := by
    have heq : ∑ p ∈ diag, f p = ∑ _p ∈ diag, (2 : ℝ) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp [f, (Finset.mem_filter.mp hp).2, diffMatrix_diag_eq_zero hR']
      norm_num
    rw [heq, Finset.sum_const, hdiag_card, nsmul_eq_mul]
    ring
  have hoff_term : ∀ p : (X ⊕ Y) × (X ⊕ Y), f p ≤ c ^ matrixDistortion X Y R' + 1 := by
    intro p
    have hle1 : f p ≤ c ^ matrixDistortion X Y R' + c ^ (-matrixDistortion X Y R') :=
      rpow_add_rpow_neg_le_of_le hc (abs_nonneg _)
        (abs_apply_le_entrywiseSupNorm (diffMatrix X Y R') p.1 p.2)
    have hle2 : c ^ (-matrixDistortion X Y R') ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hc (neg_nonpos.mpr (entrywiseSupNorm_nonneg _))
    linarith
  have hoff_sum : ∑ p ∈ Finset.univ \ diag, f p ≤
      ((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) *
        (c ^ matrixDistortion X Y R' + 1) := by
    have hle : ∑ p ∈ Finset.univ \ diag, f p ≤
        ∑ _p ∈ Finset.univ \ diag, (c ^ matrixDistortion X Y R' + 1) :=
      Finset.sum_le_sum fun p _ ↦ hoff_term p
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_prod, hdiag_card] at hle
    have hcard_le : Fintype.card (X ⊕ Y) ≤ Fintype.card (X ⊕ Y) * Fintype.card (X ⊕ Y) := by
      simpa [hdiag_card, Fintype.card_prod] using Finset.card_le_card (Finset.subset_univ diag)
    rw [Nat.cast_sub hcard_le, Nat.cast_mul] at hle
    have hnn : 0 ≤ c ^ matrixDistortion X Y R' + 1 := by
      linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ c) (matrixDistortion X Y R')]
    nlinarith
  have hsplit : ∑ p : (X ⊕ Y) × (X ⊕ Y), f p =
      ∑ p ∈ diag, f p + ∑ p ∈ Finset.univ \ diag, f p := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ diag), add_sub_cancel]
  linarith [hsplit, hdiag_sum, hoff_sum]

private theorem one_le_of_threshold {N ρ c : ℝ} (hN : 3 ≤ N) (hρ : 0 < ρ)
    (hc : ((N ^ 2 - N) / 2) ^ (1 / ρ) ≤ c) : 1 ≤ c := by
  have hbase : 1 ≤ (N ^ 2 - N) / 2 := by nlinarith
  have hexp : 0 ≤ 1 / ρ := div_nonneg zero_le_one hρ.le
  exact (Real.one_le_rpow hbase hexp).trans hc

/-- Theorem 1, strict monotonicity form: for finite nonempty
pseudometric spaces $X, Y$ with $|X \oplus Y| \ge 3$, positive distortion gap $\rho > 0$, and
$c \ge \left(\frac{(n+m)^2 - n - m}{2}\right)^{1/\rho}$, strictly smaller matrix distortion on
$\mathcal{R}$ implies strictly smaller $1$-norm relaxation objective. -/
theorem oneNormRelaxObj_strictMono_of_matrixDistortion_lt [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hcard : 3 ≤ Fintype.card (X ⊕ Y)) (hrho : 0 < distortionGap X Y)
    {c : ℝ}
    (hc : (((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2) ^
      (1 / distortionGap X Y) ≤ c)
    {R R' : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) (hR' : R' ∈ biMappingVertices X Y)
    (hlt : matrixDistortion X Y R' < matrixDistortion X Y R) :
    oneNormRelaxObj X Y c R' < oneNormRelaxObj X Y c R := by
  have _ : Nonempty Y := nonempty_snd_of_mem_biMappingPolytope hR.1
  let N : ℝ := Fintype.card (X ⊕ Y)
  let ρ : ℝ := distortionGap X Y
  have hN : 3 ≤ N := by dsimp [N]; exact_mod_cast hcard
  have hc1 : 1 ≤ c := one_le_of_threshold hN hrho hc
  have hc_pos : 0 < c := by linarith
  have hdis'_nonneg : 0 ≤ matrixDistortion X Y R' := entrywiseSupNorm_nonneg _
  have hdis_pos : 0 < matrixDistortion X Y R := lt_of_le_of_lt hdis'_nonneg hlt
  have hlb := oneNormRelaxObj_lower_bound hc1 hR hdis_pos
  have hub := oneNormRelaxObj_upper_bound hc1 hR'
  have hgap := (distortionGap_pos_and_le_abs_sub hR hR' hlt.ne').2
  rw [abs_of_pos (sub_pos.mpr hlt)] at hgap
  have hexp_le : matrixDistortion X Y R' + ρ ≤ matrixDistortion X Y R := by linarith
  have hrpow_mono : c ^ (matrixDistortion X Y R' + ρ) ≤ c ^ matrixDistortion X Y R :=
    Real.rpow_le_rpow_of_exponent_le hc1 hexp_le
  rw [Real.rpow_add hc_pos] at hrpow_mono
  have hbase_nn : 0 ≤ (N ^ 2 - N) / 2 := by nlinarith
  have hthresh : (N ^ 2 - N) / 2 ≤ c ^ ρ := by
    calc (N ^ 2 - N) / 2
        = (((N ^ 2 - N) / 2) ^ ρ⁻¹) ^ ρ :=
          (Real.rpow_inv_rpow hbase_nn hrho.ne').symm
      _ = (((N ^ 2 - N) / 2) ^ (1 / ρ)) ^ ρ := by rw [one_div]
      _ ≤ c ^ ρ := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hc hrho.le
  have hpow'_pos : 0 < c ^ matrixDistortion X Y R' := Real.rpow_pos_of_pos hc_pos _
  have hterm : (N ^ 2 - N) * c ^ matrixDistortion X Y R' ≤ 2 * c ^ matrixDistortion X Y R := by
    nlinarith
  nlinarith

/-- Theorem 1: above the threshold
$c \ge \left(\frac{(n+m)^2 - n - m}{2}\right)^{1/\rho}$, every minimizer of the $1$-norm
relaxation on $\mathcal{R}$ minimizes `matrixDistortion` on $\mathcal{R}$. -/
theorem argmin_oneNormRelaxObj_subset_argmin_matrixDistortion [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hcard : 3 ≤ Fintype.card (X ⊕ Y)) (hrho : 0 < distortionGap X Y)
    {c : ℝ}
    (hc : (((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2) ^
      (1 / distortionGap X Y) ≤ c)
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y)
    (hmin : IsMinOn (oneNormRelaxObj X Y c) (biMappingVertices X Y) R) :
    IsMinOn (matrixDistortion X Y) (biMappingVertices X Y) R := by
  intro R' hR'
  by_contra hlt
  rw [Set.mem_ofPred_eq, not_le] at hlt
  exact not_lt_of_ge (hmin hR')
    (oneNormRelaxObj_strictMono_of_matrixDistortion_lt hcard hrho hc hR hR' hlt)

end OneNormRelaxation

/-! ### Trace-Trick Equivalence and Corollary to Theorem 1 -/

section TraceTrick

variable {X : Type*} {Y : Type*}

private theorem entrywisePow_mul_of_binary_stochastic {α β γ : Type*} [Fintype β]
    {R : Matrix α β ℝ} (hbin : ∀ i j, R i j = 0 ∨ R i j = 1)
    (hrow : ∀ i, ∑ j, R i j = 1) (c : ℝ) (M : Matrix β γ ℝ) :
    entrywisePow c (R * M) = R * entrywisePow c M := by
  ext i k
  simp only [entrywisePow_apply, Matrix.mul_apply]
  exact map_sum_row_of_binary_stochastic hbin hrow (fun t ↦ c ^ t) i (fun j ↦ M j k)

private theorem mul_transpose_entrywisePow_of_binary_stochastic {α β γ : Type*} [Fintype β]
    {R : Matrix α β ℝ} (hbin : ∀ i j, R i j = 0 ∨ R i j = 1)
    (hrow : ∀ i, ∑ j, R i j = 1) (c : ℝ) (M : Matrix γ β ℝ) :
    entrywisePow c (M * Rᵀ) = entrywisePow c M * Rᵀ := by
  ext i k
  simp only [entrywisePow_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : ∑ j : β, M i j * R k j = ∑ j : β, R k j * M i j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 : ∑ j : β, c ^ M i j * R k j = ∑ j : β, R k j * c ^ M i j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1, h2]
  exact map_sum_row_of_binary_stochastic hbin hrow (fun t ↦ c ^ t) k (fun j ↦ M i j)

private theorem entrywisePow_transpose {α β : Type*} (c : ℝ) (M : Matrix α β ℝ) :
    entrywisePow c Mᵀ = (entrywisePow c M)ᵀ := by ext i j; rfl

private theorem diagBlock_offBlock_sparse [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingPolytope X Y) (i j : X ⊕ Y) :
    (blockV X Y - R * blockU X Y * Rᵀ) i j = 0 ∨
      (R * blockW X Y - (blockW X Y)ᵀ * Rᵀ) i j = 0 := by
  rcases i with x | y <;> rcases j with x' | y'
  · right; simp [Matrix.mul_apply, Fintype.sum_sum_type, hR.2.1]
  · left; simp [Matrix.mul_apply, Fintype.sum_sum_type, hR.2.1, hR.2.2.1]
  · left; simp [Matrix.mul_apply, Fintype.sum_sum_type, hR.2.1, hR.2.2.1]
  · right; simp [Matrix.mul_apply, Fintype.sum_sum_type, hR.2.2.1]

private theorem rpow_add_complement (c a b : ℝ) (hab : a = 0 ∨ b = 0) :
    c ^ (a + b) + c ^ (-(a + b)) = c ^ a + c ^ (-a) + c ^ b + c ^ (-b) - 2 := by
  rcases hab with rfl | rfl <;> simp [Real.rpow_zero] <;> ring

private theorem sum_rpow_sub_eq_frobInner {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : ℝ} (hc : 0 < c) (M N : Matrix ι κ ℝ) :
    ∑ i : ι, ∑ j : κ, c ^ (M i j - N i j) =
      frobInner (entrywisePow c M) (entrywisePow c (-N)) := by
  simp only [frobInner_def, entrywisePow_apply, Matrix.neg_apply, sub_eq_add_neg,
    Real.rpow_add hc]

private theorem frobInner_diag_term [Fintype X] [Fintype Y]
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) (c : ℝ) (V : Matrix (X ⊕ Y) (X ⊕ Y) ℝ)
    (hV : Vᵀ = V) (U : Matrix (Y ⊕ X) (Y ⊕ X) ℝ) :
    frobInner (entrywisePow c V) (entrywisePow c (-(R * U * Rᵀ))) =
      frobInner R (entrywisePow c V * R * entrywisePow c (-U)) := by
  have hneg : -(R * U * Rᵀ) = R * (-U) * Rᵀ := by simp [Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg, mul_transpose_entrywisePow_of_binary_stochastic hR.2 hR.1.2.2.2,
    entrywisePow_mul_of_binary_stochastic hR.2 hR.1.2.2.2]
  calc frobInner (entrywisePow c V) (R * entrywisePow c (-U) * Rᵀ)
      = frobInner (entrywisePow c V * Rᵀᵀ) (R * entrywisePow c (-U)) :=
        frobInner_mul_left _ _ _
    _ = frobInner ((entrywisePow c V)ᵀ * R) (R * entrywisePow c (-U)) := by
        rw [Matrix.transpose_transpose, ← entrywisePow_transpose, hV]
    _ = frobInner R (entrywisePow c V * (R * entrywisePow c (-U))) :=
        (frobInner_mul_right _ _ _).symm
    _ = frobInner R (entrywisePow c V * R * entrywisePow c (-U)) := by
        rw [Matrix.mul_assoc]

private theorem frobInner_off_term [Fintype X] [Fintype Y]
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y)
    (c : ℝ) (W₁ W₂ : Matrix (Y ⊕ X) (X ⊕ Y) ℝ) :
    frobInner (entrywisePow c (R * W₁)) (entrywisePow c (-(W₂ᵀ * Rᵀ))) =
      frobInner R ((entrywisePow c W₁ * R * entrywisePow c (-W₂))ᵀ) := by
  have hneg : -(W₂ᵀ * Rᵀ) = (-W₂)ᵀ * Rᵀ := by ext i j; simp [Matrix.mul_apply]
  rw [hneg, entrywisePow_mul_of_binary_stochastic hR.2 hR.1.2.2.2,
    mul_transpose_entrywisePow_of_binary_stochastic hR.2 hR.1.2.2.2,
    entrywisePow_transpose]
  calc frobInner (R * entrywisePow c W₁) ((entrywisePow c (-W₂))ᵀ * Rᵀ)
      = frobInner (R * entrywisePow c W₁ * Rᵀᵀ) (entrywisePow c (-W₂))ᵀ :=
        frobInner_mul_left _ _ _
    _ = frobInner (entrywisePow c (-W₂))ᵀ (R * (entrywisePow c W₁ * R)) := by
        rw [Matrix.transpose_transpose, Matrix.mul_assoc, frobInner_comm]
    _ = frobInner (Rᵀ * (entrywisePow c (-W₂))ᵀ) (entrywisePow c W₁ * R) :=
        frobInner_mul_right _ _ _
    _ = frobInner Rᵀ ((entrywisePow c W₁ * R) * entrywisePow c (-W₂)) :=
        (frobInner_mul_left _ _ _).symm
    _ = frobInner R ((entrywisePow c W₁ * R * entrywisePow c (-W₂))ᵀ) := by
        rw [← frobInner_transpose Rᵀ ((entrywisePow c W₁ * R) * entrywisePow c (-W₂)),
          Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Trace-trick equivalence on the binary vertex set $\mathcal{R}$: for every
$\mathbf{R} \in \mathcal{R}$ and $c > 0$,
$\|c^{\mathbf{D}(\mathbf{R})} + c^{-\mathbf{D}(\mathbf{R})}\|_1 =
  \sigma_c(\mathbf{R}) - 2(n+m)^2$. -/
theorem oneNormRelaxObj_eq_relaxObj_sub [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c)
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y) :
    oneNormRelaxObj X Y c R = relaxObj X Y c R - 2 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) := by
  let A := blockV X Y - R * blockU X Y * Rᵀ
  let B := R * blockW X Y - (blockW X Y)ᵀ * Rᵀ
  have hdiff : diffMatrix X Y R = A + B := by
    ext i j; simp only [diffMatrix_def, A, B, Matrix.sub_apply, Matrix.add_apply]; ring
  have hsum_1 : oneNormRelaxObj X Y c R =
      (∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ A i j) + (∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ (-A i j)) +
      (∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ B i j) + (∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ (-B i j)) -
      2 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) := by
    rw [oneNormRelaxObj_def, entrywiseOneNorm_def, hdiff]
    have hentry : ∀ i j, |c ^ (A i j + B i j) + c ^ (-(A i j + B i j))| =
        c ^ A i j + c ^ (-A i j) + c ^ B i j + c ^ (-B i j) - 2 := by
      intro i j
      rw [abs_of_pos (add_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hc _))]
      exact rpow_add_complement c (A i j) (B i j) (diagBlock_offBlock_sparse hR.1 i j)
    simp only [Matrix.add_apply, Matrix.neg_apply, entrywisePow_apply, hentry,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; ring
  have hA1 : ∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ A i j =
      frobInner R (entrywisePow c (blockV X Y) * R * entrywisePow c (-blockU X Y)) := by
    dsimp [A]; rw [sum_rpow_sub_eq_frobInner hc]
    exact frobInner_diag_term hR c (blockV X Y) (blockV_transpose X Y) (blockU X Y)
  have hA2 : ∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ (-A i j) =
      frobInner R (entrywisePow c (-blockV X Y) * R * entrywisePow c (blockU X Y)) := by
    have hnegA : ∀ i j, -A i j = (-blockV X Y) i j - (-(R * blockU X Y * Rᵀ)) i j := by
      intro i j; simp [A]; ring
    have hnegV : (-blockV X Y)ᵀ = -blockV X Y := by rw [Matrix.transpose_neg, blockV_transpose]
    simp_rw [hnegA]; rw [sum_rpow_sub_eq_frobInner hc]
    simpa [neg_neg] using frobInner_diag_term hR c (-blockV X Y) hnegV (-blockU X Y)
  have hB1 : ∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ B i j =
      frobInner R ((entrywisePow c (blockW X Y) * R * entrywisePow c (-blockW X Y))ᵀ) := by
    dsimp [B]; rw [sum_rpow_sub_eq_frobInner hc]
    exact frobInner_off_term hR c (blockW X Y) (blockW X Y)
  have hB2 : ∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ (-B i j) =
      frobInner R ((entrywisePow c (-blockW X Y) * R * entrywisePow c (blockW X Y))ᵀ) := by
    have hnegB : ∀ i j, -B i j = (-(R * blockW X Y)) i j - (-((blockW X Y)ᵀ * Rᵀ)) i j := by
      intro i j; simp [B]; ring
    have hcomm : ∑ i : X ⊕ Y, ∑ j : X ⊕ Y, c ^ (-B i j) =
        frobInner (entrywisePow c (-(R * blockW X Y))) (entrywisePow c ((blockW X Y)ᵀ * Rᵀ)) := by
      simp_rw [hnegB]; rw [sum_rpow_sub_eq_frobInner hc]; simp [neg_neg]
    rw [hcomm, frobInner_comm]
    have h := frobInner_off_term hR c (-blockW X Y) (-blockW X Y)
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_neg, neg_neg] at h
    rw [frobInner_comm]; exact h
  rw [hsum_1, hA1, hA2, hB1, hB2, relaxObj_def, Matrix.transpose_add,
    frobInner_add_right, frobInner_add_right, frobInner_add_right]; ring

/-- Corollary to Theorem 1: for $c \ge \left(\frac{(n+m)^2 - n - m}{2}\right)^{1/\rho}$, every
minimizer of the quadratic objective $\sigma_c$ on $\mathcal{R}$ minimizes `matrixDistortion` on
$\mathcal{R}$. -/
theorem argmin_relaxObj_vertices_subset_argmin_matrixDistortion [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hcard : 3 ≤ Fintype.card (X ⊕ Y)) (hrho : 0 < distortionGap X Y)
    {c : ℝ}
    (hc : (((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2) ^
      (1 / distortionGap X Y) ≤ c)
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y)
    (hmin : IsMinOn (relaxObj X Y c) (biMappingVertices X Y) R) :
    IsMinOn (matrixDistortion X Y) (biMappingVertices X Y) R := by
  have hN : 3 ≤ (Fintype.card (X ⊕ Y) : ℝ) := by exact_mod_cast hcard
  have hc_pos : 0 < c := by linarith [one_le_of_threshold hN hrho hc]
  refine argmin_oneNormRelaxObj_subset_argmin_matrixDistortion hcard hrho hc hR fun R' hR' ↦ ?_
  have hle : relaxObj X Y c R ≤ relaxObj X Y c R' := hmin hR'
  rw [Set.mem_ofPred_eq, oneNormRelaxObj_eq_relaxObj_sub hc_pos hR,
    oneNormRelaxObj_eq_relaxObj_sub hc_pos hR']
  linarith

end TraceTrick

section DistortionGapPositivity

variable {X : Type*} {Y : Type*}

private theorem distortionGap_pos_of_mem_diffSet [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {d₁ d₂ : ℝ}
    (hd₁ : d₁ ∈ distortionDiffSet X Y) (hd₂ : d₂ ∈ distortionDiffSet X Y)
    (hne : d₁ ≠ d₂) :
    0 < distortionGap X Y := by
  rw [distortionGap_def]
  dsimp only
  have hmem : (d₁, d₂) ∈
      (distortionDiffSet X Y ×ˢ distortionDiffSet X Y).filter fun q : ℝ × ℝ ↦ q.1 ≠ q.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd₁, hd₂⟩, hne⟩
  have hne_set : ((distortionDiffSet X Y ×ˢ distortionDiffSet X Y).filter
      fun q : ℝ × ℝ ↦ q.1 ≠ q.2).Nonempty := ⟨_, hmem⟩
  simp only [hne_set, ↓reduceDIte]
  rw [Finset.lt_min'_iff]
  intro d hd
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
  exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)

/-- For finite nonempty metric spaces $X$ and $Y$ with $|X \oplus Y| \ge 3$, the distortion gap
$\rho(X, Y)$ is strictly positive. -/
theorem distortionGap_pos_of_three_le_card [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MetricSpace X] [MetricSpace Y] (hcard : 3 ≤ Fintype.card (X ⊕ Y)) :
    0 < distortionGap X Y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h0_mem : (0 : ℝ) ∈ distortionDiffSet X Y := by
    simp only [distortionDiffSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.exists]
    exact ⟨x₀, x₀, y₀, y₀, by simp⟩
  rw [Fintype.card_sum] at hcard
  by_cases hx : 2 ≤ Fintype.card X
  · obtain ⟨x₁, x₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    have hpos : 0 < dist x₁ x₂ := dist_pos.mpr hne
    have hd_mem : dist x₁ x₂ ∈ distortionDiffSet X Y := by
      simp only [distortionDiffSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        true_and, Prod.exists]
      exact ⟨x₁, x₂, y₀, y₀, by simp [abs_of_pos hpos]⟩
    exact distortionGap_pos_of_mem_diffSet h0_mem hd_mem hpos.ne
  · have hy : 2 ≤ Fintype.card Y := by omega
    obtain ⟨y₁, y₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Y)
    have hpos : 0 < dist y₁ y₂ := dist_pos.mpr hne
    have hd_mem : dist y₁ y₂ ∈ distortionDiffSet X Y := by
      simp only [distortionDiffSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        true_and, Prod.exists]
      exact ⟨x₀, x₀, y₁, y₂, by simp [abs_of_pos hpos]⟩
    exact distortionGap_pos_of_mem_diffSet h0_mem hd_mem hpos.ne

/-- Unconditional metric-space form of the Corollary to Theorem 1:
for finite nonempty metric spaces with $|X \oplus Y| \ge 3$, every minimizer of $\sigma_c$ on
$\mathcal{R}$ above the threshold minimizes `matrixDistortion` on $\mathcal{R}$. -/
theorem argmin_relaxObj_vertices_subset_argmin_of_three_le_card [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [MetricSpace X] [MetricSpace Y]
    (hcard : 3 ≤ Fintype.card (X ⊕ Y))
    {c : ℝ}
    (hc : (((Fintype.card (X ⊕ Y) : ℝ) ^ 2 - (Fintype.card (X ⊕ Y) : ℝ)) / 2) ^
      (1 / distortionGap X Y) ≤ c)
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y)
    (hmin : IsMinOn (relaxObj X Y c) (biMappingVertices X Y) R) :
    IsMinOn (matrixDistortion X Y) (biMappingVertices X Y) R :=
  argmin_relaxObj_vertices_subset_argmin_matrixDistortion hcard
    (distortionGap_pos_of_three_le_card hcard) hc hR hmin

end DistortionGapPositivity

end Papers.arxiv_2307_13660

end
