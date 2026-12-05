module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SimplexSpline.TriangularBezier
public import Papers.arxiv_2310_18337.Monomials

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangular Blossoming Formulas for Tensor Product Bézier Surfaces

Formalizes the triangular polynomial blossoming formulas and closed-form triangular Bézier
control-point expansions from Subsection 2.2 of Krassimira Vlachkova, *Testing tensor product
Bézier surfaces for coincidence: A comprehensive solution* (`arXiv:2310.18337v1`), over an
arbitrary real vector space `E` under standard Lean axioms:

- Trinomial coefficients (`trinomialCoeff`), triangular monomial and polynomial blossoms
  (`triMonomialBlossom`, `triBlossom`), permutation symmetry, and diagonal evaluation.
- Closed-form triangular Bézier control points (`cor2ControlPoint`), identification with the
  three-block blossom (`triBlossom_eq_cor2ControlPoint`), and evaluation of the resulting
  triangular Bézier patch via `Polynomial.triBezierPatch` (`triBezierPatch_cor2ControlPoint`,
  `triBezierPatch_cor2ControlPoint_tpbMonomialCoeff`) recovering the three triangle vertices.

## Main declarations

- `Papers.arxiv_2310_18337.trinomialCoeff`, `Papers.arxiv_2310_18337.trinomialCoeff_eq_div`.
- `Papers.arxiv_2310_18337.triMonomialBlossom`,
  `Papers.arxiv_2310_18337.triMonomialBlossom_zero_zero`,
  `Papers.arxiv_2310_18337.triMonomialBlossom_perm`,
  `Papers.arxiv_2310_18337.triMonomialBlossom_diag`.
- `Papers.arxiv_2310_18337.triBlossom`, `Papers.arxiv_2310_18337.triBlossom_perm`,
  `Papers.arxiv_2310_18337.triBlossom_diag`,
  `Papers.arxiv_2310_18337.triBlossom_tpbMonomialCoeff_diag`.
- `Papers.arxiv_2310_18337.cor2ControlPoint`,
  `Papers.arxiv_2310_18337.triBlossom_eq_cor2ControlPoint`,
  `Papers.arxiv_2310_18337.triBezierPatch_cor2ControlPoint`,
  `Papers.arxiv_2310_18337.triBezierPatch_cor2ControlPoint_tpbMonomialCoeff`.

## Source correspondence

- Equation `(e31)`: `triBlossom`.
- Equation `(e32)`: `trinomialCoeff`, `triMonomialBlossom`.
- Corollary 2, equation `(e300)`: `cor2ControlPoint`,
  `triBlossom_eq_cor2ControlPoint`, `triBezierPatch_cor2ControlPoint`,
  `triBezierPatch_cor2ControlPoint_tpbMonomialCoeff`.

## Formalization Notes

- In Corollary 2 (`arXiv:2310.18337v1`, `CAGD_IGS2023templateKRASSI-ARXIV.tex` lines 638–643):
  1. Line 638 lists the index range as `\nu = 0, \dots, n`, `\mu = 0, \dots, m` instead of the
     simplex range `\nu + \mu \le n + m`.
  2. Line 640 writes `c_{ij} / \binom{n+m}{i,j}` in front of `b_{ij}^\triangle` (even though
     `(e32)` already divides by `\binom{n+m}{i,j}`) and omits `\sum_{i=0}^n \sum_{j=0}^m
     (c_{ij} / \binom{n+m}{i,j})` from the closed-form expansion in `(e300)`.
  3. Lines 640–643 print the four inner sums in reverse order (`j_\beta`, `j_\alpha`, `i_\beta`,
     `i_\alpha` outer-to-inner), whereas each bound depends on earlier variables in the order
     `i_\alpha` outer, then `i_\beta`, then `j_\alpha`, then `j_\beta` inner.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section TrinomialCoeff

/-- Trinomial coefficient `\binom{d}{i, j} = \binom{d}{i}\binom{d - i}{j}`. -/
def trinomialCoeff (d i j : ℕ) : ℕ := d.choose i * (d - i).choose j

/-- Definitional unfolding of `trinomialCoeff`. -/
lemma trinomialCoeff_def : trinomialCoeff = fun d i j ↦ d.choose i * (d - i).choose j := by rfl

/-- Evaluation formula for `trinomialCoeff`. -/
lemma trinomialCoeff_apply (d i j : ℕ) :
    trinomialCoeff d i j = d.choose i * (d - i).choose j := by rfl

/-- Positivity of `trinomialCoeff d i j` when `i + j ≤ d`. -/
lemma trinomialCoeff_pos {d i j : ℕ} (hij : i + j ≤ d) : 0 < trinomialCoeff d i j :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Factorial division formula for `trinomialCoeff d i j` when `i + j ≤ d`. -/
theorem trinomialCoeff_eq_div {d i j : ℕ} (hij : i + j ≤ d) :
    (trinomialCoeff d i j : ℝ) = (d.factorial : ℝ) /
      ((i.factorial : ℝ) * (j.factorial : ℝ) * ((d - i - j).factorial : ℝ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ d)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ d - i)
  have hnat : trinomialCoeff d i j * (i.factorial * j.factorial * (d - i - j).factorial) =
      d.factorial := by
    rw [trinomialCoeff_apply]
    calc d.choose i * (d - i).choose j * (i.factorial * j.factorial * (d - i - j).factorial)
        = d.choose i * i.factorial *
            ((d - i).choose j * j.factorial * (d - i - j).factorial) := by ring
      _ = d.factorial := by rw [h2, h1]
  have hpos : (0 : ℝ) < (i.factorial : ℝ) * (j.factorial : ℝ) * ((d - i - j).factorial : ℝ) := by
    positivity
  rw [eq_div_iff (ne_of_gt hpos)]
  exact_mod_cast hnat

end TrinomialCoeff

section CombinatorialHelpers

private lemma prod_eq_pow_of_subset {α : Type*} {S K : Finset α} {k : ℕ} {f : α → ℝ} {c : ℝ}
    (hSK : S ⊆ K) (hSc : S.card = k) (hf : ∀ x ∈ K, f x = c) : ∏ x ∈ S, f x = c ^ k := by
  rw [← hSc, ← prod_const]; exact prod_congr rfl fun x hx ↦ hf x (hSK hx)

private lemma inter_union_three_left {α : Type*} [DecidableEq α] {A₁ A₂ A₃ K₁ K₂ K₃ : Finset α}
    (h1 : A₁ ⊆ K₁) (h2 : A₂ ⊆ K₂) (h3 : A₃ ⊆ K₃)
    (hd12 : Disjoint K₁ K₂) (hd13 : Disjoint K₁ K₃) : (A₁ ∪ A₂ ∪ A₃) ∩ K₁ = A₁ := by
  ext x; simp only [mem_inter, mem_union]
  refine ⟨fun ⟨hx, hxK⟩ ↦ ?_, fun hx ↦ ⟨Or.inl (Or.inl hx), h1 hx⟩⟩
  rcases hx with (h | h) | h
  · exact h
  · exact absurd (h2 h) (disjoint_left.mp hd12 hxK)
  · exact absurd (h3 h) (disjoint_left.mp hd13 hxK)

private lemma sum_powersetCard_triSplit {α : Type*} [DecidableEq α] {U K₁ K₂ K₃ : Finset α}
    (h12 : Disjoint K₁ K₂) (h13 : Disjoint K₁ K₃) (h23 : Disjoint K₂ K₃)
    (hU : K₁ ∪ K₂ ∪ K₃ = U) (i : ℕ) (f : Finset α → ℝ) :
    ∑ A ∈ U.powersetCard i, f A =
      ∑ k₁ ∈ Icc (i - K₂.card - K₃.card) (min i K₁.card),
        ∑ k₂ ∈ Icc (i - K₁.card - K₃.card) (min (i - k₁) K₂.card),
          ∑ A₁ ∈ K₁.powersetCard k₁, ∑ A₂ ∈ K₂.powersetCard k₂,
            ∑ A₃ ∈ K₃.powersetCard (i - k₁ - k₂), f (A₁ ∪ A₂ ∪ A₃) := by
  let I₁ := Icc (i - K₂.card - K₃.card) (min i K₁.card)
  let I₂ := fun k₁ ↦ Icc (i - K₁.card - K₃.card) (min (i - k₁) K₂.card)
  let S := (I₁.sigma I₂).sigma fun kk ↦
    K₁.powersetCard kk.1 ×ˢ K₂.powersetCard kk.2 ×ˢ K₃.powersetCard (i - kk.1 - kk.2)
  have hRHS : (∑ k₁ ∈ I₁, ∑ k₂ ∈ I₂ k₁, ∑ A₁ ∈ K₁.powersetCard k₁,
      ∑ A₂ ∈ K₂.powersetCard k₂, ∑ A₃ ∈ K₃.powersetCard (i - k₁ - k₂), f (A₁ ∪ A₂ ∪ A₃)) =
      ∑ p ∈ S, f (p.2.1 ∪ p.2.2.1 ∪ p.2.2.2) := by
    dsimp only [S]; rw [sum_sigma, sum_sigma]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp only [sum_product]
  rw [hRHS]
  refine sum_bij' (fun A _ ↦ ⟨⟨(A ∩ K₁).card, (A ∩ K₂).card⟩, (A ∩ K₁, A ∩ K₂, A ∩ K₃)⟩)
    (fun p _ ↦ p.2.1 ∪ p.2.2.1 ∪ p.2.2.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rcases mem_powersetCard.mp hA with ⟨hAU, hAc⟩
    have hsplit : (A ∩ K₁) ∪ (A ∩ K₂) ∪ (A ∩ K₃) = A := by
      simp only [← inter_union_distrib_left, hU, inter_eq_left.mpr hAU]
    have hd12 : Disjoint (A ∩ K₁) (A ∩ K₂) := h12.mono inter_subset_right inter_subset_right
    have hd123 : Disjoint ((A ∩ K₁) ∪ (A ∩ K₂)) (A ∩ K₃) := disjoint_union_left.mpr
      ⟨h13.mono inter_subset_right inter_subset_right,
        h23.mono inter_subset_right inter_subset_right⟩
    have hsum : (A ∩ K₁).card + (A ∩ K₂).card + (A ∩ K₃).card = i := by
      rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd123, hsplit, hAc]
    have hle1 : (A ∩ K₁).card ≤ K₁.card := card_le_card inter_subset_right
    have hle2 : (A ∩ K₂).card ≤ K₂.card := card_le_card inter_subset_right
    have hle3 : (A ∩ K₃).card ≤ K₃.card := card_le_card inter_subset_right
    exact mem_sigma.mpr ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
      mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩,
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩, mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩,
          mem_powersetCard.mpr ⟨inter_subset_right, by dsimp only; omega⟩⟩⟩⟩
  · rintro ⟨⟨k₁, k₂⟩, ⟨A₁, A₂, A₃⟩⟩ hp
    simp only [S, I₁, I₂, mem_sigma, mem_Icc, mem_product, mem_powersetCard, le_min_iff] at hp
    rcases hp with ⟨⟨⟨_, hk1, _⟩, ⟨_, hk2, _⟩⟩, ⟨hA1K, hA1c⟩, ⟨hA2K, hA2c⟩, ⟨hA3K, hA3c⟩⟩
    refine mem_powersetCard.mpr ⟨union_subset (union_subset
      (hA1K.trans (hU ▸ subset_union_left.trans subset_union_left))
      (hA2K.trans (hU ▸ subset_union_right.trans subset_union_left)))
      (hA3K.trans (hU ▸ subset_union_right)), ?_⟩
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13.mono hA1K hA3K, h23.mono hA2K hA3K⟩),
      card_union_of_disjoint (h12.mono hA1K hA2K), hA1c, hA2c, hA3c]
    omega
  · intro A hA
    simp only [← inter_union_distrib_left, hU, inter_eq_left.mpr (mem_powersetCard.mp hA).1]
  · rintro ⟨⟨k₁, k₂⟩, ⟨A₁, A₂, A₃⟩⟩ hp
    simp only [S, mem_sigma, mem_product, mem_powersetCard] at hp
    rcases hp with ⟨_, ⟨hA1K, hA1c⟩, ⟨hA2K, hA2c⟩, ⟨hA3K, _⟩⟩
    have e1 := inter_union_three_left hA1K hA2K hA3K h12 h13
    have e2 : (A₁ ∪ A₂ ∪ A₃) ∩ K₂ = A₂ := by
      rw [union_comm A₁ A₂]; exact inter_union_three_left hA2K hA1K hA3K h12.symm h23
    have e3 : (A₁ ∪ A₂ ∪ A₃) ∩ K₃ = A₃ := by
      rw [union_comm (A₁ ∪ A₂) A₃, ← union_assoc]
      exact inter_union_three_left hA3K hA1K hA2K h13.symm h23.symm
    exact Sigma.ext (Sigma.ext (by rw [e1, hA1c]) (heq_of_eq (by rw [e2, hA2c])))
      (heq_of_eq (Prod.ext e1 (Prod.ext e2 e3)))
  · intro A hA
    congr 1
    simp only [← inter_union_distrib_left, hU, inter_eq_left.mpr (mem_powersetCard.mp hA).1]

end CombinatorialHelpers

section TriangularBlossom

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Triangular monomial blossom `b_{ij}^\triangle(u, v)` of degree `(n, m)`. -/
noncomputable def triMonomialBlossom {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (u v : Fin (n + m) → ℝ) : ℝ :=
  ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ)) *
    ∑ A ∈ (univ : Finset (Fin (n + m))).powersetCard i.1,
      ∑ B ∈ ((univ : Finset (Fin (n + m))) \ A).powersetCard j.1,
        (∏ α ∈ A, u α) * (∏ β ∈ B, v β)

/-- Definitional unfolding of `triMonomialBlossom`. -/
lemma triMonomialBlossom_def {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) :
    triMonomialBlossom i j = fun u v ↦
      ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ)) *
        ∑ A ∈ (univ : Finset (Fin (n + m))).powersetCard i.1,
          ∑ B ∈ ((univ : Finset (Fin (n + m))) \ A).powersetCard j.1,
            (∏ α ∈ A, u α) * (∏ β ∈ B, v β) := by rfl

/-- Evaluation formula for `triMonomialBlossom`. -/
lemma triMonomialBlossom_apply {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (u v : Fin (n + m) → ℝ) :
    triMonomialBlossom i j u v =
      ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ)) *
        ∑ A ∈ (univ : Finset (Fin (n + m))).powersetCard i.1,
          ∑ B ∈ ((univ : Finset (Fin (n + m))) \ A).powersetCard j.1,
            (∏ α ∈ A, u α) * (∏ β ∈ B, v β) := by rfl

/-- Constant-`1` normalization when `i = 0` and `j = 0`. -/
@[simp]
lemma triMonomialBlossom_zero_zero {n m : ℕ} (u v : Fin (n + m) → ℝ) :
    triMonomialBlossom (0 : Fin (n + 1)) (0 : Fin (m + 1)) u v = 1 := by
  simp [triMonomialBlossom_apply, trinomialCoeff_apply, powersetCard_zero]

/-- Symmetry of `triMonomialBlossom` under a simultaneous permutation of `u` and `v`. -/
theorem triMonomialBlossom_perm {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (σ : Equiv.Perm (Fin (n + m))) (u v : Fin (n + m) → ℝ) :
    triMonomialBlossom i j (u ∘ σ) (v ∘ σ) = triMonomialBlossom i j u v := by
  simp only [triMonomialBlossom_apply, Function.comp_apply]; congr 1
  refine sum_bij' (fun A _ ↦ A.map σ.toEmbedding) (fun A _ ↦ A.map σ.symm.toEmbedding)
    (fun A hA ↦ mem_powersetCard.mpr ⟨subset_univ _, by simp [(mem_powersetCard.mp hA).2]⟩)
    (fun A' hA' ↦ mem_powersetCard.mpr ⟨subset_univ _, by simp [(mem_powersetCard.mp hA').2]⟩)
    (fun _ _ ↦ by ext; simp) (fun _ _ ↦ by ext; simp) fun A _ ↦ ?_
  rw [show (univ : Finset (Fin (n + m))) \ A.map σ.toEmbedding =
      ((univ : Finset (Fin (n + m))) \ A).map σ.toEmbedding by ext; simp]
  refine sum_bij' (fun B _ ↦ B.map σ.toEmbedding) (fun B _ ↦ B.map σ.symm.toEmbedding)
    (fun B hB ↦ mem_powersetCard.mpr
      ⟨map_subset_map.mpr (mem_powersetCard.mp hB).1, by simp [(mem_powersetCard.mp hB).2]⟩)
    (fun B' hB' ↦ mem_powersetCard.mpr ⟨(map_subset_map.mpr (mem_powersetCard.mp hB').1).trans
      (by intro; simp), by simp [(mem_powersetCard.mp hB').2]⟩)
    (fun _ _ ↦ by ext; simp) (fun _ _ ↦ by ext; simp)
    fun _ _ ↦ by simp only [prod_map, Equiv.coe_toEmbedding]

/-- Diagonal property of `triMonomialBlossom`. -/
@[simp]
lemma triMonomialBlossom_diag {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) (x y : ℝ) :
    triMonomialBlossom i j (fun _ ↦ x) (fun _ ↦ y) = x ^ i.1 * y ^ j.1 := by
  have hij : i.1 + j.1 ≤ n + m := by have := i.isLt; have := j.isLt; omega
  have hpos : (trinomialCoeff (n + m) i.1 j.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (trinomialCoeff_pos hij).ne'
  rw [triMonomialBlossom_apply]
  have hterm : ∀ A ∈ (univ : Finset (Fin (n + m))).powersetCard i.1,
      ∑ B ∈ ((univ : Finset (Fin (n + m))) \ A).powersetCard j.1,
        (∏ _ ∈ A, x) * (∏ _ ∈ B, y) =
        (((n + m - i.1).choose j.1 : ℝ) * (x ^ i.1 * y ^ j.1)) := fun A hA ↦ by
    rcases mem_powersetCard.mp hA with ⟨hAU, hAc⟩
    rw [sum_congr rfl fun B hB ↦ by
      rw [prod_const, prod_const, hAc, (mem_powersetCard.mp hB).2],
      sum_const, card_powersetCard, card_sdiff_of_subset hAU, card_univ, Fintype.card_fin, hAc,
      nsmul_eq_mul]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((n + m).choose i.1 : ℝ) * (((n + m - i.1).choose j.1 : ℝ) * (x ^ i.1 * y ^ j.1)) =
      (trinomialCoeff (n + m) i.1 j.1 : ℝ) * (x ^ i.1 * y ^ j.1) by
      rw [trinomialCoeff_apply]; push_cast; ring,
    ← mul_assoc, one_div_mul_cancel hpos, one_mul]

/-- Triangular blossom `b^\triangle(u, v)` of a polynomial surface with coefficients `c`. -/
noncomputable def triBlossom {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (u v : Fin (n + m) → ℝ) : E :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (triMonomialBlossom i j u v) • c i j

/-- Definitional unfolding of `triBlossom`. -/
lemma triBlossom_def {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E) :
    triBlossom c = fun u v ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (triMonomialBlossom i j u v) • c i j := by rfl

/-- Evaluation formula for `triBlossom`. -/
lemma triBlossom_apply {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E) (u v : Fin (n + m) → ℝ) :
    triBlossom c u v =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (triMonomialBlossom i j u v) • c i j := by rfl

/-- Symmetry of `triBlossom` under a simultaneous permutation of its coordinate pairs. -/
theorem triBlossom_perm {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (σ : Equiv.Perm (Fin (n + m))) (u v : Fin (n + m) → ℝ) :
    triBlossom c (u ∘ σ) (v ∘ σ) = triBlossom c u v := by
  simp only [triBlossom_apply, triMonomialBlossom_perm]

/-- Diagonal evaluation of `triBlossom` recovers the monomial sum. -/
theorem triBlossom_diag {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E) (x y : ℝ) :
    triBlossom c (fun _ ↦ x) (fun _ ↦ y) =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (x ^ i.1 * y ^ j.1) • c i j := by
  simp only [triBlossom_apply, triMonomialBlossom_diag]

/-- Diagonal evaluation of `triBlossom` at `tpbMonomialCoeff p` recovers `evalTPB p`. -/
theorem triBlossom_tpbMonomialCoeff_diag {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → E) (x y : ℝ) :
    triBlossom (tpbMonomialCoeff p) (fun _ ↦ x) (fun _ ↦ y) = evalTPB p x y := by
  rw [triBlossom_diag, ← evalTPB_eq_sum_monomial]

end TriangularBlossom

section Corollary2

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def cor2InnerSum (d ν μ i j : ℕ) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : ℝ :=
  let lam := d - ν - μ
  ∑ iα ∈ Icc (i - μ - lam) (min i ν),
    ∑ iβ ∈ Icc (i - ν - lam) (min (i - iα) μ), let iγ := i - iα - iβ
      ∑ jα ∈ Icc (j - (μ - iβ) - (lam - iγ)) (min j (ν - iα)),
        ∑ jβ ∈ Icc (j - (ν - iα) - (lam - iγ)) (min (j - jα) (μ - iβ)), let jγ := j - jα - jβ
          (ν.choose iα : ℝ) * (μ.choose iβ : ℝ) * (lam.choose iγ : ℝ) *
            ((ν - iα).choose jα : ℝ) * ((μ - iβ).choose jβ : ℝ) * ((lam - iγ).choose jγ : ℝ) *
            a₁ ^ iα * b₁ ^ iβ * c₁ ^ iγ * a₂ ^ jα * b₂ ^ jβ * c₂ ^ jγ

/-- Closed-form triangular Bézier control point `q_{\nu\mu}` over triangle vertices
`(a₁, a₂)`, `(b₁, b₂)`, and `(c₁, c₂)`. -/
noncomputable def cor2ControlPoint {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ν μ : ℕ) : E :=
  let lam := n + m - ν - μ
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
      ∑ iα ∈ Icc (i.1 - μ - lam) (min i.1 ν),
        ∑ iβ ∈ Icc (i.1 - ν - lam) (min (i.1 - iα) μ), let iγ := i.1 - iα - iβ
          ∑ jα ∈ Icc (j.1 - (μ - iβ) - (lam - iγ)) (min j.1 (ν - iα)),
            ∑ jβ ∈ Icc (j.1 - (ν - iα) - (lam - iγ)) (min (j.1 - jα) (μ - iβ)),
              let jγ := j.1 - jα - jβ
              (ν.choose iα : ℝ) * (μ.choose iβ : ℝ) * (lam.choose iγ : ℝ) *
                ((ν - iα).choose jα : ℝ) * ((μ - iβ).choose jβ : ℝ) *
                ((lam - iγ).choose jγ : ℝ) *
                a₁ ^ iα * b₁ ^ iβ * c₁ ^ iγ * a₂ ^ jα * b₂ ^ jβ * c₂ ^ jγ) • c i j

/-- Definitional unfolding of `cor2ControlPoint`. -/
lemma cor2ControlPoint_def {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    cor2ControlPoint c a₁ a₂ b₁ b₂ c₁ c₂ = fun ν μ ↦
      let lam := n + m - ν - μ
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
          ∑ iα ∈ Icc (i.1 - μ - lam) (min i.1 ν),
            ∑ iβ ∈ Icc (i.1 - ν - lam) (min (i.1 - iα) μ), let iγ := i.1 - iα - iβ
              ∑ jα ∈ Icc (j.1 - (μ - iβ) - (lam - iγ)) (min j.1 (ν - iα)),
                ∑ jβ ∈ Icc (j.1 - (ν - iα) - (lam - iγ)) (min (j.1 - jα) (μ - iβ)),
                  let jγ := j.1 - jα - jβ
                  (ν.choose iα : ℝ) * (μ.choose iβ : ℝ) * (lam.choose iγ : ℝ) *
                    ((ν - iα).choose jα : ℝ) * ((μ - iβ).choose jβ : ℝ) *
                    ((lam - iγ).choose jγ : ℝ) *
                    a₁ ^ iα * b₁ ^ iβ * c₁ ^ iγ * a₂ ^ jα * b₂ ^ jβ * c₂ ^ jγ) • c i j := by rfl

/-- Evaluation formula for `cor2ControlPoint`. -/
lemma cor2ControlPoint_apply {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ν μ : ℕ) :
    cor2ControlPoint c a₁ a₂ b₁ b₂ c₁ c₂ ν μ =
      let lam := n + m - ν - μ
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
          ∑ iα ∈ Icc (i.1 - μ - lam) (min i.1 ν),
            ∑ iβ ∈ Icc (i.1 - ν - lam) (min (i.1 - iα) μ), let iγ := i.1 - iα - iβ
              ∑ jα ∈ Icc (j.1 - (μ - iβ) - (lam - iγ)) (min j.1 (ν - iα)),
                ∑ jβ ∈ Icc (j.1 - (ν - iα) - (lam - iγ)) (min (j.1 - jα) (μ - iβ)),
                  let jγ := j.1 - jα - jβ
                  (ν.choose iα : ℝ) * (μ.choose iβ : ℝ) * (lam.choose iγ : ℝ) *
                    ((ν - iα).choose jα : ℝ) * ((μ - iβ).choose jβ : ℝ) *
                    ((lam - iγ).choose jγ : ℝ) *
                    a₁ ^ iα * b₁ ^ iβ * c₁ ^ iγ * a₂ ^ jα * b₂ ^ jβ * c₂ ^ jγ) • c i j := by rfl

private lemma cor2ControlPoint_eq_inner {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ν μ : ℕ) :
    cor2ControlPoint c a₁ a₂ b₁ b₂ c₁ c₂ ν μ =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
          cor2InnerSum (n + m) ν μ i.1 j.1 a₁ a₂ b₁ b₂ c₁ c₂) • c i j := rfl

private lemma triMonomialBlossom_threePart {n m ν μ : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    {K₁ K₂ K₃ : Finset (Fin (n + m))} (h12 : Disjoint K₁ K₂) (h13 : Disjoint K₁ K₃)
    (h23 : Disjoint K₂ K₃) (hU : K₁ ∪ K₂ ∪ K₃ = univ) (hK1 : K₁.card = ν) (hK2 : K₂.card = μ)
    (hK3 : K₃.card = n + m - ν - μ) {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {u v : Fin (n + m) → ℝ}
    (hu1 : ∀ x ∈ K₁, u x = a₁) (hu2 : ∀ x ∈ K₂, u x = b₁) (hu3 : ∀ x ∈ K₃, u x = c₁)
    (hv1 : ∀ x ∈ K₁, v x = a₂) (hv2 : ∀ x ∈ K₂, v x = b₂) (hv3 : ∀ x ∈ K₃, v x = c₂) :
    triMonomialBlossom i j u v =
      (1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
        cor2InnerSum (n + m) ν μ i.1 j.1 a₁ a₂ b₁ b₂ c₁ c₂ := by
  rw [triMonomialBlossom_apply]; congr 1
  rw [sum_powersetCard_triSplit h12 h13 h23 hU i.1]
  simp only [hK1, hK2, hK3]; dsimp only [cor2InnerSum]
  refine sum_congr rfl fun iα _ ↦ sum_congr rfl fun iβ _ ↦ ?_
  have hinnerA : ∀ A₁ ∈ K₁.powersetCard iα, ∀ A₂ ∈ K₂.powersetCard iβ,
      ∀ A₃ ∈ K₃.powersetCard (i.1 - iα - iβ),
        ∑ B ∈ ((univ : Finset (Fin (n + m))) \ (A₁ ∪ A₂ ∪ A₃)).powersetCard j.1,
          (∏ α ∈ A₁ ∪ A₂ ∪ A₃, u α) * (∏ β ∈ B, v β) =
          ∑ jα ∈ Icc (j.1 - (μ - iβ) - (n + m - ν - μ - (i.1 - iα - iβ))) (min j.1 (ν - iα)),
            ∑ jβ ∈ Icc (j.1 - (ν - iα) - (n + m - ν - μ - (i.1 - iα - iβ)))
                (min (j.1 - jα) (μ - iβ)),
              ((ν - iα).choose jα : ℝ) * ((μ - iβ).choose jβ : ℝ) *
                ((n + m - ν - μ - (i.1 - iα - iβ)).choose (j.1 - jα - jβ) : ℝ) *
                (a₁ ^ iα * b₁ ^ iβ * c₁ ^ (i.1 - iα - iβ) *
                  (a₂ ^ jα * b₂ ^ jβ * c₂ ^ (j.1 - jα - jβ))) := by
    intro A₁ hA1 A₂ hA2 A₃ hA3
    rcases mem_powersetCard.mp hA1 with ⟨hA1K, hA1c⟩
    rcases mem_powersetCard.mp hA2 with ⟨hA2K, hA2c⟩
    rcases mem_powersetCard.mp hA3 with ⟨hA3K, hA3c⟩
    have hprodA : (∏ α ∈ A₁ ∪ A₂ ∪ A₃, u α) = a₁ ^ iα * b₁ ^ iβ * c₁ ^ (i.1 - iα - iβ) := by
      rw [prod_union (disjoint_union_left.mpr ⟨h13.mono hA1K hA3K, h23.mono hA2K hA3K⟩),
        prod_union (h12.mono hA1K hA2K), prod_eq_pow_of_subset hA1K hA1c hu1,
        prod_eq_pow_of_subset hA2K hA2c hu2, prod_eq_pow_of_subset hA3K hA3c hu3]
    have hsdiff : (univ : Finset (Fin (n + m))) \ (A₁ ∪ A₂ ∪ A₃) =
        (K₁ \ A₁) ∪ (K₂ \ A₂) ∪ (K₃ \ A₃) := by
      rw [← hU, union_sdiff_distrib, union_sdiff_distrib,
        show K₁ \ (A₁ ∪ A₂ ∪ A₃) = K₁ \ A₁ by rw [← sdiff_sdiff_left, ← sdiff_sdiff_left,
          ((h12.mono_right hA2K).mono_left sdiff_subset).sdiff_eq_left,
          ((h13.mono_right hA3K).mono_left sdiff_subset).sdiff_eq_left],
        show K₂ \ (A₁ ∪ A₂ ∪ A₃) = K₂ \ A₂ by rw [← sdiff_sdiff_left, ← sdiff_sdiff_left,
          (h12.symm.mono_right hA1K).sdiff_eq_left,
          ((h23.mono_right hA3K).mono_left sdiff_subset).sdiff_eq_left],
        show K₃ \ (A₁ ∪ A₂ ∪ A₃) = K₃ \ A₃ by rw [← sdiff_sdiff_left, ← sdiff_sdiff_left,
          (h13.symm.mono_right hA1K).sdiff_eq_left, (h23.symm.mono_right hA2K).sdiff_eq_left]]
    have hdK12 := h12.mono (sdiff_subset (s := K₁) (t := A₁)) (sdiff_subset (s := K₂) (t := A₂))
    have hdK13 := h13.mono (sdiff_subset (s := K₁) (t := A₁)) (sdiff_subset (s := K₃) (t := A₃))
    have hdK23 := h23.mono (sdiff_subset (s := K₂) (t := A₂)) (sdiff_subset (s := K₃) (t := A₃))
    have hKc1 : (K₁ \ A₁).card = ν - iα := by rw [card_sdiff_of_subset hA1K, hK1, hA1c]
    have hKc2 : (K₂ \ A₂).card = μ - iβ := by rw [card_sdiff_of_subset hA2K, hK2, hA2c]
    have hKc3 : (K₃ \ A₃).card = n + m - ν - μ - (i.1 - iα - iβ) := by
      rw [card_sdiff_of_subset hA3K, hK3, hA3c]
    rw [sum_powersetCard_triSplit hdK12 hdK13 hdK23 hsdiff.symm j.1, hKc1, hKc2, hKc3]
    refine sum_congr rfl fun jα _ ↦ sum_congr rfl fun jβ _ ↦ ?_
    rw [sum_congr rfl fun B₁ hB1 ↦ sum_congr rfl fun B₂ hB2 ↦ sum_congr rfl fun B₃ hB3 ↦ by
      rcases mem_powersetCard.mp hB1 with ⟨hB1K, hB1c⟩
      rcases mem_powersetCard.mp hB2 with ⟨hB2K, hB2c⟩
      rcases mem_powersetCard.mp hB3 with ⟨hB3K, hB3c⟩
      rw [hprodA, prod_union (disjoint_union_left.mpr ⟨hdK13.mono hB1K hB3K, hdK23.mono hB2K hB3K⟩),
        prod_union (hdK12.mono hB1K hB2K), prod_eq_pow_of_subset (hB1K.trans sdiff_subset) hB1c hv1,
        prod_eq_pow_of_subset (hB2K.trans sdiff_subset) hB2c hv2,
        prod_eq_pow_of_subset (hB3K.trans sdiff_subset) hB3c hv3]]
    simp only [sum_const, card_powersetCard, hKc1, hKc2, hKc3, nsmul_eq_mul]; ring
  rw [sum_congr rfl fun A₁ hA1 ↦ sum_congr rfl fun A₂ hA2 ↦
    sum_congr rfl fun A₃ hA3 ↦ hinnerA A₁ hA1 A₂ hA2 A₃ hA3]
  simp only [sum_const, card_powersetCard, hK1, hK2, hK3, nsmul_eq_mul, ← mul_assoc]; rw [mul_sum]
  refine sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma card_filter_Ico {d a b : ℕ} (hbd : b ≤ d) :
    ((univ : Finset (Fin d)).filter (fun idx ↦ a ≤ idx.1 ∧ idx.1 < b)).card = b - a := by
  rw [show (univ : Finset (Fin d)).filter (fun idx ↦ a ≤ idx.1 ∧ idx.1 < b) =
      (Ico a b).attach.map ⟨fun m ↦ (⟨m.1, (mem_Ico.mp m.2).2.trans_le hbd⟩ : Fin d),
        fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ by
      ext idx; simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists,
        mem_Ico]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨idx.1, ⟨h1, h2⟩, rfl⟩, by rintro ⟨m, hm, rfl⟩; exact hm⟩,
    card_map, card_attach, Nat.card_Ico]

/-- Evaluating `triBlossom c` on the three-block simplex assignment yields `cor2ControlPoint`
whenever `ν + μ ≤ n + m`. -/
theorem triBlossom_eq_cor2ControlPoint {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) {ν μ : ℕ} (hνμ : ν + μ ≤ n + m) :
    triBlossom c
      (fun idx : Fin (n + m) ↦ if idx.1 < ν then a₁ else if idx.1 < ν + μ then b₁ else c₁)
      (fun idx : Fin (n + m) ↦ if idx.1 < ν then a₂ else if idx.1 < ν + μ then b₂ else c₂) =
      cor2ControlPoint c a₁ a₂ b₁ b₂ c₁ c₂ ν μ := by
  let K₁ := (univ : Finset (Fin (n + m))).filter (fun idx ↦ idx.1 < ν)
  let K₂ := (univ : Finset (Fin (n + m))).filter (fun idx ↦ ν ≤ idx.1 ∧ idx.1 < ν + μ)
  let K₃ := (univ : Finset (Fin (n + m))).filter (fun idx ↦ ν + μ ≤ idx.1)
  have h12 : Disjoint K₁ K₂ := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h13 : Disjoint K₁ K₃ := disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
  have h23 : Disjoint K₂ K₃ := disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
  have hU : K₁ ∪ K₂ ∪ K₃ = univ := by
    ext; simp only [K₁, K₂, K₃, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hK1 : K₁.card = ν := by simpa [K₁] using card_filter_Ico (d := n + m) (a := 0) (by omega)
  have hK2 : K₂.card = μ := by simpa [K₂] using card_filter_Ico (d := n + m) (a := ν) hνμ
  have hK3 : K₃.card = n + m - ν - μ := by
    rw [show K₃ = (univ : Finset (Fin (n + m))).filter
        (fun idx ↦ ν + μ ≤ idx.1 ∧ idx.1 < n + m) by ext; simp [K₃],
      card_filter_Ico le_rfl]; omega
  have heval (p q r : ℝ) :
      (∀ x ∈ K₁, (if x.1 < ν then p else if x.1 < ν + μ then q else r) = p) ∧
      (∀ x ∈ K₂, (if x.1 < ν then p else if x.1 < ν + μ then q else r) = q) ∧
      (∀ x ∈ K₃, (if x.1 < ν then p else if x.1 < ν + μ then q else r) = r) := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
      simp only [K₁, K₂, K₃, mem_filter, mem_univ, true_and] at hx <;>
      split_ifs <;> first | rfl | omega
  rcases heval a₁ b₁ c₁ with ⟨hu1, hu2, hu3⟩; rcases heval a₂ b₂ c₂ with ⟨hv1, hv2, hv3⟩
  rw [triBlossom_apply, cor2ControlPoint_eq_inner]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [triMonomialBlossom_threePart i j h12 h13 h23 hU hK1 hK2 hK3 hu1 hu2 hu3 hv1 hv2 hv3]

private lemma sum_fin3_prod_triMonomial {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (w u v : Fin 3 → ℝ) (hw : w 0 + w 1 + w 2 = 1) :
    ∑ g : Fin (n + m) → Fin 3,
        (∏ x : Fin (n + m), w (g x)) * triMonomialBlossom i j (u ∘ g) (v ∘ g) =
      (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) ^ i.1 *
        (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ^ j.1 := by
  have hij : i.1 + j.1 ≤ n + m := by have := i.isLt; have := j.isLt; omega
  have hpos : (trinomialCoeff (n + m) i.1 j.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (trinomialCoeff_pos hij).ne'
  simp only [triMonomialBlossom_apply, Function.comp_apply, mul_sum]
  rw [sum_comm, sum_congr rfl fun A _ ↦ sum_comm]
  simp_rw [mul_left_comm _ ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ)), ← mul_sum]
  have hAB : ∀ A ∈ (univ : Finset (Fin (n + m))).powersetCard i.1,
      ∀ B ∈ ((univ : Finset (Fin (n + m))) \ A).powersetCard j.1,
        (∑ g : Fin (n + m) → Fin 3,
          (∏ x : Fin (n + m), w (g x)) * ((∏ α ∈ A, u (g α)) * (∏ β ∈ B, v (g β)))) =
        (w 0 * u 0 + w 1 * u 1 + w 2 * u 2) ^ i.1 *
          (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ^ j.1 := by
    intro A hA B hB
    rcases mem_powersetCard.mp hA with ⟨_, hAc⟩; rcases mem_powersetCard.mp hB with ⟨hBA, hBc⟩
    have hdAB : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦ (mem_sdiff.mp (hBA hxB)).2 hxA
    have hsplit (f : Fin (n + m) → ℝ) : (∏ x : Fin (n + m), f x) =
        (∏ x ∈ A, f x) * (∏ x ∈ B, f x) * (∏ x ∈ (univ \ A) \ B, f x) := by
      rw [← prod_sdiff (subset_univ A), ← prod_sdiff hBA]; ring
    have hprod_g (g : Fin (n + m) → Fin 3) :
        (∏ x : Fin (n + m), w (g x)) * ((∏ α ∈ A, u (g α)) * (∏ β ∈ B, v (g β))) =
          ∏ x : Fin (n + m),
            w (g x) * (if x ∈ A then u (g x) else if x ∈ B then v (g x) else 1) := by
      rw [prod_mul_distrib]; congr 1
      rw [hsplit (fun x ↦ if x ∈ A then u (g x) else if x ∈ B then v (g x) else 1),
        prod_congr rfl (fun x hx ↦ by simp [hx] :
          ∀ x ∈ A, (if x ∈ A then u (g x) else if x ∈ B then v (g x) else 1) = u (g x)),
        prod_congr rfl (fun x hx ↦ by simp [disjoint_right.mp hdAB hx, hx] :
          ∀ x ∈ B, (if x ∈ A then u (g x) else if x ∈ B then v (g x) else 1) = v (g x)),
        show ∏ x ∈ (univ \ A) \ B, (if x ∈ A then u (g x) else if x ∈ B then v (g x) else 1) =
          1 from prod_eq_one fun x hx ↦ by
            have hx' := mem_sdiff.mp hx; simp [(mem_sdiff.mp hx'.1).2, hx'.2], mul_one]
    simp_rw [hprod_g]
    rw [← Fintype.prod_sum fun x k ↦ w k * (if x ∈ A then u k else if x ∈ B then v k else 1),
      hsplit, prod_eq_pow_of_subset Subset.rfl hAc (c := w 0 * u 0 + w 1 * u 1 + w 2 * u 2)
        (fun x hx ↦ by rw [Fin.sum_univ_three]; simp [hx]),
      prod_eq_pow_of_subset Subset.rfl hBc (c := w 0 * v 0 + w 1 * v 1 + w 2 * v 2)
        (fun x hx ↦ by rw [Fin.sum_univ_three]; simp [disjoint_right.mp hdAB hx, hx]),
      prod_eq_one fun x hx ↦ by
        have hx' := mem_sdiff.mp hx; rw [Fin.sum_univ_three]
        simp [(mem_sdiff.mp hx'.1).2, hx'.2, hw], mul_one]
  rw [sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ hAB A hA B hB,
    sum_congr rfl fun A hA ↦ by rw [sum_const, card_powersetCard,
      card_sdiff_of_subset (mem_powersetCard.mp hA).1, card_univ, Fintype.card_fin,
      (mem_powersetCard.mp hA).2, nsmul_eq_mul],
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, show (1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
      ((n + m).choose i.1 : ℝ) * ((n + m - i.1).choose j.1 : ℝ) = 1 by
      rw [mul_assoc, show ((n + m).choose i.1 : ℝ) * ((n + m - i.1).choose j.1 : ℝ) =
        (trinomialCoeff (n + m) i.1 j.1 : ℝ) by rw [trinomialCoeff_apply]; push_cast; rfl,
        one_div_mul_cancel hpos], one_mul]

private lemma sum_fin3_prod_triMonomial_eq_bernstein {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (a₁ a₂ b₁ b₂ c₁ c₂ ξ η : ℝ) :
    ∑ g : Fin (n + m) → Fin 3,
        (∏ x : Fin (n + m), ![ξ, η, 1 - ξ - η] (g x)) *
          triMonomialBlossom i j (![a₁, b₁, c₁] ∘ g) (![a₂, b₂, c₂] ∘ g) =
      ∑ ν ∈ range (n + m + 1), ∑ μ ∈ range (n + m + 1 - ν),
        Polynomial.triBernstein (n + m) ν μ (n + m - ν - μ) ξ η *
          ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
            cor2InnerSum (n + m) ν μ i.1 j.1 a₁ a₂ b₁ b₂ c₁ c₂) := by
  let d := n + m
  let fK (g : Fin d → Fin 3) (k : Fin 3) := (univ : Finset (Fin d)).filter (fun x ↦ g x = k)
  let S := (range (d + 1)).sigma fun ν ↦ (range (d + 1 - ν)).sigma fun μ ↦
    ((univ : Finset (Fin d)).powersetCard ν).sigma fun K₁ ↦
      ((univ : Finset (Fin d)) \ K₁).powersetCard μ
  have hbij : ∑ g : Fin d → Fin 3, (∏ x : Fin d, ![ξ, η, 1 - ξ - η] (g x)) *
        triMonomialBlossom i j (![a₁, b₁, c₁] ∘ g) (![a₂, b₂, c₂] ∘ g) =
      ∑ p ∈ S, (ξ ^ p.1 * η ^ p.2.1 * (1 - ξ - η) ^ (d - p.1 - p.2.1)) *
        ((1 : ℝ) / (trinomialCoeff d i.1 j.1 : ℝ) *
          cor2InnerSum d p.1 p.2.1 i.1 j.1 a₁ a₂ b₁ b₂ c₁ c₂) := by
    refine sum_bij' (fun g _ ↦ ⟨(fK g 0).card, ⟨(fK g 1).card, ⟨fK g 0, fK g 1⟩⟩⟩)
      (fun p _ x ↦ if x ∈ p.2.2.1 then 0 else if x ∈ p.2.2.2 then 1 else 2)
      ?_ (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · intro g _
      have hd : Disjoint (fK g 0) (fK g 1) :=
        disjoint_filter.mpr fun _ _ h0 h1 ↦ by rw [h0] at h1; cases h1
      have hsumle : (fK g 0).card + (fK g 1).card ≤ d := by
        rw [← card_union_of_disjoint hd]; exact (card_le_univ _).trans_eq (Fintype.card_fin d)
      have h1lt : (fK g 0).card < d + 1 := by omega
      have h2lt : (fK g 1).card < d + 1 - (fK g 0).card := by omega
      exact mem_sigma.mpr ⟨mem_range.mpr h1lt, mem_sigma.mpr ⟨mem_range.mpr h2lt,
        mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_powersetCard.mpr
          ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ x, disjoint_right.mp hd hx⟩, rfl⟩⟩⟩⟩
    · intro g _; ext x; simp only [fK, mem_filter, mem_univ, true_and]
      rcases (by decide : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2) (g x) with h | h | h <;> simp [h]
    · rintro ⟨ν, μ, K₁, K₂⟩ hp
      simp only [S, mem_sigma, mem_powersetCard] at hp
      rcases hp with ⟨_, _, ⟨_, hK1c⟩, ⟨hK2U, hK2c⟩⟩
      have h1 : fK (fun x ↦ if x ∈ K₁ then 0 else if x ∈ K₂ then 1 else 2) 0 = K₁ := by
        ext x; simp only [fK, mem_filter, mem_univ, true_and]
        by_cases hx1 : x ∈ K₁ <;> by_cases hx2 : x ∈ K₂ <;> simp [hx1, hx2]
      have h2 : fK (fun x ↦ if x ∈ K₁ then 0 else if x ∈ K₂ then 1 else 2) 1 = K₂ := by
        ext x; simp only [fK, mem_filter, mem_univ, true_and]
        by_cases hx1 : x ∈ K₁
        · simp [hx1, show x ∉ K₂ from fun h ↦ (mem_sdiff.mp (hK2U h)).2 hx1]
        · by_cases hx2 : x ∈ K₂ <;> simp [hx1, hx2]
      exact Sigma.ext (by rw [h1, hK1c]) (heq_of_eq (Sigma.ext (by rw [h2, hK2c])
        (heq_of_eq (Sigma.ext h1 (heq_of_eq h2)))))
    · intro g _
      have hd {a b : Fin 3} (hab : a ≠ b) : Disjoint (fK g a) (fK g b) :=
        disjoint_filter.mpr fun _ _ ha hb ↦ hab (ha.symm.trans hb)
      have h12 := hd (by decide : (0 : Fin 3) ≠ 1)
      have h13 := hd (by decide : (0 : Fin 3) ≠ 2)
      have h23 := hd (by decide : (1 : Fin 3) ≠ 2)
      have hU : fK g 0 ∪ fK g 1 ∪ fK g 2 = univ := by
        ext x; simp only [fK, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact (by decide : ∀ y : Fin 3, (y = 0 ∨ y = 1) ∨ y = 2) (g x)
      have hK3c : (fK g 2).card = d - (fK g 0).card - (fK g 1).card := by
        have hcard : (fK g 0 ∪ fK g 1 ∪ fK g 2).card =
            (fK g 0).card + (fK g 1).card + (fK g 2).card := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
            card_union_of_disjoint h12]
        rw [hU, card_univ, Fintype.card_fin] at hcard; omega
      have hval (k : Fin 3) (f : Fin 3 → ℝ) : ∀ x ∈ fK g k, f (g x) = f k :=
        fun _ hx ↦ congrArg f (mem_filter.mp hx).2
      rw [show ∏ x : Fin d, ![ξ, η, 1 - ξ - η] (g x) =
          ξ ^ (fK g 0).card * η ^ (fK g 1).card *
            (1 - ξ - η) ^ (d - (fK g 0).card - (fK g 1).card) by
          rw [← hU, prod_union (disjoint_union_left.mpr ⟨h13, h23⟩), prod_union h12,
            prod_eq_pow_of_subset Subset.rfl rfl (hval 0 ![ξ, η, 1 - ξ - η]),
            prod_eq_pow_of_subset Subset.rfl rfl (hval 1 ![ξ, η, 1 - ξ - η]),
            prod_eq_pow_of_subset Subset.rfl hK3c (hval 2 ![ξ, η, 1 - ξ - η])]; rfl]
      dsimp only; congr 1
      exact triMonomialBlossom_threePart i j h12 h13 h23 hU rfl rfl hK3c
        (hval 0 ![a₁, b₁, c₁]) (hval 1 ![a₁, b₁, c₁]) (hval 2 ![a₁, b₁, c₁])
        (hval 0 ![a₂, b₂, c₂]) (hval 1 ![a₂, b₂, c₂]) (hval 2 ![a₂, b₂, c₂])
  rw [hbij]; dsimp only [S]; rw [sum_sigma]
  refine sum_congr rfl fun ν hν ↦ ?_; rw [sum_sigma]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hνle : ν ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hν); have hμlt := mem_range.mp hμ
  rw [sum_sigma]; dsimp only
  rw [sum_congr rfl fun K₁ hK1 ↦ by
      rw [sum_const, card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp hK1).1,
        card_univ, Fintype.card_fin, (mem_powersetCard.mp hK1).2, nsmul_eq_mul],
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Polynomial.triBernstein_eq_choose_mul (by omega : ν + μ ≤ d)]
  ring

private lemma sum_triBernstein_mul_cor2Inner {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (a₁ a₂ b₁ b₂ c₁ c₂ ξ η : ℝ) :
    ∑ ν ∈ range (n + m + 1), ∑ μ ∈ range (n + m + 1 - ν),
      Polynomial.triBernstein (n + m) ν μ (n + m - ν - μ) ξ η *
        ((1 : ℝ) / (trinomialCoeff (n + m) i.1 j.1 : ℝ) *
          cor2InnerSum (n + m) ν μ i.1 j.1 a₁ a₂ b₁ b₂ c₁ c₂) =
      (ξ * a₁ + η * b₁ + (1 - ξ - η) * c₁) ^ i.1 *
        (ξ * a₂ + η * b₂ + (1 - ξ - η) * c₂) ^ j.1 := by
  rw [← sum_fin3_prod_triMonomial_eq_bernstein,
    sum_fin3_prod_triMonomial i j ![ξ, η, 1 - ξ - η] ![a₁, b₁, c₁] ![a₂, b₂, c₂] (by simp)]
  simp

/-- Evaluating `Polynomial.triBezierPatch` at `cor2ControlPoint` yields the monomial polynomial
reparameterized over the triangle `(a₁, a₂)`, `(b₁, b₂)`, `(c₁, c₂)`. -/
theorem triBezierPatch_cor2ControlPoint {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a₁ a₂ b₁ b₂ c₁ c₂ ξ η : ℝ) :
    Polynomial.triBezierPatch (n + m)
        (fun idx ↦ cor2ControlPoint c a₁ a₂ b₁ b₂ c₁ c₂ idx.1 idx.2.1) ξ η =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        ((ξ * a₁ + η * b₁ + (1 - ξ - η) * c₁) ^ i.1 *
          (ξ * a₂ + η * b₂ + (1 - ξ - η) * c₂) ^ j.1) • c i j := by
  rw [Polynomial.triBezierPatch_apply]; simp_rw [cor2ControlPoint_eq_inner, smul_sum]
  conv_lhs => arg 2; ext ν; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; ext ν; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [smul_smul, ← sum_smul]; congr 1
  exact sum_triBernstein_mul_cor2Inner i j a₁ a₂ b₁ b₂ c₁ c₂ ξ η

/-- Specializing `triBezierPatch_cor2ControlPoint` to `tpbMonomialCoeff p` recovers
`evalTPB p` at the barycentric combination `ξ(a₁, a₂) + η(b₁, b₂) + (1 - ξ - η)(c₁, c₂)`. -/
theorem triBezierPatch_cor2ControlPoint_tpbMonomialCoeff {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → E) (a₁ a₂ b₁ b₂ c₁ c₂ ξ η : ℝ) :
    Polynomial.triBezierPatch (n + m)
        (fun idx ↦ cor2ControlPoint (tpbMonomialCoeff p) a₁ a₂ b₁ b₂ c₁ c₂ idx.1 idx.2.1) ξ η =
      evalTPB p (ξ * a₁ + η * b₁ + (1 - ξ - η) * c₁) (ξ * a₂ + η * b₂ + (1 - ξ - η) * c₂) := by
  rw [triBezierPatch_cor2ControlPoint, ← evalTPB_eq_sum_monomial]

/-- Vertex recovery at `(ξ, η) = (1, 0)`: recovers `evalTPB p a₁ a₂`. -/
theorem triBezierPatch_cor2ControlPoint_tpbMonomialCoeff_one_zero {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → E) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    Polynomial.triBezierPatch (n + m)
        (fun idx ↦ cor2ControlPoint (tpbMonomialCoeff p) a₁ a₂ b₁ b₂ c₁ c₂ idx.1 idx.2.1) 1 0 =
      evalTPB p a₁ a₂ := by rw [triBezierPatch_cor2ControlPoint_tpbMonomialCoeff]; norm_num

/-- Vertex recovery at `(ξ, η) = (0, 1)`: recovers `evalTPB p b₁ b₂`. -/
theorem triBezierPatch_cor2ControlPoint_tpbMonomialCoeff_zero_one {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → E) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    Polynomial.triBezierPatch (n + m)
        (fun idx ↦ cor2ControlPoint (tpbMonomialCoeff p) a₁ a₂ b₁ b₂ c₁ c₂ idx.1 idx.2.1) 0 1 =
      evalTPB p b₁ b₂ := by rw [triBezierPatch_cor2ControlPoint_tpbMonomialCoeff]; norm_num

/-- Vertex recovery at `(ξ, η) = (0, 0)`: recovers `evalTPB p c₁ c₂`. -/
theorem triBezierPatch_cor2ControlPoint_tpbMonomialCoeff_zero_zero {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → E) (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) :
    Polynomial.triBezierPatch (n + m)
        (fun idx ↦ cor2ControlPoint (tpbMonomialCoeff p) a₁ a₂ b₁ b₂ c₁ c₂ idx.1 idx.2.1) 0 0 =
      evalTPB p c₁ c₂ := by rw [triBezierPatch_cor2ControlPoint_tpbMonomialCoeff]; norm_num

end Corollary2

end Papers.arxiv_2310_18337
