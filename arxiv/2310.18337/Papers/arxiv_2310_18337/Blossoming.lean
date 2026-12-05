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

public import Papers.arxiv_2310_18337.Monomials

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Blossoming Formulas for Tensor Product Bézier Surfaces

Formalizes the rectangular (tensor product) polynomial blossoming formulas and closed-form
control-point expansions from Subsection 2.1 of Krassimira Vlachkova, *Testing tensor product
Bézier surfaces for coincidence: A comprehensive solution* (`arXiv:2310.18337v1`), over an
arbitrary real vector space `E` under standard Lean axioms:

- Rectangular monomial and polynomial blossoms (`rectMonomialBlossom`, `rectBlossom`),
  permutation symmetry, diagonal property on monomials and TPB surfaces, closed-form expansion
  (`cor1ControlPoint`), and Bernstein evaluation identities (both directly and via `gridFlip 3`).

## Main declarations

- `Papers.arxiv_2310_18337.rectMonomialBlossom`, `Papers.arxiv_2310_18337.rectBlossom`,
  `Papers.arxiv_2310_18337.cor1ControlPoint`.
- `Papers.arxiv_2310_18337.rectBlossom_perm`,
  `Papers.arxiv_2310_18337.rectBlossom_tpbMonomialCoeff_diag`,
  `Papers.arxiv_2310_18337.rectBlossom_eq_cor1ControlPoint`,
  `Papers.arxiv_2310_18337.evalTPB_cor1ControlPoint`,
  `Papers.arxiv_2310_18337.evalTPB_gridFlip_three_cor1ControlPoint`,
  `Papers.arxiv_2310_18337.evalTPB_gridFlip_three_cor1ControlPoint_tpbMonomialCoeff`.

## Source correspondence

- Equation `(e225)`: `rectMonomialBlossom`.
- Equation `(e14)`: `rectBlossom`.
- Corollary 1, equation `(e226)`: `cor1ControlPoint`,
  `rectBlossom_eq_cor1ControlPoint`, `evalTPB_cor1ControlPoint`,
  `evalTPB_gridFlip_three_cor1ControlPoint`.

## Formalization Notes

- In `(e14)` and Corollary 1 `(e226)` (lines 340, 353), placing $\nu$ copies of $a$ before
  $n - \nu$ copies of $b$ (and $\mu$ copies of $c$ before $m - \mu$ copies of $d$) yields control
  points whose Bernstein surface evaluates to $S((1-s)b + sa, (1-t)d + tc)$ rather than
  $S((1-s)a + sb, (1-t)c + td)$; applying `gridFlip 3` recovers the direct orientation.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section CombinatorialHelpers

private lemma sum_powersetCard_disjUnion {α : Type*} [DecidableEq α] {U L R : Finset α}
    (hdisj : Disjoint L R) (hU : L ∪ R = U) (i : ℕ) (f : Finset α → ℝ) :
    ∑ A ∈ U.powersetCard i, f A =
      ∑ k ∈ Finset.Icc (i + L.card - U.card) (min i L.card),
        ∑ A₁ ∈ L.powersetCard k, ∑ A₂ ∈ R.powersetCard (i - k), f (A₁ ∪ A₂) := by
  have hcardU : U.card = L.card + R.card := by rw [← hU, Finset.card_union_of_disjoint hdisj]
  let S := (Finset.Icc (i + L.card - U.card) (min i L.card)).sigma
    (fun k ↦ L.powersetCard k ×ˢ R.powersetCard (i - k))
  have hRHS : (∑ k ∈ Finset.Icc (i + L.card - U.card) (min i L.card),
      ∑ A₁ ∈ L.powersetCard k, ∑ A₂ ∈ R.powersetCard (i - k), f (A₁ ∪ A₂)) =
      ∑ p ∈ S, f (p.2.1 ∪ p.2.2) := by
    dsimp only [S]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product]
  rw [hRHS]
  refine Finset.sum_bij'
    (fun A _ ↦ ⟨(A ∩ L).card, (A ∩ L, A ∩ R)⟩)
    (fun p _ ↦ p.2.1 ∪ p.2.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAcard⟩
    have hsplit : (A ∩ L) ∪ (A ∩ R) = A := by
      rw [← Finset.inter_union_distrib_left, hU, Finset.inter_eq_left.mpr hAU]
    have hdisjA : Disjoint (A ∩ L) (A ∩ R) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (A ∩ L).card + (A ∩ R).card = i := by
      rw [← Finset.card_union_of_disjoint hdisjA, hsplit, hAcard]
    have hLle : (A ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
    have hRle : (A ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
    have hcard1 : i + L.card - U.card ≤ (A ∩ L).card := by omega
    have hcard2 : (A ∩ L).card ≤ min i L.card := by omega
    have hcard3 : (A ∩ R).card = i - (A ∩ L).card := by omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hcard1, hcard2⟩,
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard3⟩⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hk, hp2⟩
    rcases Finset.mem_product.mp hp2 with ⟨h1, h2⟩
    rcases Finset.mem_powersetCard.mp h1 with ⟨hA1L, hA1c⟩
    rcases Finset.mem_powersetCard.mp h2 with ⟨hA2R, hA2c⟩
    have hkmin : p.1 ≤ i := (Finset.mem_Icc.mp hk).2.trans (min_le_left _ _)
    have hdisj12 : Disjoint p.2.1 p.2.2 := hdisj.mono hA1L hA2R
    refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset (hA1L.trans (hU ▸ subset_union_left))
      (hA2R.trans (hU ▸ subset_union_right)), ?_⟩
    rw [Finset.card_union_of_disjoint hdisj12, hA1c, hA2c]
    omega
  · intro A hA
    have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
    rw [← Finset.inter_union_distrib_left, hU, Finset.inter_eq_left.mpr hAU]
  · intro p hp
    rcases p with ⟨k, ⟨A₁, A₂⟩⟩
    rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
    rcases Finset.mem_product.mp hp2 with ⟨h1, h2⟩
    rcases Finset.mem_powersetCard.mp h1 with ⟨hA1L, hA1c⟩
    rcases Finset.mem_powersetCard.mp h2 with ⟨hA2R, _⟩
    dsimp only at hA1L hA1c hA2R
    have hdisj2L : Disjoint A₂ L := (hdisj.mono_right hA2R).symm
    have hdisj1R : Disjoint A₁ R := hdisj.mono_left hA1L
    have hinterL : (A₁ ∪ A₂) ∩ L = A₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA1L,
        Finset.disjoint_iff_inter_eq_empty.mp hdisj2L, Finset.union_empty]
    have hinterR : (A₁ ∪ A₂) ∩ R = A₂ := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj1R,
        Finset.empty_union, Finset.inter_eq_left.mpr hA2R]
    have hk' : ((A₁ ∪ A₂) ∩ L).card = k := by rw [hinterL, hA1c]
    exact Sigma.ext hk' (heq_of_eq (Prod.ext hinterL hinterR))
  · intro A hA
    have hAU : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
    congr 1
    rw [← Finset.inter_union_distrib_left, hU, Finset.inter_eq_left.mpr hAU]

end CombinatorialHelpers

section RectangularBlossom

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Monomial blossom `b_{ij}^□(u, v)` of the monomial `u^i v^j` for degree `(n, m)`. -/
noncomputable def rectMonomialBlossom {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (u : Fin n → ℝ) (v : Fin m → ℝ) : ℝ :=
  ((1 / (n.choose i.1 : ℝ)) *
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i.1, ∏ α ∈ A, u α) *
    ((1 / (m.choose j.1 : ℝ)) *
      ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard j.1, ∏ β ∈ B, v β)

/-- Definitional unfolding of `rectMonomialBlossom`. -/
lemma rectMonomialBlossom_def {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) :
    rectMonomialBlossom i j = fun u v ↦
      ((1 / (n.choose i.1 : ℝ)) *
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i.1, ∏ α ∈ A, u α) *
        ((1 / (m.choose j.1 : ℝ)) *
          ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard j.1, ∏ β ∈ B, v β) := by
  rfl

/-- Evaluation formula for `rectMonomialBlossom`. -/
lemma rectMonomialBlossom_apply {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    rectMonomialBlossom i j u v =
      ((1 / (n.choose i.1 : ℝ)) *
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i.1, ∏ α ∈ A, u α) *
        ((1 / (m.choose j.1 : ℝ)) *
          ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard j.1, ∏ β ∈ B, v β) := by
  rfl

/-- Constant-`1` normalization when `i = 0` and `j = 0`. -/
@[simp]
lemma rectMonomialBlossom_zero_zero {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ) :
    rectMonomialBlossom (0 : Fin (n + 1)) (0 : Fin (m + 1)) u v = 1 := by
  simp [rectMonomialBlossom_apply, Finset.powersetCard_zero]

private lemma sum_powersetCard_perm {d k : ℕ} (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ) :
    ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ α ∈ A, u (σ α) =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ α ∈ A, u α := by
  refine Finset.sum_bij (fun A _ ↦ A.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨_, hcard⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hcard]⟩
  · intro A₁ _ A₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨_, hcard⟩
    refine ⟨B.map σ.symm.toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp [hcard]⟩, ?_⟩
    ext x
    simp
  · intro A _
    exact (Finset.prod_map A σ.toEmbedding u).symm

/-- Symmetry of `rectMonomialBlossom` under independent permutations of `u` and `v`. -/
lemma rectMonomialBlossom_perm {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    rectMonomialBlossom i j (u ∘ σ) (v ∘ τ) = rectMonomialBlossom i j u v := by
  simp only [rectMonomialBlossom_apply, Function.comp_apply,
    sum_powersetCard_perm σ u, sum_powersetCard_perm τ v]

/-- Diagonal property of `rectMonomialBlossom`. -/
@[simp]
lemma rectMonomialBlossom_diag {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) (x y : ℝ) :
    rectMonomialBlossom i j (fun _ ↦ x) (fun _ ↦ y) = x ^ i.1 * y ^ j.1 := by
  have hchoose : ∀ {d : ℕ} (k : Fin (d + 1)) (z : ℝ),
      (1 / (d.choose k.1 : ℝ)) *
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k.1, (∏ _ ∈ A, z) = z ^ k.1 := by
    intro d k z
    have hk : k.1 ≤ d := Nat.lt_succ_iff.mp k.isLt
    have hpos : (d.choose k.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have hsum : ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k.1, (∏ _ ∈ A, z) =
        (d.choose k.1 : ℝ) * z ^ k.1 := by
      calc ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k.1, (∏ _ ∈ A, z)
          = ∑ _ ∈ (Finset.univ : Finset (Fin d)).powersetCard k.1, z ^ k.1 := by
              refine Finset.sum_congr rfl fun A hA ↦ ?_
              rw [Finset.prod_const, (Finset.mem_powersetCard.mp hA).2]
        _ = ((d.choose k.1 : ℕ) : ℝ) * z ^ k.1 := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
    rw [hsum, ← mul_assoc, one_div_mul_cancel hpos, one_mul]
  rw [rectMonomialBlossom_apply, hchoose i x, hchoose j y]

/-- Rectangular blossom `b^□(u, v)` of a polynomial surface with monomial coefficients `c`. -/
noncomputable def rectBlossom {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (u : Fin n → ℝ) (v : Fin m → ℝ) : E :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (rectMonomialBlossom i j u v) • c i j

/-- Definitional unfolding of `rectBlossom`. -/
lemma rectBlossom_def {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E) :
    rectBlossom c = fun u v ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (rectMonomialBlossom i j u v) • c i j := by
  rfl

/-- Evaluation formula for `rectBlossom`. -/
lemma rectBlossom_apply {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    rectBlossom c u v =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (rectMonomialBlossom i j u v) • c i j := by
  rfl

/-- Symmetry of `rectBlossom` under independent permutations of its two coordinate blocks. -/
theorem rectBlossom_perm {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    rectBlossom c (u ∘ σ) (v ∘ τ) = rectBlossom c u v := by
  simp only [rectBlossom_apply, rectMonomialBlossom_perm]

/-- Diagonal evaluation of `rectBlossom` recovers the monomial sum. -/
theorem rectBlossom_diag {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E) (x y : ℝ) :
    rectBlossom c (fun _ ↦ x) (fun _ ↦ y) =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (x ^ i.1 * y ^ j.1) • c i j := by
  simp only [rectBlossom_apply, rectMonomialBlossom_diag]

/-- Diagonal evaluation of `rectBlossom` at `tpbMonomialCoeff p` recovers `evalTPB p`. -/
theorem rectBlossom_tpbMonomialCoeff_diag {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → E) (x y : ℝ) :
    rectBlossom (tpbMonomialCoeff p) (fun _ ↦ x) (fun _ ↦ y) = evalTPB p x y := by
  rw [rectBlossom_diag, ← evalTPB_eq_sum_monomial]

/-- Closed-form Bézier control points for the rectangular blossom evaluated on repeated
endpoints `(a, ..., a, b, ..., b)` and `(c₀, ..., c₀, d, ..., d)`. -/
noncomputable def cor1ControlPoint {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a b c₀ d : ℝ) (ν : Fin (n + 1)) (μ : Fin (m + 1)) : E :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    ((1 / ((n.choose i.1 : ℝ) * (m.choose j.1 : ℝ))) *
      ((∑ k ∈ Finset.Icc (i.1 + ν.1 - n) (min i.1 ν.1),
        (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k)) *
       (∑ r ∈ Finset.Icc (j.1 + μ.1 - m) (min j.1 μ.1),
        (μ.1.choose r : ℝ) * ((m - μ.1).choose (j.1 - r) : ℝ) * c₀ ^ r * d ^ (j.1 - r)))) •
      c i j

/-- Definitional unfolding of `cor1ControlPoint`. -/
lemma cor1ControlPoint_def {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E) (a b c₀ d : ℝ) :
    cor1ControlPoint c a b c₀ d = fun ν μ ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        ((1 / ((n.choose i.1 : ℝ) * (m.choose j.1 : ℝ))) *
          ((∑ k ∈ Finset.Icc (i.1 + ν.1 - n) (min i.1 ν.1),
            (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k)) *
           (∑ r ∈ Finset.Icc (j.1 + μ.1 - m) (min j.1 μ.1),
            (μ.1.choose r : ℝ) * ((m - μ.1).choose (j.1 - r) : ℝ) *
              c₀ ^ r * d ^ (j.1 - r)))) • c i j := by
  rfl

/-- Evaluation formula for `cor1ControlPoint`. -/
lemma cor1ControlPoint_apply {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a b c₀ d : ℝ) (ν : Fin (n + 1)) (μ : Fin (m + 1)) :
    cor1ControlPoint c a b c₀ d ν μ =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        ((1 / ((n.choose i.1 : ℝ) * (m.choose j.1 : ℝ))) *
          ((∑ k ∈ Finset.Icc (i.1 + ν.1 - n) (min i.1 ν.1),
            (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k)) *
           (∑ r ∈ Finset.Icc (j.1 + μ.1 - m) (min j.1 μ.1),
            (μ.1.choose r : ℝ) * ((m - μ.1).choose (j.1 - r) : ℝ) *
              c₀ ^ r * d ^ (j.1 - r)))) • c i j := by
  rfl

private lemma sum_powersetCard_twoVal {n : ℕ} (i : Fin (n + 1)) (x y : ℝ)
    {S : Finset (Fin n)} {ν : ℕ} (hS : S.card = ν) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard i.1,
        ∏ α ∈ A, (if α ∈ S then x else y) =
      ∑ k ∈ Finset.Icc (i.1 + ν - n) (min i.1 ν),
        (ν.choose k : ℝ) * ((n - ν).choose (i.1 - k) : ℝ) * x ^ k * y ^ (i.1 - k) := by
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  have hU : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
  rw [sum_powersetCard_disjUnion hdisj hU i.1 (fun A ↦ ∏ α ∈ A, if α ∈ S then x else y)]
  have hSc : Sᶜ.card = n - ν := by rw [Finset.card_compl, Fintype.card_fin, hS]
  rw [Finset.card_univ, Fintype.card_fin, hS]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i.1 := (Finset.mem_Icc.mp hk).2.trans (min_le_left _ _)
  have hprod : ∀ A₁ ∈ S.powersetCard k, ∀ A₂ ∈ Sᶜ.powersetCard (i.1 - k),
      (∏ α ∈ A₁ ∪ A₂, if α ∈ S then x else y) = x ^ k * y ^ (i.1 - k) := by
    intro A₁ hA₁ A₂ hA₂
    rcases Finset.mem_powersetCard.mp hA₁ with ⟨hA1S, hA1c⟩
    rcases Finset.mem_powersetCard.mp hA₂ with ⟨hA2Sc, hA2c⟩
    rw [Finset.prod_union (hdisj.mono hA1S hA2Sc)]
    have h1 : ∏ α ∈ A₁, (if α ∈ S then x else y) = x ^ k := by
      rw [← hA1c, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun α hα ↦ by simp [hA1S hα]
    have h2 : ∏ α ∈ A₂, (if α ∈ S then x else y) = y ^ (i.1 - k) := by
      rw [← hA2c, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun α hα ↦ by simp [Finset.mem_compl.mp (hA2Sc hα)]
    rw [h1, h2]
  calc ∑ A₁ ∈ S.powersetCard k, ∑ A₂ ∈ Sᶜ.powersetCard (i.1 - k),
        ∏ α ∈ A₁ ∪ A₂, (if α ∈ S then x else y)
      = ∑ A₁ ∈ S.powersetCard k, ∑ _ ∈ Sᶜ.powersetCard (i.1 - k), x ^ k * y ^ (i.1 - k) := by
        refine Finset.sum_congr rfl fun A₁ hA₁ ↦ Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
        exact hprod A₁ hA₁ A₂ hA₂
    _ = (ν.choose k : ℝ) * ((n - ν).choose (i.1 - k) : ℝ) * x ^ k * y ^ (i.1 - k) := by
        simp only [Finset.sum_const, Finset.card_powersetCard, hS, hSc, nsmul_eq_mul]
        ring

private lemma card_filter_lt {n : ℕ} (ν : Fin (n + 1)) :
    ((Finset.univ : Finset (Fin n)).filter (fun idx ↦ idx.1 < ν.1)).card = ν.1 := by
  have hν : ν.1 ≤ n := Nat.lt_succ_iff.mp ν.isLt
  have hset : (Finset.univ : Finset (Fin n)).filter (fun idx ↦ idx.1 < ν.1) =
      (Finset.range ν.1).attach.map
        ⟨fun m ↦ ⟨m.1, (Finset.mem_range.mp m.2).trans_le hν⟩,
          fun a b h ↦ by ext; exact congrArg Fin.val h⟩ := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro h; exact ⟨idx.1, h, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact hm
  rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Rectangular blossom evaluated at repeated endpoints equals `cor1ControlPoint`. -/
theorem rectBlossom_eq_cor1ControlPoint {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a b c₀ d : ℝ) (ν : Fin (n + 1)) (μ : Fin (m + 1)) :
    rectBlossom c (fun idx : Fin n ↦ if idx.1 < ν.1 then a else b)
      (fun idx : Fin m ↦ if idx.1 < μ.1 then c₀ else d) =
      cor1ControlPoint c a b c₀ d ν μ := by
  let S : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun idx ↦ idx.1 < ν.1)
  let T : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun idx ↦ idx.1 < μ.1)
  have hS : S.card = ν.1 := card_filter_lt ν
  have hT : T.card = μ.1 := card_filter_lt μ
  rw [rectBlossom_apply, cor1ControlPoint_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [rectMonomialBlossom_apply]
  have hu : (fun idx : Fin n ↦ if idx.1 < ν.1 then a else b) =
      fun idx : Fin n ↦ if idx ∈ S then a else b := by
    ext idx; simp [S]
  have hv : (fun idx : Fin m ↦ if idx.1 < μ.1 then c₀ else d) =
      fun idx : Fin m ↦ if idx ∈ T then c₀ else d := by
    ext idx; simp [T]
  rw [hu, hv, sum_powersetCard_twoVal i a b hS, sum_powersetCard_twoVal j c₀ d hT]
  ring

private lemma sum_bernstein_mul_twoVal {n : ℕ} (i : Fin (n + 1)) (a b s : ℝ) :
    ∑ ν : Fin (n + 1), (bernsteinPolynomial ℝ n ν).eval s *
      ((1 / (n.choose i.1 : ℝ)) *
        ∑ k ∈ Finset.Icc (i.1 + ν.1 - n) (min i.1 ν.1),
          (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k)) =
      ((1 - s) * b + s * a) ^ i.1 := by
  have hin : i.1 ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hnpos : (n.choose i.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
  have hext : ∀ ν : Fin (n + 1),
      (∑ k ∈ Finset.Icc (i.1 + ν.1 - n) (min i.1 ν.1),
        (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k)) =
      ∑ k ∈ Finset.range (i.1 + 1),
        (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k) := by
    intro ν
    refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans (min_le_left _ _)))) ?_
    intro k hk hknot
    simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hk hknot
    rcases lt_or_ge k (i.1 + ν.1 - n) with hlt | hge
    · have hlt2 : n - ν.1 < i.1 - k := by omega
      simp [Nat.choose_eq_zero_of_lt hlt2]
    · have hlt2 : ν.1 < k := by have := hknot hge; omega
      simp [Nat.choose_eq_zero_of_lt hlt2]
  simp_rw [hext, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range (i.1 + 1),
      ∑ ν : Fin (n + 1), (bernsteinPolynomial ℝ n ν).eval s *
        ((1 / (n.choose i.1 : ℝ)) *
          ((ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k))) =
        (i.1.choose k : ℝ) * (s * a) ^ k * ((1 - s) * b) ^ (i.1 - k) := by
    intro k hk
    have hki : k ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Fin.sum_univ_eq_sum_range (fun ν : ℕ ↦ (bernsteinPolynomial ℝ n ν).eval s *
      ((1 / (n.choose i.1 : ℝ)) *
        ((ν.choose k : ℝ) * ((n - ν).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k))))]
    rw [← Finset.sum_subset (s₁ := Finset.Icc k (n - (i.1 - k)))
      (fun ν hν ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hν; omega))
      fun ν hν hnot ↦ by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hν hnot
        rcases lt_or_ge ν k with hlt | hge
        · simp [Nat.choose_eq_zero_of_lt hlt]
        · have hlt2 : n - ν < i.1 - k := by have := hnot hge; omega
          simp [Nat.choose_eq_zero_of_lt hlt2]]
    have hinner : ∀ ν ∈ Finset.Icc k (n - (i.1 - k)),
        (bernsteinPolynomial ℝ n ν).eval s *
          ((1 / (n.choose i.1 : ℝ)) *
            ((ν.choose k : ℝ) * ((n - ν).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k))) =
          ((i.1.choose k : ℝ) * (s * a) ^ k * ((1 - s) * b) ^ (i.1 - k)) *
            (((n - i.1).choose (ν - k) : ℝ) * s ^ (ν - k) * (1 - s) ^ (n - i.1 - (ν - k))) := by
      intro ν hν
      rcases Finset.mem_Icc.mp hν with ⟨hkν, hνub⟩
      have hνn : ν ≤ n := by omega
      have h1 : n.choose ν * ν.choose k = n.choose k * (n - k).choose (ν - k) :=
        Nat.choose_mul hkν
      have h2 : (n - k).choose (n - ν) * (n - ν).choose (i.1 - k) =
          (n - k).choose (i.1 - k) * ((n - k) - (i.1 - k)).choose ((n - ν) - (i.1 - k)) :=
        Nat.choose_mul (by omega)
      have hsym1 : (n - k).choose (n - ν) = (n - k).choose (ν - k) := by
        simpa [show n - k - (ν - k) = n - ν by omega] using
          Nat.choose_symm (by omega : ν - k ≤ n - k)
      have hsym2 : (n - i.1).choose (n - i.1 - (ν - k)) = (n - i.1).choose (ν - k) :=
        Nat.choose_symm (by omega : ν - k ≤ n - i.1)
      have h2' : (n - k).choose (ν - k) * (n - ν).choose (i.1 - k) =
          (n - k).choose (i.1 - k) * (n - i.1).choose (ν - k) := by
        rw [← hsym1, h2, show n - k - (i.1 - k) = n - i.1 by omega,
          show n - ν - (i.1 - k) = n - i.1 - (ν - k) by omega, hsym2]
      have h3 : n.choose i.1 * i.1.choose k = n.choose k * (n - k).choose (i.1 - k) :=
        Nat.choose_mul hki
      have hcombNat : n.choose ν * ν.choose k * (n - ν).choose (i.1 - k) =
          n.choose i.1 * i.1.choose k * (n - i.1).choose (ν - k) := by
        calc n.choose ν * ν.choose k * (n - ν).choose (i.1 - k)
            = n.choose k * ((n - k).choose (ν - k) * (n - ν).choose (i.1 - k)) := by
                rw [h1, mul_assoc]
          _ = (n.choose k * (n - k).choose (i.1 - k)) * (n - i.1).choose (ν - k) := by
                rw [h2', mul_assoc]
          _ = n.choose i.1 * i.1.choose k * (n - i.1).choose (ν - k) := by rw [← h3]
      have hcomb : (n.choose ν : ℝ) * (ν.choose k : ℝ) * ((n - ν).choose (i.1 - k) : ℝ) =
          (n.choose i.1 : ℝ) * (i.1.choose k : ℝ) * ((n - i.1).choose (ν - k) : ℝ) := by
        exact_mod_cast hcombNat
      simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
      have hs : s ^ ν = s ^ k * s ^ (ν - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkν]
      have h1s : (1 - s) ^ (n - ν) = (1 - s) ^ (i.1 - k) * (1 - s) ^ (n - i.1 - (ν - k)) := by
        rw [← pow_add, show i.1 - k + (n - i.1 - (ν - k)) = n - ν by omega]
      calc ((n.choose ν : ℝ) * s ^ ν * (1 - s) ^ (n - ν)) *
            ((1 / (n.choose i.1 : ℝ)) *
              ((ν.choose k : ℝ) * ((n - ν).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k)))
          = (1 / (n.choose i.1 : ℝ)) *
              ((n.choose ν : ℝ) * (ν.choose k : ℝ) * ((n - ν).choose (i.1 - k) : ℝ)) *
              s ^ ν * (1 - s) ^ (n - ν) * a ^ k * b ^ (i.1 - k) := by ring
        _ = ((1 / (n.choose i.1 : ℝ)) * (n.choose i.1 : ℝ)) *
              ((i.1.choose k : ℝ) * ((n - i.1).choose (ν - k) : ℝ)) *
              s ^ ν * (1 - s) ^ (n - ν) * a ^ k * b ^ (i.1 - k) := by rw [hcomb]; ring
        _ = ((i.1.choose k : ℝ) * (s * a) ^ k * ((1 - s) * b) ^ (i.1 - k)) *
              (((n - i.1).choose (ν - k) : ℝ) * s ^ (ν - k) *
                (1 - s) ^ (n - i.1 - (ν - k))) := by
            rw [one_div_mul_cancel hnpos, one_mul, hs, h1s, mul_pow, mul_pow]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hsum1 : ∑ ν ∈ Finset.Icc k (n - (i.1 - k)),
        ((n - i.1).choose (ν - k) : ℝ) * s ^ (ν - k) * (1 - s) ^ (n - i.1 - (ν - k)) =
        (s + (1 - s)) ^ (n - i.1) := by
      rw [add_pow]
      refine Finset.sum_bij (fun ν _ ↦ ν - k)
        (fun ν hν ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hν; omega))
        (fun ν₁ hν₁ ν₂ hν₂ heq ↦ by
          have := Finset.mem_Icc.mp hν₁; have := Finset.mem_Icc.mp hν₂; omega)
        (fun r hr ↦ ⟨k + r, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
          by have := Finset.mem_range.mp hr; omega⟩, Nat.add_sub_cancel_left _ _⟩)
        (fun ν _ ↦ by ring)
    rw [hsum1, add_sub_cancel, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm]
  calc ∑ k ∈ Finset.range (i.1 + 1),
        (i.1.choose k : ℝ) * (s * a) ^ k * ((1 - s) * b) ^ (i.1 - k)
      = ∑ k ∈ Finset.range (i.1 + 1),
          (s * a) ^ k * ((1 - s) * b) ^ (i.1 - k) * (i.1.choose k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (s * a + (1 - s) * b) ^ i.1 := (add_pow (s * a) ((1 - s) * b) i.1).symm
    _ = ((1 - s) * b + s * a) ^ i.1 := by rw [add_comm]

/-- Evaluating `evalTPB` at `cor1ControlPoint c a b c₀ d` yields the affine reparameterization
with `(1 - s) * b + s * a` and `(1 - t) * d + t * c₀`. -/
theorem evalTPB_cor1ControlPoint {n m : ℕ} (c : Fin (n + 1) → Fin (m + 1) → E)
    (a b c₀ d s t : ℝ) :
    evalTPB (cor1ControlPoint c a b c₀ d) s t =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (((1 - s) * b + s * a) ^ i.1 * ((1 - t) * d + t * c₀) ^ j.1) • c i j := by
  rw [evalTPB_eq_bernsteinPolynomial]
  simp_rw [cor1ControlPoint_apply, Finset.smul_sum]
  conv_lhs =>
    arg 2; ext ν
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs =>
    arg 2; ext ν
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  have hfactor : ∀ ν : Fin (n + 1), ∀ μ : Fin (m + 1),
      (bernsteinPolynomial ℝ n ν).eval s * (bernsteinPolynomial ℝ m μ).eval t *
        ((1 / ((n.choose i.1 : ℝ) * (m.choose j.1 : ℝ))) *
          ((∑ k ∈ Finset.Icc (i.1 + ν.1 - n) (min i.1 ν.1),
            (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k)) *
           (∑ r ∈ Finset.Icc (j.1 + μ.1 - m) (min j.1 μ.1),
            (μ.1.choose r : ℝ) * ((m - μ.1).choose (j.1 - r) : ℝ) *
              c₀ ^ r * d ^ (j.1 - r)))) =
        ((bernsteinPolynomial ℝ n ν).eval s *
          ((1 / (n.choose i.1 : ℝ)) *
            ∑ k ∈ Finset.Icc (i.1 + ν.1 - n) (min i.1 ν.1),
              (ν.1.choose k : ℝ) * ((n - ν.1).choose (i.1 - k) : ℝ) * a ^ k * b ^ (i.1 - k))) *
        ((bernsteinPolynomial ℝ m μ).eval t *
          ((1 / (m.choose j.1 : ℝ)) *
            ∑ r ∈ Finset.Icc (j.1 + μ.1 - m) (min j.1 μ.1),
              (μ.1.choose r : ℝ) * ((m - μ.1).choose (j.1 - r) : ℝ) *
                c₀ ^ r * d ^ (j.1 - r))) := by
    intro ν μ; ring
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_bernstein_mul_twoVal i a b s, sum_bernstein_mul_twoVal j c₀ d t]

/-- Evaluating `gridFlip 3` of `cor1ControlPoint c a b c₀ d` recovers the direct orientation
`((1 - s) * a + s * b, (1 - t) * c₀ + t * d)`. -/
theorem evalTPB_gridFlip_three_cor1ControlPoint {n m : ℕ}
    (c : Fin (n + 1) → Fin (m + 1) → E) (a b c₀ d s t : ℝ) :
    evalTPB (gridFlip 3 (cor1ControlPoint c a b c₀ d)) s t =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (((1 - s) * a + s * b) ^ i.1 * ((1 - t) * c₀ + t * d) ^ j.1) • c i j := by
  rw [evalTPB_gridFlip]
  dsimp only
  rw [evalTPB_cor1ControlPoint]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-- Specializing `evalTPB_gridFlip_three_cor1ControlPoint` to `tpbMonomialCoeff p` yields
`evalTPB p ((1 - s) * a + s * b) ((1 - t) * c₀ + t * d)`. -/
theorem evalTPB_gridFlip_three_cor1ControlPoint_tpbMonomialCoeff {n m : ℕ}
    (p : Fin (n + 1) → Fin (m + 1) → E) (a b c₀ d s t : ℝ) :
    evalTPB (gridFlip 3 (cor1ControlPoint (tpbMonomialCoeff p) a b c₀ d)) s t =
      evalTPB p ((1 - s) * a + s * b) ((1 - t) * c₀ + t * d) := by
  rw [evalTPB_gridFlip_three_cor1ControlPoint, ← evalTPB_eq_sum_monomial]

end RectangularBlossom

end Papers.arxiv_2310_18337
