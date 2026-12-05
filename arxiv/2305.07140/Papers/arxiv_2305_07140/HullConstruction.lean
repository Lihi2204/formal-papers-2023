module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Linear Codes with
   Prescribed Hull Dimension and Minimum Distance", arXiv:2305.07140,
   https://arxiv.org/abs/2305.07140v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Ghurumuruhan Ganesan,
  "Linear Codes with Prescribed Hull Dimension and Minimum Distance",
  arXiv:2305.07140 (v1), https://arxiv.org/abs/2305.07140v1.
Original paper copyright (c) 2023 Ghurumuruhan Ganesan, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_07140/README.md.
-/

public import Papers.arxiv_2305_07140.Defs
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.ZMod.Basic
import TauCeti.InformationTheory.Coding.Reindex
import TauCeti.InformationTheory.Hamming
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned

/-!
# Block-Matrix Hull Constructions over Finite Fields (`arXiv:2305.07140v1`)

This module formalizes Step 2 of Theorem 1 (`\label{thm_main}`, lines 395–423) from Section 2 of
Ghurumuruhan Ganesan, *"Linear Codes with Prescribed Hull Dimension
and Minimum Distance"* (`arXiv:2305.07140v1`), using canonical `Matrix.fromCols`,
`TauCeti.reindex`, `TauCeti.LinearCode`, `Module.finrank`, `Submodule.hullDim`, and
`Set.hammingMinDist`:

1. **Case (i): Even $q$ (lines 395–410)**: for primitive $\beta \in \mathbb{F}_q^\times$,
   $\beta^2$ generates $\mathbb{F}_q^\times$ (`exists_primitiveRoot_sq_of_even_card`), giving
   weights $\alpha_i$ with $\alpha_i^2 + g_i \cdot g_i^T = 0 \iff i < t$ and $[m + k, k]_q$-code
   $G_1 = [\mathrm{diag}(\alpha) \mid B]$ (`evenHullGeneratorMatrix`).
2. **Case (ii): $q \equiv 1 \pmod 4$ (lines 412–416)**: $1 + a^2 = 0$ has a nonzero root $a$,
   and $G_2 = [\Delta \mid B \mid a B]$ (`modFourOneHullGeneratorMatrix`) satisfies
   $G_2 G_2^T = \Delta^2$ (`modFourOneHullGeneratorMatrix_mul_transpose`), giving a
   $[2m + k, k]_q$-code of hull dimension $t$ and minimum distance at least $2d$.
3. **Case (iii): $q \equiv 3 \pmod 4$ (lines 418–422)**: $1 + a^2 + b^2 = 0$ has nonzero roots
   $a, b$, and $G_3 = [\Delta \mid B \mid a B \mid b B]$ (`modFourThreeHullGeneratorMatrix`)
   satisfies $G_3 G_3^T = \Delta^2$ (`modFourThreeHullGeneratorMatrix_mul_transpose`), giving a
   $[3m + k, k]_q$-code of hull dimension $t$ and minimum distance at least $3d$.

## Main declarations

* Helpers: `row_fromCols_dotProduct`, `row_submatrix_id_dotProduct`, `row_smul_dotProduct`,
  `row_diagonal_dotProduct`, `linearIndependent_row_submatrix_id`,
  `vecMul_ne_zero_of_linearIndependent_row`, `generatedBy_submatrix_id_eq_reindex`,
  `vecMul_submatrix_id`, `le_hammingMinDist_generatedBy_of_mul_hammingNorm_le`.
* Case (i): `exists_primitiveRoot_sq_of_even_card`, `sq_bijective_of_even_card`,
  `exists_diagonal_weights_of_even`, `evenHullGeneratorMatrix`,
  `evenHullGeneratorMatrix_mul_transpose`, `exists_code_hullDim_minDist_of_basis_even`.
* Case (ii): `exists_sq_eq_neg_one_of_mod_four_eq_one`, `hullIndicatorDiag`,
  `modFourOneHullGeneratorMatrix`, `modFourOneHullGeneratorMatrix_mul_transpose`,
  `exists_code_hullDim_minDist_of_basis_mod_four_eq_one`,
  `erratum_line412_galoisField_three_two`.
* Case (iii): `sq_ne_neg_one_of_mod_four_eq_three`,
  `exists_add_sq_eq_neg_one_of_mod_four_eq_three`, `modFourThreeHullGeneratorMatrix`,
  `modFourThreeHullGeneratorMatrix_mul_transpose`,
  `exists_code_hullDim_minDist_of_basis_mod_four_eq_three`.

## Source correspondence (`main.tex`, `arXiv:2305.07140v1`)

* Lines 395–410 (`\label{g_deff}`, Theorem 1(i)): `exists_primitiveRoot_sq_of_even_card`,
  `evenHullGeneratorMatrix`, `evenHullGeneratorMatrix_mul_transpose`,
  `exists_code_hullDim_minDist_of_basis_even`.
* Lines 412–416 (`\label{g_deff2}`, Theorem 1(ii)): `exists_sq_eq_neg_one_of_mod_four_eq_one`,
  `modFourOneHullGeneratorMatrix`, `modFourOneHullGeneratorMatrix_mul_transpose`,
  `exists_code_hullDim_minDist_of_basis_mod_four_eq_one`.
* Lines 418–422 (`\label{g_deff3}`, Theorem 1(iii)):
  `exists_add_sq_eq_neg_one_of_mod_four_eq_three`, `modFourThreeHullGeneratorMatrix`,
  `modFourThreeHullGeneratorMatrix_mul_transpose`,
  `exists_code_hullDim_minDist_of_basis_mod_four_eq_three`.

## Formalization Notes

* Line 412: the paper claims $q = p^r \equiv 1 \pmod 4$ implies $p \equiv 1 \pmod 4$ and finds
  $a \in \mathbb{F}_p$ with $a^2 \equiv -1 \pmod p$. For $q = 9$ (`GaloisField 3 2`), $p = 3
  \not\equiv 1 \pmod 4$ and $-1$ is not a square in $\mathbb{F}_3$, yet $-1$ is a square in
  $\mathbb{F}_9$ (`erratum_line412_galoisField_three_two`,
  `exists_sq_eq_neg_one_of_mod_four_eq_one`), preserving Theorem 1(ii) and (`\ref{g_deff2}`).
-/

public section

noncomputable section

open Finset Function Matrix Module Set
open scoped Matrix

namespace Papers.arxiv_2305_07140

/-! ### Canonical `Matrix.fromCols`, `submatrix`, and `Set.hammingMinDist` helpers -/

section BlockHelpers

/-- The dot product of rows `i` and `j` of `Matrix.fromCols A B` is the sum of their dot products
in `A` and in `B`. -/
theorem row_fromCols_dotProduct {R κ ι₁ ι₂ : Type*} [Mul R] [AddCommMonoid R]
    [Fintype ι₁] [Fintype ι₂] (A : Matrix κ ι₁ R) (B : Matrix κ ι₂ R) (i j : κ) :
    (Matrix.fromCols A B).row i ⬝ᵥ (Matrix.fromCols A B).row j =
      A.row i ⬝ᵥ A.row j + B.row i ⬝ᵥ B.row j := by
  simp only [dotProduct, Matrix.row_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]

/-- Reindexing columns along an equivalence preserves row dot products. -/
theorem row_submatrix_id_dotProduct {R κ ι ι' : Type*} [Mul R] [AddCommMonoid R]
    [Fintype ι] [Fintype ι'] (M : Matrix κ ι' R) (e : ι ≃ ι') (i j : κ) :
    (M.submatrix id e).row i ⬝ᵥ (M.submatrix id e).row j = M.row i ⬝ᵥ M.row j := by
  simp only [dotProduct, Matrix.row_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp fun x ↦ M i x * M j x

/-- Scaling a matrix by `c` in a commutative semiring scales its row dot products by `c ^ 2`. -/
theorem row_smul_dotProduct {R κ ι : Type*} [CommSemiring R] [Fintype ι]
    (c : R) (A : Matrix κ ι R) (i j : κ) :
    (c • A).row i ⬝ᵥ (c • A).row j = c ^ 2 * (A.row i ⬝ᵥ A.row j) := by
  change (c • A.row i) ⬝ᵥ (c • A.row j) = c ^ 2 * (A.row i ⬝ᵥ A.row j)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

/-- The dot product of rows `i` and `j` of `Matrix.diagonal α` is `α i ^ 2` when `i = j` and `0`
otherwise. -/
theorem row_diagonal_dotProduct {R κ : Type*} [Semiring R] [Fintype κ] [DecidableEq κ]
    (α : κ → R) (i j : κ) :
    (Matrix.diagonal α).row i ⬝ᵥ (Matrix.diagonal α).row j =
      if i = j then α i ^ 2 else 0 := by
  simp only [dotProduct, Matrix.row_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp [sq]
    · simp [hij, Ne.symm hij]
  · intro x _ hxi; simp [hxi.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Reindexing columns along an equivalence preserves linear independence of rows. -/
theorem linearIndependent_row_submatrix_id {R κ ι ι' : Type*} [Semiring R]
    {M : Matrix κ ι' R} (hM : LinearIndependent R M.row) (e : ι ≃ ι') :
    LinearIndependent R (M.submatrix id e).row := by
  refine LinearIndependent.of_comp (LinearMap.funLeft R R e.symm) ?_
  convert hM using 1
  ext i j; simp

/-- If the rows of `B` are linearly independent and `x ≠ 0`, then `x ᵥ* B ≠ 0`. -/
theorem vecMul_ne_zero_of_linearIndependent_row {R κ ι : Type*} [Ring R] [Fintype κ]
    {B : Matrix κ ι R} (hli : LinearIndependent R B.row) {x : κ → R} (hx : x ≠ 0) :
    x ᵥ* B ≠ 0 := by
  intro hzero
  rw [vecMul_eq_sum] at hzero
  exact hx (funext (Fintype.linearIndependent_iff.mp hli x hzero))

/-- Reindexing columns of `M` along `e` transports `M.generatedBy` via `TauCeti.reindex`. -/
theorem generatedBy_submatrix_id_eq_reindex {F κ ι ι' : Type*} [Field F] [Fintype κ]
    (M : Matrix κ ι' F) (e : ι ≃ ι') :
    (M.submatrix id e).generatedBy = TauCeti.reindex M.generatedBy e := by
  rw [TauCeti.reindex_def, Matrix.generatedBy_submatrix_equiv]

/-- Reindexing columns along a function `e` commutes with `x ᵥ* _`. -/
theorem vecMul_submatrix_id {R κ ι ι' : Type*} [NonUnitalNonAssocSemiring R] [Fintype κ]
    (M : Matrix κ ι' R) (x : κ → R) (e : ι → ι') :
    x ᵥ* M.submatrix id e = (x ᵥ* M) ∘ e :=
  submatrix_vecMul_equiv M x (Equiv.refl κ) e

/-- Scaling a vector by a nonzero scalar preserves its Hamming weight. -/
private lemma hammingNorm_smul_of_ne_zero {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {c : F} (hc : c ≠ 0) (v : ι → F) :
    hammingNorm (c • v) = hammingNorm v := by
  simp only [hammingNorm, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]

/-- Minimum-distance transfer from `B` to `G` under `r * hammingNorm (x ᵥ* B) ≤ hammingNorm
(x ᵥ* G)` (requiring `hk : 1 ≤ k`). -/
theorem le_hammingMinDist_generatedBy_of_mul_hammingNorm_le {F ι ι' : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [Fintype ι'] {k d r : ℕ} (hk : 1 ≤ k)
    {B : Matrix (Fin k) ι F} {G : Matrix (Fin k) ι' F} (hli : LinearIndependent F B.row)
    (hdist : d ≤ (B.generatedBy : Set (ι → F)).hammingMinDist)
    (hweight : ∀ x : Fin k → F, r * hammingNorm (x ᵥ* B) ≤ hammingNorm (x ᵥ* G)) :
    r * d ≤ (G.generatedBy : Set (ι' → F)).hammingMinDist := by
  rcases Nat.eq_zero_or_pos (r * d) with hrd | hrd
  · rw [hrd]; exact Nat.zero_le _
  · have hdimB : 1 ≤ Module.finrank F B.generatedBy := by
      rw [finrank_generatedBy_of_linearIndependent hli]; exact hk
    have hnormB := (le_hammingMinDist_iff_hammingNorm hdimB).mp hdist
    have hne_bot : G.generatedBy ≠ ⊥ := by
      let x₀ : Fin k → F := fun _ ↦ 1
      have hx₀ : x₀ ≠ 0 := fun hzero ↦ one_ne_zero (congrFun hzero ⟨0, hk⟩)
      have hwG : 1 ≤ hammingNorm (x₀ ᵥ* G) := hrd.trans_le ((Nat.mul_le_mul_left r
        (hnormB _ (Matrix.mem_generatedBy_iff.mpr ⟨x₀, rfl⟩)
          (vecMul_ne_zero_of_linearIndependent_row hli hx₀))).trans (hweight x₀))
      intro hbot
      have hxG0 : x₀ ᵥ* G = 0 := by
        rw [← Submodule.mem_bot F, ← hbot]; exact Matrix.mem_generatedBy_iff.mpr ⟨x₀, rfl⟩
      rw [hxG0, hammingNorm_zero] at hwG; omega
    have hdimG : 1 ≤ Module.finrank F G.generatedBy :=
      Nat.pos_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hne_bot)
    refine (le_hammingMinDist_iff_hammingNorm hdimG).mpr fun c hc hc0 ↦ ?_
    obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    have hx0 : x ≠ 0 := fun hzero ↦ hc0 (by subst hzero; exact zero_vecMul _)
    exact (Nat.mul_le_mul_left r (hnormB _ (Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩)
      (vecMul_ne_zero_of_linearIndependent_row hli hx0))).trans (hweight x)

end BlockHelpers

/-! ### Part 1: Block-Matrix Construction $G_1$ for even $q$ -/

section EvenCase

variable {F : Type*} [Field F]

/-- Over a finite field `F` of even cardinality, the ring characteristic is `2`. -/
theorem ringChar_eq_two_of_even_card [Fintype F] (heven : Even (Fintype.card F)) :
    ringChar F = 2 := by
  obtain ⟨n, hprime, hn⟩ := FiniteField.card F (ringChar F)
  have hdvd : 2 ∣ ringChar F :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two (hn ▸ even_iff_two_dvd.mp heven)
  rcases (Nat.dvd_prime hprime).mp hdvd with h21 | h2p
  · omega
  · exact h2p.symm

/-- Over a finite field `F` of even cardinality, `F` has characteristic `2`. -/
theorem charP_two_of_even_card [Fintype F] (heven : Even (Fintype.card F)) : CharP F 2 :=
  ringChar.eq_iff.mp (ringChar_eq_two_of_even_card heven)

/-- In a finite field `F` of even cardinality, every element satisfies `x + x = 0`. -/
theorem add_self_eq_zero_of_even_card [Fintype F] (heven : Even (Fintype.card F)) (x : F) :
    x + x = 0 := by
  have : CharP F 2 := charP_two_of_even_card heven
  exact CharTwo.add_self_eq_zero x

/-- In a finite field `F` of even cardinality, the squaring map `a ↦ a ^ 2` is injective. -/
theorem sq_injective_of_even_card [Fintype F] (heven : Even (Fintype.card F)) :
    Function.Injective (fun a : F ↦ a ^ 2) := by
  have : CharP F 2 := charP_two_of_even_card heven
  intro a b (hab : a ^ 2 = b ^ 2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab with rfl | hneg
  · rfl
  · rw [hneg, CharTwo.neg_eq]

/-- Over a finite field `F` of even cardinality, if `β : Fˣ` generates `Fˣ`, then `β ^ 2` also
generates `Fˣ`. -/
theorem zpowers_sq_eq_top_of_even_card [Fintype F] (heven : Even (Fintype.card F))
    {β : Fˣ} (hβ : Subgroup.zpowers β = ⊤) :
    Subgroup.zpowers (β ^ 2) = ⊤ := by
  classical
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hord : orderOf β = Fintype.card F - 1 := by
    rw [← Nat.card_zpowers, hβ, Subgroup.card_top, Nat.card_eq_fintype_card, hcard_units]
  have hcop : (orderOf β).Coprime 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff, hord]
    rcases even_iff_two_dvd.mp heven with ⟨k, hk⟩; omega
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hcop.orderOf_pow, hord, Nat.card_eq_fintype_card, hcard_units]

/-- Existence of a primitive element `β : Fˣ` whose square `β ^ 2` also generates `Fˣ` in an
even-cardinality finite field. -/
theorem exists_primitiveRoot_sq_of_even_card [Fintype F] (heven : Even (Fintype.card F)) :
    ∃ β : Fˣ, Subgroup.zpowers β = ⊤ ∧ Subgroup.zpowers (β ^ 2) = ⊤ := by
  obtain ⟨β, hβ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hz : Subgroup.zpowers β = ⊤ := by rw [eq_top_iff]; intro x _; exact hβ x
  exact ⟨β, hz, zpowers_sq_eq_top_of_even_card heven hz⟩

/-- In a finite field `F` of even cardinality, every element is a square. -/
theorem sq_surjective_of_even_card [Fintype F] (heven : Even (Fintype.card F)) :
    Function.Surjective (fun a : F ↦ a ^ 2) := by
  classical
  obtain ⟨β, -, hz2⟩ := exists_primitiveRoot_sq_of_even_card heven
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · have hu : Units.mk0 x hx ∈ Subgroup.zpowers (β ^ 2) := hz2.symm ▸ Subgroup.mem_top _
    obtain ⟨ω, hω⟩ := mem_powers_iff_mem_zpowers.mpr hu
    dsimp only at hω
    refine ⟨((β ^ ω : Fˣ) : F), ?_⟩
    have hpow : ((β ^ ω : Fˣ) : F) ^ 2 = (((β ^ 2) ^ ω : Fˣ) : F) := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]
    dsimp only; rw [hpow, hω, Units.val_mk0]

/-- In a finite field `F` of even cardinality, the squaring map `a ↦ a ^ 2` is bijective. -/
theorem sq_bijective_of_even_card [Fintype F] (heven : Even (Fintype.card F)) :
    Function.Bijective (fun a : F ↦ a ^ 2) :=
  ⟨sq_injective_of_even_card heven, sq_surjective_of_even_card heven⟩

/-- Over any field `F`, for every `x : F` there exists `b : F` such that `b ^ 2 + x ≠ 0`. -/
theorem exists_sq_add_ne_zero (x : F) : ∃ b : F, b ^ 2 + x ≠ 0 := by
  by_cases hx : x = 0
  · exact ⟨1, by rw [hx, one_pow, add_zero]; exact one_ne_zero⟩
  · exact ⟨0, by simpa using hx⟩

/-- Over an even-cardinality finite field, for any `B` and `t` there exist diagonal weights `α`
with `α i ^ 2 + B.row i ⬝ᵥ B.row i = 0` if and only if `i.val < t`. -/
theorem exists_diagonal_weights_of_even [Fintype F] (heven : Even (Fintype.card F))
    {k m : ℕ} (B : Matrix (Fin k) (Fin m) F) (t : ℕ) :
    ∃ α : Fin k → F, ∀ i : Fin k, α i ^ 2 + B.row i ⬝ᵥ B.row i = 0 ↔ i.val < t := by
  have hchoice : ∀ i : Fin k, ∃ a : F, a ^ 2 + B.row i ⬝ᵥ B.row i = 0 ↔ i.val < t := fun i ↦ by
    by_cases hi : i.val < t
    · obtain ⟨a, ha⟩ := sq_surjective_of_even_card heven (-(B.row i ⬝ᵥ B.row i))
      exact ⟨a, by simp [ha, hi]⟩
    · obtain ⟨b, hb⟩ := exists_sq_add_ne_zero (B.row i ⬝ᵥ B.row i)
      exact ⟨b, ⟨fun h ↦ False.elim (hb h), fun h ↦ False.elim (hi h)⟩⟩
  choose α hα using hchoice
  exact ⟨α, hα⟩

/-- Block generator matrix `G₁ = [diag(α) ∣ B]` with columns reindexed to `Fin (m + k)`. -/
def evenHullGeneratorMatrix {k m : ℕ} (α : Fin k → F) (B : Matrix (Fin k) (Fin m) F) :
    Matrix (Fin k) (Fin (m + k)) F :=
  (Matrix.fromCols (Matrix.diagonal α) B).submatrix id
    ((finCongr (Nat.add_comm m k)).trans finSumFinEquiv.symm)

/-- Definitional expansion of `evenHullGeneratorMatrix`. -/
theorem evenHullGeneratorMatrix_def {k m : ℕ} (α : Fin k → F) (B : Matrix (Fin k) (Fin m) F) :
    evenHullGeneratorMatrix α B =
      (Matrix.fromCols (Matrix.diagonal α) B).submatrix id
        ((finCongr (Nat.add_comm m k)).trans finSumFinEquiv.symm) := by
  rfl

/-- The code generated by `evenHullGeneratorMatrix α B` is `TauCeti.reindex` of
`(Matrix.fromCols (Matrix.diagonal α) B).generatedBy`. -/
theorem generatedBy_evenHullGeneratorMatrix {k m : ℕ} (α : Fin k → F)
    (B : Matrix (Fin k) (Fin m) F) :
    (evenHullGeneratorMatrix α B).generatedBy =
      TauCeti.reindex (Matrix.fromCols (Matrix.diagonal α) B).generatedBy
        ((finCongr (Nat.add_comm m k)).trans finSumFinEquiv.symm) :=
  generatedBy_submatrix_id_eq_reindex _ _

/-- The dot product of rows `i` and `j` of `evenHullGeneratorMatrix α B` equals
`(if i = j then α i ^ 2 else 0) + B.row i ⬝ᵥ B.row j`. -/
theorem row_evenHullGeneratorMatrix_dotProduct {k m : ℕ} (α : Fin k → F)
    (B : Matrix (Fin k) (Fin m) F) (i j : Fin k) :
    (evenHullGeneratorMatrix α B).row i ⬝ᵥ (evenHullGeneratorMatrix α B).row j =
      (if i = j then α i ^ 2 else 0) + B.row i ⬝ᵥ B.row j := by
  rw [evenHullGeneratorMatrix_def, row_submatrix_id_dotProduct, row_fromCols_dotProduct,
    row_diagonal_dotProduct]

/-- When the rows of `B` are mutually orthogonal, `G₁ * G₁ᵀ` is diagonal with entries
`α i ^ 2 + B.row i ⬝ᵥ B.row i`. -/
theorem evenHullGeneratorMatrix_mul_transpose {k m : ℕ} (α : Fin k → F)
    {B : Matrix (Fin k) (Fin m) F} (horth : IsMutuallyOrthogonal B.row) :
    evenHullGeneratorMatrix α B * (evenHullGeneratorMatrix α B)ᵀ =
      Matrix.diagonal (fun i ↦ α i ^ 2 + B.row i ⬝ᵥ B.row i) := by
  ext i j
  change (evenHullGeneratorMatrix α B).row i ⬝ᵥ (evenHullGeneratorMatrix α B).row j = _
  rw [row_evenHullGeneratorMatrix_dotProduct, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, isMutuallyOrthogonal_iff.mp horth i j hij]

/-- If the rows of `B` are mutually orthogonal, so are the rows of
`evenHullGeneratorMatrix α B`. -/
theorem isMutuallyOrthogonal_row_evenHullGeneratorMatrix {k m : ℕ} (α : Fin k → F)
    {B : Matrix (Fin k) (Fin m) F} (horth : IsMutuallyOrthogonal B.row) :
    IsMutuallyOrthogonal (evenHullGeneratorMatrix α B).row := by
  rw [isMutuallyOrthogonal_iff] at horth ⊢
  intro i j hij
  rw [row_evenHullGeneratorMatrix_dotProduct, horth i j hij]; simp [hij]

/-- If the rows of `B` are linearly independent, so are the rows of
`evenHullGeneratorMatrix α B`. -/
theorem linearIndependent_row_evenHullGeneratorMatrix {k m : ℕ} (α : Fin k → F)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row) :
    LinearIndependent F (evenHullGeneratorMatrix α B).row :=
  linearIndependent_row_submatrix_id
    (Matrix.linearIndependent_row_fromCols_of_right hli (Matrix.diagonal α))
    ((finCongr (Nat.add_comm m k)).trans finSumFinEquiv.symm)

/-- For `x : Fin k → F`, `hammingNorm (x ᵥ* B) ≤ hammingNorm (x ᵥ* evenHullGeneratorMatrix α B)`.
-/
theorem hammingNorm_vecMul_le_evenHullGeneratorMatrix [DecidableEq F] {k m : ℕ} (α : Fin k → F)
    (B : Matrix (Fin k) (Fin m) F) (x : Fin k → F) :
    hammingNorm (x ᵥ* B) ≤ hammingNorm (x ᵥ* evenHullGeneratorMatrix α B) := by
  rw [evenHullGeneratorMatrix_def, vecMul_submatrix_id, Equiv.hammingNorm_comp,
    Matrix.vecMul_fromCols, TauCeti.hammingNorm_sumElim]
  exact Nat.le_add_left _ _

/-- Minimum distance lower bound for the code generated by `evenHullGeneratorMatrix α B`. -/
theorem le_hammingMinDist_generatedBy_evenHullGeneratorMatrix [DecidableEq F] {k m d : ℕ}
    (hk : 1 ≤ k) (α : Fin k → F) {B : Matrix (Fin k) (Fin m) F}
    (hli : LinearIndependent F B.row)
    (hdist : d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist) :
    d ≤ ((evenHullGeneratorMatrix α B).generatedBy : Set (Fin (m + k) → F)).hammingMinDist := by
  simpa only [one_mul] using
    le_hammingMinDist_generatedBy_of_mul_hammingNorm_le (r := 1) hk hli hdist fun x ↦ by
      simpa only [one_mul] using hammingNorm_vecMul_le_evenHullGeneratorMatrix α B x

/-- If the rows of `B` are linearly independent, `evenHullGeneratorMatrix α B` generates a code
of dimension `k`. -/
theorem finrank_generatedBy_evenHullGeneratorMatrix {k m : ℕ} (α : Fin k → F)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row) :
    Module.finrank F (evenHullGeneratorMatrix α B).generatedBy = k :=
  finrank_generatedBy_of_linearIndependent (linearIndependent_row_evenHullGeneratorMatrix α hli)

/-- Hull dimension of the code generated by `evenHullGeneratorMatrix α B`. -/
theorem hullDim_generatedBy_evenHullGeneratorMatrix {k m t : ℕ} (ht : t ≤ k) (α : Fin k → F)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row)
    (horth : IsMutuallyOrthogonal B.row)
    (hα : ∀ i : Fin k, α i ^ 2 + B.row i ⬝ᵥ B.row i = 0 ↔ i.val < t) :
    (evenHullGeneratorMatrix α B).generatedBy.hullDim = t := by
  refine hullDim_generatedBy_of_diagonal_gram
    (linearIndependent_row_evenHullGeneratorMatrix α hli)
    (isMutuallyOrthogonal_row_evenHullGeneratorMatrix α horth) ht fun i ↦ ?_
  rw [row_evenHullGeneratorMatrix_dotProduct]; simpa using hα i

/-- Given a `k × m` matrix `B` (`1 ≤ k`) over an even-cardinality finite field `F` with linearly
independent, mutually orthogonal rows whose code has minimum distance at least `d`, and `t ≤ k`,
there exists an `[m + k, k]_q`-code `C₁` with hull dimension `t` and minimum distance at least `d`.
-/
theorem exists_code_hullDim_minDist_of_basis_even [Fintype F] [DecidableEq F]
    {m k d t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k) (heven : Even (Fintype.card F))
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row)
    (horth : IsMutuallyOrthogonal B.row)
    (hdist : d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist) :
    ∃ C₁ : TauCeti.LinearCode F (Fin (m + k)),
      Module.finrank F C₁ = k ∧ C₁.hullDim = t ∧
        d ≤ (C₁ : Set (Fin (m + k) → F)).hammingMinDist := by
  obtain ⟨α, hα⟩ := exists_diagonal_weights_of_even heven B t
  exact ⟨(evenHullGeneratorMatrix α B).generatedBy,
    finrank_generatedBy_evenHullGeneratorMatrix α hli,
    hullDim_generatedBy_evenHullGeneratorMatrix ht α hli horth hα,
    le_hammingMinDist_generatedBy_evenHullGeneratorMatrix hk α hli hdist⟩

end EvenCase

/-! ### Part 2: Block-Matrix Construction $G_2$ for $q \equiv 1 \pmod 4$ -/

section ModFourOneCase

variable {F : Type*} [Field F]

/-- Existence of a nonzero `a : F` with `1 + a ^ 2 = 0` when `Fintype.card F % 4 = 1`. -/
theorem exists_sq_eq_neg_one_of_mod_four_eq_one [Fintype F] (hmod : Fintype.card F % 4 = 1) :
    ∃ a : F, 1 + a ^ 2 = 0 ∧ a ≠ 0 := by
  classical
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [← hcard_units, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let s : ℕ := (Fintype.card F - 1) / 4
  have hs4 : 4 * s = Fintype.card F - 1 := by omega
  let u : Fˣ := g ^ s
  have hu4 : (u ^ 2) ^ 2 = 1 := by
    calc (u ^ 2) ^ 2 = g ^ (4 * s) := by dsimp [u]; rw [← pow_mul, ← pow_mul]; ring_nf
      _ = g ^ (Fintype.card F - 1) := by rw [hs4]
      _ = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro hu2
    have hpow : g ^ (2 * s) = 1 := by rw [mul_comm, pow_mul]; exact hu2
    have hle : orderOf g ≤ 2 * s := orderOf_le_of_pow_eq_one (by omega) hpow
    omega
  refine ⟨(u : F), ?_, Units.ne_zero u⟩
  have hmul : (((u : F) ^ 2 - 1) * (1 + (u : F) ^ 2)) = 0 := by
    calc ((u : F) ^ 2 - 1) * (1 + (u : F) ^ 2) = (((u ^ 2) ^ 2 : Fˣ) : F) - 1 := by
          push_cast; ring
      _ = 0 := by rw [hu4, Units.val_one, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left fun hsub ↦
    hu2_ne (by ext; simpa [sub_eq_zero] using hsub)

/-- The `k`-entry indicator vector with `0` at indices `i.val < t` and `1` at `t ≤ i.val`. -/
def hullIndicatorDiag (k t : ℕ) : Fin k → F :=
  fun i ↦ if i.val < t then 0 else 1

/-- Definitional expansion of `hullIndicatorDiag`. -/
theorem hullIndicatorDiag_def (k t : ℕ) :
    (hullIndicatorDiag k t : Fin k → F) = fun i ↦ if i.val < t then 0 else 1 := by
  rfl

/-- Entrywise evaluation of `hullIndicatorDiag`. -/
@[simp, grind =]
theorem hullIndicatorDiag_apply (k t : ℕ) (i : Fin k) :
    (hullIndicatorDiag k t i : F) = if i.val < t then 0 else 1 := by
  rfl

/-- Squaring `hullIndicatorDiag k t i` leaves it unchanged. -/
theorem hullIndicatorDiag_sq (k t : ℕ) (i : Fin k) :
    (hullIndicatorDiag k t i : F) ^ 2 = hullIndicatorDiag k t i := by
  rw [hullIndicatorDiag_apply]; split_ifs <;> simp

/-- `hullIndicatorDiag k t i ^ 2 = 0` if and only if `i.val < t`. -/
theorem hullIndicatorDiag_sq_eq_zero_iff (k t : ℕ) (i : Fin k) :
    (hullIndicatorDiag k t i : F) ^ 2 = 0 ↔ i.val < t := by
  rw [hullIndicatorDiag_sq, hullIndicatorDiag_apply]
  split_ifs with hi <;> simp [hi, one_ne_zero]

/-- Block generator matrix `G₂ = [Δ ∣ B ∣ a • B]` with columns reindexed to `Fin (2 * m + k)`. -/
def modFourOneHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a : F) (B : Matrix (Fin k) (Fin m) F) :
    Matrix (Fin k) (Fin (2 * m + k)) F :=
  (Matrix.fromCols (Matrix.diagonal (hullIndicatorDiag k t))
    (Matrix.fromCols B (a • B))).submatrix id
    ((finCongr (by omega : 2 * m + k = k + (m + m))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))

/-- Definitional expansion of `modFourOneHullGeneratorMatrix`. -/
theorem modFourOneHullGeneratorMatrix_def {k m : ℕ} (t : ℕ) (a : F)
    (B : Matrix (Fin k) (Fin m) F) :
    modFourOneHullGeneratorMatrix t a B =
      (Matrix.fromCols (Matrix.diagonal (hullIndicatorDiag k t))
        (Matrix.fromCols B (a • B))).submatrix id
        ((finCongr (by omega : 2 * m + k = k + (m + m))).trans
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))) := by
  rfl

/-- The code generated by `modFourOneHullGeneratorMatrix t a B` is `TauCeti.reindex` of the
column-partitioned matrix code. -/
theorem generatedBy_modFourOneHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a : F)
    (B : Matrix (Fin k) (Fin m) F) :
    (modFourOneHullGeneratorMatrix t a B).generatedBy =
      TauCeti.reindex
        (Matrix.fromCols (Matrix.diagonal (hullIndicatorDiag k t))
          (Matrix.fromCols B (a • B))).generatedBy
        ((finCongr (by omega : 2 * m + k = k + (m + m))).trans
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))) :=
  generatedBy_submatrix_id_eq_reindex _ _

/-- General row dot product formula for `modFourOneHullGeneratorMatrix t a B`. -/
theorem row_modFourOneHullGeneratorMatrix_dotProduct_eq {k m : ℕ} (t : ℕ) (a : F)
    (B : Matrix (Fin k) (Fin m) F) (i j : Fin k) :
    (modFourOneHullGeneratorMatrix t a B).row i ⬝ᵥ
        (modFourOneHullGeneratorMatrix t a B).row j =
      (if i = j then (hullIndicatorDiag k t i : F) ^ 2 else 0) +
        (1 + a ^ 2) * (B.row i ⬝ᵥ B.row j) := by
  rw [modFourOneHullGeneratorMatrix_def, row_submatrix_id_dotProduct, row_fromCols_dotProduct,
    row_diagonal_dotProduct, row_fromCols_dotProduct, row_smul_dotProduct]
  ring

/-- When `1 + a ^ 2 = 0`, the `(i, j)`-th entry of `G₂ * G₂ᵀ` equals
`if i = j then (hullIndicatorDiag k t i : F) ^ 2 else 0`. -/
theorem row_modFourOneHullGeneratorMatrix_dotProduct {k m : ℕ} (t : ℕ) {a : F}
    (ha : 1 + a ^ 2 = 0) (B : Matrix (Fin k) (Fin m) F) (i j : Fin k) :
    (modFourOneHullGeneratorMatrix t a B).row i ⬝ᵥ
        (modFourOneHullGeneratorMatrix t a B).row j =
      if i = j then (hullIndicatorDiag k t i : F) ^ 2 else 0 := by
  rw [row_modFourOneHullGeneratorMatrix_dotProduct_eq, ha, zero_mul, add_zero]

/-- Gram matrix identity: when `1 + a ^ 2 = 0`, `G₂ * G₂ᵀ = Δ ^ 2`. -/
theorem modFourOneHullGeneratorMatrix_mul_transpose {k m : ℕ} (t : ℕ) {a : F}
    (ha : 1 + a ^ 2 = 0) (B : Matrix (Fin k) (Fin m) F) :
    modFourOneHullGeneratorMatrix t a B * (modFourOneHullGeneratorMatrix t a B)ᵀ =
      (Matrix.diagonal (hullIndicatorDiag (F := F) k t)) ^ 2 := by
  ext i j
  change (modFourOneHullGeneratorMatrix t a B).row i ⬝ᵥ
      (modFourOneHullGeneratorMatrix t a B).row j = _
  rw [row_modFourOneHullGeneratorMatrix_dotProduct t ha B i j, Matrix.diagonal_pow,
    Matrix.diagonal_apply, Pi.pow_apply]

/-- If the rows of $B$ are mutually orthogonal, so are the rows of
`modFourOneHullGeneratorMatrix t a B`. -/
theorem isMutuallyOrthogonal_row_modFourOneHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a : F)
    {B : Matrix (Fin k) (Fin m) F} (horth : IsMutuallyOrthogonal B.row) :
    IsMutuallyOrthogonal (modFourOneHullGeneratorMatrix t a B).row := by
  rw [isMutuallyOrthogonal_iff] at horth ⊢
  intro i j hij
  rw [row_modFourOneHullGeneratorMatrix_dotProduct_eq, horth i j hij]; simp [hij]

/-- When $1 + a^2 = 0$, the rows of `modFourOneHullGeneratorMatrix t a B` are mutually
orthogonal. -/
theorem isMutuallyOrthogonal_row_modFourOneHullGeneratorMatrix_of_add_sq_eq_zero {k m : ℕ}
    (t : ℕ) {a : F} (ha : 1 + a ^ 2 = 0) (B : Matrix (Fin k) (Fin m) F) :
    IsMutuallyOrthogonal (modFourOneHullGeneratorMatrix t a B).row := by
  rw [isMutuallyOrthogonal_iff]
  intro i j hij
  rw [row_modFourOneHullGeneratorMatrix_dotProduct t ha B i j]; simp [hij]

/-- If the rows of $B$ are linearly independent, so are the rows of
`modFourOneHullGeneratorMatrix t a B`. -/
theorem linearIndependent_row_modFourOneHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a : F)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row) :
    LinearIndependent F (modFourOneHullGeneratorMatrix t a B).row :=
  linearIndependent_row_submatrix_id
    (Matrix.linearIndependent_row_fromCols_of_right
      (Matrix.linearIndependent_row_fromCols_of_left hli (a • B))
      (Matrix.diagonal (hullIndicatorDiag k t)))
    ((finCongr (by omega : 2 * m + k = k + (m + m))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))

/-- For $a \ne 0$ and $x : \mathrm{Fin}\,k \to F$, the Hamming weight of $x \cdot G_2$ is at
least $2 \cdot \mathrm{wt}(x \cdot B)$. -/
theorem two_mul_hammingNorm_vecMul_le_modFourOneHullGeneratorMatrix [DecidableEq F] {k m : ℕ}
    (t : ℕ) {a : F} (ha0 : a ≠ 0) (B : Matrix (Fin k) (Fin m) F) (x : Fin k → F) :
    2 * hammingNorm (x ᵥ* B) ≤ hammingNorm (x ᵥ* modFourOneHullGeneratorMatrix t a B) := by
  rw [modFourOneHullGeneratorMatrix_def, vecMul_submatrix_id, Equiv.hammingNorm_comp,
    Matrix.vecMul_fromCols, TauCeti.hammingNorm_sumElim, Matrix.vecMul_fromCols,
    TauCeti.hammingNorm_sumElim, vecMul_smul, hammingNorm_smul_of_ne_zero ha0]
  omega

/-- Minimum distance lower bound for the code generated by
`modFourOneHullGeneratorMatrix t a B`. -/
theorem le_hammingMinDist_generatedBy_modFourOneHullGeneratorMatrix [DecidableEq F] {k m d : ℕ}
    (hk : 1 ≤ k) (t : ℕ) {a : F} (ha0 : a ≠ 0) {B : Matrix (Fin k) (Fin m) F}
    (hli : LinearIndependent F B.row)
    (hdist : d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist) :
    2 * d ≤
      ((modFourOneHullGeneratorMatrix t a B).generatedBy :
        Set (Fin (2 * m + k) → F)).hammingMinDist :=
  le_hammingMinDist_generatedBy_of_mul_hammingNorm_le hk hli hdist
    (two_mul_hammingNorm_vecMul_le_modFourOneHullGeneratorMatrix t ha0 B)

/-- If the rows of $B$ are linearly independent, `modFourOneHullGeneratorMatrix t a B`
generates a code of dimension $k$. -/
theorem finrank_generatedBy_modFourOneHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a : F)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row) :
    Module.finrank F (modFourOneHullGeneratorMatrix t a B).generatedBy = k :=
  finrank_generatedBy_of_linearIndependent
    (linearIndependent_row_modFourOneHullGeneratorMatrix t a hli)

/-- Hull dimension of the code generated by `modFourOneHullGeneratorMatrix t a B`. -/
theorem hullDim_generatedBy_modFourOneHullGeneratorMatrix {k m t : ℕ} (ht : t ≤ k) {a : F}
    (ha : 1 + a ^ 2 = 0) {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row)
    (horth : IsMutuallyOrthogonal B.row) :
    (modFourOneHullGeneratorMatrix t a B).generatedBy.hullDim = t := by
  refine hullDim_generatedBy_of_diagonal_gram
    (linearIndependent_row_modFourOneHullGeneratorMatrix t a hli)
    (isMutuallyOrthogonal_row_modFourOneHullGeneratorMatrix t a horth) ht fun i ↦ ?_
  rw [row_modFourOneHullGeneratorMatrix_dotProduct t ha B i i]; simp

/-- Given a `k × m` matrix `B` (`1 ≤ k`) over `F` with `Fintype.card F % 4 = 1` and linearly
independent, mutually orthogonal rows whose code has minimum distance at least `d`, and `t ≤ k`,
there exists a `[2m + k, k]_q`-code `C₂` with hull dimension `t` and minimum distance at least
`2 * d`. -/
theorem exists_code_hullDim_minDist_of_basis_mod_four_eq_one [Fintype F] [DecidableEq F]
    {m k d t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k) (hmod : Fintype.card F % 4 = 1)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row)
    (horth : IsMutuallyOrthogonal B.row)
    (hdist : d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist) :
    ∃ C₂ : TauCeti.LinearCode F (Fin (2 * m + k)),
      Module.finrank F C₂ = k ∧ C₂.hullDim = t ∧
        2 * d ≤ (C₂ : Set (Fin (2 * m + k) → F)).hammingMinDist := by
  obtain ⟨a, ha, ha0⟩ := exists_sq_eq_neg_one_of_mod_four_eq_one hmod
  exact ⟨(modFourOneHullGeneratorMatrix t a B).generatedBy,
    finrank_generatedBy_modFourOneHullGeneratorMatrix t a hli,
    hullDim_generatedBy_modFourOneHullGeneratorMatrix ht ha hli horth,
    le_hammingMinDist_generatedBy_modFourOneHullGeneratorMatrix hk t ha0 hli hdist⟩

section ErratumLine412

private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Local `Fintype` instance for `GaloisField 3 2`. -/
local instance instFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) := Fintype.ofFinite _

/-- Counterexample over `GaloisField 3 2`: `Fintype.card (GaloisField 3 2) = 9 ≡ 1 (mod 4)` while
`ringChar (GaloisField 3 2) = 3 ≢ 1 (mod 4)` and `-1` has no square root in `ZMod 3`, yet
`1 + a ^ 2 = 0` has a nonzero solution `a` in `GaloisField 3 2`. -/
theorem erratum_line412_galoisField_three_two :
    Fintype.card (GaloisField 3 2) = 9 ∧ Fintype.card (GaloisField 3 2) % 4 = 1 ∧
      ringChar (GaloisField 3 2) = 3 ∧ ringChar (GaloisField 3 2) % 4 ≠ 1 ∧
      (¬ ∃ a : ZMod 3, a ^ 2 = -1) ∧
      (∃ a : GaloisField 3 2, 1 + a ^ 2 = 0 ∧ a ≠ 0) := by
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
  have hmod : Fintype.card (GaloisField 3 2) % 4 = 1 := by omega
  exact ⟨hcard, hmod, ringChar.eq_iff.mpr inferInstance,
    by rw [ringChar.eq_iff.mpr inferInstance]; decide,
    by decide, exists_sq_eq_neg_one_of_mod_four_eq_one hmod⟩

end ErratumLine412

end ModFourOneCase

/-! ### Part 3: Block-Matrix Construction $G_3$ for $q \equiv 3 \pmod 4$ -/

section ModFourThreeCase

variable {F : Type*} [Field F]

/-- When `Fintype.card F % 4 = 3`, `-1` is not a square in `F`. -/
theorem sq_ne_neg_one_of_mod_four_eq_three [Fintype F] (hmod : Fintype.card F % 4 = 3)
    (x : F) : x ^ 2 ≠ -1 := by
  intro hx
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hpow1 : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx0
  have hcard : Fintype.card F - 1 = 2 * (2 * (Fintype.card F / 4) + 1) := by omega
  have hpow_neg : x ^ (Fintype.card F - 1) = -1 := by
    rw [hcard, pow_mul, hx, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  have htwo_zero : ((2 : ℕ) : F) = 0 := by
    calc ((2 : ℕ) : F) = (1 : F) + 1 := by norm_num
      _ = -1 + 1 := by nth_rw 1 [hpow1.symm.trans hpow_neg]
      _ = 0 := neg_add_cancel 1
  have heven : Even (Fintype.card F) := by
    obtain ⟨n, hprime, hn⟩ := FiniteField.card F (ringChar F)
    have hdvd2 : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp htwo_zero
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with hp1 | hp2
    · exact False.elim (hprime.ne_one hp1)
    · rw [hn, hp2]; exact Even.pow_of_ne_zero even_two n.ne_zero
  rcases even_iff_two_dvd.mp heven with ⟨c, hc⟩; omega

/-- When `Fintype.card F % 4 = 3`, for every `z : F` either `z` or `-z` is a square in `F`. -/
theorem exists_sq_eq_or_sq_eq_neg_of_mod_four_eq_three [Fintype F]
    (hmod : Fintype.card F % 4 = 3) (z : F) :
    ∃ w : F, w ^ 2 = z ∨ w ^ 2 = -z := by
  by_cases hz : z = 0
  · exact ⟨0, Or.inl (by simp [hz])⟩
  · have hm : 4 * ((Fintype.card F + 1) / 4) = Fintype.card F - 1 + 2 := by omega
    refine ⟨z ^ ((Fintype.card F + 1) / 4), ?_⟩
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    calc ((z ^ ((Fintype.card F + 1) / 4)) ^ 2) ^ 2 =
        z ^ (4 * ((Fintype.card F + 1) / 4)) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ = z ^ (Fintype.card F - 1) * z ^ 2 := by rw [hm, pow_add]
      _ = z ^ 2 := by rw [FiniteField.pow_card_sub_one_eq_one z hz, one_mul]

/-- Existence of nonzero `a, b : F` with `1 + a ^ 2 + b ^ 2 = 0` when
`Fintype.card F % 4 = 3`. -/
theorem exists_add_sq_eq_neg_one_of_mod_four_eq_three [Fintype F]
    (hmod : Fintype.card F % 4 = 3) :
    ∃ a b : F, 1 + a ^ 2 + b ^ 2 = 0 ∧ a ≠ 0 ∧ b ≠ 0 := by
  have hnot_all_sq : ∃ a : F, ∀ b : F, b ^ 2 ≠ 1 + a ^ 2 := by
    by_contra! hall
    have hind : ∀ n : ℕ, ∃ b : F, b ^ 2 = (n : F) := fun n ↦ by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨a, ha⟩ := ih; obtain ⟨b, hb⟩ := hall a
        exact ⟨b, by rw [hb, ha, Nat.cast_add, Nat.cast_one, add_comm]⟩
    have hchar_pos : 1 ≤ ringChar F := (CharP.char_is_prime F (ringChar F)).one_le
    obtain ⟨b, hb⟩ := hind (ringChar F - 1)
    have hcast : ((ringChar F - 1 : ℕ) : F) = -1 := by
      rw [Nat.cast_sub hchar_pos, CharP.cast_eq_zero F (ringChar F), zero_sub, Nat.cast_one]
    exact sq_ne_neg_one_of_mod_four_eq_three hmod b (hcast ▸ hb)
  obtain ⟨a, ha_not_sq⟩ := hnot_all_sq
  obtain ⟨b, hb | hb⟩ := exists_sq_eq_or_sq_eq_neg_of_mod_four_eq_three hmod (1 + a ^ 2)
  · exact False.elim (ha_not_sq b hb)
  · have hsum : 1 + a ^ 2 + b ^ 2 = 0 := by rw [hb, add_neg_cancel]
    refine ⟨a, b, hsum, ?_, ?_⟩
    · rintro rfl; exact sq_ne_neg_one_of_mod_four_eq_three hmod b (by simpa using hb)
    · rintro rfl; apply sq_ne_neg_one_of_mod_four_eq_three hmod a; linear_combination hsum

/-- Block generator matrix `G₃ = [Δ ∣ B ∣ a • B ∣ b • B]` with columns reindexed to
`Fin (3 * m + k)`. -/
def modFourThreeHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a b : F) (B : Matrix (Fin k) (Fin m) F) :
    Matrix (Fin k) (Fin (3 * m + k)) F :=
  (Matrix.fromCols (Matrix.diagonal (hullIndicatorDiag k t))
    (Matrix.fromCols B (Matrix.fromCols (a • B) (b • B)))).submatrix id
    ((finCongr (by omega : 3 * m + k = k + (m + (m + m)))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))))

/-- Definitional expansion of `modFourThreeHullGeneratorMatrix`. -/
theorem modFourThreeHullGeneratorMatrix_def {k m : ℕ} (t : ℕ) (a b : F)
    (B : Matrix (Fin k) (Fin m) F) :
    modFourThreeHullGeneratorMatrix t a b B =
      (Matrix.fromCols (Matrix.diagonal (hullIndicatorDiag k t))
        (Matrix.fromCols B (Matrix.fromCols (a • B) (b • B)))).submatrix id
        ((finCongr (by omega : 3 * m + k = k + (m + (m + m)))).trans
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
            (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))))) := by
  rfl

/-- The code generated by `modFourThreeHullGeneratorMatrix t a b B` is `TauCeti.reindex` of
the column-partitioned matrix code. -/
theorem generatedBy_modFourThreeHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a b : F)
    (B : Matrix (Fin k) (Fin m) F) :
    (modFourThreeHullGeneratorMatrix t a b B).generatedBy =
      TauCeti.reindex
        (Matrix.fromCols (Matrix.diagonal (hullIndicatorDiag k t))
          (Matrix.fromCols B (Matrix.fromCols (a • B) (b • B)))).generatedBy
        ((finCongr (by omega : 3 * m + k = k + (m + (m + m)))).trans
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
            (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))))) :=
  generatedBy_submatrix_id_eq_reindex _ _

/-- General row dot product formula for `modFourThreeHullGeneratorMatrix t a b B`. -/
theorem row_modFourThreeHullGeneratorMatrix_dotProduct_eq {k m : ℕ} (t : ℕ) (a b : F)
    (B : Matrix (Fin k) (Fin m) F) (i j : Fin k) :
    (modFourThreeHullGeneratorMatrix t a b B).row i ⬝ᵥ
        (modFourThreeHullGeneratorMatrix t a b B).row j =
      (if i = j then (hullIndicatorDiag k t i : F) ^ 2 else 0) +
        (1 + a ^ 2 + b ^ 2) * (B.row i ⬝ᵥ B.row j) := by
  rw [modFourThreeHullGeneratorMatrix_def, row_submatrix_id_dotProduct, row_fromCols_dotProduct,
    row_diagonal_dotProduct, row_fromCols_dotProduct, row_fromCols_dotProduct, row_smul_dotProduct,
    row_smul_dotProduct]
  ring

/-- When `1 + a ^ 2 + b ^ 2 = 0`, the `(i, j)`-th entry of `G₃ * G₃ᵀ` equals
`if i = j then (hullIndicatorDiag k t i : F) ^ 2 else 0`. -/
theorem row_modFourThreeHullGeneratorMatrix_dotProduct {k m : ℕ} (t : ℕ) {a b : F}
    (hab : 1 + a ^ 2 + b ^ 2 = 0) (B : Matrix (Fin k) (Fin m) F) (i j : Fin k) :
    (modFourThreeHullGeneratorMatrix t a b B).row i ⬝ᵥ
        (modFourThreeHullGeneratorMatrix t a b B).row j =
      if i = j then (hullIndicatorDiag k t i : F) ^ 2 else 0 := by
  rw [row_modFourThreeHullGeneratorMatrix_dotProduct_eq, hab, zero_mul, add_zero]

/-- Gram matrix identity: when `1 + a ^ 2 + b ^ 2 = 0`, `G₃ * G₃ᵀ = Δ ^ 2`. -/
theorem modFourThreeHullGeneratorMatrix_mul_transpose {k m : ℕ} (t : ℕ) {a b : F}
    (hab : 1 + a ^ 2 + b ^ 2 = 0) (B : Matrix (Fin k) (Fin m) F) :
    modFourThreeHullGeneratorMatrix t a b B * (modFourThreeHullGeneratorMatrix t a b B)ᵀ =
      (Matrix.diagonal (hullIndicatorDiag (F := F) k t)) ^ 2 := by
  ext i j
  change (modFourThreeHullGeneratorMatrix t a b B).row i ⬝ᵥ
      (modFourThreeHullGeneratorMatrix t a b B).row j = _
  rw [row_modFourThreeHullGeneratorMatrix_dotProduct t hab B i j, Matrix.diagonal_pow,
    Matrix.diagonal_apply, Pi.pow_apply]

/-- If the rows of $B$ are mutually orthogonal, so are the rows of
`modFourThreeHullGeneratorMatrix t a b B`. -/
theorem isMutuallyOrthogonal_row_modFourThreeHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a b : F)
    {B : Matrix (Fin k) (Fin m) F} (horth : IsMutuallyOrthogonal B.row) :
    IsMutuallyOrthogonal (modFourThreeHullGeneratorMatrix t a b B).row := by
  rw [isMutuallyOrthogonal_iff] at horth ⊢
  intro i j hij
  rw [row_modFourThreeHullGeneratorMatrix_dotProduct_eq, horth i j hij]; simp [hij]

/-- When $1 + a^2 + b^2 = 0$, the rows of `modFourThreeHullGeneratorMatrix t a b B` are mutually
orthogonal. -/
theorem isMutuallyOrthogonal_row_modFourThreeHullGeneratorMatrix_of_add_sq_eq_zero {k m : ℕ}
    (t : ℕ) {a b : F} (hab : 1 + a ^ 2 + b ^ 2 = 0) (B : Matrix (Fin k) (Fin m) F) :
    IsMutuallyOrthogonal (modFourThreeHullGeneratorMatrix t a b B).row := by
  rw [isMutuallyOrthogonal_iff]
  intro i j hij
  rw [row_modFourThreeHullGeneratorMatrix_dotProduct t hab B i j]; simp [hij]

/-- If the rows of $B$ are linearly independent, so are the rows of
`modFourThreeHullGeneratorMatrix t a b B`. -/
theorem linearIndependent_row_modFourThreeHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a b : F)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row) :
    LinearIndependent F (modFourThreeHullGeneratorMatrix t a b B).row :=
  linearIndependent_row_submatrix_id
    (Matrix.linearIndependent_row_fromCols_of_right
      (Matrix.linearIndependent_row_fromCols_of_left hli (Matrix.fromCols (a • B) (b • B)))
      (Matrix.diagonal (hullIndicatorDiag k t)))
    ((finCongr (by omega : 3 * m + k = k + (m + (m + m)))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))))

/-- For $a \ne 0$, $b \ne 0$, and $x : \mathrm{Fin}\,k \to F$, the Hamming weight of $x \cdot G_3$
is at least $3 \cdot \mathrm{wt}(x \cdot B)$. -/
theorem three_mul_hammingNorm_vecMul_le_modFourThreeHullGeneratorMatrix [DecidableEq F] {k m : ℕ}
    (t : ℕ) {a b : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (B : Matrix (Fin k) (Fin m) F)
    (x : Fin k → F) :
    3 * hammingNorm (x ᵥ* B) ≤ hammingNorm (x ᵥ* modFourThreeHullGeneratorMatrix t a b B) := by
  rw [modFourThreeHullGeneratorMatrix_def, vecMul_submatrix_id, Equiv.hammingNorm_comp,
    Matrix.vecMul_fromCols, TauCeti.hammingNorm_sumElim, Matrix.vecMul_fromCols,
    TauCeti.hammingNorm_sumElim, Matrix.vecMul_fromCols, TauCeti.hammingNorm_sumElim, vecMul_smul,
    vecMul_smul, hammingNorm_smul_of_ne_zero ha0, hammingNorm_smul_of_ne_zero hb0]
  omega

/-- Minimum distance lower bound for the code generated by
`modFourThreeHullGeneratorMatrix t a b B`. -/
theorem le_hammingMinDist_generatedBy_modFourThreeHullGeneratorMatrix [DecidableEq F]
    {k m d : ℕ} (hk : 1 ≤ k) (t : ℕ) {a b : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row)
    (hdist : d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist) :
    3 * d ≤
      ((modFourThreeHullGeneratorMatrix t a b B).generatedBy :
        Set (Fin (3 * m + k) → F)).hammingMinDist :=
  le_hammingMinDist_generatedBy_of_mul_hammingNorm_le hk hli hdist
    (three_mul_hammingNorm_vecMul_le_modFourThreeHullGeneratorMatrix t ha0 hb0 B)

/-- If the rows of $B$ are linearly independent, `modFourThreeHullGeneratorMatrix t a b B`
generates a code of dimension $k$. -/
theorem finrank_generatedBy_modFourThreeHullGeneratorMatrix {k m : ℕ} (t : ℕ) (a b : F)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row) :
    Module.finrank F (modFourThreeHullGeneratorMatrix t a b B).generatedBy = k :=
  finrank_generatedBy_of_linearIndependent
    (linearIndependent_row_modFourThreeHullGeneratorMatrix t a b hli)

/-- Hull dimension of the code generated by `modFourThreeHullGeneratorMatrix t a b B`. -/
theorem hullDim_generatedBy_modFourThreeHullGeneratorMatrix {k m t : ℕ} (ht : t ≤ k) {a b : F}
    (hab : 1 + a ^ 2 + b ^ 2 = 0) {B : Matrix (Fin k) (Fin m) F}
    (hli : LinearIndependent F B.row) (horth : IsMutuallyOrthogonal B.row) :
    (modFourThreeHullGeneratorMatrix t a b B).generatedBy.hullDim = t := by
  refine hullDim_generatedBy_of_diagonal_gram
    (linearIndependent_row_modFourThreeHullGeneratorMatrix t a b hli)
    (isMutuallyOrthogonal_row_modFourThreeHullGeneratorMatrix t a b horth) ht fun i ↦ ?_
  rw [row_modFourThreeHullGeneratorMatrix_dotProduct t hab B i i]; simp

/-- Given a `k × m` matrix `B` (`1 ≤ k`) over `F` with `Fintype.card F % 4 = 3` and linearly
independent, mutually orthogonal rows whose code has minimum distance at least `d`, and `t ≤ k`,
there exists a `[3m + k, k]_q`-code `C₃` with hull dimension `t` and minimum distance at least
`3 * d`. -/
theorem exists_code_hullDim_minDist_of_basis_mod_four_eq_three [Fintype F] [DecidableEq F]
    {m k d t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k) (hmod : Fintype.card F % 4 = 3)
    {B : Matrix (Fin k) (Fin m) F} (hli : LinearIndependent F B.row)
    (horth : IsMutuallyOrthogonal B.row)
    (hdist : d ≤ (B.generatedBy : Set (Fin m → F)).hammingMinDist) :
    ∃ C₃ : TauCeti.LinearCode F (Fin (3 * m + k)),
      Module.finrank F C₃ = k ∧ C₃.hullDim = t ∧
        3 * d ≤ (C₃ : Set (Fin (3 * m + k) → F)).hammingMinDist := by
  obtain ⟨a, b, hab, ha0, hb0⟩ := exists_add_sq_eq_neg_one_of_mod_four_eq_three hmod
  exact ⟨(modFourThreeHullGeneratorMatrix t a b B).generatedBy,
    finrank_generatedBy_modFourThreeHullGeneratorMatrix t a b hli,
    hullDim_generatedBy_modFourThreeHullGeneratorMatrix ht hab hli horth,
    le_hammingMinDist_generatedBy_modFourThreeHullGeneratorMatrix hk t ha0 hb0 hli hdist⟩

end ModFourThreeCase

end Papers.arxiv_2305_07140
