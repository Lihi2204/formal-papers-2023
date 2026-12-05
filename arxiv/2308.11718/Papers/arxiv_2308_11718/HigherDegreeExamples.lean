module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dillon Snyder, "Products of $p$-Adic
   Valuation Trees", arXiv:2308.11718, https://arxiv.org/abs/2308.11718v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11718.ProductTrees

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Section 6 Examples: Higher-Degree Polynomial Product Valuation Trees

This module formalizes the worked quartic polynomial-product examples (Examples 6.3 and 6.5,
Remark 6.4, and the Example 6.3 level-$4$ node erratum counterexample) from Section 6 of Dillon
Snyder, "Products of $p$-Adic Valuation Trees" (`arXiv:2308.11718v1`, `CC BY 4.0`), in Lean under
standard Lean axioms.

## Main declarations

- `ex63SqAddFour`, `ex63SqAddSeven`, `ex63Poly`, `ex63_poly_eq`, `ex63_sqAddSeven_roots`,
  `ex63_sqAddFour_no_roots_and_isFiniteTree`, `ex63_ncard_infiniteBranches`,
  `ex63_tree_levels_0_to_4`, `erratum_example_6_3_node_five_nonterminating`: Hensel lifting of
  $\pm\sqrt{-7} \in \mathbb{Z}_2$, $2$-adic valuation trees of $n^2 + 7$ and
  $(n^2 + 4)(n^2 + 7) = n^4 + 11n^2 + 28$, and the level-$4$ node $5$ vs. $13$ counterexample.
- `ex65SqAddOne`, `ex65SqAddTwo`, `ex65Poly`, `ex65_poly_eq`, `ex65_factors_tree_and_remark_6_4`:
  cancellation of non-terminating root nodes in $(n^2 + 1)(n^2 + 2) = n^4 + 3n^2 + 2$.

## Source correspondence

- Example 6.3 (`\label{n^4+11n^2+28}`, lines 778–816): `ex63SqAddFour`, `ex63SqAddSeven`,
  `ex63Poly`, `ex63_poly_eq`, `ex63_sqAddSeven_roots`, `ex63_sqAddFour_no_roots_and_isFiniteTree`,
  `ex63_ncard_infiniteBranches`, `ex63_tree_levels_0_to_4`,
  `erratum_example_6_3_node_five_nonterminating`.
- Remark 6.4 (lines 820–822) and Example 6.5 (`\label{bad}`, lines 824–847): `ex65SqAddOne`,
  `ex65SqAddTwo`, `ex65Poly`, `ex65_poly_eq`, `ex65_factors_tree_and_remark_6_4`.

## Formalization Notes

- Example 6.3 (`\label{n^4+11n^2+28}`, line 805): at level $4$ of $(n^2 + 4)(n^2 + 7)$ at $p = 2$,
  the node $2^4 n + 2^2 + 1$ ($5$) is non-terminating, while the level-$4$ node terminating with
  valuation $4$ is $2^4 n + 2^3 + 2^2 + 1$ ($13$) (`erratum_example_6_3_node_five_nonterminating`).
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2308_11718

section HigherDegreeExampleHelpers

private lemma appr_eq_of_dvd_sub {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k A : ℕ}
    (hA : A < p ^ k) (hdvd : (p : ℤ_[p]) ^ k ∣ x - (A : ℤ_[p])) : x.appr k = A := by
  have hval := congrArg ZMod.val ((PadicInt.toZModPow_eq_iff_dvd_sub k).mpr hdvd).symm
  rwa [PadicInt.val_toZModPow_eq_appr, map_natCast, ZMod.val_natCast_of_lt hA] at hval

private lemma appr_le_of_appr_eq {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k A m : ℕ}
    (hx : x.appr k = A) (hm : m ≤ k) : x.appr m = A % p ^ m := by
  rw [← hx, appr_eq_digitPrefix, appr_eq_digitPrefix, digitPrefix_mod_pow hm fun i _ ↦ x.digit_lt i]

private lemma digit_eq_baseDigit {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k A j : ℕ}
    (hx : x.appr k = A) (hj : j + 1 ≤ k) : x.digit j = (A % p ^ (j + 1)) / p ^ j := by
  rw [PadicInt.digit_eq_appr_div, appr_le_of_appr_eq hx hj]

private lemma terminatingTreeNodes_eq_of_eq {S : ℕ → ℚ} {p k : ℕ} {A B : Set ℕ}
    (htr : treeNodes S p k = A) (hnt : nonTerminatingTreeNodes S p k = B) :
    terminatingTreeNodes S p k = A \ B := by
  ext u; rw [Set.mem_sdiff, mem_terminatingTreeNodes_iff, ← htr, ← not_isNonTerminatingNode_iff]
  exact ⟨fun ⟨hu, hnot⟩ ↦ ⟨hu, fun h ↦ hnot (hnt ▸ h).2⟩,
    fun ⟨hu, hnot⟩ ↦ ⟨hu, fun h ↦ hnot (hnt ▸ ⟨hu, h⟩)⟩⟩

private lemma treeNodes_succ_eq_of_nt {S : ℕ → ℚ} {p k : ℕ} {B : Set ℕ}
    (hnt : nonTerminatingTreeNodes S p k = B) :
    treeNodes S p (k + 1) = {b : ℕ | ∃ c ∈ B, ∃ j < p, b = c + j * p ^ k} := by
  ext b; simp [treeNodes_succ, ← hnt, mem_nonTerminatingTreeNodes_iff, and_assoc]

private lemma treeNodes_succ_two_singleton {S : ℕ → ℚ} {k c : ℕ}
    (hnt : nonTerminatingTreeNodes S 2 k = {c}) : treeNodes S 2 (k + 1) = {c, c + 2 ^ k} := by
  rw [treeNodes_succ_eq_of_nt hnt]; ext b
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  exact ⟨by rintro ⟨d, hd, j, hj, rfl⟩; subst hd; interval_cases j <;> simp,
    by rintro (hb | hb); exacts [⟨c, rfl, 0, by omega, by simp [hb]⟩,
      ⟨c, rfl, 1, by omega, by simp [hb]⟩]⟩

private lemma treeNodes_succ_two_pair {S : ℕ → ℚ} {k c₁ c₂ : ℕ}
    (hnt : nonTerminatingTreeNodes S 2 k = {c₁, c₂}) :
    treeNodes S 2 (k + 1) = {c₁, c₁ + 2 ^ k, c₂, c₂ + 2 ^ k} := by
  rw [treeNodes_succ_eq_of_nt hnt]; ext b
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨d, (hd | hd), j, hj, rfl⟩ <;> subst hd <;> interval_cases j <;> simp,
    by rintro (hb | hb | hb | hb); exacts [⟨c₁, .inl rfl, 0, by omega, by simp [hb]⟩,
      ⟨c₁, .inl rfl, 1, by omega, by simp [hb]⟩, ⟨c₂, .inr rfl, 0, by omega, by simp [hb]⟩,
      ⟨c₂, .inr rfl, 1, by omega, by simp [hb]⟩]⟩

private lemma split_level {S : ℕ → ℚ} {p k : ℕ} {A : Set ℕ} (B C : Set ℕ)
    (htr : treeNodes S p k = A) (hB : ∀ u ∈ B, IsNonTerminatingNode S p k u)
    (hC : ∀ u ∈ C, IsTerminatingNode S p k u) (hABC : ∀ u ∈ A, u ∈ B ∨ u ∈ C)
    (hBA : B ⊆ A) (hCA : C ⊆ A) (hdisj : ∀ u ∈ B, u ∉ C) :
    nonTerminatingTreeNodes S p k = B ∧ terminatingTreeNodes S p k = C := by
  have hnt : nonTerminatingTreeNodes S p k = B := by
    ext u; rw [mem_nonTerminatingTreeNodes_iff, htr]
    exact ⟨fun ⟨hu, hnt⟩ ↦ (hABC u hu).resolve_right
        fun h ↦ isNonTerminatingNode_iff_not_isTerminatingNode.mp hnt (hC u h),
      fun hu ↦ ⟨hBA hu, hB u hu⟩⟩
  refine ⟨hnt, ?_⟩; rw [terminatingTreeNodes_eq_of_eq htr hnt]; ext u; simp only [Set.mem_sdiff]
  exact ⟨fun ⟨hu, huB⟩ ↦ (hABC u hu).resolve_left huB, fun hu ↦ ⟨hCA hu, fun huB ↦ hdisj u huB hu⟩⟩

private lemma split_two_four {S : ℕ → ℚ} {k a b c d : ℕ} {T : Set ℕ}
    (htr : treeNodes S 2 k = T) (h1 : IsNonTerminatingNode S 2 k a)
    (h2 : IsNonTerminatingNode S 2 k b) (h3 : IsTerminatingNode S 2 k c)
    (h4 : IsTerminatingNode S 2 k d) (hT : ∀ u, u ∈ T ↔ u = a ∨ u = b ∨ u = c ∨ u = d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    nonTerminatingTreeNodes S 2 k = {a, b} ∧ terminatingTreeNodes S 2 k = {c, d} :=
  split_level {a, b} {c, d} htr (by rintro u (rfl | rfl); exacts [h1, h2])
    (by rintro u (rfl | rfl); exacts [h3, h4])
    (fun u hu ↦ by rcases (hT u).mp hu with rfl | rfl | rfl | rfl <;> simp)
    (fun u hu ↦ (hT u).mpr (by rcases hu with rfl | rfl <;> simp))
    (fun u hu ↦ (hT u).mpr (by rcases hu with rfl | rfl <;> simp)) (by intro u; simp; omega)

private lemma ratExtVal_two_sqAddConst_parity {c : ℤ} {v0 v1 : ℕ}
    (h0 : ∀ q : ℤ, (2 : ℤ) ^ v0 ∣ (2 * q) ^ 2 + c ∧ ¬ (2 : ℤ) ^ (v0 + 1) ∣ (2 * q) ^ 2 + c)
    (h1 : ∀ q : ℤ,
      (2 : ℤ) ^ v1 ∣ (2 * q + 1) ^ 2 + c ∧ ¬ (2 : ℤ) ^ (v1 + 1) ∣ (2 * q + 1) ^ 2 + c)
    (n : ℕ) :
    ratExtVal 2 (polySeq ((Polynomial.X ^ 2 + Polynomial.C c).map (algebraMap ℤ ℚ)) n) =
      if n % 2 = 0 then ((v0 : ℕ) : WithTop ℤ) else ((v1 : ℕ) : WithTop ℤ) := by
  have hs : polySeq ((Polynomial.X ^ 2 + Polynomial.C c).map (algebraMap ℤ ℚ)) n =
      (((n : ℤ) ^ 2 + c : ℤ) : ℚ) := by simp
  rw [hs]; split_ifs with hn
  · rw [ratExtVal_intCast_eq_iff_dvd, show (n : ℤ) = 2 * (n / 2 : ℕ) from by omega]; exact h0 _
  · rw [ratExtVal_intCast_eq_iff_dvd, show (n : ℤ) = 2 * (n / 2 : ℕ) + 1 from by omega]; exact h1 _

private lemma card_subtype_eq_two {α : Type*} {P : α → Prop} {x₀ x₁ : α} (h01 : x₀ ≠ x₁)
    (h : ∀ x, P x ↔ x = x₀ ∨ x = x₁) : Nat.card {x // P x} = 2 := by
  classical
  let e : {x // P x} ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = x₀ then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨x₀, (h x₀).mpr (.inl rfl)⟩ else ⟨x₁, (h x₁).mpr (.inr rfl)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        rcases (h x.1).mp x.2 with hx | hx <;> simp [hx, h01.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [h01.symm] }
  rw [Nat.card_congr e, Nat.card_fin]

end HigherDegreeExampleHelpers

section HigherDegreeExamples

/-! ### Worked higher-degree product examples -/

/-- Factor $X^2 + 4 \in \mathbb{Z}[X]$. -/
noncomputable def ex63SqAddFour : ℤ[X] := Polynomial.X ^ 2 + 4
/-- Factor $X^2 + 7 \in \mathbb{Z}[X]$. -/
noncomputable def ex63SqAddSeven : ℤ[X] := Polynomial.X ^ 2 + 7
/-- Product polynomial $(X^2 + 4)(X^2 + 7) \in \mathbb{Z}[X]$. -/
noncomputable def ex63Poly : ℤ[X] := ex63SqAddFour * ex63SqAddSeven
/-- Expanded form $(X^2 + 4)(X^2 + 7) = X^4 + 11X^2 + 28$. -/
theorem ex63_poly_eq : ex63Poly = Polynomial.X ^ 4 + 11 * Polynomial.X ^ 2 + 28 := by
  rw [ex63Poly, ex63SqAddFour, ex63SqAddSeven]; ring

/-- Existence, uniqueness, and first four binary digits of the two roots of $X^2 + 7$ in
$\mathbb{Z}_2$ ($\alpha_1 \equiv 5 \pmod{16}$ and $\alpha_2 = -\alpha_1 \equiv 11 \pmod{16}$). -/
theorem ex63_sqAddSeven_roots :
    ∃ α₁ α₂ : ℤ_[2], α₁ ^ 2 + 7 = 0 ∧ α₂ ^ 2 + 7 = 0 ∧ α₁ ≠ α₂ ∧
      α₁.appr 4 = 5 ∧ α₂.appr 4 = 11 ∧
      (∀ j < 4, α₁.digit j = ([1, 0, 1, 0] : List ℕ)[j]!) ∧
      (∀ j < 4, α₂.digit j = ([1, 1, 0, 1] : List ℕ)[j]!) ∧
      (∀ α : ℤ_[2],
        Polynomial.aeval (α : ℚ_[2]) (ex63SqAddSeven.map (algebraMap ℤ ℚ)) = 0 ↔
          α = α₁ ∨ α = α₂) := by
  have h2n : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [← PadicInt.norm_coe, show ((2 : ℤ_[2]) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl]
    exact Padic.norm_p
  have h5n : ‖(5 : ℤ_[2])‖ = 1 :=
    PadicInt.isUnit_iff.mp (PadicInt.isUnit_intCast_iff.mpr (by decide))
  have hfa : ex63SqAddSeven.aeval (5 : ℤ_[2]) = (2 : ℤ_[2]) ^ 5 := by
    simp only [ex63SqAddSeven, map_add, map_pow, Polynomial.aeval_X, map_ofNat]; norm_num
  have hda : ex63SqAddSeven.derivative.aeval (5 : ℤ_[2]) = (2 : ℤ_[2]) * 5 := by
    rw [show ex63SqAddSeven.derivative = 2 * Polynomial.X by simp [ex63SqAddSeven]]
    simp [map_ofNat]
  obtain ⟨α₁, hr1, hdist, -⟩ := hensels_lemma (show ‖ex63SqAddSeven.aeval (5 : ℤ_[2])‖ <
      ‖ex63SqAddSeven.derivative.aeval (5 : ℤ_[2])‖ ^ 2 by
    rw [hfa, hda, norm_pow, norm_mul, h2n, h5n]; norm_num)
  have hsq1 : α₁ ^ 2 + 7 = 0 := by
    simpa only [ex63SqAddSeven, map_add, map_pow, Polynomial.aeval_X, map_ofNat] using hr1
  rw [hda, norm_mul, h2n, h5n, mul_one] at hdist
  obtain ⟨s, hs⟩ := (PadicInt.norm_lt_one_iff_dvd (α₁ - 5)).mp (by linarith)
  obtain ⟨t, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd s).mp
    (by simp only [Nat.cast_ofNat] at hs; rw [hs, norm_mul, h2n] at hdist; linarith)
  simp only [Nat.cast_ofNat] at hs
  have hu5 : IsUnit (2 * t + 5 : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]; refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨q, hq⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hlt; simp only [Nat.cast_ofNat] at hq
    have h25 : (2 : ℤ_[2]) ∣ 5 := ⟨q - t, by linear_combination hq⟩
    linarith [h5n, (PadicInt.norm_lt_one_iff_dvd (5 : ℤ_[2])).mpr (by simpa using h25)]
  have hmul : (2 : ℤ_[2]) * ((2 * t + 5) * (α₁ - 5)) = (2 : ℤ_[2]) * (-(2 : ℤ_[2]) ^ 4) := by
    rw [← mul_assoc, show 2 * (2 * t + 5) = α₁ + 5 by linear_combination -hs]
    linear_combination hsq1
  have h16_1 : (2 : ℤ_[2]) ^ 4 ∣ α₁ - 5 :=
    hu5.dvd_mul_left.mp ⟨-1, by rw [mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ≠ 0) hmul]; ring⟩
  have hap1 : α₁.appr 4 = 5 := appr_eq_of_dvd_sub (by decide) h16_1
  let α₂ : ℤ_[2] := -α₁
  have hap2 : α₂.appr 4 = 11 := appr_eq_of_dvd_sub (by decide)
    ((show α₂ - 11 = -(α₁ - 5) - (2 : ℤ_[2]) ^ 4 by dsimp [α₂]; ring) ▸
      dvd_sub h16_1.neg_right dvd_rfl)
  refine ⟨α₁, α₂, hsq1, by simp [α₂, hsq1], fun h ↦ by have := congrArg (·.appr 4) h; omega,
    hap1, hap2, fun j hj ↦ by rw [digit_eq_baseDigit hap1 hj]; interval_cases j <;> decide,
    fun j hj ↦ by rw [digit_eq_baseDigit hap2 hj]; interval_cases j <;> decide, fun α ↦ ?_⟩
  rw [show Polynomial.aeval (α : ℚ_[2]) (ex63SqAddSeven.map (algebraMap ℤ ℚ)) = 0 ↔
      α ^ 2 + 7 = 0 by
    simp only [ex63SqAddSeven, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, map_add, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [← PadicInt.coe_eq_zero]; push_cast; rfl,
    show α ^ 2 + 7 = (α - α₁) * (α - α₂) by dsimp [α₂]; linear_combination hsq1,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma ex63_polySeq_sqAddFour :
    polySeq (ex63SqAddFour.map (algebraMap ℤ ℚ)) = sqAddFourSeq :=
  funext fun n ↦ by rw [polySeq_apply, sqAddFourSeq_apply]; simp [ex63SqAddFour]

/-- $X^2 + 4$ has no roots in $\mathbb{Z}_2$, and its $2$-adic valuation tree is finite. -/
theorem ex63_sqAddFour_no_roots_and_isFiniteTree :
    IsFiniteTree (polySeq (ex63SqAddFour.map (algebraMap ℤ ℚ))) 2 ∧
      ∀ α : ℤ_[2], Polynomial.aeval (α : ℚ_[2]) (ex63SqAddFour.map (algebraMap ℤ ℚ)) ≠ 0 :=
  have hfin : IsFiniteTree (polySeq (ex63SqAddFour.map (algebraMap ℤ ℚ))) 2 :=
    ex63_polySeq_sqAddFour ▸ treeNodes_x_sq_add_four_three_and_isFiniteTree.2
  ⟨hfin, fun α h0 ↦ hfin ((isInfiniteTree_iff_exists_isInfiniteBranch (by decide)).mpr
    ⟨_, isInfiniteBranch_appr_of_aeval_eq_zero (fun h ↦ by
      have := congrArg (fun P : ℚ[X] ↦ P.eval 0) h; norm_num [ex63SqAddFour] at this) h0⟩)⟩

/-- The $2$-adic valuation tree of $(n^2 + 4)(n^2 + 7)$ has exactly $2$ infinite branches, coming
from the two roots of $X^2 + 7$ in $\mathbb{Z}_2$. -/
theorem ex63_ncard_infiniteBranches :
    Nat.card
      {w : ℕ → ℕ // IsInfiniteBranch (polySeq (ex63Poly.map (algebraMap ℤ ℚ))) 2 w} = 2 := by
  rw [polySeq_ncard_infiniteBranches (fun h ↦ by
    have := congrArg (fun P : ℚ[X] ↦ P.eval 0) h; norm_num [ex63_poly_eq] at this)]
  obtain ⟨α₁, α₂, _, _, h12, _, _, _, _, hiff⟩ := ex63_sqAddSeven_roots
  refine card_subtype_eq_two h12 fun α ↦ ?_
  rw [ex63Poly, Polynomial.map_mul, map_mul, mul_eq_zero,
    or_iff_right (ex63_sqAddFour_no_roots_and_isFiniteTree.2 α), hiff α]

private lemma ratExtVal_two_sqAddSeven_val (n : ℕ) :
    (n % 2 = 0 → ratExtVal 2 (polySeq (ex63SqAddSeven.map (algebraMap ℤ ℚ)) n) = 0) ∧
    (n % 8 = 1 ∨ n % 8 = 7 →
      ratExtVal 2 (polySeq (ex63SqAddSeven.map (algebraMap ℤ ℚ)) n) = 3) ∧
    (n % 16 = 3 ∨ n % 16 = 13 →
      ratExtVal 2 (polySeq (ex63SqAddSeven.map (algebraMap ℤ ℚ)) n) = 4) := by
  rw [show polySeq (ex63SqAddSeven.map (algebraMap ℤ ℚ)) n = (((n : ℤ) ^ 2 + 7 : ℤ) : ℚ) by
    simp [ex63SqAddSeven]]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show (0 : WithTop ℤ) = ((0 : ℕ) : WithTop ℤ) from rfl, ratExtVal_intCast_eq_iff_dvd]
    exact ⟨one_dvd _, fun ⟨t, ht⟩ ↦ by
      have := (by rw [show (n : ℤ) = 2 * (n / 2 : ℕ) from by omega]; ring :
        (n : ℤ) ^ 2 + 7 = 2 * (2 * ((n / 2 : ℕ) : ℤ) ^ 2 + 3) + 1); omega⟩
  · rw [show (3 : WithTop ℤ) = ((3 : ℕ) : WithTop ℤ) from rfl, ratExtVal_intCast_eq_iff_dvd]
    have hm : (n : ℤ) = 8 * (n / 8 : ℕ) + (n % 8 : ℕ) := by omega
    rcases h with h | h <;> rw [h] at hm
    · exact ⟨⟨8 * ((n / 8 : ℕ) : ℤ) ^ 2 + 2 * (n / 8 : ℕ) + 1, by rw [hm]; ring⟩, fun ⟨t, ht⟩ ↦ by
        have := (by rw [hm]; ring :
          (n : ℤ) ^ 2 + 7 = 16 * (4 * ((n / 8 : ℕ) : ℤ) ^ 2 + (n / 8 : ℕ)) + 8); omega⟩
    · exact ⟨⟨8 * ((n / 8 : ℕ) : ℤ) ^ 2 + 14 * (n / 8 : ℕ) + 7, by rw [hm]; ring⟩, fun ⟨t, ht⟩ ↦ by
        have := (by rw [hm]; ring :
          (n : ℤ) ^ 2 + 7 = 16 * (4 * ((n / 8 : ℕ) : ℤ) ^ 2 + 7 * (n / 8 : ℕ) + 3) + 8); omega⟩
  · rw [show (4 : WithTop ℤ) = ((4 : ℕ) : WithTop ℤ) from rfl, ratExtVal_intCast_eq_iff_dvd]
    have hm : (n : ℤ) = 16 * (n / 16 : ℕ) + (n % 16 : ℕ) := by omega
    rcases h with h | h <;> rw [h] at hm
    · exact ⟨⟨16 * ((n / 16 : ℕ) : ℤ) ^ 2 + 6 * (n / 16 : ℕ) + 1, by rw [hm]; ring⟩, fun ⟨t, ht⟩ ↦
        by have := (by rw [hm]; ring : (n : ℤ) ^ 2 + 7 =
          32 * (8 * ((n / 16 : ℕ) : ℤ) ^ 2 + 3 * (n / 16 : ℕ)) + 16); omega⟩
    · exact ⟨⟨16 * ((n / 16 : ℕ) : ℤ) ^ 2 + 26 * (n / 16 : ℕ) + 11, by rw [hm]; ring⟩, fun ⟨t, ht⟩ ↦
        by have := (by rw [hm]; ring : (n : ℤ) ^ 2 + 7 =
          32 * (8 * ((n / 16 : ℕ) : ℤ) ^ 2 + 13 * (n / 16 : ℕ) + 5) + 16); omega⟩

private lemma ex63_levels_3_4 {S : ℕ → ℚ} (hnt2 : nonTerminatingTreeNodes S 2 2 = {1, 3})
    (h33 : IsNonTerminatingNode S 2 3 3) (h35 : IsNonTerminatingNode S 2 3 5)
    (h31 : IsTerminatingNode S 2 3 1) (h37 : IsTerminatingNode S 2 3 7)
    (h45 : IsNonTerminatingNode S 2 4 5) (h411 : IsNonTerminatingNode S 2 4 11)
    (h43 : IsTerminatingNode S 2 4 3) (h413 : IsTerminatingNode S 2 4 13) :
    (treeNodes S 2 3 = {1, 3, 5, 7} ∧ nonTerminatingTreeNodes S 2 3 = {3, 5} ∧
      terminatingTreeNodes S 2 3 = {1, 7}) ∧
    (treeNodes S 2 4 = {3, 5, 11, 13} ∧ nonTerminatingTreeNodes S 2 4 = {5, 11} ∧
      terminatingTreeNodes S 2 4 = {3, 13}) := by
  have htr3 : treeNodes S 2 3 = {1, 3, 5, 7} := by
    rw [treeNodes_succ_two_pair hnt2]; norm_num; ext b; simp; omega
  have h3 := split_two_four htr3 h33 h35 h31 h37 (fun u ↦ by simp; tauto) (by decide)
  have htr4 : treeNodes S 2 4 = {3, 5, 11, 13} := by
    rw [treeNodes_succ_two_pair h3.1]; norm_num; ext b; simp; omega
  exact ⟨⟨htr3, h3.1, h3.2⟩,
    ⟨htr4, split_two_four htr4 h45 h411 h43 h413 (fun u ↦ by simp; tauto) (by decide)⟩⟩

/-- Levels $0$ through $4$ of the $2$-adic valuation trees of $n^2 + 7$ and
$(n^2 + 4)(n^2 + 7) = n^4 + 11n^2 + 28$. -/
theorem ex63_tree_levels_0_to_4 :
    let S7 := polySeq (ex63SqAddSeven.map (algebraMap ℤ ℚ))
    let S := polySeq (ex63Poly.map (algebraMap ℤ ℚ))
    ((treeNodes S7 2 0 = {0} ∧ nonTerminatingTreeNodes S7 2 0 = {0}) ∧
     (treeNodes S7 2 1 = {0, 1} ∧ nonTerminatingTreeNodes S7 2 1 = {1} ∧
       terminatingTreeNodes S7 2 1 = {0} ∧ IsTerminatingWithVal S7 2 1 0 0) ∧
     (treeNodes S7 2 2 = {1, 3} ∧ nonTerminatingTreeNodes S7 2 2 = {1, 3} ∧
       terminatingTreeNodes S7 2 2 = ∅) ∧
     (treeNodes S7 2 3 = {1, 3, 5, 7} ∧ nonTerminatingTreeNodes S7 2 3 = {3, 5} ∧
       terminatingTreeNodes S7 2 3 = {1, 7} ∧
       IsTerminatingWithVal S7 2 3 1 3 ∧ IsTerminatingWithVal S7 2 3 7 3) ∧
     (treeNodes S7 2 4 = {3, 5, 11, 13} ∧ nonTerminatingTreeNodes S7 2 4 = {5, 11} ∧
       terminatingTreeNodes S7 2 4 = {3, 13} ∧
       IsTerminatingWithVal S7 2 4 3 4 ∧ IsTerminatingWithVal S7 2 4 13 4)) ∧
    ((treeNodes S 2 0 = {0} ∧ nonTerminatingTreeNodes S 2 0 = {0}) ∧
     (treeNodes S 2 1 = {0, 1} ∧ nonTerminatingTreeNodes S 2 1 = {0, 1} ∧
       terminatingTreeNodes S 2 1 = ∅) ∧
     (treeNodes S 2 2 = {0, 1, 2, 3} ∧ nonTerminatingTreeNodes S 2 2 = {1, 3} ∧
       terminatingTreeNodes S 2 2 = {0, 2} ∧
       IsTerminatingWithVal S 2 2 0 2 ∧ IsTerminatingWithVal S 2 2 2 3) ∧
     (treeNodes S 2 3 = {1, 3, 5, 7} ∧ nonTerminatingTreeNodes S 2 3 = {3, 5} ∧
       terminatingTreeNodes S 2 3 = {1, 7} ∧
       IsTerminatingWithVal S 2 3 1 3 ∧ IsTerminatingWithVal S 2 3 7 3) ∧
     (treeNodes S 2 4 = {3, 5, 11, 13} ∧ nonTerminatingTreeNodes S 2 4 = {5, 11} ∧
       terminatingTreeNodes S 2 4 = {3, 13} ∧
       IsTerminatingWithVal S 2 4 3 4 ∧ IsTerminatingWithVal S 2 4 13 4)) := by
  intro S7 S
  obtain ⟨α₁, α₂, hsq1, hsq2, -, hap1, hap2, -, -, -⟩ := ex63_sqAddSeven_roots
  have h7_ae : Polynomial.aeval α₁ ex63SqAddSeven = 0 ∧ Polynomial.aeval α₂ ex63SqAddSeven = 0 := by
    simp only [ex63SqAddSeven, map_add, map_pow, Polynomial.aeval_X, map_ofNat]; exact ⟨hsq1, hsq2⟩
  have h7_ne : ex63SqAddSeven ≠ 0 := fun h ↦ by
    have := congrArg (fun P : ℤ[X] ↦ P.eval 0) h; norm_num [ex63SqAddSeven] at this
  have h7_nt : ∀ {k u}, k ≤ 4 → (u = 5 % 2 ^ k ∨ u = 11 % 2 ^ k) →
      IsNonTerminatingNode S7 2 k u := by
    intro k u hk hu
    have h1 : (∏ _ : Fin 1, ex63SqAddSeven) = ex63SqAddSeven := Fin.prod_univ_one _
    have go : ∀ {α : ℤ_[2]}, Polynomial.aeval α ex63SqAddSeven = 0 →
        α.appr k ∈ nonTerminatingTreeNodes S7 2 k := fun h ↦ by
      have hm := (intPolyProd_isNonTerminating_of_root (p := 2)
        (g := fun _ : Fin 1 ↦ ex63SqAddSeven) (fun h0 ↦ h7_ne (h1 ▸ h0)) (j := 0) h).1 k
      rwa [h1] at hm
    rcases hu with rfl | rfl
    · exact (appr_le_of_appr_eq hap1 hk ▸ go h7_ae.1).2
    · exact (appr_le_of_appr_eq hap2 hk ▸ go h7_ae.2).2
  let mk7 (k u : ℕ) (v : ℤ) (h : ∀ n, ratExtVal 2 (S7 (u + n * 2 ^ k)) = (v : WithTop ℤ)) :
      IsTerminatingWithVal S7 2 k u v := isTerminatingWithVal_iff_ratExtVal.mpr h
  have h7t1 := mk7 1 0 0 fun _ ↦ (ratExtVal_two_sqAddSeven_val _).1 (by omega)
  have h7t3a := mk7 3 1 3 fun _ ↦ (ratExtVal_two_sqAddSeven_val _).2.1 (.inl (by omega))
  have h7t3b := mk7 3 7 3 fun _ ↦ (ratExtVal_two_sqAddSeven_val _).2.1 (.inr (by omega))
  have h7t4a := mk7 4 3 4 fun _ ↦ (ratExtVal_two_sqAddSeven_val _).2.2 (.inl (by omega))
  have h7t4b := mk7 4 13 4 fun _ ↦ (ratExtVal_two_sqAddSeven_val _).2.2 (.inr (by omega))
  let mk_nt0 : ∀ {S : ℕ → ℚ}, IsNonTerminatingNode S 2 0 0 →
      nonTerminatingTreeNodes S 2 0 = {0} := fun {S} h ↦ by
    ext u; exact ⟨fun x ↦ treeNodes_zero S 2 ▸ x.1, by rintro rfl; exact ⟨rfl, h⟩⟩
  have h7_nt0 := mk_nt0 (h7_nt (by decide) (.inl rfl))
  have h7_tr1 : treeNodes S7 2 1 = {0, 1} := by rw [treeNodes_succ_two_singleton h7_nt0]; norm_num
  have h7_1 := split_level {1} {0} h7_tr1 (by rintro u rfl; exact h7_nt (by decide) (.inl rfl))
    (by rintro u rfl; exact h7t1.isTerminatingNode)
    (fun u hu ↦ by rcases hu with rfl | rfl <;> simp) (by simp) (by simp) (by simp)
  have h7_tr2 : treeNodes S7 2 2 = {1, 3} := by rw [treeNodes_succ_two_singleton h7_1.1]; norm_num
  have h7_2 := split_level {1, 3} ∅ h7_tr2
    (by rintro u (rfl | rfl); exacts [h7_nt (by decide) (.inl rfl), h7_nt (by decide) (.inr rfl)])
    (by simp) (fun u hu ↦ Or.inl hu) (fun u ↦ id) (by simp) (by simp)
  have h7_34 := ex63_levels_3_4 h7_2.1 (h7_nt (by decide) (.inr rfl)) (h7_nt (by decide) (.inl rfl))
    h7t3a.isTerminatingNode h7t3b.isTerminatingNode (h7_nt (by decide) (.inl rfl))
    (h7_nt (by decide) (.inr rfl)) h7t4a.isTerminatingNode h7t4b.isTerminatingNode
  let g : Fin 2 → ℤ[X] := ![ex63SqAddFour, ex63SqAddSeven]
  have hprod : (∏ i : Fin 2, g i) = ex63Poly := by rw [Fin.prod_univ_two]; rfl
  have hg_ne : (∏ i : Fin 2, g i) ≠ 0 := fun h0 ↦ by
    rw [hprod] at h0; have := congrArg (fun P : ℤ[X] ↦ P.eval 0) h0; norm_num [ex63_poly_eq] at this
  have hSp : ∀ {k u}, k ≤ 4 → (u = 5 % 2 ^ k ∨ u = 11 % 2 ^ k) →
      IsNonTerminatingNode S 2 k u := by
    intro k u hk hu
    have go : ∀ {α : ℤ_[2]}, Polynomial.aeval α ex63SqAddSeven = 0 →
        α.appr k ∈ nonTerminatingTreeNodes S 2 k := fun h ↦ by
      have hm := (intPolyProd_isNonTerminating_of_root (p := 2) (g := g) hg_ne (j := 1) h).1 k
      rwa [hprod] at hm
    rcases hu with rfl | rfl
    · exact (appr_le_of_appr_eq hap1 hk ▸ go h7_ae.1).2
    · exact (appr_le_of_appr_eq hap2 hk ▸ go h7_ae.2).2
  have ht_go : ∀ (k u : ℕ) {k0 k1 : ℕ} {v0 v1 : ℤ}, k0 ≤ k → k1 ≤ k →
      IsTerminatingWithVal (polySeq (ex63SqAddFour.map (algebraMap ℤ ℚ))) 2 k0 (u % 2 ^ k0) v0 →
      IsTerminatingWithVal S7 2 k1 (u % 2 ^ k1) v1 → IsTerminatingWithVal S 2 k u (v0 + v1) :=
    fun k u k0 k1 v0 v1 hk0 hk1 h0 h1 ↦ by
      have h : ∀ i : Fin 2, ![k0, k1] i ≤ k ∧ IsTerminatingWithVal
          (polySeq ((g i).map (algebraMap ℤ ℚ))) 2 (![k0, k1] i) (u % 2 ^ (![k0, k1] i))
            (![v0, v1] i) := fun i ↦ by fin_cases i; exacts [⟨hk0, h0⟩, ⟨hk1, h1⟩]
      simpa [hprod, S] using ((intPolyProd_isTerminatingNode_of_ancestors g k u).2 h).1
  let s4 := ex63_polySeq_sqAddFour.symm
  have ⟨ht20, ht22⟩ := And.intro
    (ht_go 2 0 (by decide) (by decide) (s4 ▸ treeNodes_x_sq_add_four_two.2.2.2.1) h7t1)
    (ht_go 2 2 (by decide) (by decide) (s4 ▸ treeNodes_x_sq_add_four_two.2.2.2.2) h7t1)
  have ⟨ht31, ht37⟩ := And.intro
    (ht_go 3 1 (by decide) (by decide) (s4 ▸ treeNodes_x_sq_add_four_one.2.2.2.1) h7t3a)
    (ht_go 3 7 (by decide) (by decide) (s4 ▸ treeNodes_x_sq_add_four_one.2.2.2.1) h7t3b)
  have ⟨ht43, ht413⟩ := And.intro
    (ht_go 4 3 (by decide) (by decide) (s4 ▸ treeNodes_x_sq_add_four_one.2.2.2.1) h7t4a)
    (ht_go 4 13 (by decide) (by decide) (s4 ▸ treeNodes_x_sq_add_four_one.2.2.2.1) h7t4b)
  have hnt10 : IsNonTerminatingNode S 2 1 0 := ⟨0, 1, by
    rw [show ratExtVal 2 (S (0 + 0 * 2 ^ 1)) = ((2 : ℕ) : WithTop ℤ) from by
        rw [show S (0 + 0 * 2 ^ 1) = ((28 : ℤ) : ℚ) by simp [S, ex63_poly_eq],
          ratExtVal_intCast_eq_iff_dvd]; decide,
      show ratExtVal 2 (S (0 + 1 * 2 ^ 1)) = ((3 : ℕ) : WithTop ℤ) from by
        rw [show S (0 + 1 * 2 ^ 1) = ((88 : ℤ) : ℚ) by simp [S, ex63_poly_eq]; norm_num,
          ratExtVal_intCast_eq_iff_dvd]; decide]; decide⟩
  have hnt0 := mk_nt0 (hSp (by decide) (.inl rfl))
  have htr1 : treeNodes S 2 1 = {0, 1} := by rw [treeNodes_succ_two_singleton hnt0]; norm_num
  have h_1 := split_level {0, 1} ∅ htr1
    (by rintro u (rfl | rfl); exacts [hnt10, hSp (by decide) (.inl rfl)])
    (by simp) (fun u hu ↦ Or.inl hu) (fun u ↦ id) (by simp) (by simp)
  have htr2 : treeNodes S 2 2 = {0, 1, 2, 3} := by
    rw [treeNodes_succ_two_pair h_1.1]; norm_num; ext b; simp; omega
  have h_2 := split_two_four htr2 (hSp (by decide) (.inl rfl)) (hSp (by decide) (.inr rfl))
    ht20.isTerminatingNode ht22.isTerminatingNode (fun u ↦ by simp; tauto) (by decide)
  have h_34 := ex63_levels_3_4 h_2.1 (hSp (by decide) (.inr rfl)) (hSp (by decide) (.inl rfl))
    ht31.isTerminatingNode ht37.isTerminatingNode (hSp (by decide) (.inl rfl))
    (hSp (by decide) (.inr rfl)) ht43.isTerminatingNode ht413.isTerminatingNode
  exact ⟨⟨⟨treeNodes_zero S7 2, h7_nt0⟩, ⟨h7_tr1, h7_1.1, h7_1.2, h7t1⟩,
      ⟨h7_tr2, h7_2.1, h7_2.2⟩, ⟨h7_34.1.1, h7_34.1.2.1, h7_34.1.2.2, h7t3a, h7t3b⟩,
      ⟨h7_34.2.1, h7_34.2.2.1, h7_34.2.2.2, h7t4a, h7t4b⟩⟩,
    ⟨⟨treeNodes_zero S 2, hnt0⟩, ⟨htr1, h_1.1, h_1.2⟩, ⟨htr2, h_2.1, h_2.2, ht20, ht22⟩,
      ⟨h_34.1.1, h_34.1.2.1, h_34.1.2.2, ht31, ht37⟩,
      ⟨h_34.2.1, h_34.2.2.1, h_34.2.2.2, ht43, ht413⟩⟩⟩

/-- Erratum counterexample: at level $4$ of the $2$-adic valuation tree of $(n^2+4)(n^2+7)$,
the node $2^4 n + 2^2 + 1$ ($5$) is non-terminating (since $(5^2+4)(5^2+7) = 928 = 2^5 \cdot 29$
has valuation $5$ whereas $(21^2+4)(21^2+7) = 199360 = 2^6 \cdot 3115$ has valuation $6$); the
node at level $4$ terminating with valuation $4$ is $2^4 n + 2^3 + 2^2 + 1$ ($13$). -/
theorem erratum_example_6_3_node_five_nonterminating :
    let S := polySeq (ex63Poly.map (algebraMap ℤ ℚ))
    5 ∈ nonTerminatingTreeNodes S 2 4 ∧ ¬ IsTerminatingNode S 2 4 5 ∧
      ratExtVal 2 (S (5 + 0 * 2 ^ 4)) = 5 ∧ ratExtVal 2 (S (5 + 1 * 2 ^ 4)) = 6 ∧
      13 ∈ terminatingTreeNodes S 2 4 ∧ IsTerminatingWithVal S 2 4 13 4 := by
  intro S; have hl4 := ex63_tree_levels_0_to_4.2.2.2.2.2
  have h5 : 5 ∈ nonTerminatingTreeNodes S 2 4 := by rw [hl4.2.1]; simp
  refine ⟨h5, isNonTerminatingNode_iff_not_isTerminatingNode.mp h5.2,
    by rw [show S (5 + 0 * 2 ^ 4) = ((928 : ℤ) : ℚ) by simp [S, ex63_poly_eq]; norm_num,
      show (5 : WithTop ℤ) = ((5 : ℕ) : WithTop ℤ) from rfl, ratExtVal_intCast_eq_iff_dvd]; decide,
    by rw [show S (5 + 1 * 2 ^ 4) = ((199360 : ℤ) : ℚ) by simp [S, ex63_poly_eq]; norm_num,
      show (6 : WithTop ℤ) = ((6 : ℕ) : WithTop ℤ) from rfl, ratExtVal_intCast_eq_iff_dvd]; decide,
    by rw [hl4.2.2.1]; simp, hl4.2.2.2.2⟩

/-- Factor $X^2 + 1 \in \mathbb{Z}[X]$. -/
noncomputable def ex65SqAddOne : ℤ[X] := Polynomial.X ^ 2 + 1
/-- Factor $X^2 + 2 \in \mathbb{Z}[X]$. -/
noncomputable def ex65SqAddTwo : ℤ[X] := Polynomial.X ^ 2 + 2
/-- Product polynomial $(X^2 + 1)(X^2 + 2) \in \mathbb{Z}[X]$. -/
noncomputable def ex65Poly : ℤ[X] := ex65SqAddOne * ex65SqAddTwo
/-- Expanded form $(X^2 + 1)(X^2 + 2) = X^4 + 3X^2 + 2$. -/
theorem ex65_poly_eq : ex65Poly = Polynomial.X ^ 4 + 3 * Polynomial.X ^ 2 + 2 := by
  rw [ex65Poly, ex65SqAddOne, ex65SqAddTwo]; ring

private lemma ex65_factor_tree {S : ℕ → ℚ} {v0 v1 : ℕ} (hne : v0 ≠ v1)
    (hv : ∀ n : ℕ, ratExtVal 2 (S n) = if n % 2 = 0 then (v0 : WithTop ℤ) else v1) :
    nonTerminatingTreeNodes S 2 0 = {0} ∧ treeNodes S 2 1 = {0, 1} ∧
      nonTerminatingTreeNodes S 2 1 = ∅ ∧ terminatingTreeNodes S 2 1 = {0, 1} ∧
      IsTerminatingWithVal S 2 1 0 v0 ∧ IsTerminatingWithVal S 2 1 1 v1 ∧
      treeNodes S 2 2 = ∅ ∧ IsFiniteTree S 2 := by
  have ht0 : IsTerminatingWithVal S 2 1 0 v0 :=
    isTerminatingWithVal_iff_ratExtVal.mpr fun n ↦ by rw [hv, ite_eq_left (by omega)]; rfl
  have ht1 : IsTerminatingWithVal S 2 1 1 v1 :=
    isTerminatingWithVal_iff_ratExtVal.mpr fun n ↦ by rw [hv, ite_eq_right (by omega)]; rfl
  have hnt0 : nonTerminatingTreeNodes S 2 0 = {0} := by
    ext u; exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, 0, 1, by simpa [hv] using hne⟩⟩
  have htr1 : treeNodes S 2 1 = {0, 1} := by rw [treeNodes_succ_two_singleton hnt0]; norm_num
  have h1 := split_level ∅ {0, 1} htr1 (by simp)
    (by rintro u (rfl | rfl); exacts [ht0.isTerminatingNode, ht1.isTerminatingNode])
    (fun u hu ↦ Or.inr hu) (by simp) (fun u ↦ id) (by simp)
  exact ⟨hnt0, htr1, h1.1, h1.2, ht0, ht1,
    by rw [treeNodes_succ_eq_of_nt h1.1]; simp, isFiniteTree_iff_exists_empty.mpr ⟨1, h1.1⟩⟩

/-- Non-terminating nodes can become terminating at an earlier level upon multiplication: at
$p = 2$, both $n^2 + 1$ and $n^2 + 2$ have finite trees of depth $1$ (terminating at $\{0, 1\}$ with
valuations $0, 1$ and $1, 0$, respectively), whereas their product $(n^2 + 1)(n^2 + 2)$ terminates
immediately at the root node $\{0\}$ at level $0$ with constant valuation $1$. -/
theorem ex65_factors_tree_and_remark_6_4 :
    let S1 := polySeq (ex65SqAddOne.map (algebraMap ℤ ℚ))
    let S2 := polySeq (ex65SqAddTwo.map (algebraMap ℤ ℚ))
    let S := polySeq (ex65Poly.map (algebraMap ℤ ℚ))
    (nonTerminatingTreeNodes S1 2 0 = {0} ∧ treeNodes S1 2 1 = {0, 1} ∧
      nonTerminatingTreeNodes S1 2 1 = ∅ ∧ terminatingTreeNodes S1 2 1 = {0, 1} ∧
      IsTerminatingWithVal S1 2 1 0 0 ∧ IsTerminatingWithVal S1 2 1 1 1 ∧
      treeNodes S1 2 2 = ∅ ∧ IsFiniteTree S1 2) ∧
    (nonTerminatingTreeNodes S2 2 0 = {0} ∧ treeNodes S2 2 1 = {0, 1} ∧
      nonTerminatingTreeNodes S2 2 1 = ∅ ∧ terminatingTreeNodes S2 2 1 = {0, 1} ∧
      IsTerminatingWithVal S2 2 1 0 1 ∧ IsTerminatingWithVal S2 2 1 1 0 ∧
      treeNodes S2 2 2 = ∅ ∧ IsFiniteTree S2 2) ∧
    (treeNodes S 2 0 = {0} ∧ nonTerminatingTreeNodes S 2 0 = ∅ ∧
      terminatingTreeNodes S 2 0 = {0} ∧ IsTerminatingWithVal S 2 0 0 1 ∧
      treeNodes S 2 1 = ∅ ∧ IsFiniteTree S 2) := by
  intro S1 S2 S
  have hv1 : ∀ n : ℕ, ratExtVal 2 (S1 n) = if n % 2 = 0 then (0 : WithTop ℤ) else 1 :=
    ratExtVal_two_sqAddConst_parity (c := 1) (v0 := 0) (v1 := 1)
      (fun q ↦ ⟨one_dvd _, fun ⟨t, ht⟩ ↦ by
        have := (by ring : (2 * q) ^ 2 + 1 = 2 * (2 * q ^ 2) + 1); omega⟩)
      (fun q ↦ ⟨⟨2 * q ^ 2 + 2 * q + 1, by ring⟩, fun ⟨t, ht⟩ ↦ by
        have := (by ring : (2 * q + 1) ^ 2 + 1 = 4 * (q ^ 2 + q) + 2); omega⟩)
  have hv2 : ∀ n : ℕ, ratExtVal 2 (S2 n) = if n % 2 = 0 then (1 : WithTop ℤ) else 0 :=
    ratExtVal_two_sqAddConst_parity (c := 2) (v0 := 1) (v1 := 0)
      (fun q ↦ ⟨⟨2 * q ^ 2 + 1, by ring⟩, fun ⟨t, ht⟩ ↦ by
        have := (by ring : (2 * q) ^ 2 + 2 = 4 * q ^ 2 + 2); omega⟩)
      (fun q ↦ ⟨one_dvd _, fun ⟨t, ht⟩ ↦ by
        have := (by ring : (2 * q + 1) ^ 2 + 2 = 2 * (2 * q ^ 2 + 2 * q + 1) + 1); omega⟩)
  have hSt : IsTerminatingWithVal S 2 0 0 1 := isTerminatingWithVal_iff_ratExtVal.mpr fun n ↦ by
    simp only [zero_add, pow_zero, mul_one]
    rw [show S n = S1 n * S2 n by simp [S, S1, S2, ex65Poly], ratExtVal_mul, hv1, hv2]
    split_ifs <;> rfl
  have hS_0 := split_level ∅ {0} (treeNodes_zero S 2) (by simp)
    (by rintro u rfl; exact hSt.isTerminatingNode) (fun u hu ↦ Or.inr hu) (by simp)
    (fun u ↦ id) (by simp)
  exact ⟨ex65_factor_tree (by decide) hv1, ex65_factor_tree (by decide) hv2,
    ⟨rfl, hS_0.1, hS_0.2, hSt, by rw [treeNodes_succ_eq_of_nt hS_0.1]; simp,
      isFiniteTree_iff_exists_empty.mpr ⟨0, hS_0.1⟩⟩⟩

end HigherDegreeExamples

end Papers.arxiv_2308_11718
