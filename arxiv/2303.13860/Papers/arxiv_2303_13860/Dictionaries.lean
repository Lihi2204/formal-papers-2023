module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhusudan Kumar Sinha, Arun Pachai Kannu,
   "Generalized Sparse Regression Codes for Short Block Lengths", arXiv:2303.13860 (v1),
   https://arxiv.org/abs/2303.13860v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.MutuallyUnbiasedBases
public import PaperLib.InformationTheory.Coding.GoldSequence
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2303_13860.Encoding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dictionary Matrix Constructions: Mutual Coherence, Gold Codes, and MUBs

Formalization of Section III of Sinha and Kannu, *Generalized Sparse
Regression Codes for Short Block Lengths* (`arXiv:2303.13860v1`), covering:

1. **Dictionary mutual coherence**: finite `Finset.offDiag.sup'` formula for
   `Matrix.colMutualCoherence`, its unit-norm-column simplification
   `colMutualCoherence_eq_sup_of_hasUnitNormCols`, and its equivalence with
   `Matrix.mutualCoherence` over `ℝ`.
2. **Section III-A Gold code dictionaries**: `goldDictionary` and standard-basis-augmented
   `goldAugmentedDictionary` (`N = 2^n - 1`, `L = 2^(2n)`), cyclic-shift correspondence via
   `InformationTheory.goldColEquiv`, three-valued cross-correlation spectrum
   `{-1/N, -t(n)/N, (t(n)-2)/N}`, coherence `t(n)/N` for `3 ≤ n` with `¬ 4 ∣ n`, odd-vs-even
   `t(n)` comparison, `N * (N + 1)^2` bit storage (`goldAugmentedDictionary_storage_bits`),
   explicit domain-restriction counterexamples for `n ∈ {1, 2}` (`gold_coh_gt_one_of_le_two`) and
   `n = 4` (`gold_four_gf16_counterexample`), and the `n = 7` (`N = 127, L = 16384`) parameter
   verification.
3. **Section III-B mutually unbiased bases (MUBs)**: stacked `mubDictionary` (`Matrix.stackMUB`),
   `HasUnitNormCols` and `μ = 1 / √N`, the Wootters--Fields upper bound `Q(N) ≤ N` (excluding the
   standard basis) and prime-power equality `Q(N) = N`, power-of-two four-sign MUB dictionaries
   with `2 * N^3` bit storage (`mub_fourSign_storage_bits`), complete proof of the Section III-B
   root-of-unity inner-product conjecture (`\eqref{innerProdsMUB}`) for all `n ≥ 1`
   (`mub_inner_prod_rootOfUnity_conj_proved`), SPA sub-block bounds `N^2 / (2K) < L_k`, and
   concrete witnesses for `N ∈ {4, 8, 64}`.
-/

public section

namespace Papers.arxiv_2303_13860

open scoped InnerProductSpace Matrix

/-! ### 1. Dictionary mutual coherence and unit-norm column simplifications -/

section MutualCoherence

private lemma norm_frameCol_submatrix {𝕜 I I' J J' : Type*} [RCLike 𝕜]
    [Fintype I] [Fintype I'] (A : Matrix I J 𝕜) (e₁ : I' ≃ I) (e₂ : J' → J) (j : J') :
    ‖Matrix.frameCol (A.submatrix e₁ e₂) j‖ = ‖Matrix.frameCol A (e₂ j)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Matrix.frameCol_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl

private lemma inner_frameCol_submatrix {𝕜 I I' J J' : Type*} [RCLike 𝕜]
    [Fintype I] [Fintype I'] (A : Matrix I J 𝕜) (e₁ : I' ≃ I) (e₂ : J' → J) (j₁ j₂ : J') :
    ⟪Matrix.frameCol (A.submatrix e₁ e₂) j₁, Matrix.frameCol (A.submatrix e₁ e₂) j₂⟫_𝕜 =
      ⟪Matrix.frameCol A (e₂ j₁), Matrix.frameCol A (e₂ j₂)⟫_𝕜 := by
  simp only [PiLp.inner_apply, Matrix.frameCol_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl

private lemma hasUnitNormCols_submatrix {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I]
    {N L : ℕ} {A : Matrix I J 𝕜} (hA : ∀ j : J, ‖Matrix.frameCol A j‖ = 1)
    (e₁ : Fin N ≃ I) (e₂ : Fin L → J) : HasUnitNormCols (A.submatrix e₁ e₂) := by
  rw [hasUnitNormCols_def]
  intro j
  exact (norm_frameCol_submatrix A e₁ e₂ j).trans (hA (e₂ j))

private lemma colMutualCoherence_submatrix_equiv {𝕜 I I' J J' : Type*} [RCLike 𝕜]
    [Fintype I] [Fintype I'] (A : Matrix I J 𝕜) (e₁ : I' ≃ I) (e₂ : J' ≃ J) :
    (A.submatrix e₁ e₂).colMutualCoherence = A.colMutualCoherence := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.colMutualCoherence_le_iff _ (Matrix.colMutualCoherence_nonneg A)]
    intro j₁ j₂ hj
    rw [inner_frameCol_submatrix, norm_frameCol_submatrix, norm_frameCol_submatrix]
    by_cases h0 : ‖Matrix.frameCol A (e₂ j₁)‖ * ‖Matrix.frameCol A (e₂ j₂)‖ = 0
    · rw [h0, div_zero]
      exact Matrix.colMutualCoherence_nonneg A
    · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0)), ← mul_assoc]
      exact Matrix.norm_inner_frameCol_le_colMutualCoherence A (e₂.injective.ne hj)
  · rw [Matrix.colMutualCoherence_le_iff _ (Matrix.colMutualCoherence_nonneg _)]
    intro j₁ j₂ hj
    have hnorm (j : J) : ‖Matrix.frameCol A j‖ =
        ‖Matrix.frameCol (A.submatrix e₁ e₂) (e₂.symm j)‖ := by
      rw [norm_frameCol_submatrix, e₂.apply_symm_apply]
    have hinn : ⟪Matrix.frameCol A j₁, Matrix.frameCol A j₂⟫_𝕜 =
        ⟪Matrix.frameCol (A.submatrix e₁ e₂) (e₂.symm j₁),
          Matrix.frameCol (A.submatrix e₁ e₂) (e₂.symm j₂)⟫_𝕜 := by
      rw [inner_frameCol_submatrix, e₂.apply_symm_apply, e₂.apply_symm_apply]
    rw [hinn, hnorm j₁, hnorm j₂]
    by_cases h0 : ‖Matrix.frameCol (A.submatrix e₁ e₂) (e₂.symm j₁)‖ *
        ‖Matrix.frameCol (A.submatrix e₁ e₂) (e₂.symm j₂)‖ = 0
    · rw [h0, div_zero]
      exact Matrix.colMutualCoherence_nonneg _
    · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0)), ← mul_assoc]
      exact Matrix.norm_inner_frameCol_le_colMutualCoherence _ (e₂.symm.injective.ne hj)

/-- Off-diagonal index pairs of a finite nontrivial type are nonempty. -/
lemma offDiag_nonempty_of_nontrivial {J : Type*} [Fintype J]
    [Nontrivial J] : (Finset.univ : Finset J).offDiag.Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne J
  exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩

/-- Off-diagonal index pairs of `Fin L` are nonempty whenever `2 ≤ L`. -/
lemma offDiag_fin_nonempty {L : ℕ} (hL : 2 ≤ L) :
    (Finset.univ : Finset (Fin L)).offDiag.Nonempty := by
  have : Nontrivial (Fin L) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact offDiag_nonempty_of_nontrivial

/-- Finite `max_{p ≠ q}` characterization of `Matrix.colMutualCoherence` on any `[Nontrivial J]`
column index type (paper Section III, line 815). -/
theorem colMutualCoherence_eq_sup'_offDiag {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I]
    [Fintype J] [Nontrivial J] (A : Matrix I J 𝕜) :
    A.colMutualCoherence =
      (Finset.univ : Finset J).offDiag.sup' offDiag_nonempty_of_nontrivial
        (fun pq ↦ ‖⟪Matrix.frameCol A pq.1, Matrix.frameCol A pq.2⟫_𝕜‖ /
          (‖Matrix.frameCol A pq.1‖ * ‖Matrix.frameCol A pq.2‖)) := by
  let S := (Finset.univ : Finset J).offDiag
  let f : J × J → ℝ := fun pq ↦
    ‖⟪Matrix.frameCol A pq.1, Matrix.frameCol A pq.2⟫_𝕜‖ /
      (‖Matrix.frameCol A pq.1‖ * ‖Matrix.frameCol A pq.2‖)
  obtain ⟨pq₀, hpq₀⟩ := offDiag_nonempty_of_nontrivial (J := J)
  have hnonneg : 0 ≤ S.sup' offDiag_nonempty_of_nontrivial f :=
    le_trans (by positivity : 0 ≤ f pq₀) (Finset.le_sup' f hpq₀)
  refine le_antisymm ?_ ?_
  · rw [Matrix.colMutualCoherence_le_iff A hnonneg]
    intro p q hpq
    exact Finset.le_sup' f
      (show (p, q) ∈ S by
        rw [Finset.mem_offDiag]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hpq⟩)
  · refine Finset.sup'_le offDiag_nonempty_of_nontrivial f fun pq hpq ↦ ?_
    have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
    exact (Matrix.colMutualCoherence_le_iff A (Matrix.colMutualCoherence_nonneg A)).mp
      le_rfl pq.1 pq.2 hne

/-- Finite `Fin L` characterization of `Matrix.colMutualCoherence` for `2 ≤ L`. -/
theorem colMutualCoherence_fin_eq_sup' {N L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin N) (Fin L) 𝕜) (hL : 2 ≤ L) :
    A.colMutualCoherence =
      (Finset.univ : Finset (Fin L)).offDiag.sup' (offDiag_fin_nonempty hL)
        (fun pq ↦ ‖⟪Matrix.frameCol A pq.1, Matrix.frameCol A pq.2⟫_𝕜‖ /
          (‖Matrix.frameCol A pq.1‖ * ‖Matrix.frameCol A pq.2‖)) := by
  have : Nontrivial (Fin L) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  exact colMutualCoherence_eq_sup'_offDiag A

/-- Upper-bound characterization of `Matrix.colMutualCoherence` for unit-norm column dictionaries
(valid for every `N, L : ℕ`). -/
theorem colMutualCoherence_le_iff_of_hasUnitNormCols {N L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin L) 𝕜} (hA : HasUnitNormCols A) {C : ℝ} (hC : 0 ≤ C) :
    A.colMutualCoherence ≤ C ↔
      ∀ p q : Fin L, p ≠ q → ‖⟪Matrix.frameCol A p, Matrix.frameCol A q⟫_𝕜‖ ≤ C := by
  rw [hasUnitNormCols_def] at hA
  rw [Matrix.colMutualCoherence_le_iff A hC]
  refine forall₃_congr fun p q _ ↦ ?_
  rw [hA p, hA q, mul_one, div_one]

/-- When a dictionary matrix `A` has unit-norm columns (`HasUnitNormCols A`) and `2 ≤ L`,
`Matrix.colMutualCoherence A` simplifies to `max_{p ≠ q} ‖⟪a_p, a_q⟫‖`. -/
theorem colMutualCoherence_eq_sup_of_hasUnitNormCols {N L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin L) 𝕜} (hA : HasUnitNormCols A) (hL : 2 ≤ L) :
    A.colMutualCoherence =
      (Finset.univ : Finset (Fin L)).offDiag.sup' (offDiag_fin_nonempty hL)
        (fun pq ↦ ‖⟪Matrix.frameCol A pq.1, Matrix.frameCol A pq.2⟫_𝕜‖) := by
  rw [hasUnitNormCols_def] at hA
  rw [colMutualCoherence_fin_eq_sup' A hL]
  refine Finset.sup'_congr (offDiag_fin_nonempty hL) rfl fun pq _ ↦ ?_
  rw [hA pq.1, hA pq.2, mul_one, div_one]

/-- Gram-matrix formulation of `colMutualCoherence_eq_sup_of_hasUnitNormCols`:
`μ(A) = max_{p ≠ q} ‖(Aᴴ * A) p q‖`. -/
theorem colMutualCoherence_eq_sup_gram_of_hasUnitNormCols {N L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin L) 𝕜} (hA : HasUnitNormCols A) (hL : 2 ≤ L) :
    A.colMutualCoherence =
      (Finset.univ : Finset (Fin L)).offDiag.sup' (offDiag_fin_nonempty hL)
        (fun pq ↦ ‖(Aᴴ * A) pq.1 pq.2‖) := by
  rw [colMutualCoherence_eq_sup_of_hasUnitNormCols hA hL]
  refine Finset.sup'_congr (offDiag_fin_nonempty hL) rfl fun pq _ ↦ ?_
  rw [Matrix.inner_frameCol_eq_conjTranspose_mul]

/-- Bridge on `ℝ`: `Matrix.colMutualCoherence A` coincides with `Matrix.mutualCoherence A`. -/
theorem colMutualCoherence_real_eq_mutualCoherence {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℝ) :
    A.colMutualCoherence = A.mutualCoherence :=
  Matrix.colMutualCoherence_eq_mutualCoherence A

/-- Over `ℝ`, unit-norm column dictionaries have `Matrix.mutualCoherence` equal to
`max_{p ≠ q} |⟪A.colEuclidean p, A.colEuclidean q⟫_ℝ|`. -/
theorem mutualCoherence_eq_sup_of_hasUnitNormCols {N L : ℕ} {A : Matrix (Fin N) (Fin L) ℝ}
    (hA : HasUnitNormCols A) (hL : 2 ≤ L) :
    A.mutualCoherence =
      (Finset.univ : Finset (Fin L)).offDiag.sup' (offDiag_fin_nonempty hL)
        (fun pq ↦ |⟪A.colEuclidean pq.1, A.colEuclidean pq.2⟫_ℝ|) := by
  rw [← colMutualCoherence_real_eq_mutualCoherence,
    colMutualCoherence_eq_sup_of_hasUnitNormCols hA hL]
  refine Finset.sup'_congr (offDiag_fin_nonempty hL) rfl fun _ _ ↦ rfl

end MutualCoherence

/-! ### 2. Section III-A: Gold Code Dictionaries and Domain Restrictions -/

section GoldCodeDictionaries

/-- Explicit piecewise formula for `t(n)` (`\eqref{mugold}` / Section III-A). -/
theorem goldCorrBound_eq_paper_cases (n : ℕ) :
    InformationTheory.goldCorrBound n =
      if Even n then 1 + 2 ^ ((n + 2) / 2) else 1 + 2 ^ ((n + 1) / 2) := by
  by_cases hn : Even n <;> simp [InformationTheory.goldCorrBound_def, hn]

/-- Odd vs. even comparison: for every odd `n`, `t(n) < t(n + 1)`, i.e.
`t(2m + 1) < t(2m + 2)` (`bare_conf.tex:832`). -/
theorem goldCorrBound_odd_lt_even_succ {n : ℕ} (hn : Odd n) :
    InformationTheory.goldCorrBound n < InformationTheory.goldCorrBound (n + 1) := by
  have hev : Even (n + 1) := hn.add_one
  rw [InformationTheory.goldCorrBound_of_odd hn, InformationTheory.goldCorrBound_of_even hev]
  have hlt : (n + 1) / 2 < (n + 1 + 2) / 2 := by omega
  have hpow : 2 ^ ((n + 1) / 2) < 2 ^ ((n + 1 + 2) / 2) :=
    Nat.pow_lt_pow_right (by decide) hlt
  omega

/-- For even `n`, `t(n) = t(n + 1)`. -/
theorem goldCorrBound_even_eq_succ_odd {n : ℕ} (hn : Even n) :
    InformationTheory.goldCorrBound n = InformationTheory.goldCorrBound (n + 1) := by
  have hodd : Odd (n + 1) := hn.add_odd odd_one
  rw [InformationTheory.goldCorrBound_of_even hn, InformationTheory.goldCorrBound_of_odd hodd]

/-- Moving from an even `n ≥ 2` to the odd exponent `n + 1` strictly decreases the Gold
dictionary mutual coherence `t(n) / (2^n - 1)` while preserving `t`. -/
theorem goldCoherence_succ_lt_of_even {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) :
    (InformationTheory.goldCorrBound (n + 1) : ℝ) / (2 ^ (n + 1) - 1 : ℕ) <
      (InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  rw [← goldCorrBound_even_eq_succ_odd hn]
  have hnum : (0 : ℝ) < InformationTheory.goldCorrBound n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (InformationTheory.three_le_goldCorrBound n))
  have hN1 : (0 : ℝ) < (2 ^ n - 1 : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hpow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  have hden : ((2 ^ n - 1 : ℕ) : ℝ) < ((2 ^ (n + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by
      have := Nat.one_le_pow n 2 (by decide)
      omega : 2 ^ n - 1 < 2 ^ (n + 1) - 1)
  exact div_lt_div_of_pos_left hnum hN1 hden

/-- Admissible decimation exponent `k(n)`: `1` when `n` is odd (`d = 3`), `2` when `n` is even
(`d = 5`). -/
def goldAdmissibleExponent (n : ℕ) : ℕ :=
  if n % 2 = 1 then 1 else 2

theorem goldAdmissibleExponent_def (n : ℕ) :
    goldAdmissibleExponent n = if n % 2 = 1 then 1 else 2 := by
  rfl

private lemma goldAdmissible_spec {n : ℕ} (hn4 : n % 4 ≠ 0) :
    (Odd n ∧ Nat.Coprime (goldAdmissibleExponent n) n) ∨
      (n % 4 = 2 ∧ Nat.gcd (goldAdmissibleExponent n) n = 2) := by
  by_cases hodd : n % 2 = 1
  · exact Or.inl ⟨Nat.odd_iff.mpr hodd, by simp [goldAdmissibleExponent_def, hodd]⟩
  · refine Or.inr ⟨by omega, ?_⟩
    simp only [goldAdmissibleExponent_def, hodd, ↓reduceIte]
    exact Nat.gcd_eq_left (by omega)

/-- Canonical primitive element of `GaloisField 2 n` used to instantiate the Gold dictionary. -/
noncomputable def goldPrimRoot (n : ℕ) [Fintype (GaloisField 2 n)] : GaloisField 2 n :=
  Classical.choose (InformationTheory.exists_isPrimitiveRoot_card_sub_one (GaloisField 2 n))

private lemma isPrimitiveRoot_goldPrimRoot (n : ℕ) [Fintype (GaloisField 2 n)] :
    IsPrimitiveRoot (goldPrimRoot n) (Fintype.card (GaloisField 2 n) - 1) :=
  Classical.choose_spec (InformationTheory.exists_isPrimitiveRoot_card_sub_one (GaloisField 2 n))

private lemma card_galoisField_two (n : ℕ) (hn : 1 ≤ n) [Fintype (GaloisField 2 n)] :
    Fintype.card (GaloisField 2 n) = 2 ^ n :=
  Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 n (by omega))

/-- Row-index equivalence between `Fin (2^n - 1)` and `ZMod (|GF(2^n)| - 1)`. -/
noncomputable def goldRowEquiv (n : ℕ) (hn : 1 ≤ n) [Fintype (GaloisField 2 n)] :
    Fin (2 ^ n - 1) ≃ ZMod (Fintype.card (GaloisField 2 n) - 1) := by
  have : NeZero (Fintype.card (GaloisField 2 n) - 1) :=
    InformationTheory.neZero_card_sub_one (GaloisField 2 n)
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card, card_galoisField_two n hn])

/-- Column-index equivalence between `Fin (2^(2n) - 1)` and nonzero pairs in `GF(2^n)^2`. -/
noncomputable def goldColFinEquiv (n : ℕ) (hn : 1 ≤ n) [Fintype (GaloisField 2 n)] :
    Fin (2 ^ (2 * n) - 1) ≃ {p : GaloisField 2 n × GaloisField 2 n // p ≠ 0} := by
  classical
  exact Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_prod, card_galoisField_two n hn, ← pow_add, two_mul]

/-- Gold code dictionary parameterized by an explicit `[Fintype (GaloisField 2 n)]` instance. -/
noncomputable def goldDictionaryWith (n : ℕ) (hn : 1 ≤ n) [Fintype (GaloisField 2 n)] :
    Matrix (Fin (2 ^ n - 1)) (Fin (2 ^ (2 * n) - 1)) ℝ :=
  (InformationTheory.goldFamily (goldPrimRoot n) (2 ^ goldAdmissibleExponent n + 1)).submatrix
    (goldRowEquiv n hn) (goldColFinEquiv n hn)

/-- The `(2^n - 1) × (2^(2n) - 1)` real Gold code dictionary matrix (`bare_conf.tex:821`), built
from `InformationTheory.goldFamily` over `GaloisField 2 n`. -/
noncomputable def goldDictionary (n : ℕ) (hn : 1 ≤ n) :
    Matrix (Fin (2 ^ n - 1)) (Fin (2 ^ (2 * n) - 1)) ℝ :=
  @goldDictionaryWith n hn (Fintype.ofFinite _)

theorem goldDictionary_def (n : ℕ) (hn : 1 ≤ n) :
    goldDictionary n hn = @goldDictionaryWith n hn (Fintype.ofFinite _) := by
  rfl

/-- Canonical split of `Fin (L + 1)` into `Fin L ⊕ Unit` placing the appended vector at index
`L`. -/
def finAddOneSumUnitEquiv (L : ℕ) : Fin (L + 1) ≃ Fin L ⊕ Unit where
  toFun j := if h : j.1 < L then Sum.inl ⟨j.1, h⟩ else Sum.inr ()
  invFun
    | Sum.inl i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    | Sum.inr () => ⟨L, Nat.lt_succ_self L⟩
  left_inv j := by
    by_cases h : j.1 < L
    · simp [h]
    · have hj : j.1 = L := by omega
      simp [Fin.ext_iff, hj]
  right_inv x := by
    rcases x with i | ⟨⟨⟩⟩
    · simp [i.2]
    · simp

/-- Equivalence between `Fin (2^(2n))` and `Fin (2^(2n) - 1) ⊕ Unit`. -/
def goldAugmentedColEquiv (n : ℕ) : Fin (2 ^ (2 * n)) ≃ Fin (2 ^ (2 * n) - 1) ⊕ Unit :=
  (Fin.castOrderIso
    (Nat.sub_add_cancel (Nat.one_le_pow (2 * n) 2 (by decide))).symm).toEquiv.trans
      (finAddOneSumUnitEquiv (2 ^ (2 * n) - 1))

/-- The standard-basis-augmented Gold code dictionary matrix (`bare_conf.tex:832`) of size
`(2^n - 1) × 2^(2n)`, obtained by appending column `t₀` of the identity matrix. -/
noncomputable def goldAugmentedDictionary (n : ℕ) (hn : 1 ≤ n) (t₀ : Fin (2 ^ n - 1)) :
    Matrix (Fin (2 ^ n - 1)) (Fin (2 ^ (2 * n))) ℝ :=
  (Matrix.fromCols (goldDictionary n hn)
    (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0)).submatrix id
    (goldAugmentedColEquiv n)

theorem goldAugmentedDictionary_def (n : ℕ) (hn : 1 ≤ n) (t₀ : Fin (2 ^ n - 1)) :
    goldAugmentedDictionary n hn t₀ =
      (Matrix.fromCols (goldDictionary n hn)
        (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0)).submatrix id
        (goldAugmentedColEquiv n) := by
  rfl

/-- Every entry of `goldDictionary n hn` belongs to `{± 1 / √(2^n - 1)}` (`bare_conf.tex:821`). -/
theorem goldDictionary_entry_mem {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ n - 1))
    (j : Fin (2 ^ (2 * n) - 1)) :
    goldDictionary n hn i j = (Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ ∨
      goldDictionary n hn i j = -(Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [goldDictionary_def, goldDictionaryWith, Matrix.submatrix_apply,
    InformationTheory.goldFamily_apply]
  have hsq : Real.sqrt ((Fintype.card (GaloisField 2 n) - 1 : ℕ) : ℝ) =
      Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ) := by
    rw [card_galoisField_two n hn]
  rw [hsq]
  split_ifs
  · exact Or.inl (mul_one _)
  · exact Or.inr (mul_neg_one _)

/-- Every column of `goldDictionary n hn` has unit Euclidean norm. -/
theorem hasUnitNormCols_goldDictionary {n : ℕ} (hn : 1 ≤ n) :
    HasUnitNormCols (goldDictionary n hn) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have : NeZero (Fintype.card (GaloisField 2 n) - 1) :=
    InformationTheory.neZero_card_sub_one (GaloisField 2 n)
  exact hasUnitNormCols_submatrix
    (InformationTheory.norm_frameCol_goldFamily (GaloisField 2 n) (goldPrimRoot n)
      (2 ^ goldAdmissibleExponent n + 1))
    (goldRowEquiv n hn) (goldColFinEquiv n hn)

/-- Every column of `goldAugmentedDictionary n hn t₀` has unit Euclidean norm. -/
theorem hasUnitNormCols_goldAugmentedDictionary {n : ℕ} (hn : 1 ≤ n) (t₀ : Fin (2 ^ n - 1)) :
    HasUnitNormCols (goldAugmentedDictionary n hn t₀) := by
  rw [hasUnitNormCols_def]
  intro j
  rw [goldAugmentedDictionary_def]
  change ‖Matrix.frameCol ((Matrix.fromCols (goldDictionary n hn) _).submatrix
    (Equiv.refl (Fin (2 ^ n - 1))) (goldAugmentedColEquiv n)) j‖ = 1
  rw [norm_frameCol_submatrix]
  rcases goldAugmentedColEquiv n j with c | ⟨⟨⟩⟩
  · have hcol : Matrix.frameCol (Matrix.fromCols (goldDictionary n hn)
        (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0)) (Sum.inl c) =
        Matrix.frameCol (goldDictionary n hn) c := by
      ext t
      simp
    rw [hcol]
    exact (hasUnitNormCols_def _).mp (hasUnitNormCols_goldDictionary hn) c
  · have hnonneg : 0 ≤ ‖Matrix.frameCol (Matrix.fromCols (goldDictionary n hn)
        (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0)) (Sum.inr ())‖ :=
      norm_nonneg _
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith)
    rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.frameCol_apply]

/-- Cyclic-shift correspondence (`bare_conf.tex:821`): the `2^(2n) - 1` columns of
`goldDictionary` are all cyclic shifts of the `2^n + 1` Gold sequences (when `3 ≤ n` and
`n % 4 ≠ 0`). -/
theorem goldDictionary_cyclicShifts {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n % 4 ≠ 0) :
    let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
    Fintype.card (GaloisField 2 n) = 2 ^ n ∧
    ∃ e : (Unit ⊕ Unit ⊕ ZMod (Fintype.card (GaloisField 2 n) - 1)) ×
        ZMod (Fintype.card (GaloisField 2 n) - 1) ≃ Fin (2 ^ (2 * n) - 1),
      ∀ i s t,
        goldDictionary n (by omega) t (e (i, s)) =
          (Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ))⁻¹ *
            InformationTheory.goldSequence (goldPrimRoot n) (2 ^ goldAdmissibleExponent n + 1)
              i ((goldRowEquiv n (by omega) t).val + s.val) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hn : 1 ≤ n := by omega
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := card_galoisField_two n hn
  have hcop : Nat.Coprime (2 ^ goldAdmissibleExponent n + 1)
      (Fintype.card (GaloisField 2 n) - 1) := by
    rw [hcard]
    exact InformationTheory.nat_coprime_two_pow_add_one_two_pow_sub_one hn3
      (goldAdmissible_spec hn4)
  let hα := isPrimitiveRoot_goldPrimRoot n
  let e := (InformationTheory.goldColEquiv hα hcop).trans (goldColFinEquiv n hn).symm
  refine ⟨hcard, e, fun i s t ↦ ?_⟩
  rw [goldDictionary_def, goldDictionaryWith, Matrix.submatrix_apply]
  have he : goldColFinEquiv n hn (e (i, s)) = InformationTheory.goldColEquiv hα hcop (i, s) := by
    simp [e]
  rw [he, InformationTheory.goldFamily_apply_goldColEquiv_add_val hα hcop]
  have hsqrt : Real.sqrt ((Fintype.card (GaloisField 2 n) - 1 : ℕ) : ℝ) =
      Real.sqrt ((2 ^ n - 1 : ℕ) : ℝ) := by
    rw [hcard]
  rw [hsqrt]

/-- Three-valued cross-correlation spectrum (`bare_conf.tex:821`) and attainment of all three
values `{-1/N, -t(n)/N, (t(n)-2)/N}` for `goldDictionary n hn` when `3 ≤ n` and `n % 4 ≠ 0`. -/
theorem goldDictionary_three_valued_inner {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n % 4 ≠ 0) :
    (∀ p q : Fin (2 ^ (2 * n) - 1), p ≠ q →
      ⟪Matrix.frameCol (goldDictionary n (by omega)) p,
          Matrix.frameCol (goldDictionary n (by omega)) q⟫_ℝ = (-1 : ℝ) / (2 ^ n - 1 : ℕ) ∨
        ⟪Matrix.frameCol (goldDictionary n (by omega)) p,
          Matrix.frameCol (goldDictionary n (by omega)) q⟫_ℝ =
            -((InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ)) ∨
        ⟪Matrix.frameCol (goldDictionary n (by omega)) p,
          Matrix.frameCol (goldDictionary n (by omega)) q⟫_ℝ =
            ((InformationTheory.goldCorrBound n : ℝ) - 2) / (2 ^ n - 1 : ℕ)) ∧
    (∃ p q : Fin (2 ^ (2 * n) - 1), p ≠ q ∧
      ⟪Matrix.frameCol (goldDictionary n (by omega)) p,
        Matrix.frameCol (goldDictionary n (by omega)) q⟫_ℝ = (-1 : ℝ) / (2 ^ n - 1 : ℕ)) ∧
    (∃ p q : Fin (2 ^ (2 * n) - 1), p ≠ q ∧
      ⟪Matrix.frameCol (goldDictionary n (by omega)) p,
        Matrix.frameCol (goldDictionary n (by omega)) q⟫_ℝ =
          -((InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ))) ∧
    (∃ p q : Fin (2 ^ (2 * n) - 1), p ≠ q ∧
      ⟪Matrix.frameCol (goldDictionary n (by omega)) p,
        Matrix.frameCol (goldDictionary n (by omega)) q⟫_ℝ =
          ((InformationTheory.goldCorrBound n : ℝ) - 2) / (2 ^ n - 1 : ℕ)) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hn : 1 ≤ n := by omega
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := card_galoisField_two n hn
  have : NeZero (Fintype.card (GaloisField 2 n) - 1) :=
    InformationTheory.neZero_card_sub_one (GaloisField 2 n)
  let hα := isPrimitiveRoot_goldPrimRoot n
  have hk := goldAdmissible_spec hn4
  have hinner_eq (p q : Fin (2 ^ (2 * n) - 1)) :
      ⟪Matrix.frameCol (goldDictionary n hn) p, Matrix.frameCol (goldDictionary n hn) q⟫_ℝ =
        ⟪(InformationTheory.goldFamily (goldPrimRoot n)
            (2 ^ goldAdmissibleExponent n + 1)).colEuclidean (goldColFinEquiv n hn p),
          (InformationTheory.goldFamily (goldPrimRoot n)
            (2 ^ goldAdmissibleExponent n + 1)).colEuclidean (goldColFinEquiv n hn q)⟫_ℝ :=
    inner_frameCol_submatrix _ (goldRowEquiv n hn) (goldColFinEquiv n hn) p q
  obtain ⟨⟨p1, q1, hpq1, h1⟩, ⟨p2, q2, hpq2, h2⟩, ⟨p3, q3, hpq3, h3⟩⟩ :=
    InformationTheory.inner_colEuclidean_goldFamily_exists_three_values
      (GaloisField 2 n) hcard hn3 hk hα
  have hwit : ∀ {p q : {p : GaloisField 2 n × GaloisField 2 n // p ≠ 0}} {v : ℝ}, p ≠ q →
      ⟪(InformationTheory.goldFamily (goldPrimRoot n)
          (2 ^ goldAdmissibleExponent n + 1)).colEuclidean p,
        (InformationTheory.goldFamily (goldPrimRoot n)
          (2 ^ goldAdmissibleExponent n + 1)).colEuclidean q⟫_ℝ = v →
      ∃ i j : Fin (2 ^ (2 * n) - 1), i ≠ j ∧
        ⟪Matrix.frameCol (goldDictionary n hn) i,
          Matrix.frameCol (goldDictionary n hn) j⟫_ℝ = v :=
    fun hpq hv ↦ ⟨(goldColFinEquiv n hn).symm _, (goldColFinEquiv n hn).symm _,
      (goldColFinEquiv n hn).symm.injective.ne hpq, by
        rw [hinner_eq, (goldColFinEquiv n hn).apply_symm_apply,
          (goldColFinEquiv n hn).apply_symm_apply]
        exact hv⟩
  refine ⟨fun p q hpq ↦ ?_, hwit hpq1 h1, hwit hpq2 h2, hwit hpq3 h3⟩
  rw [hinner_eq]
  exact InformationTheory.inner_colEuclidean_goldFamily_mem_three_values
    (GaloisField 2 n) hcard hn3 hk hα ((goldColFinEquiv n hn).injective.ne hpq)

/-- Exact mutual coherence (`\eqref{mugold}`) of `goldDictionary`:
`μ = t(n) / (2^n - 1)` when `3 ≤ n` and `n % 4 ≠ 0`. -/
theorem colMutualCoherence_goldDictionary {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n % 4 ≠ 0) :
    (goldDictionary n (by omega)).colMutualCoherence =
      (InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hn : 1 ≤ n := by omega
  have : NeZero (Fintype.card (GaloisField 2 n) - 1) :=
    InformationTheory.neZero_card_sub_one (GaloisField 2 n)
  rw [goldDictionary_def, goldDictionaryWith, colMutualCoherence_submatrix_equiv,
    Matrix.colMutualCoherence_eq_mutualCoherence]
  exact InformationTheory.mutualCoherence_goldFamily (GaloisField 2 n)
    (card_galoisField_two n hn) hn3 (goldAdmissible_spec hn4) (isPrimitiveRoot_goldPrimRoot n)

/-- Bridge to `InformationTheory.exists_goldDictionary_of_not_four_dvd`: for `3 ≤ n` and
`n % 4 ≠ 0`, there exists a `(2^n - 1) × (2^(2n) - 1)` real dictionary with `HasUnitNormCols`,
three-valued cross-correlations, and `colMutualCoherence = t(n) / (2^n - 1)`. -/
theorem exists_goldDictionary_colMutualCoherence_of_not_four_dvd {n : ℕ} (hn3 : 3 ≤ n)
    (hn4 : n % 4 ≠ 0) :
    ∃ A : Matrix (Fin (2 ^ n - 1)) (Fin (2 ^ (2 * n) - 1)) ℝ,
      HasUnitNormCols A ∧
      A.colMutualCoherence = (InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  obtain ⟨A, hunit, _, _, _, _, hcoh⟩ :=
    InformationTheory.exists_goldDictionary_of_not_four_dvd hn3 hn4
  exact ⟨A, (hasUnitNormCols_def A).mpr hunit,
    (colMutualCoherence_real_eq_mutualCoherence A).trans hcoh⟩

/-- Standard-basis column augmentation preserves mutual coherence (`bare_conf.tex:832`):
`goldAugmentedDictionary n hn t₀` has `L = 2^(2n)` columns and
`colMutualCoherence = t(n) / (2^n - 1)` when `3 ≤ n` and `n % 4 ≠ 0`. -/
theorem colMutualCoherence_goldAugmentedDictionary {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n % 4 ≠ 0)
    (t₀ : Fin (2 ^ n - 1)) :
    (goldAugmentedDictionary n (by omega) t₀).colMutualCoherence =
      (InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hn : 1 ≤ n := by omega
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := card_galoisField_two n hn
  have : NeZero (Fintype.card (GaloisField 2 n) - 1) :=
    InformationTheory.neZero_card_sub_one (GaloisField 2 n)
  let hα := isPrimitiveRoot_goldPrimRoot n
  have hk := goldAdmissible_spec hn4
  let t₀' := goldRowEquiv n hn t₀
  let B₀ := Matrix.fromCols
    (InformationTheory.goldFamily (goldPrimRoot n) (2 ^ goldAdmissibleExponent n + 1))
    (Matrix.of fun t (_ : Unit) ↦ if t = t₀' then (1 : ℝ) else 0)
  let eCol₁ : Fin (2 ^ (2 * n) - 1) ⊕ Unit ≃
      {p : GaloisField 2 n × GaloisField 2 n // p ≠ 0} ⊕ Unit :=
    Equiv.sumCongr (goldColFinEquiv n hn) (Equiv.refl Unit)
  have hsub : Matrix.fromCols (goldDictionary n hn)
      (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0) =
      B₀.submatrix (goldRowEquiv n hn) eCol₁ := by
    ext t j
    rcases j with c | ⟨⟨⟩⟩
    · simp [B₀, goldDictionary_def, goldDictionaryWith, eCol₁]
    · simp [B₀, t₀', eCol₁, (goldRowEquiv n hn).apply_eq_iff_eq]
  rw [goldAugmentedDictionary_def, hsub]
  change ((B₀.submatrix (goldRowEquiv n hn) eCol₁).submatrix (Equiv.refl _)
    (goldAugmentedColEquiv n)).colMutualCoherence = _
  rw [colMutualCoherence_submatrix_equiv, colMutualCoherence_submatrix_equiv,
    Matrix.colMutualCoherence_eq_mutualCoherence]
  exact InformationTheory.mutualCoherence_fromCols_goldFamily_basis
    (GaloisField 2 n) hcard hn3 hk hα t₀'

/-- Card and storage bit count (`bare_conf.tex:832-833`): the augmented `N × 2^(2n)` matrix has
`N * 2^(2n) = N * (N + 1)^2` binary sign entries, where `N = 2^n - 1`. -/
theorem goldAugmentedDictionary_storage_bits (n : ℕ) :
    let N := 2 ^ n - 1
    N * 2 ^ (2 * n) = N * (N + 1) ^ 2 := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  dsimp
  rw [Nat.sub_add_cancel hpow, ← pow_mul, mul_comm n 2]

/-- Card check corresponding to `InformationTheory.card_goldFamily_sum_unit`. -/
theorem card_goldAugmentedDictionary_cols (n : ℕ) (hn : 1 ≤ n) :
    let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
    Nat.card ({p : GaloisField 2 n × GaloisField 2 n // p ≠ 0} ⊕ Unit) = 2 ^ (2 * n) := by
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  exact InformationTheory.card_goldFamily_sum_unit (card_galoisField_two n hn)

/-! #### Erratum: domain restriction `3 ≤ n` and `¬ 4 ∣ n` (`bare_conf.tex:821-831`) -/

/-- Erratum part 1 (`n ∈ {1, 2}`): `t(n) / (2^n - 1) > 1`, so no real matrix can have mutual
coherence `t(n) / (2^n - 1)` when `1 ≤ n ≤ 2` (`bare_conf.tex:821-831`). -/
theorem gold_coh_gt_one_of_le_two {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    (1 : ℝ) < (InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  interval_cases n
  · exact InformationTheory.one_lt_goldCorrBound_div_one
  · exact InformationTheory.one_lt_goldCorrBound_div_two

/-- No matrix (in particular neither `goldDictionary` nor `goldAugmentedDictionary`) can have
`colMutualCoherence = t(n) / (2^n - 1)` when `n ∈ {1, 2}`. -/
theorem not_colMutualCoherence_gold_of_le_two {m κ : Type*} [Fintype m] (A : Matrix m κ ℝ)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    A.colMutualCoherence ≠ (InformationTheory.goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  rw [Matrix.colMutualCoherence_eq_mutualCoherence]
  exact InformationTheory.mutualCoherence_ne_goldCorrBound_div_of_le_two A hn1 hn2

/-- Erratum part 2 (`n = 4`, `GF(16)`): over any finite field `F` of characteristic `2` and size
`16` (in particular `GaloisField 2 4`), no decimation `d ∈ {1..14}` yields three-valued
cross-correlations `{-1/15, -9/15, 7/15}` for `goldFamily α d`, and no coprime decimation yields
mutual coherence `t(4)/(2^4 - 1) = 9/15`. -/
theorem gold_four_gf16_counterexample (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [NeZero (Fintype.card F - 1)] (hcard : Fintype.card F = 16)
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (∀ d ∈ Finset.Icc 1 14,
      ∃ p q : {p : F × F // p ≠ 0}, p ≠ q ∧
        ⟪(InformationTheory.goldFamily α d).colEuclidean p,
          (InformationTheory.goldFamily α d).colEuclidean q⟫_ℝ ≠ (-1 : ℝ) / 15 ∧
        ⟪(InformationTheory.goldFamily α d).colEuclidean p,
          (InformationTheory.goldFamily α d).colEuclidean q⟫_ℝ ≠ (-9 : ℝ) / 15 ∧
        ⟪(InformationTheory.goldFamily α d).colEuclidean p,
          (InformationTheory.goldFamily α d).colEuclidean q⟫_ℝ ≠ (7 : ℝ) / 15) ∧
    (∀ d ∈ Finset.Icc 1 14, Nat.Coprime d 15 →
      (InformationTheory.goldFamily α d).colMutualCoherence ≠
        (InformationTheory.goldCorrBound 4 : ℝ) / (2 ^ 4 - 1 : ℕ)) ∧
    (∀ d ∈ Finset.Icc 1 14,
      ∃ a b : GaloisField 2 4, a ≠ 0 ∧ let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
        InformationTheory.goldCharSum a b d - 1 ∉ ({-1, -9, 7} : Finset ℤ)) := by
  refine ⟨fun d hd ↦
      InformationTheory.not_threeValued_goldFamily_of_card_eq_sixteen F hcard hα hd,
    fun d hd hcop ↦ ?_,
    fun d hd ↦ InformationTheory.not_threeValued_goldCharSum_galoisField_four hd⟩
  rw [Matrix.colMutualCoherence_eq_mutualCoherence]
  exact InformationTheory.mutualCoherence_goldFamily_ne_nine_div_fifteen_of_coprime F
    hcard hα hd hcop

/-- Concrete Section III-A / VI parameter check (`n = 7`): `N = 127`, `L = 16384`, `t(7) = 17`,
`μ = 17 / 127`, and storage `2,080,768` bits (`bare_conf.tex:834`, `1145`). -/
theorem gold_param_n7 (t₀ : Fin (2 ^ 7 - 1)) :
    2 ^ 7 - 1 = 127 ∧
    2 ^ (2 * 7) = 16384 ∧
    InformationTheory.goldCorrBound 7 = 17 ∧
    HasUnitNormCols (goldAugmentedDictionary 7 (by decide) t₀) ∧
    (goldAugmentedDictionary 7 (by decide) t₀).colMutualCoherence = 17 / 127 ∧
    (2 ^ 7 - 1) * 2 ^ (2 * 7) = 2080768 := by
  have hgt : InformationTheory.goldCorrBound 7 = 17 := by
    rw [InformationTheory.goldCorrBound_of_odd (by decide)]
    norm_num
  have hcoh := colMutualCoherence_goldAugmentedDictionary (n := 7) (by decide) (by decide) t₀
  rw [hgt] at hcoh
  norm_num at hcoh
  exact ⟨by norm_num, by norm_num, hgt, hasUnitNormCols_goldAugmentedDictionary (by decide) t₀,
    hcoh, by norm_num⟩

end GoldCodeDictionaries

/-! ### 3. Section III-B: Mutually Unbiased Bases and Proof of the L858 Conjecture -/

section MutuallyUnbiasedDictionaries

/-- Horizontal stacking of a finite family `U : Fin R → Matrix (Fin N) (Fin N) 𝕜` of `N × N`
matrices into an `N × (R * N)` dictionary matrix, reindexing `Matrix.stackMUB U` to `Fin (R * N)`.
-/
def mubDictionary {𝕜 : Type*} {R N : ℕ} (U : Fin R → Matrix (Fin N) (Fin N) 𝕜) :
    Matrix (Fin N) (Fin (R * N)) 𝕜 :=
  (Matrix.stackMUB U).submatrix id finProdFinEquiv.symm

theorem mubDictionary_def {𝕜 : Type*} {R N : ℕ} (U : Fin R → Matrix (Fin N) (Fin N) 𝕜) :
    mubDictionary U = (Matrix.stackMUB U).submatrix id finProdFinEquiv.symm := by
  rfl

theorem mubDictionary_apply {𝕜 : Type*} {R N : ℕ} (U : Fin R → Matrix (Fin N) (Fin N) 𝕜)
    (i : Fin N) (c : Fin (R * N)) :
    mubDictionary U i c =
      U (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2 := by
  rfl

theorem mubDictionary_apply_finProdFinEquiv {𝕜 : Type*} {R N : ℕ}
    (U : Fin R → Matrix (Fin N) (Fin N) 𝕜) (r : Fin R) (i j : Fin N) :
    mubDictionary U i (finProdFinEquiv (r, j)) = U r i j := by
  rw [mubDictionary_apply, Equiv.symm_apply_apply]

/-- Column `finProdFinEquiv (r, j)` of `mubDictionary U` equals column `j` of `U r`. -/
@[simp]
theorem frameCol_mubDictionary {𝕜 : Type*} {R N : ℕ}
    (U : Fin R → Matrix (Fin N) (Fin N) 𝕜) (r : Fin R) (j : Fin N) :
    Matrix.frameCol (mubDictionary U) (finProdFinEquiv (r, j)) = Matrix.frameCol (U r) j := by
  ext i
  simp [mubDictionary_apply_finProdFinEquiv]

/-- Every column of `mubDictionary U` has unit norm when `U` is an `IsMUBFamily`. -/
theorem hasUnitNormCols_mubDictionary {𝕜 : Type*} [RCLike 𝕜] {R N : ℕ}
    {U : Fin R → Matrix (Fin N) (Fin N) 𝕜} (hU : Matrix.IsMUBFamily U) :
    HasUnitNormCols (mubDictionary U) := by
  rw [mubDictionary_def]
  exact hasUnitNormCols_submatrix
    (fun (p : Fin R × Fin N) ↦ hU.norm_frameCol p.1 p.2)
    (Equiv.refl (Fin N)) finProdFinEquiv.symm

/-- Mutual coherence of `mubDictionary U`: whenever `1 ≤ N`, `2 ≤ R`, and `IsMUBFamily U`,
`colMutualCoherence (mubDictionary U) = 1 / √N` (`bare_conf.tex:862`). -/
theorem colMutualCoherence_mubDictionary {𝕜 : Type*} [RCLike 𝕜] {R N : ℕ}
    (hN : 1 ≤ N) (hR : 2 ≤ R) {U : Fin R → Matrix (Fin N) (Fin N) 𝕜} (hU : Matrix.IsMUBFamily U) :
    (mubDictionary U).colMutualCoherence = 1 / Real.sqrt N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (Fin R) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [mubDictionary_def]
  change ((Matrix.stackMUB U).submatrix (Equiv.refl (Fin N))
    finProdFinEquiv.symm).colMutualCoherence = 1 / Real.sqrt N
  rw [colMutualCoherence_submatrix_equiv, Matrix.colMutualCoherence_stackMUB hU, Fintype.card_fin]

/-- Specialization to `R = N ≥ 2`: an `N × N^2` MUB dictionary has mutual coherence `1 / √N`. -/
theorem colMutualCoherence_mubDictionary_sq {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 2 ≤ N)
    {U : Fin N → Matrix (Fin N) (Fin N) 𝕜} (hU : Matrix.IsMUBFamily U) :
    (mubDictionary U).colMutualCoherence = 1 / Real.sqrt N :=
  colMutualCoherence_mubDictionary (by omega) hN hU

/-! #### Wootters--Fields upper bound `Q(N) ≤ N` and prime-power equality `Q(N) = N` -/

/-- Prepends the standard basis `1` (`none ↦ 1`, `some r ↦ U r`) to a matrix family `U`. -/
def withStdBasis {𝕜 I R : Type*} [One (Matrix I I 𝕜)] (U : R → Matrix I I 𝕜) :
    Option R → Matrix I I 𝕜
  | none => 1
  | some r => U r

theorem withStdBasis_def {𝕜 I R : Type*} [One (Matrix I I 𝕜)] (U : R → Matrix I I 𝕜) :
    withStdBasis U = fun o ↦ match o with | none => 1 | some r => U r := by
  rfl

@[simp]
theorem withStdBasis_none {𝕜 I R : Type*} [One (Matrix I I 𝕜)] (U : R → Matrix I I 𝕜) :
    withStdBasis U none = 1 := by
  rfl

@[simp]
theorem withStdBasis_some {𝕜 I R : Type*} [One (Matrix I I 𝕜)] (U : R → Matrix I I 𝕜) (r : R) :
    withStdBasis U (some r) = U r := by
  rfl

/-- A family `U` together with the standard basis `1` (`withStdBasis U`) forms an `IsMUBFamily`
iff `U` is an `IsMUBFamily` whose members are all mutually unbiased with `1`. -/
theorem isMUBFamily_withStdBasis_iff {𝕜 I R : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
    (U : R → Matrix I I 𝕜) :
    Matrix.IsMUBFamily (withStdBasis U) ↔
      Matrix.IsMUBFamily U ∧
        ∀ r : R, Matrix.IsMutuallyUnbiased (1 : Matrix I I 𝕜) (U r)
          (1 / Real.sqrt (Fintype.card I)) := by
  rw [Matrix.isMUBFamily_iff, Matrix.isMUBFamily_iff]
  constructor
  · rintro ⟨hunit, hmu⟩
    refine ⟨⟨fun r ↦ hunit (some r), fun r s hrs ↦ hmu (some r) (some s) (by simp [hrs])⟩,
      fun r ↦ hmu none (some r) (by simp)⟩
  · rintro ⟨⟨hunit, hmu⟩, hstd⟩
    refine ⟨fun o ↦ ?_, fun o₁ o₂ ho ↦ ?_⟩
    · rcases o with _ | r
      · simp
      · exact hunit r
    · rcases o₁ with _ | r <;> rcases o₂ with _ | s
      · exact (ho rfl).elim
      · exact hstd s
      · exact (hstd r).symm
      · exact hmu r s (fun h ↦ ho (congrArg some h))

/-- Total Wootters--Fields bound: in dimension `N ≥ 2`, any MUB family has at most `N + 1` bases.
-/
theorem woottersFields_total_card_le {R N : ℕ} (hN : 2 ≤ N)
    {U : Fin R → Matrix (Fin N) (Fin N) ℂ} (hU : Matrix.IsMUBFamily U) :
    R ≤ N + 1 := by
  simpa using Matrix.card_le_add_one_of_isMUBFamily (by simpa using hN) hU

/-- Wootters--Fields upper bound excluding the standard basis (`bare_conf.tex:838`): any MUB
family in `ℂ^N` (`N ≥ 2`) whose bases are mutually unbiased with `1` has at most `N` bases. -/
theorem woottersFields_card_le_excluding_std {R N : ℕ} (hN : 2 ≤ N)
    {U : Fin R → Matrix (Fin N) (Fin N) ℂ}
    (hU : Matrix.IsMUBFamily (withStdBasis U)) : R ≤ N := by
  have hle := Matrix.card_le_add_one_of_isMUBFamily (by simpa using hN) hU
  simp only [Fintype.card_option, Fintype.card_fin] at hle
  omega

/-- Maximum number `Q(N)` of pairwise mutually unbiased bases of `ℂ^N` mutually unbiased with
(and excluding) the standard basis (`bare_conf.tex:838`). -/
noncomputable def maxMUBExcludingStd (N : ℕ) : ℕ :=
  sSup {R : ℕ | ∃ U : Fin R → Matrix (Fin N) (Fin N) ℂ, Matrix.IsMUBFamily (withStdBasis U)}

theorem maxMUBExcludingStd_def (N : ℕ) :
    maxMUBExcludingStd N =
      sSup {R : ℕ | ∃ U : Fin R → Matrix (Fin N) (Fin N) ℂ,
        Matrix.IsMUBFamily (withStdBasis U)} := by
  rfl

private lemma bddAbove_mubExcludingStd_set {N : ℕ} (hN : 2 ≤ N) :
    BddAbove {R : ℕ | ∃ U : Fin R → Matrix (Fin N) (Fin N) ℂ,
      Matrix.IsMUBFamily (withStdBasis U)} :=
  ⟨N, fun _ ⟨_, hU⟩ ↦ woottersFields_card_le_excluding_std hN hU⟩

private lemma zero_mem_mubExcludingStd_set (N : ℕ) :
    0 ∈ {R : ℕ | ∃ U : Fin R → Matrix (Fin N) (Fin N) ℂ,
      Matrix.IsMUBFamily (withStdBasis U)} := by
  refine ⟨Fin.elim0, (isMUBFamily_withStdBasis_iff Fin.elim0).mpr ?_⟩
  exact ⟨⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩, fun r ↦ Fin.elim0 r⟩

/-- `Q(N) ≤ N` for all `N ≥ 2` (`bare_conf.tex:838`). -/
theorem maxMUBExcludingStd_le {N : ℕ} (hN : 2 ≤ N) : maxMUBExcludingStd N ≤ N := by
  rw [maxMUBExcludingStd_def]
  exact csSup_le ⟨0, zero_mem_mubExcludingStd_set N⟩ fun _ ⟨_, hU⟩ ↦
    woottersFields_card_le_excluding_std hN hU

/-- Prime-power existence (`N + 1` MUBs) via `Matrix.exists_mubFamily_card_add_one_of_isPrimePow`.
-/
theorem woottersFields_exists_add_one_of_isPrimePow {N : ℕ} (hN : IsPrimePow N) :
    ∃ U : Fin (N + 1) → Matrix (Fin N) (Fin N) ℂ, Matrix.IsMUBFamily U :=
  Matrix.exists_mubFamily_card_add_one_of_isPrimePow hN

/-- Rotating an `(N + 1)`-member MUB family by `(U 0)ᴴ` produces `N` MUBs mutually unbiased with
and excluding the standard basis `1`. -/
theorem exists_n_mub_excluding_std_of_isPrimePow {N : ℕ} (hN : IsPrimePow N) :
    ∃ W : Fin N → Matrix (Fin N) (Fin N) ℂ, Matrix.IsMUBFamily (withStdBasis W) := by
  obtain ⟨U, hU⟩ := Matrix.exists_mubFamily_card_add_one_of_isPrimePow hN
  let W : Fin N → Matrix (Fin N) (Fin N) ℂ := fun k ↦ (U 0)ᴴ * U k.succ
  have hunit0 : U 0 * (U 0)ᴴ = 1 := hU.mul_conjTranspose_self 0
  have hprod (r s : Fin (N + 1)) : ((U 0)ᴴ * U r)ᴴ * ((U 0)ᴴ * U s) = (U r)ᴴ * U s := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U 0), hunit0, Matrix.one_mul]
  refine ⟨W, (isMUBFamily_withStdBasis_iff W).mpr ⟨⟨fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩, fun k ↦ ?_⟩⟩
  · dsimp only [W]
    rw [hprod]
    exact hU.conjTranspose_mul_self k.succ
  · rw [Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
    have hmu := Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply.mp
      (hU.isMutuallyUnbiased (Fin.succ_injective N |>.ne hk))
    refine ⟨hmu.1, fun i j ↦ ?_⟩
    dsimp only [W]
    rw [hprod]
    exact hmu.2 i j
  · rw [Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply, Matrix.conjTranspose_one,
      Matrix.one_mul]
    have hmu := Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply.mp
      (hU.isMutuallyUnbiased (Fin.succ_ne_zero k).symm)
    refine ⟨hmu.1, fun i j ↦ ?_⟩
    simpa [W] using hmu.2 i j

/-- Exact equality `Q(N) = N` when `N` is a prime power (`bare_conf.tex:838`). -/
theorem maxMUBExcludingStd_eq_of_isPrimePow {N : ℕ} (hN : IsPrimePow N) :
    maxMUBExcludingStd N = N := by
  have hN2 : 2 ≤ N := hN.two_le
  refine le_antisymm (maxMUBExcludingStd_le hN2) ?_
  obtain ⟨W, hW⟩ := exists_n_mub_excluding_std_of_isPrimePow hN
  exact le_csSup (bddAbove_mubExcludingStd_set hN2) ⟨W, hW⟩

/-! #### Four-sign power-of-two MUBs and complete proof of the L858 conjecture -/

/-- The four-sign alphabet `{± 1/√N, ± I/√N}` (`bare_conf.tex:846`). -/
noncomputable def mubFourSignSet (N : ℕ) : Set ℂ :=
  {(Real.sqrt N : ℂ)⁻¹, -(Real.sqrt N : ℂ)⁻¹,
    (Real.sqrt N : ℂ)⁻¹ * Complex.I, -(Real.sqrt N : ℂ)⁻¹ * Complex.I}

theorem mubFourSignSet_def (N : ℕ) :
    mubFourSignSet N =
      {(Real.sqrt N : ℂ)⁻¹, -(Real.sqrt N : ℂ)⁻¹,
        (Real.sqrt N : ℂ)⁻¹ * Complex.I, -(Real.sqrt N : ℂ)⁻¹ * Complex.I} := by
  rfl

private lemma mubFourSignSet_two_pow (n : ℕ) :
    mubFourSignSet (2 ^ n) =
      {(Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹, -(Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹,
        (Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ * Complex.I,
        -(Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ * Complex.I} := by
  simp [mubFourSignSet_def]

/-- The `k`-th root-of-unity inner-product set `{(1/√N) * exp(I * m * 2π / k) | m < k}` from
`\eqref{innerProdsMUB}` (`bare_conf.tex:852-855`). -/
noncomputable def mubInnerProdRootSet (N k : ℕ) : Set ℂ :=
  {z : ℂ | ∃ m : Fin k,
    z = (Real.sqrt N : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / k))}

theorem mubInnerProdRootSet_def (N k : ℕ) :
    mubInnerProdRootSet N k =
      {z : ℂ | ∃ m : Fin k,
        z = (Real.sqrt N : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / k))} := by
  rfl

theorem mem_mubInnerProdRootSet_iff (N k : ℕ) (z : ℂ) :
    z ∈ mubInnerProdRootSet N k ↔
      ∃ m : Fin k,
        z = (Real.sqrt N : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℕ) * (2 * Real.pi / k)) := by
  rfl

/-- **Complete proof of the Section III-B (`\eqref{innerProdsMUB}`, line 858) conjecture for ALL
`n ≥ 1`** (indeed all `n : ℕ`): in any four-sign MUB family in dimension `2^n`, every
cross-basis inner product `⟪x, y⟫` lies in the 4th-root-of-unity set `(1/√N) * {1, i, -1, -i}`
when `n` is even and in the 8th-root-of-unity set `(1/√N) * {ζ_8^m : m < 8}` when `n` is odd. -/
theorem mub_inner_prod_rootOfUnity_conj_proved {I R : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (hcard : Fintype.card I = 2 ^ n) {U : R → Matrix I I ℂ}
    (hU : Matrix.IsMUBFamily U) (hfour : ∀ r i j, U r i j ∈ mubFourSignSet (2 ^ n))
    {r s : R} (hrs : r ≠ s) (j k : I) :
    (Even n →
      ⟪Matrix.frameCol (U r) j, Matrix.frameCol (U s) k⟫_ℂ ∈ mubInnerProdRootSet (2 ^ n) 4) ∧
    (Odd n →
      ⟪Matrix.frameCol (U r) j, Matrix.frameCol (U s) k⟫_ℂ ∈ mubInnerProdRootSet (2 ^ n) 8) := by
  have hfour' : ∀ r i j, U r i j ∈ ({(Real.sqrt (2 ^ n) : ℂ)⁻¹, -(Real.sqrt (2 ^ n) : ℂ)⁻¹,
      (Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I,
      -(Real.sqrt (2 ^ n) : ℂ)⁻¹ * Complex.I} : Set ℂ) := fun r i j ↦
    mubFourSignSet_two_pow n ▸ hfour r i j
  have h := Matrix.inner_frameCol_mem_rootOfUnity_of_fourSign_two_pow hcard hU hfour' hrs j k
  refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h.1 hev
    exact ⟨m, by simpa using hm⟩
  · obtain ⟨m, hm⟩ := h.2 hodd
    exact ⟨m, by simpa using hm⟩

/-- Power-of-two four-sign MUB dictionary construction (`bare_conf.tex:842-863`, valid for all
`n ≥ 1`, and in particular `n ≥ 2`): `N = 2^n` unitary MUBs stacked into an `N × N^2` dictionary
with entries in `{±1/√N, ±I/√N}`, `HasUnitNormCols`, `colMutualCoherence = 1/√N`, and all
distinct-basis inner products in the proven `\eqref{innerProdsMUB}` root-of-unity set. -/
theorem exists_fourSign_mubDictionary_two_pow {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Fin (2 ^ n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      (∀ r i j, U r i j ∈ mubFourSignSet (2 ^ n)) ∧
      Matrix.IsMUBFamily U ∧
      HasUnitNormCols (mubDictionary U) ∧
      (mubDictionary U).colMutualCoherence = 1 / Real.sqrt (2 ^ n) ∧
      (∀ p q : Fin (2 ^ n * 2 ^ n), p ≠ q →
        ⟪Matrix.frameCol (mubDictionary U) p, Matrix.frameCol (mubDictionary U) q⟫_ℂ = 0 ∨
        ⟪Matrix.frameCol (mubDictionary U) p, Matrix.frameCol (mubDictionary U) q⟫_ℂ ∈
          mubInnerProdRootSet (2 ^ n) (if Even n then 4 else 8)) := by
  obtain ⟨U, hfour, hU⟩ := Matrix.exists_fourSign_mubFamily_of_two_pow hn
  have hfour' : ∀ r i j, U r i j ∈ mubFourSignSet (2 ^ n) := fun r i j ↦
    (mubFourSignSet_two_pow n).symm ▸ hfour r i j
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hN2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  refine ⟨U, hfour', hU, hasUnitNormCols_mubDictionary hU, ?_, ?_⟩
  · simpa [Nat.cast_pow, Nat.cast_ofNat] using colMutualCoherence_mubDictionary hN1 hN2 hU
  · intro p q hpq
    obtain ⟨⟨r₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨r₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [frameCol_mubDictionary, frameCol_mubDictionary]
    by_cases hr : r₁ = r₂
    · subst hr
      have hj : j₁ ≠ j₂ := fun h ↦ hpq (by simp [h])
      left
      rw [hU.inner_frameCol_eq_ite r₁ j₁ j₂]
      simp [hj]
    · right
      have hconj := mub_inner_prod_rootOfUnity_conj_proved (Fintype.card_fin (2 ^ n)) hU hfour'
        hr j₁ j₂
      by_cases hev : Even n
      · simpa [hev] using hconj.1 hev
      · simpa [hev] using hconj.2 (Nat.not_even_iff_odd.mp hev)

/-- Storage bit count (`bare_conf.tex:846`): storing `N` matrices of size `N × N` (`N * N^2`
entries) at `2` bits per `{±1, ±I}` entry requires `2 * N^3` bits. -/
theorem mub_fourSign_storage_bits (N : ℕ) : 2 * N * (N * N) = 2 * N ^ 3 := by
  ring

/-- SPA partitioning of a power-of-two MUB dictionary (`bare_conf.tex:862`): for `N = 2^n`,
`L = N^2`, and `0 < K ≤ N^2`, SPA gives a full power-of-two partition of all `N^2` columns with
`N^2 / (2 * K) < L_k` (strictly strengthening `L_k ≥ N^2 / (2 * K)`). -/
theorem mub_spaPartition_bounds {n K : ℕ} (hK : 0 < K) (hKN : K ≤ (2 ^ n) ^ 2) :
    let L := (2 ^ n) ^ 2
    let P := spaPartition L K hK hKN
    P.IsPowTwoSizes ∧
    P.IsFull ∧
    ∀ k : Fin K, (L : ℝ) / (2 * (K : ℝ)) < (P.sizes k : ℝ) := by
  intro L P
  refine ⟨spaPartition_isPowTwoSizes L K hK hKN, ?_, fun k ↦ ?_⟩
  · rw [SubblockPartition.isFull_def, spaPartition_sizes]
    have hsum := (sum_spaSize_eq hK hKN).2
    have hdiv : 1 ≤ L / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
    have hpow_le : 2 ^ Nat.log 2 (L / K) ≤ L :=
      (Nat.pow_log_le_self 2 (by omega)).trans (Nat.div_le_self L K)
    have hLpow : L = 2 ^ (2 * n) := by
      dsimp [L]
      rw [← pow_mul, mul_comm n 2]
    have hlog_le : Nat.log 2 (L / K) ≤ 2 * n := by
      by_contra hlt
      have hlt1 : 2 * n + 1 ≤ Nat.log 2 (L / K) := by omega
      have h2 : 2 ^ (2 * n + 1) ≤ 2 ^ Nat.log 2 (L / K) := Nat.pow_le_pow_right (by decide) hlt1
      have h3 : 2 ^ (2 * n) < 2 ^ (2 * n + 1) :=
        Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (2 * n))
      omega
    have hdvd_L : 2 ^ Nat.log 2 (L / K) ∣ L := by
      have hpow : 2 ^ Nat.log 2 (L / K) ∣ 2 ^ (2 * n) := Nat.pow_dvd_pow 2 hlog_le
      rwa [← hLpow] at hpow
    have hdvd_r : 2 ^ Nat.log 2 (L / K) ∣ L - K * 2 ^ Nat.log 2 (L / K) :=
      Nat.dvd_sub hdvd_L (dvd_mul_left _ K)
    have hmod : (L - K * 2 ^ Nat.log 2 (L / K)) % 2 ^ Nat.log 2 (L / K) = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd_r
    rw [hmod, add_zero] at hsum
    exact hsum
  · rw [spaPartition_sizes]
    exact div_two_mul_lt_spaSize hK hKN k

/-! #### Concrete Section III-B and Section VI parameter witnesses (`N ∈ {4, 8, 64}`) -/

private lemma fourSign_set_fin_four :
    mubFourSignSet (2 ^ 2) =
      {(1 / 2 : ℂ), -(1 / 2 : ℂ), (1 / 2 : ℂ) * Complex.I, -(1 / 2 : ℂ) * Complex.I} := by
  have h : (Real.sqrt ((2 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [show ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [mubFourSignSet_def, h]

private lemma fourSign_set_fin_sixty_four :
    mubFourSignSet (2 ^ 6) =
      {(1 / 8 : ℂ), -(1 / 8 : ℂ), (1 / 8 : ℂ) * Complex.I, -(1 / 8 : ℂ) * Complex.I} := by
  have h : (Real.sqrt ((2 ^ 6 : ℕ) : ℝ) : ℂ)⁻¹ = (1 / 8 : ℂ) := by
    rw [show ((2 ^ 6 : ℕ) : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [mubFourSignSet_def, h]

/-- Concrete witness (`N = 4, L = 16`, `n = 2` even): `4 × 16` four-sign MUB dictionary with
entries in `{±1/2, ±I/2}`, `μ = 1/2`, storage `128` bits, and 4th-root cross-inner products. -/
theorem mub_witness_four :
    ∃ U : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ r i j, U r i j ∈ ({(1 / 2 : ℂ), -(1 / 2 : ℂ), (1 / 2 : ℂ) * Complex.I,
        -(1 / 2 : ℂ) * Complex.I} : Set ℂ)) ∧
      Matrix.IsMUBFamily U ∧
      HasUnitNormCols (mubDictionary U) ∧
      Fintype.card (Fin (4 * 4)) = 16 ∧
      (mubDictionary U).colMutualCoherence = 1 / 2 ∧
      (∀ {r s : Fin 4}, r ≠ s → ∀ j k : Fin 4,
        ⟪Matrix.frameCol (U r) j, Matrix.frameCol (U s) k⟫_ℂ ∈ mubInnerProdRootSet 4 4) ∧
      2 * 4 * (4 * 4) = 128 := by
  obtain ⟨U, hfour, hU, hunit, hcoh, _⟩ :=
    exists_fourSign_mubDictionary_two_pow (n := 2) (by decide)
  have hfour' : ∀ r i j, U r i j ∈ ({(1 / 2 : ℂ), -(1 / 2 : ℂ), (1 / 2 : ℂ) * Complex.I,
      -(1 / 2 : ℂ) * Complex.I} : Set ℂ) := fun r i j ↦
    fourSign_set_fin_four ▸ hfour r i j
  have hcoh' : (mubDictionary U).colMutualCoherence = 1 / 2 := by
    rw [hcoh, Real.sqrt_sq (by norm_num)]
  refine ⟨U, hfour', hU, hunit, by norm_num, hcoh', fun {r s} hrs j k ↦ ?_, by norm_num⟩
  exact (mub_inner_prod_rootOfUnity_conj_proved (Fintype.card_fin 4) hU hfour hrs j k).1
    (by decide)

/-- Concrete odd-`n` witness (`N = 8, L = 64`, `n = 3` odd, Section VI `(16, 8)` code): `8 × 64`
four-sign MUB dictionary with `μ = 1 / √8`, storage `1024` bits, and 8th-root cross-inner
products. -/
theorem mub_witness_eight :
    ∃ U : Fin 8 → Matrix (Fin 8) (Fin 8) ℂ,
      (∀ r i j, U r i j ∈ mubFourSignSet 8) ∧
      Matrix.IsMUBFamily U ∧
      HasUnitNormCols (mubDictionary U) ∧
      Fintype.card (Fin (8 * 8)) = 64 ∧
      (mubDictionary U).colMutualCoherence = 1 / Real.sqrt 8 ∧
      (∀ {r s : Fin 8}, r ≠ s → ∀ j k : Fin 8,
        ⟪Matrix.frameCol (U r) j, Matrix.frameCol (U s) k⟫_ℂ ∈ mubInnerProdRootSet 8 8) ∧
      2 * 8 * (8 * 8) = 1024 := by
  obtain ⟨U, hfour, hU, hunit, hcoh, _⟩ :=
    exists_fourSign_mubDictionary_two_pow (n := 3) (by decide)
  have hcoh' : (mubDictionary U).colMutualCoherence = 1 / Real.sqrt 8 := by
    rw [hcoh, show (2 : ℝ) ^ 3 = 8 by norm_num]
  refine ⟨U, hfour, hU, hunit, by norm_num, hcoh', fun {r s} hrs j k ↦ ?_, by norm_num⟩
  exact (mub_inner_prod_rootOfUnity_conj_proved (Fintype.card_fin 8) hU hfour hrs j k).2
    (by decide)

/-- Concrete Section VI flagship witness (`N = 64, L = 4096`, `n = 6` even): `64 × 4096` four-sign
MUB dictionary with entries in `{±1/8, ±I/8}`, `μ = 1/8`, storage `524,288` bits, 4th-root
cross-inner products (`bare_conf.tex:1082`), and `(128, 68)` QPSK SSE code rate `68 / 128`. -/
theorem mub_witness_sixty_four :
    let qpsk : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
    ∃ U : Fin 64 → Matrix (Fin 64) (Fin 64) ℂ,
      (∀ r i j, U r i j ∈ ({(1 / 8 : ℂ), -(1 / 8 : ℂ), (1 / 8 : ℂ) * Complex.I,
        -(1 / 8 : ℂ) * Complex.I} : Set ℂ)) ∧
      Matrix.IsMUBFamily U ∧
      HasUnitNormCols (mubDictionary U) ∧
      Fintype.card (Fin (64 * 64)) = 4096 ∧
      (mubDictionary U).colMutualCoherence = 1 / 8 ∧
      (∀ {r s : Fin 64}, r ≠ s → ∀ j k : Fin 64,
        ⟪Matrix.frameCol (U r) j, Matrix.frameCol (U s) k⟫_ℂ ∈ mubInnerProdRootSet 64 4) ∧
      2 * 64 * (64 * 64) = 524288 ∧
      sseCodeRate (mubDictionary U) qpsk (spaSize 4096 6) = 68 / 128 := by
  intro qpsk
  obtain ⟨U, hfour, hU, hunit, hcoh, _⟩ :=
    exists_fourSign_mubDictionary_two_pow (n := 6) (by decide)
  have hfour' : ∀ r i j, U r i j ∈ ({(1 / 8 : ℂ), -(1 / 8 : ℂ), (1 / 8 : ℂ) * Complex.I,
      -(1 / 8 : ℂ) * Complex.I} : Set ℂ) := fun r i j ↦
    fourSign_set_fin_sixty_four ▸ hfour r i j
  have hcoh' : (mubDictionary U).colMutualCoherence = 1 / 8 := by
    rw [hcoh, show (2 : ℝ) ^ 6 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hqpsk_not_real :
      ¬ ((∀ i j, RCLike.im (mubDictionary U i j) = 0) ∧ (∀ m, RCLike.im (qpsk m) = 0)) := by
    rintro ⟨_, hq⟩
    have him := hq 2
    simp [qpsk] at him
  have hpow : ∀ k : Fin 6, ∃ e : ℕ, spaSize 4096 6 k = 2 ^ e := spaSize_isPowTwo 4096 6
  have hrate : sseCodeRate (mubDictionary U) qpsk (spaSize 4096 6) = 68 / 128 := by
    rw [sseCodeRate_def, realChannelUses_complex_of_not_real _ _ hqpsk_not_real,
      sseBitCount_eq_natCast (⟨2, by norm_num⟩ : ∃ r, 4 = 2 ^ r) hpow, sse_mub64_k6.1]
    norm_num
  refine ⟨U, hfour', hU, hunit, by norm_num, hcoh', fun {r s} hrs j k ↦ ?_, by norm_num, hrate⟩
  exact (mub_inner_prod_rootOfUnity_conj_proved (Fintype.card_fin 64) hU hfour hrs j k).1
    (by decide)

end MutuallyUnbiasedDictionaries

end Papers.arxiv_2303_13860
