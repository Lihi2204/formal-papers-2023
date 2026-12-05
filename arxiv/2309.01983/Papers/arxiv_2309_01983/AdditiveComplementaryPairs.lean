module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md Ajaharul Hossain and Ramakrishna Bandi, "Quaternary Conjucyclic Codes with an Application to
EAQEC Codes", arXiv:2309.01983 (v1, 2023-09-05), https://arxiv.org/abs/2309.01983. Original paper
copyright (c) 2023 Md Ajaharul Hossain and Ramakrishna Bandi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_01983.ConjucyclicCodes
public import TauCeti.InformationTheory.Coding.Additive.Equivalence

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Generator Matrices and Additive Complementary Pairs of ACC Codes

This module formalizes the generator-matrix and additive complementary pair (ACP) theory from
Section 3 (`acc_code.tex`, lines 247–311) of Md Ajaharul Hossain and Ramakrishna Bandi, *"Quaternary
Conjucyclic Codes with an Application to EAQEC Codes"* (`arXiv:2309.01983v1`), proving Lemma 1
(`\label{agm}`), Proposition 6 (`\label{lcp1}`), Proposition 7 (`\label{rpc}`), Corollary 2
(`\label{lcp2}`), Theorem 1 (`\label{acp}`), and Example 2 (including the errata witness for the
transposed/typo'd `8 × 8` matrix and swapped vectors in `acc_code.tex`, lines 306–309).

## Main declarations

* `Papers.«arxiv-2309.01983».cyclicGenMatrix`, `Papers.«arxiv-2309.01983».conjucyclicGenMatrix`,
  `Papers.«arxiv-2309.01983».isAdditiveGeneratorMatrix_conjucyclicGenMatrix` (`\label{agm}`):
  generator matrices of binary cyclic codes and quaternary ACC codes.
* `Papers.«arxiv-2309.01983».rank_mul_transpose_add_finrank_generatedBy_inf_checkedBy`,
  `Papers.«arxiv-2309.01983».rank_mul_transpose_of_isCompl` (`\label{lcp1}`),
  `Papers.«arxiv-2309.01983».reverse_parityPoly_eq` (`\label{rpc}`),
  `Papers.«arxiv-2309.01983».rank_cyclicGenMatrix_mul_reverse_of_isCompl` (`\label{lcp2}`): rank
  identities for linear and cyclic complementary pairs.
* `Papers.«arxiv-2309.01983».rank_conjucyclicGenMatrix_traceMul_and_equiv_of_isACP` (`\label{acp}`):
  rank equalities and permutation equivalence `C₁ ~ C₂^{\perp_{Tr}}` for an ACP of ACC codes.
* `Papers.«arxiv-2309.01983».example2CodeOne`, `Papers.«arxiv-2309.01983».example2CodeTwo`,
  `Papers.«arxiv-2309.01983».example2_isACP_and_ranks`,
  `Papers.«arxiv-2309.01983».example2_matrix_eq_and_errata`: concrete length-`7` quaternary ACP
  witness and trace-product verification (Example 2).

## Source correspondence

* `acc_code.tex` (`arXiv:2309.01983v1`), Section 3, lines 247–311:
  Lemma `\label{agm}`, Propositions `\label{lcp1}` and `\label{rpc}`, Corollary `\label{lcp2}`,
  Theorem `\label{acp}`, and Example 2.
-/

@[expose] public section

namespace Papers.arxiv_2309_01983

open Finset Matrix Polynomial

/-! ### Cyclic and conjucyclic generator matrices and complementary pairs -/

noncomputable section GeneratorAndACP

/-- The generator matrix `G_g = [g, σ g, …, σ^{m - deg g - 1} g]^T` of a length-`m` cyclic code
with generator polynomial `g`. -/
def cyclicGenMatrix {K : Type*} [CommRing K] (m : ℕ) (g : K[X]) :
    Matrix (Fin (m - g.natDegree)) (Fin m) K :=
  Matrix.of fun i : Fin (m - g.natDegree) ↦
    (TauCeti.cyclicShiftEquiv K m ^ (i : ℕ)) (TauCeti.polyToCodeword m g)

/-- Defining equation for `cyclicGenMatrix`. -/
theorem cyclicGenMatrix_def {K : Type*} [CommRing K] (m : ℕ) (g : K[X]) :
    cyclicGenMatrix m g =
      Matrix.of fun i : Fin (m - g.natDegree) ↦
        (TauCeti.cyclicShiftEquiv K m ^ (i : ℕ)) (TauCeti.polyToCodeword m g) :=
  rfl

/-- Row evaluation of `cyclicGenMatrix`. -/
@[simp, grind =]
theorem cyclicGenMatrix_row {K : Type*} [CommRing K] (m : ℕ) (g : K[X])
    (i : Fin (m - g.natDegree)) :
    (cyclicGenMatrix m g).row i =
      (TauCeti.cyclicShiftEquiv K m ^ (i : ℕ)) (TauCeti.polyToCodeword m g) := rfl

private lemma codewordToPoly_cyclicGenMatrix_row_aux {K : Type*} [CommRing K] {m : ℕ}
    [NeZero m] {g : K[X]} (hdeg : g.natDegree < m) (k : ℕ) (hk : k < m - g.natDegree) :
    TauCeti.codewordToPoly
        ((TauCeti.cyclicShiftEquiv K m ^ k) (TauCeti.polyToCodeword m g)) =
      X ^ k * g := by
  induction k with
  | zero =>
    simp [TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hdeg]
  | succ k ih =>
    have ihk := ih (by omega)
    rw [pow_succ', mul_apply_eq_comp]
    change TauCeti.codewordToPoly (TauCeti.cyclicShift K m _) = _
    rw [TauCeti.codewordToPoly_cyclicShift, ihk]
    have hcoeff_eq : ((TauCeti.cyclicShiftEquiv K m ^ k) (TauCeti.polyToCodeword m g))
        ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ =
        (TauCeti.codewordToPoly
          ((TauCeti.cyclicShiftEquiv K m ^ k) (TauCeti.polyToCodeword m g))).coeff (m - 1) :=
      (TauCeti.coeff_codewordToPoly _ _).symm
    have hcoeff : ((TauCeti.cyclicShiftEquiv K m ^ k) (TauCeti.polyToCodeword m g))
        ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ = 0 := by
      rw [hcoeff_eq, ihk]
      by_cases hg0 : g = 0
      · simp [hg0]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have : Nontrivial K := ⟨⟨g.leadingCoeff, 0, Polynomial.leadingCoeff_ne_zero.mpr hg0⟩⟩
        have hle := Polynomial.natDegree_mul_le (p := X ^ k) (q := g)
        rw [Polynomial.natDegree_X_pow] at hle
        omega
    rw [hcoeff, map_zero, zero_mul, sub_zero]
    ring

/-- For a divisor `g ∣ X ^ m - 1` over a field `K` (`m ≠ 0`), `cyclicGenMatrix m g` has linearly
independent rows. -/
theorem linearIndependent_cyclicGenMatrix_row {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {g : K[X]} (hg : g ∣ X ^ m - 1) :
    LinearIndependent K (cyclicGenMatrix m g).row := by
  by_cases hlt : g.natDegree < m
  · rw [Fintype.linearIndependent_iff]
    intro α hα
    have hpoly : TauCeti.codewordToPoly
        (∑ i : Fin (m - g.natDegree), α i • (cyclicGenMatrix m g).row i) = 0 := by
      rw [hα, map_zero]
    rw [map_sum] at hpoly
    have hsum :
        (∑ i : Fin (m - g.natDegree),
          TauCeti.codewordToPoly (α i • (cyclicGenMatrix m g).row i)) =
          (∑ i : Fin (m - g.natDegree), Polynomial.monomial (i : ℕ) (α i)) * g := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul TauCeti.codewordToPoly, cyclicGenMatrix_row,
        codewordToPoly_cyclicGenMatrix_row_aux hlt i i.2,
        ← Polynomial.C_mul_X_pow_eq_monomial, smul_eq_C_mul]
      ring
    rw [hsum] at hpoly
    have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
    have hq0 : (∑ i : Fin (m - g.natDegree), Polynomial.monomial (i : ℕ) (α i)) = 0 :=
      (mul_eq_zero.mp hpoly).resolve_right hg0
    intro i
    have hi := congrArg (fun p : K[X] ↦ p.coeff (i : ℕ)) hq0
    simpa [TauCeti.codewordToPoly_def] using
      (TauCeti.coeff_codewordToPoly α i).symm.trans hi
  · have hge : m ≤ g.natDegree := Nat.le_of_not_lt hlt
    have hsub0 : m - g.natDegree = 0 := Nat.sub_eq_zero_of_le hge
    rw [Fintype.linearIndependent_iff]
    intro α _ i
    exact Fin.elim0 (Fin.cast hsub0 i)

/-- For a divisor `g ∣ X ^ m - 1` over a field `K` (`m ≠ 0`), `cyclicGenMatrix m g` is a generator
matrix of `TauCeti.cyclicCodeOfGenPoly m g`. -/
theorem isGeneratorMatrix_cyclicGenMatrix {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {g : K[X]} (hg : g ∣ X ^ m - 1) :
    (TauCeti.cyclicCodeOfGenPoly m g).IsGeneratorMatrix (cyclicGenMatrix m g) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]
  have hle : (cyclicGenMatrix m g).generatedBy ≤ TauCeti.cyclicCodeOfGenPoly m g := by
    rw [Matrix.generatedBy_le_iff]
    intro r
    by_cases hlt : g.natDegree < m
    · rw [TauCeti.mem_cyclicCodeOfGenPoly, cyclicGenMatrix_row,
        codewordToPoly_cyclicGenMatrix_row_aux hlt r r.2]
      exact dvd_mul_left g _
    · have hsub0 : m - g.natDegree = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
      exact Fin.elim0 (Fin.cast hsub0 r)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [Matrix.finrank_generatedBy,
    (linearIndependent_cyclicGenMatrix_row hg).rank_matrix, Fintype.card_fin,
    TauCeti.finrank_cyclicCodeOfGenPoly hg]

/-- If `f * g = X ^ m - 1` over a field `K` (`m ≠ 0`), then `cyclicGenMatrix m f.reverse` is a
parity-check matrix of `TauCeti.cyclicCodeOfGenPoly m g`. -/
theorem isParityCheckMatrix_cyclicGenMatrix_reverse {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {f g : K[X]} (hfg : f * g = X ^ m - 1) :
    (TauCeti.cyclicCodeOfGenPoly m g).IsParityCheckMatrix (cyclicGenMatrix m f.reverse) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hfg]
  exact isGeneratorMatrix_cyclicGenMatrix (TauCeti.reverse_dvd_X_pow_sub_one hfg)

/-- The additive generator matrix
`G_{η_g} = [Ψ(ξ_g), T(Ψ(ξ_g)), …, T^{2n - deg g - 1}(Ψ(ξ_g))]^T`
of a length-`n` quaternary ACC code associated to a binary divisor `g ∣ X ^ (2 * n) - 1`. -/
def conjucyclicGenMatrix {F : Type*} [Field F] [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) (g : (ZMod 2)[X]) :
    Matrix (Fin (2 * n - g.natDegree)) (Fin n) F :=
  Matrix.of fun i : Fin (2 * n - g.natDegree) ↦
    (conjucyclicShiftEquiv hF n ^ (i : ℕ))
      (psiLinearEquiv hF hω n (TauCeti.polyToCodeword (2 * n) g))

/-- Defining equation for `conjucyclicGenMatrix`. -/
theorem conjucyclicGenMatrix_def {F : Type*} [Field F] [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) (g : (ZMod 2)[X]) :
    conjucyclicGenMatrix hF hω n g =
      Matrix.of fun i : Fin (2 * n - g.natDegree) ↦
        (conjucyclicShiftEquiv hF n ^ (i : ℕ))
          (psiLinearEquiv hF hω n (TauCeti.polyToCodeword (2 * n) g)) :=
  rfl

/-- Each row of `conjucyclicGenMatrix hF hω n g` is the `Ψ`-image of the corresponding row of
`cyclicGenMatrix (2 * n) g`. -/
@[simp, grind =]
theorem conjucyclicGenMatrix_row {F : Type*} [Field F] [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) (g : (ZMod 2)[X])
    (i : Fin (2 * n - g.natDegree)) :
    (conjucyclicGenMatrix hF hω n g).row i =
      psiLinearEquiv hF hω n ((cyclicGenMatrix (2 * n) g).row i) := by
  simp [conjucyclicGenMatrix_def, cyclicGenMatrix_row, psiLinearEquiv_cyclicShiftEquiv_pow]

/-- **Lemma 1 (`\label{agm}`)**: For `n ≠ 0` and `g ∣ X ^ (2 * n) - 1` over `ZMod 2`,
`conjucyclicGenMatrix hF hω n g` is an additive generator matrix of
`Ψ(cyclicCodeOfGenPoly (2 * n) g)`. -/
theorem isAdditiveGeneratorMatrix_conjucyclicGenMatrix {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} [NeZero n]
    {g : (ZMod 2)[X]} (hg : g ∣ X ^ (2 * n) - 1) :
    IsAdditiveGeneratorMatrix
      ((TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (psiLinearEquiv hF hω n).toLinearMap)
      (conjucyclicGenMatrix hF hω n g) := by
  have hgen := isGeneratorMatrix_cyclicGenMatrix hg
  have hli := linearIndependent_cyclicGenMatrix_row hg
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows] at hgen
  refine ⟨?_, ?_⟩
  · rw [← hgen, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp [conjucyclicGenMatrix_row]
  · have hcomp : (conjucyclicGenMatrix hF hω n g).row =
        (psiLinearEquiv hF hω n).toLinearMap ∘ (cyclicGenMatrix (2 * n) g).row :=
      funext fun i ↦ conjucyclicGenMatrix_row hF hω n g i
    rw [hcomp]
    exact hli.map' (psiLinearEquiv hF hω n).toLinearMap (psiLinearEquiv hF hω n).ker

/-- **Master rank identity**: For any matrices `G : Matrix ρ ι K` and `H : Matrix σ ι K` over a
field `K`, `rank (G * Hᵀ) + finrank K (G.generatedBy ⊓ H.checkedBy) = finrank K G.generatedBy`. -/
theorem rank_mul_transpose_add_finrank_generatedBy_inf_checkedBy
    {K ι ρ σ : Type*} [Field K] [Fintype ι] [Fintype ρ] [Fintype σ]
    (G : Matrix ρ ι K) (H : Matrix σ ι K) :
    (G * Hᵀ).rank + Module.finrank K ↥(G.generatedBy ⊓ H.checkedBy) =
      Module.finrank K G.generatedBy := by
  let T : G.generatedBy →ₗ[K] (σ → K) := H.mulVecLin.comp G.generatedBy.subtype
  have hrange : LinearMap.range T = LinearMap.range (H * Gᵀ).mulVecLin := by
    ext y
    simp only [T, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists,
      Matrix.mem_generatedBy_iff, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, by rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a ᵥ* G, ⟨a, rfl⟩, by rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]⟩
  have hker : LinearMap.ker T = (G.generatedBy ⊓ H.checkedBy).comap G.generatedBy.subtype := by
    ext ⟨x, hx⟩
    simp only [T, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_comap, Submodule.mem_inf, Matrix.mem_checkedBy_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  have hker_dim : Module.finrank K (LinearMap.ker T) =
      Module.finrank K ↥(G.generatedBy ⊓ H.checkedBy) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hrange_dim : Module.finrank K (LinearMap.range T) = (G * Hᵀ).rank := by
    rw [hrange]
    change (H * Gᵀ).rank = (G * Hᵀ).rank
    rw [← Matrix.rank_transpose (G * Hᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdim := T.finrank_range_add_finrank_ker
  rw [hrange_dim, hker_dim] at hdim
  exact hdim

/-- **Proposition (`\label{lcp1}`, `[GKG20, Cor. 2.3]`)**: If `(E₁, E₂)` is a linear complementary
pair over `K` with generator matrices `G₁, G₂` and parity-check matrices `H₁, H₂`, then
`rank (G₁ * H₂ᵀ) = finrank K E₁` and `rank (G₂ * H₁ᵀ) = finrank K E₂`. -/
theorem rank_mul_transpose_of_isCompl {K : Type*} [Field K] {n k₁ k₂ m₁ m₂ : ℕ}
    {E₁ E₂ : TauCeti.LinearCode K (Fin n)}
    {G₁ : Matrix (Fin k₁) (Fin n) K} {H₁ : Matrix (Fin m₁) (Fin n) K}
    {G₂ : Matrix (Fin k₂) (Fin n) K} {H₂ : Matrix (Fin m₂) (Fin n) K}
    (hG₁ : E₁.IsGeneratorMatrix G₁) (hH₁ : E₁.IsParityCheckMatrix H₁)
    (hG₂ : E₂.IsGeneratorMatrix G₂) (hH₂ : E₂.IsParityCheckMatrix H₂)
    (hLCP : E₁ ⊓ E₂ = ⊥ ∧ E₁ ⊔ E₂ = ⊤)
    (hk₁ : Module.finrank K E₁ = k₁) (hk₂ : Module.finrank K E₂ = k₂) :
    (G₁ * H₂ᵀ).rank = k₁ ∧ (G₂ * H₁ᵀ).rank = k₂ := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG₁ hG₂
  rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH₁ hH₂
  have h1 := rank_mul_transpose_add_finrank_generatedBy_inf_checkedBy G₁ H₂
  have h2 := rank_mul_transpose_add_finrank_generatedBy_inf_checkedBy G₂ H₁
  rw [hG₁, hH₂, hLCP.1, finrank_bot, add_zero, hk₁] at h1
  rw [hG₂, hH₁, inf_comm, hLCP.1, finrank_bot, add_zero, hk₂] at h2
  exact ⟨h1, h2⟩

/-- **Proposition (`\label{rpc}`)**: For length-`n` cyclic codes over a field `K` (`n ≠ 0`) with
`g₁ * h₁ = X ^ n - 1`, `g₂ * h₂ = X ^ n - 1`, and `g₂ = h₁`, we have `h₂.reverse = g₁.reverse` and
`h₁.reverse = g₂.reverse`. -/
theorem reverse_parityPoly_eq {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {g₁ h₁ g₂ h₂ : K[X]} (hg₁ : g₁ * h₁ = X ^ n - 1) (hg₂ : g₂ * h₂ = X ^ n - 1)
    (heq : g₂ = h₁) :
    h₂.reverse = g₁.reverse ∧ h₁.reverse = g₂.reverse := by
  have hh₁0 : h₁ ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨g₁, by rw [mul_comm, hg₁]⟩
  have hg₁h₂ : g₁ = h₂ := by
    apply mul_right_cancel₀ hh₁0
    calc
      g₁ * h₁ = X ^ n - 1 := hg₁
      _ = g₂ * h₂ := hg₂.symm
      _ = h₁ * h₂ := by rw [heq]
      _ = h₂ * h₁ := mul_comm h₁ h₂
  exact ⟨congrArg Polynomial.reverse hg₁h₂.symm, congrArg Polynomial.reverse heq.symm⟩

/-- **Corollary 2 (`\label{lcp2}`)**: If `g₁ * g₂ = X ^ n - 1` (`n ≠ 0`), `g₂.natDegree = k`, and
`(cyclicCodeOfGenPoly n g₁, cyclicCodeOfGenPoly n g₂)` is a cyclic complementary pair over `ZMod 2`,
then `rank (G_{g₁} * G_{g₁*}ᵀ) = k` and `rank (G_{g₂} * G_{g₂*}ᵀ) = n - k`. -/
theorem rank_cyclicGenMatrix_mul_reverse_of_isCompl {n k : ℕ} [NeZero n]
    {g₁ g₂ : (ZMod 2)[X]} (hg : g₁ * g₂ = X ^ n - 1) (hdeg : g₂.natDegree = k)
    (hLCP : TauCeti.cyclicCodeOfGenPoly n g₁ ⊓ TauCeti.cyclicCodeOfGenPoly n g₂ = ⊥ ∧
      TauCeti.cyclicCodeOfGenPoly n g₁ ⊔ TauCeti.cyclicCodeOfGenPoly n g₂ = ⊤) :
    (cyclicGenMatrix n g₁ * (cyclicGenMatrix n g₁.reverse)ᵀ).rank = k ∧
      (cyclicGenMatrix n g₂ * (cyclicGenMatrix n g₂.reverse)ᵀ).rank = n - k := by
  have hg₁_dvd : g₁ ∣ X ^ n - 1 := ⟨g₂, hg.symm⟩
  have hg₂_dvd : g₂ ∣ X ^ n - 1 := ⟨g₁, by rw [mul_comm, hg]⟩
  have hg₁0 : g₁ ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₁_dvd
  have hg₂0 : g₂ ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₂_dvd
  have hdeg_sum : g₁.natDegree + g₂.natDegree = n := by
    rw [← Polynomial.natDegree_mul hg₁0 hg₂0, hg, ← Polynomial.C_1,
      Polynomial.natDegree_X_pow_sub_C]
  obtain ⟨hr1, hr2⟩ := rank_mul_transpose_of_isCompl
    (isGeneratorMatrix_cyclicGenMatrix hg₁_dvd)
    (isParityCheckMatrix_cyclicGenMatrix_reverse (by rw [mul_comm]; exact hg))
    (isGeneratorMatrix_cyclicGenMatrix hg₂_dvd)
    (isParityCheckMatrix_cyclicGenMatrix_reverse hg)
    hLCP
    (TauCeti.finrank_cyclicCodeOfGenPoly hg₁_dvd)
    (TauCeti.finrank_cyclicCodeOfGenPoly hg₂_dvd)
  exact ⟨by omega, by rw [hr2, hdeg]⟩

private lemma codewordToPoly_comp_rev {K : Type*} [CommSemiring K] {m : ℕ} [NeZero m]
    (v : Fin m → K) :
    TauCeti.codewordToPoly (v ∘ Fin.rev) =
      Polynomial.reflect (m - 1) (TauCeti.codewordToPoly v) := by
  have hm : 0 < m := NeZero.pos m
  ext k
  by_cases hk : k < m
  · have hk_le : k ≤ m - 1 := by omega
    have hidx : (⟨k, hk⟩ : Fin m).rev = ⟨m - 1 - k, by omega⟩ := Fin.ext (by simp; omega)
    have h1 : (TauCeti.codewordToPoly (v ∘ Fin.rev)).coeff k = (v ∘ Fin.rev) ⟨k, hk⟩ :=
      TauCeti.coeff_codewordToPoly (v ∘ Fin.rev) ⟨k, hk⟩
    have h2 : (TauCeti.codewordToPoly v).coeff (m - 1 - k) = v ⟨m - 1 - k, by omega⟩ :=
      TauCeti.coeff_codewordToPoly v ⟨m - 1 - k, by omega⟩
    rw [h1, Function.comp_apply, hidx, Polynomial.coeff_reflect, Polynomial.revAt_le hk_le, h2]
  · have hle : m ≤ k := Nat.le_of_not_lt hk
    have hk_gt : m - 1 < k := by omega
    rw [TauCeti.coeff_codewordToPoly_of_ge _ hle, Polynomial.coeff_reflect,
      Polynomial.revAt_eq_self_of_lt hk_gt,
      TauCeti.coeff_codewordToPoly_of_ge _ hle]

private lemma reflect_eq_reverse_mul_X_pow_local {K : Type*} [Semiring K] {N : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [Polynomial.coeff_reflect, Polynomial.coeff_mul_X_pow']
  split_ifs with hm
  · rw [Polynomial.coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [Polynomial.revAt_le hmN, Polynomial.revAt_le (by omega)]
      congr 1
      omega
    · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN),
        Polynomial.revAt_eq_self_of_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hmN : m ≤ N := by omega
    rw [Polynomial.revAt_le hmN, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Coordinate reversal `Fin.rev : Fin m ≃ Fin m` maps `TauCeti.cyclicCodeOfGenPoly m f` onto
`TauCeti.cyclicCodeOfGenPoly m f.reverse` for every divisor `f ∣ X ^ m - 1` (`m ≠ 0`). -/
theorem reindex_cyclicCodeOfGenPoly_rev {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {f : K[X]} (hf : f ∣ X ^ m - 1) :
    TauCeti.reindex (TauCeti.cyclicCodeOfGenPoly m f)
        ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ =
      TauCeti.cyclicCodeOfGenPoly m f.reverse := by
  have hfrev_rev : f.reverse.reverse = f := by
    ext k
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one hf, Polynomial.revAt_invol]
  have hrev_rev_mul : ∀ r : K[X], r.reverse.reverse * X ^ r.natTrailingDegree = r := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; simp
    · ext k
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hk
      · simp only [Polynomial.coeff_reverse, Polynomial.reverse_natDegree]
        have ht_le : r.natTrailingDegree ≤ r.natDegree :=
          Polynomial.natTrailingDegree_le_natDegree r
        by_cases hkr : k ≤ r.natDegree
        · have hk1 : k - r.natTrailingDegree ≤ r.natDegree - r.natTrailingDegree := by omega
          rw [Polynomial.revAt_le hk1, Polynomial.revAt_le (by omega)]
          congr 1
          omega
        · rw [Polynomial.revAt_eq_self_of_lt
              (show r.natDegree - r.natTrailingDegree < k - r.natTrailingDegree by omega)]
          by_cases hk2 : k - r.natTrailingDegree ≤ r.natDegree
          · rw [Polynomial.revAt_le hk2,
              Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          · rw [Polynomial.revAt_eq_self_of_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · exact (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_not_ge hk)).symm
  ext v
  rw [TauCeti.mem_reindex, TauCeti.mem_cyclicCodeOfGenPoly]
  have hrev_v : (∃ x ∈ TauCeti.cyclicCodeOfGenPoly m f, ∀ j, x (Fin.rev j) = v j) ↔
      v ∘ Fin.rev ∈ TauCeti.cyclicCodeOfGenPoly m f := by
    constructor
    · rintro ⟨x, hx, hxv⟩
      have hxeq : v ∘ Fin.rev = x := funext fun j ↦ by
        rw [Function.comp_apply, ← hxv (Fin.rev j), Fin.rev_rev]
      rwa [hxeq]
    · intro hv
      exact ⟨v ∘ Fin.rev, hv, fun j ↦ by simp⟩
  change (∃ x ∈ TauCeti.cyclicCodeOfGenPoly m f, ∀ j, x (Fin.rev j) = v j) ↔
    f.reverse ∣ TauCeti.codewordToPoly v
  rw [hrev_v, TauCeti.mem_cyclicCodeOfGenPoly, codewordToPoly_comp_rev]
  set p := TauCeti.codewordToPoly v
  have hp_deg : p.natDegree ≤ m - 1 := Nat.le_sub_one_of_lt (TauCeti.natDegree_codewordToPoly_lt v)
  rw [reflect_eq_reverse_mul_X_pow_local hp_deg]
  constructor
  · rintro ⟨q, hq⟩
    have hXrev : (X ^ (m - 1 - p.natDegree) : K[X]).reverse = 1 := by
      rw [← one_mul (X ^ (m - 1 - p.natDegree)), Polynomial.reverse_mul_X_pow,
        ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]
    have hrev := congrArg Polynomial.reverse hq
    rw [Polynomial.reverse_mul_of_domain, hXrev, mul_one,
      Polynomial.reverse_mul_of_domain] at hrev
    refine ⟨q.reverse * X ^ p.natTrailingDegree, ?_⟩
    calc p = p.reverse.reverse * X ^ p.natTrailingDegree := (hrev_rev_mul p).symm
      _ = (f.reverse * q.reverse) * X ^ p.natTrailingDegree := by rw [hrev]
      _ = f.reverse * (q.reverse * X ^ p.natTrailingDegree) := by ring
  · rintro ⟨q, hq⟩
    have hrev := congrArg Polynomial.reverse hq
    rw [Polynomial.reverse_mul_of_domain, hfrev_rev] at hrev
    refine ⟨q.reverse * X ^ (m - 1 - p.natDegree), ?_⟩
    rw [hrev]
    ring

/-- Reversing coordinates commutes with `psiLinearEquiv` up to coordinatewise conjugation `conjVec`.
-/
theorem psiLinearEquiv_comp_rev {F : Type*} [Field F] [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) (u : Fin (2 * n) → ZMod 2) :
    psiLinearEquiv hF hω n (u ∘ Fin.rev) =
      conjVec hF ((psiLinearEquiv hF hω n u) ∘ Fin.rev) := by
  have h2 : (2 : F) = 0 := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  ext i
  simp only [psiLinearEquiv_apply, conjVec_apply, Function.comp_apply, conj_apply]
  have hrev1 : Fin.rev (⟨(i : ℕ), by omega⟩ : Fin (2 * n)) =
      (⟨(Fin.rev i : ℕ) + n, by omega⟩ : Fin (2 * n)) :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hrev2 : Fin.rev (⟨(i : ℕ) + n, by omega⟩ : Fin (2 * n)) =
      (⟨(Fin.rev i : ℕ), by omega⟩ : Fin (2 * n)) :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [hrev1, hrev2, map_add (algebraMap (ZMod 2) F), map_add (algebraMap (ZMod 2) F)]
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  set a := u ⟨(Fin.rev i : ℕ), by omega⟩
  set b := u ⟨(Fin.rev i : ℕ) + n, by omega⟩
  rcases hcases a with ha | ha <;> rcases hcases b with hb | hb
  · simp [a, b, ha, hb]
  · simp only [a, b, ha, hb, map_zero, map_one, zero_add, add_zero, one_mul]
    linear_combination -hω + (1 + ω) * h2
  · simp only [a, b, ha, hb, map_zero, map_one, zero_add, add_zero, one_mul]
    linear_combination -hω
  · simp only [a, b, ha, hb, map_one]
    linear_combination (-ω - 2 * ω ^ 2) * h2

/-- **Theorem 1 (`\label{acp}`)**: Let `C₁ = Ψ(D₁)` and `C₂ = Ψ(D₂)` be length-`n` quaternary ACC
codes associated with binary cyclic codes `D₁ = ⟨g₁⟩` and `D₂ = ⟨g₂⟩`, where
`g₁ * g₂ = X ^ (2 * n) - 1` and `g₂.natDegree = k`. If `(C₁, C₂)` is an additive complementary pair
(ACP), then:
1. `rank (G_{η_{g₁}} ⊙_{Tr} G_{η_{g₁*}}ᵀ) = k`,
2. `rank (G_{η_{g₂}} ⊙_{Tr} G_{η_{g₂*}}ᵀ) = 2 * n - k`, and
3. `C₁` and `C₂^{\perp_{Tr}}` are permutation equivalent
   (`TauCeti.AdditiveCode.IsPermutationEquivalent`). -/
theorem rank_conjucyclicGenMatrix_traceMul_and_equiv_of_isACP
    {F : Type*} [Field F] [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {n k : ℕ} [NeZero n]
    {g₁ g₂ : (ZMod 2)[X]} (hg : g₁ * g₂ = X ^ (2 * n) - 1) (hdeg : g₂.natDegree = k)
    {C₁ C₂ : Submodule (ZMod 2) (Fin n → F)}
    (hC₁ : C₁ = (TauCeti.cyclicCodeOfGenPoly (2 * n) g₁).map (psiLinearEquiv hF hω n).toLinearMap)
    (hC₂ : C₂ = (TauCeti.cyclicCodeOfGenPoly (2 * n) g₂).map (psiLinearEquiv hF hω n).toLinearMap)
    (hACP : IsACP C₁ C₂) :
    (traceMul (conjucyclicGenMatrix hF hω n g₁)
        (conjucyclicGenMatrix hF hω n g₁.reverse)ᵀ).rank = k ∧
      (traceMul (conjucyclicGenMatrix hF hω n g₂)
        (conjucyclicGenMatrix hF hω n g₂.reverse)ᵀ).rank = 2 * n - k ∧
      TauCeti.AdditiveCode.IsPermutationEquivalent
        C₁.toAddSubgroup (traceDual C₂).toAddSubgroup := by
  let D₁ := TauCeti.cyclicCodeOfGenPoly (2 * n) g₁
  let D₂ := TauCeti.cyclicCodeOfGenPoly (2 * n) g₂
  have hLCP : D₁ ⊓ D₂ = ⊥ ∧ D₁ ⊔ D₂ = ⊤ := by
    rw [isACP_def, hC₁, hC₂] at hACP
    refine ⟨?_, ?_⟩
    · apply Submodule.map_injective_of_injective (psiLinearEquiv hF hω n).injective
      rw [Submodule.map_inf _ (psiLinearEquiv hF hω n).injective, Submodule.map_bot]
      exact hACP.1
    · apply Submodule.map_injective_of_injective (psiLinearEquiv hF hω n).injective
      rw [Submodule.map_sup, ← LinearMap.range_eq_map,
        LinearMap.range_eq_top.mpr (psiLinearEquiv hF hω n).surjective]
      exact hACP.2
  obtain ⟨hr1, hr2⟩ := rank_cyclicGenMatrix_mul_reverse_of_isCompl hg hdeg hLCP
  have htm_eq : ∀ f₁ f₂ : (ZMod 2)[X],
      traceMul (conjucyclicGenMatrix hF hω n f₁) (conjucyclicGenMatrix hF hω n f₂)ᵀ =
        cyclicGenMatrix (2 * n) f₁ * (cyclicGenMatrix (2 * n) f₂)ᵀ := by
    intro f₁ f₂
    ext i j
    rw [traceMul_apply_eq_traceInner, Matrix.col_transpose, conjucyclicGenMatrix_row,
      conjucyclicGenMatrix_row, Matrix.mul_apply]
    have hdot :
        ((cyclicGenMatrix (2 * n) f₁).row i) ⬝ᵥ ((cyclicGenMatrix (2 * n) f₂).row j) =
          ∑ x : Fin (2 * n), cyclicGenMatrix (2 * n) f₁ i x * (cyclicGenMatrix (2 * n) f₂)ᵀ x j :=
      rfl
    rw [← hdot, traceInner_psiLinearEquiv]
  refine ⟨?_, ?_, ?_⟩
  · rw [htm_eq g₁ g₁.reverse, hr1]
  · rw [htm_eq g₂ g₂.reverse, hr2]
  · rw [TauCeti.AdditiveCode.isPermutationEquivalent_iff]
    let revEquiv : ∀ m : ℕ, Fin m ≃ Fin m :=
      fun m ↦ ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    refine ⟨revEquiv n, ?_⟩
    have hg₁_dvd : g₁ ∣ X ^ (2 * n) - 1 := ⟨g₂, hg.symm⟩
    have hC₁_acc : IsConjucyclicCode hF C₁ := by
      rw [hC₁, isConjucyclicCode_map_psiLinearEquiv_iff]
      exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg₁_dvd
    have hdual_D₂ : Submodule.euclideanDual D₂ = TauCeti.reindex D₁ (revEquiv (2 * n)) := by
      rw [TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hg,
        reindex_cyclicCodeOfGenPoly_rev hg₁_dvd]
    have hdual_C₂ : traceDual C₂ =
        (TauCeti.reindex D₁ (revEquiv (2 * n))).map (psiLinearEquiv hF hω n).toLinearMap := by
      rw [hC₂, traceDual_map_psiLinearEquiv hF hω, hdual_D₂]
    ext y
    change y ∈ TauCeti.AdditiveCode.reindex C₁.toAddSubgroup (revEquiv n) ↔ y ∈ traceDual C₂
    rw [TauCeti.AdditiveCode.mem_reindex, hdual_C₂, Submodule.mem_map]
    simp only [revEquiv, Equiv.coe_fn_symm_mk, LinearEquiv.coe_toLinearMap,
      TauCeti.mem_reindex, Equiv.coe_fn_mk]
    constructor
    · intro hy
      refine ⟨(psiLinearEquiv hF hω n).symm y, ?_, ?_⟩
      · refine ⟨(psiLinearEquiv hF hω n).symm y ∘ Fin.rev, ?_, fun j ↦ by simp⟩
        have hconj_mem : conjVec hF (y ∘ Fin.rev) ∈ C₁ := hC₁_acc.conjVec_mem hF hy
        have hpsi_rev : psiLinearEquiv hF hω n ((psiLinearEquiv hF hω n).symm y ∘ Fin.rev) =
            conjVec hF (y ∘ Fin.rev) := by
          simp only [psiLinearEquiv_comp_rev, LinearEquiv.apply_symm_apply]
        rw [← hpsi_rev] at hconj_mem
        obtain ⟨z, hzD₁, hz_eq⟩ := Submodule.mem_map.mp (hC₁ ▸ hconj_mem)
        have hzeq' : z = (psiLinearEquiv hF hω n).symm y ∘ Fin.rev :=
          (psiLinearEquiv hF hω n).injective hz_eq
        exact hzeq' ▸ hzD₁
      · exact (psiLinearEquiv hF hω n).apply_symm_apply y
    · rintro ⟨u, ⟨z, hzD₁, hzu⟩, rfl⟩
      have hu_eq : u = z ∘ Fin.rev := funext fun j ↦ (hzu j).symm
      rw [hu_eq, psiLinearEquiv_comp_rev hF hω]
      have hconj_comp : (conjVec hF (psiLinearEquiv hF hω n z ∘ Fin.rev)) ∘ Fin.rev =
          conjVec hF (psiLinearEquiv hF hω n z) := by
        ext i
        simp [conjVec_apply]
      rw [hconj_comp]
      exact hC₁_acc.conjVec_mem hF (hC₁ ▸ Submodule.mem_map_of_mem hzD₁)

end GeneratorAndACP

/-! ### Example 2: Concrete length-7 quaternary ACP witness -/

noncomputable section ExampleTwo

/-- First generating polynomial `g₁(x) = (x + 1)^2 (x^3 + x + 1)^2` in `(ZMod 2)[X]`. -/
def example2Poly1 : (ZMod 2)[X] := (X + 1) ^ 2 * (X ^ 3 + X + 1) ^ 2

/-- Second generating polynomial `g₂(x) = (x^3 + x^2 + 1)^2` in `(ZMod 2)[X]`. -/
def example2Poly2 : (ZMod 2)[X] := (X ^ 3 + X ^ 2 + 1) ^ 2

private lemma two_eq_zero_zmod2_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2, h2, map_zero]

private lemma example2_mul_eq : example2Poly1 * example2Poly2 = X ^ 14 - 1 := by
  have hchar := two_eq_zero_zmod2_poly
  rw [example2Poly1, example2Poly2]
  have h1 : (X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) = X ^ 7 + 1 := by
    calc (X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1)
        = X ^ 7 + 1 + 2 * (X ^ 6 + X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X) := by ring
      _ = X ^ 7 + 1 := by rw [hchar, zero_mul, add_zero]
  have h2 : (X ^ 7 + 1 : (ZMod 2)[X]) ^ 2 = X ^ 14 - 1 := by
    calc (X ^ 7 + 1 : (ZMod 2)[X]) ^ 2 = X ^ 14 - 1 + 2 * (X ^ 7 + 1) := by ring
      _ = X ^ 14 - 1 := by rw [hchar, zero_mul, add_zero]
  calc (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X + 1) ^ 2 * (X ^ 3 + X ^ 2 + 1) ^ 2
      = ((X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1)) ^ 2 := by ring
    _ = (X ^ 7 + 1) ^ 2 := by rw [h1]
    _ = X ^ 14 - 1 := h2

private lemma example2_bezout :
    example2Poly1 * ((X + 1) ^ 4) + example2Poly2 * (X ^ 6) = 1 := by
  have hchar := two_eq_zero_zmod2_poly
  have hcop :
      ((X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1)) * (X + 1) ^ 2 +
        (X ^ 3 + X ^ 2 + 1) * X ^ 3 = 1 := by
    calc ((X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1)) * (X + 1) ^ 2 +
          (X ^ 3 + X ^ 2 + 1) * X ^ 3
        = 1 + 2 * (X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 2 * X) := by ring
      _ = 1 := by rw [hchar, zero_mul, add_zero]
  have hsq := congrArg (fun p : (ZMod 2)[X] ↦ p ^ 2) hcop
  rw [one_pow] at hsq
  calc example2Poly1 * (X + 1) ^ 4 + example2Poly2 * X ^ 6
      = (((X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1)) * (X + 1) ^ 2 +
          (X ^ 3 + X ^ 2 + 1) * X ^ 3) ^ 2 -
        2 * (((X + 1) * (X ^ 3 + X + 1) * (X + 1) ^ 2) *
          ((X ^ 3 + X ^ 2 + 1) * X ^ 3)) := by
        rw [example2Poly1, example2Poly2]; ring
    _ = 1 := by rw [hsq, hchar, zero_mul, sub_zero]

/-- First length-`7` quaternary ACC code `C₁ = Ψ(⟨(x + 1)^2 (x^3 + x + 1)^2⟩)` in Example 2. -/
def example2CodeOne : Submodule (ZMod 2) (Fin 7 → GaloisField 2 2) :=
  (TauCeti.cyclicCodeOfGenPoly 14 example2Poly1).map
    (psiLinearEquiv (GaloisField.card 2 2 (by decide))
      TauCeti.Hexacode.omega_sq_add_omega_add_one 7).toLinearMap

/-- Second length-`7` quaternary ACC code `C₂ = Ψ(⟨(x^3 + x^2 + 1)^2⟩)` in Example 2. -/
def example2CodeTwo : Submodule (ZMod 2) (Fin 7 → GaloisField 2 2) :=
  (TauCeti.cyclicCodeOfGenPoly 14 example2Poly2).map
    (psiLinearEquiv (GaloisField.card 2 2 (by decide))
      TauCeti.Hexacode.omega_sq_add_omega_add_one 7).toLinearMap

/-- **Example 2**: `(example2CodeOne, example2CodeTwo)` is a length-`7` quaternary ACP of ACC
codes with trace-product ranks `6` and `8` and permutation equivalence `C₁ ~ C₂^{\perp_{Tr}}`. -/
theorem example2_isACP_and_ranks
    (hF : Nat.card (GaloisField 2 2) = 4)
    {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    (hω_eq : ω = TauCeti.Hexacode.omega) :
    IsACP example2CodeOne example2CodeTwo ∧
      (traceMul (conjucyclicGenMatrix hF hω 7 example2Poly1)
        (conjucyclicGenMatrix hF hω 7 example2Poly1.reverse)ᵀ).rank = 6 ∧
      (traceMul (conjucyclicGenMatrix hF hω 7 example2Poly2)
        (conjucyclicGenMatrix hF hω 7 example2Poly2.reverse)ᵀ).rank = 8 ∧
      TauCeti.AdditiveCode.IsPermutationEquivalent
        example2CodeOne.toAddSubgroup (traceDual example2CodeTwo).toAddSubgroup := by
  subst hω_eq
  have hdeg2 : example2Poly2.natDegree = 6 := by rw [example2Poly2]; compute_degree!
  have hLCP : TauCeti.cyclicCodeOfGenPoly 14 example2Poly1 ⊓
      TauCeti.cyclicCodeOfGenPoly 14 example2Poly2 = ⊥ ∧
      TauCeti.cyclicCodeOfGenPoly 14 example2Poly1 ⊔
      TauCeti.cyclicCodeOfGenPoly 14 example2Poly2 = ⊤ := by
    refine ⟨eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦ ?_, Submodule.eq_top_iff'.mpr fun v ↦ ?_⟩
    · obtain ⟨q₁, hq₁⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hv1
      obtain ⟨q₂, hq₂⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hv2
      have ht1 : TauCeti.codewordToPoly v * example2Poly1 =
          example2Poly2 * q₂ * example2Poly1 := by rw [hq₂]
      have ht2 : TauCeti.codewordToPoly v * example2Poly2 =
          example2Poly1 * q₁ * example2Poly2 := by rw [hq₁]
      have hdvd : X ^ 14 - 1 ∣ TauCeti.codewordToPoly v := by
        refine ⟨q₂ * (X + 1) ^ 4 + q₁ * X ^ 6, ?_⟩
        calc TauCeti.codewordToPoly v
            = TauCeti.codewordToPoly v * 1 := (mul_one _).symm
          _ = TauCeti.codewordToPoly v *
                (example2Poly1 * (X + 1) ^ 4 + example2Poly2 * X ^ 6) := by
            rw [example2_bezout]
          _ = (TauCeti.codewordToPoly v * example2Poly1) * (X + 1) ^ 4 +
                (TauCeti.codewordToPoly v * example2Poly2) * X ^ 6 := by ring
          _ = (example2Poly2 * q₂ * example2Poly1) * (X + 1) ^ 4 +
                (example2Poly1 * q₁ * example2Poly2) * X ^ 6 := by rw [ht1, ht2]
          _ = (example2Poly1 * example2Poly2) *
                (q₂ * (X + 1) ^ 4 + q₁ * X ^ 6) := by ring
          _ = (X ^ 14 - 1) * _ := by rw [example2_mul_eq]
      rw [← TauCeti.cyclicCodeOfGenPoly_X_pow_sub_one (R := ZMod 2) (n := 14)]
      exact TauCeti.mem_cyclicCodeOfGenPoly.mpr hdvd
    · rw [Submodule.mem_sup]
      let u₁ : (ZMod 2)[X] := (X + 1) ^ 4
      let u₂ : (ZMod 2)[X] := X ^ 6
      let w₁ : Fin 14 → ZMod 2 :=
        TauCeti.polyToCodeword 14 ((example2Poly1 * u₁ * TauCeti.codewordToPoly v) % (X ^ 14 - 1))
      let w₂ : Fin 14 → ZMod 2 :=
        TauCeti.polyToCodeword 14 ((example2Poly2 * u₂ * TauCeti.codewordToPoly v) % (X ^ 14 - 1))
      have hXn_deg : (X ^ 14 - 1 : (ZMod 2)[X]).degree = (14 : WithBot ℕ) := by
        rw [← Polynomial.C_1]; exact Polynomial.degree_X_pow_sub_C (by norm_num) (1 : ZMod 2)
      have hXn0 : (X ^ 14 - 1 : (ZMod 2)[X]) ≠ 0 := by
        rw [← Polynomial.C_1]
        exact (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (by norm_num)).ne_zero
      have hw₁_mem : w₁ ∈ TauCeti.cyclicCodeOfGenPoly 14 example2Poly1 := by
        refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
          ((Polynomial.degree_mod_lt _ hXn0).trans_eq hXn_deg) ?_
        rw [EuclideanDomain.mod_eq_sub_mul_div]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right example2Poly1 u₁) _)
          (dvd_mul_of_dvd_left ⟨example2Poly2, example2_mul_eq.symm⟩ _)
      have hw₂_mem : w₂ ∈ TauCeti.cyclicCodeOfGenPoly 14 example2Poly2 := by
        refine TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
          ((Polynomial.degree_mod_lt _ hXn0).trans_eq hXn_deg) ?_
        rw [EuclideanDomain.mod_eq_sub_mul_div]
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right example2Poly2 u₂) _)
          (dvd_mul_of_dvd_left ⟨example2Poly1, by rw [mul_comm, example2_mul_eq]⟩ _)
      refine ⟨w₁, hw₁_mem, w₂, hw₂_mem, ?_⟩
      apply TauCeti.codewordToPoly_injective
      rw [map_add, TauCeti.codewordToPoly_polyToCodeword_of_degree_lt
          ((Polynomial.degree_mod_lt _ hXn0).trans_eq hXn_deg),
        TauCeti.codewordToPoly_polyToCodeword_of_degree_lt
          ((Polynomial.degree_mod_lt _ hXn0).trans_eq hXn_deg),
        ← Polynomial.add_mod]
      have hsum_mod :
          (example2Poly1 * u₁ * TauCeti.codewordToPoly v +
              example2Poly2 * u₂ * TauCeti.codewordToPoly v) =
            TauCeti.codewordToPoly v := by
        calc example2Poly1 * u₁ * TauCeti.codewordToPoly v +
              example2Poly2 * u₂ * TauCeti.codewordToPoly v
            = (example2Poly1 * u₁ + example2Poly2 * u₂) * TauCeti.codewordToPoly v := by ring
          _ = 1 * TauCeti.codewordToPoly v := by rw [example2_bezout]
          _ = TauCeti.codewordToPoly v := one_mul _
      rw [hsum_mod]
      exact (Polynomial.mod_eq_self_iff hXn0).mpr
        ((TauCeti.degree_codewordToPoly_lt v).trans_eq hXn_deg.symm)
  have hC₁_eq : example2CodeOne = (TauCeti.cyclicCodeOfGenPoly 14 example2Poly1).map
      (psiLinearEquiv hF hω 7).toLinearMap := rfl
  have hC₂_eq : example2CodeTwo = (TauCeti.cyclicCodeOfGenPoly 14 example2Poly2).map
      (psiLinearEquiv hF hω 7).toLinearMap := rfl
  have hACP : IsACP example2CodeOne example2CodeTwo := by
    rw [isACP_def, hC₁_eq, hC₂_eq]
    refine ⟨?_, ?_⟩
    · rw [← Submodule.map_inf _ (psiLinearEquiv hF hω 7).injective, hLCP.1, Submodule.map_bot]
    · rw [← Submodule.map_sup, hLCP.2, ← LinearMap.range_eq_map,
        LinearMap.range_eq_top.mpr (psiLinearEquiv hF hω 7).surjective]
  obtain ⟨hr1, hr2, heq⟩ := rank_conjucyclicGenMatrix_traceMul_and_equiv_of_isACP
    hF hω example2_mul_eq hdeg2 hC₁_eq hC₂_eq hACP
  exact ⟨hACP, hr1, hr2, heq⟩

private lemma reverse_sq_eq {R : Type*} [CommRing R] [NoZeroDivisors R] (p : R[X]) :
    (p ^ 2).reverse = p.reverse ^ 2 := by
  rw [sq, sq, Polynomial.reverse_mul_of_domain]

private lemma example2_poly_forms :
    example2Poly1 = 1 + X ^ 4 + X ^ 6 + X ^ 8 ∧
      example2Poly1.reverse = 1 + X ^ 2 + X ^ 4 + X ^ 8 ∧
      example2Poly2 = 1 + X ^ 4 + X ^ 6 ∧
      example2Poly2.reverse = 1 + X ^ 2 + X ^ 6 := by
  have hchar := two_eq_zero_zmod2_poly
  have hp1 : example2Poly1 = 1 + X ^ 4 + X ^ 6 + X ^ 8 := by
    rw [example2Poly1]
    calc (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X + 1) ^ 2
        = 1 + X ^ 4 + X ^ 6 + X ^ 8 +
            2 * (X ^ 7 + X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + 3 * X ^ 2 + 2 * X) := by
          ring
      _ = 1 + X ^ 4 + X ^ 6 + X ^ 8 := by rw [hchar, zero_mul, add_zero]
  have hp2 : example2Poly2 = 1 + X ^ 4 + X ^ 6 := by
    rw [example2Poly2]
    calc (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ^ 2
        = 1 + X ^ 4 + X ^ 6 + 2 * (X ^ 5 + X ^ 3 + X ^ 2) := by ring
      _ = 1 + X ^ 4 + X ^ 6 := by rw [hchar, zero_mul, add_zero]
  have hX1 : (X + 1 : (ZMod 2)[X]).reverse = X + 1 := by
    rw [← Polynomial.C_1, Polynomial.reverse_add_C, Polynomial.natDegree_X, pow_one]
    have hXr : (X : (ZMod 2)[X]).reverse = 1 := by
      rw [← one_mul X, Polynomial.reverse_mul_X, ← Polynomial.C_1, Polynomial.reverse_C,
        Polynomial.C_1]
    rw [hXr, Polynomial.C_1, one_mul, add_comm]
  have hX3_1 : (X ^ 3 + X + 1 : (ZMod 2)[X]).reverse = X ^ 3 + X ^ 2 + 1 := by
    have hd : (X ^ 3 + X : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    have hd2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    have hX2r : (X ^ 2 : (ZMod 2)[X]).reverse = 1 := by
      rw [← one_mul (X ^ 2), Polynomial.reverse_mul_X_pow, ← Polynomial.C_1,
        Polynomial.reverse_C, Polynomial.C_1]
    have hX3r : (X ^ 3 + X : (ZMod 2)[X]).reverse = X ^ 2 + 1 := by
      rw [show (X ^ 3 + X : (ZMod 2)[X]) = (X ^ 2 + 1) * X by ring, Polynomial.reverse_mul_X,
        ← Polynomial.C_1, Polynomial.reverse_add_C, hd2, hX2r, Polynomial.C_1, one_mul, add_comm]
    rw [← Polynomial.C_1, Polynomial.reverse_add_C, hd, hX3r, Polynomial.C_1]; ring
  have hX3_2 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).reverse = X ^ 3 + X + 1 := by
    have hrev := congrArg Polynomial.reverse hX3_1
    have hc0 : (X ^ 3 + X + 1 : (ZMod 2)[X]).coeff 0 ≠ 0 := by simp
    have hdeg : (X ^ 3 + X + 1 : (ZMod 2)[X]).reverse.natDegree =
        (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree := by
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
        Nat.sub_zero]
    have hrr : (X ^ 3 + X + 1 : (ZMod 2)[X]).reverse.reverse = X ^ 3 + X + 1 := by
      ext k; rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg, Polynomial.revAt_invol]
    exact hrr ▸ hrev.symm
  have hr1 : example2Poly1.reverse = 1 + X ^ 2 + X ^ 4 + X ^ 8 := by
    rw [example2Poly1, Polynomial.reverse_mul_of_domain, reverse_sq_eq, reverse_sq_eq, hX1, hX3_1]
    calc (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X ^ 2 + 1) ^ 2
        = 1 + X ^ 2 + X ^ 4 + X ^ 8 +
            2 * (2 * X ^ 7 + 3 * X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + X) := by
          ring
      _ = 1 + X ^ 2 + X ^ 4 + X ^ 8 := by rw [hchar, zero_mul, add_zero]
  have hr2 : example2Poly2.reverse = 1 + X ^ 2 + X ^ 6 := by
    rw [example2Poly2, reverse_sq_eq, hX3_2]
    calc (X ^ 3 + X + 1 : (ZMod 2)[X]) ^ 2
        = 1 + X ^ 2 + X ^ 6 + 2 * (X ^ 4 + X ^ 3 + X) := by ring
      _ = 1 + X ^ 2 + X ^ 6 := by rw [hchar, zero_mul, add_zero]
  exact ⟨hp1, hr1, hp2, hr2⟩

private lemma psi_apply_val {F : Type*} [Field F] [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) (u : Fin (2 * n) → ZMod 2) (i : Fin n) :
    psiLinearEquiv hF hω n u i =
      match (u ⟨i, by omega⟩).val, (u ⟨i + n, by omega⟩).val with
      | 0, 0 => 0
      | 0, _ => ω
      | _, 0 => ω ^ 2
      | _, _ => 1 := by
  have h2 : (2 : F) = 0 := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  have hsq : ω ^ 2 = 1 + ω := by
    calc ω ^ 2 = ω ^ 2 + (ω ^ 2 + ω + 1) := by rw [hω, add_zero]
      _ = 1 + ω + 2 * ω ^ 2 := by ring
      _ = 1 + ω := by rw [h2, zero_mul, add_zero]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  set a := u ⟨i, by omega⟩
  set b := u ⟨i + n, by omega⟩
  rcases hcases a with ha | ha <;>
    rcases hcases b with hb | hb <;>
    simp [psiLinearEquiv_apply, a, b, ha, hb, hsq, h11]

private lemma coeff_add_X_pow (p q : (ZMod 2)[X]) (k : ℕ) :
    (p + q).coeff k = p.coeff k + q.coeff k := Polynomial.coeff_add p q k

private lemma polyToCodeword14_eq {p q : (ZMod 2)[X]} (hpq : p = q) (v : Fin 14 → ZMod 2)
    (hv : ∀ j : Fin 14, q.coeff (j : ℕ) = v j) : TauCeti.polyToCodeword 14 p = v := by
  ext j; rw [TauCeti.polyToCodeword_apply, hpq, hv]

private lemma example2_codewords :
    TauCeti.polyToCodeword 14 example2Poly1 = ![1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0] ∧
      TauCeti.polyToCodeword 14 example2Poly1.reverse =
        ![1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] ∧
      TauCeti.polyToCodeword 14 example2Poly2 = ![1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] ∧
      TauCeti.polyToCodeword 14 example2Poly2.reverse =
        ![1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] := by
  obtain ⟨hp1, hr1, hp2, hr2⟩ := example2_poly_forms
  refine ⟨polyToCodeword14_eq hp1 _ fun j ↦ ?_, polyToCodeword14_eq hr1 _ fun j ↦ ?_,
      polyToCodeword14_eq hp2 _ fun j ↦ ?_, polyToCodeword14_eq hr2 _ fun j ↦ ?_⟩ <;>
    · fin_cases j <;> simp only [coeff_add_X_pow, Polynomial.coeff_one, Polynomial.coeff_X_pow] <;>
        decide

private lemma psi7_eq {F : Type*} [Field F] [Algebra (ZMod 2) F] (hF : Nat.card F = 4)
    {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {u v : Fin 14 → ZMod 2} (huv : u = v) (w : Fin 7 → F)
    (hw : ∀ i : Fin 7,
      (match (v ⟨i, by omega⟩).val, (v ⟨i + 7, by omega⟩).val with
      | 0, 0 => (0 : F) | 0, _ => ω | _, 0 => ω ^ 2 | _, _ => 1) = w i) :
    psiLinearEquiv hF hω 7 u = w := by
  subst huv; ext i; rw [psi_apply_val hF hω]; exact hw i

/-- Exact generator vectors `η_{g₁}`, `η_{g₁*}`, `η_{g₂}`, and `η_{g₂*}` in Example 2. -/
theorem example2_eta_vectors
    (hF : Nat.card (GaloisField 2 2) = 4)
    {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0) :
    psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example2Poly1) =
        ![ω ^ 2, ω, 0, 0, ω ^ 2, 0, ω ^ 2] ∧
      psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example2Poly1.reverse) =
        ![ω ^ 2, ω, ω ^ 2, 0, ω ^ 2, 0, 0] ∧
      psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example2Poly2) =
        ![ω ^ 2, 0, 0, 0, ω ^ 2, 0, ω ^ 2] ∧
      psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example2Poly2.reverse) =
        ![ω ^ 2, 0, ω ^ 2, 0, 0, 0, ω ^ 2] := by
  obtain ⟨hv1, hvr1, hv2, hvr2⟩ := example2_codewords
  refine ⟨psi7_eq hF hω hv1 _ fun i ↦ ?_, psi7_eq hF hω hvr1 _ fun i ↦ ?_,
      psi7_eq hF hω hv2 _ fun i ↦ ?_, psi7_eq hF hω hvr2 _ fun i ↦ ?_⟩ <;>
    · fin_cases i <;> rfl

/-- Exact `6 × 6` trace-product matrix `G_{η_{g₁}} ⊙_{Tr} G_{η_{g₁*}}ᵀ` displayed in Example 2. -/
def example2ExpectedMatrix1 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 4 => 1 | 1, 1 => 1 | 1, 5 => 1 | 2, 2 => 1
    | 3, 3 => 1 | 4, 4 => 1 | 5, 5 => 1 | _, _ => 0

/-- Exact `8 × 8` transpose matrix `(G_{η_{g₂}} ⊙_{Tr} G_{η_{g₂*}}ᵀ)ᵀ` (equal to
`G_{η_{g₂*}} ⊙_{Tr} G_{η_{g₂}}ᵀ`). -/
def example2ExpectedMatrix2 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 6 => 1 | 1, 7 => 1 | 2, 0 => 1 | 3, 1 => 1
    | 4, 2 => 1 | 5, 3 => 1 | 6, 0 => 1 | 6, 4 => 1
    | 7, 1 => 1 | 7, 5 => 1 | _, _ => 0

/-- Displayed `8 × 8` matrix in Example 2 (`acc_code.tex`, line 309), which equals
`example2ExpectedMatrix2` except for a `1` at entry `(5, 1)`. -/
def example2PrintedMatrix2 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 6 => 1 | 1, 7 => 1 | 2, 0 => 1 | 3, 1 => 1
    | 4, 2 => 1 | 5, 1 => 1 | 5, 3 => 1 | 6, 0 => 1
    | 6, 4 => 1 | 7, 1 => 1 | 7, 5 => 1 | _, _ => 0

private lemma example2_degs :
    example2Poly1.natDegree = 8 ∧ example2Poly1.reverse.natDegree = 8 ∧
      example2Poly2.natDegree = 6 ∧ example2Poly2.reverse.natDegree = 6 := by
  obtain ⟨hp1, hr1, hp2, hr2⟩ := example2_poly_forms
  exact ⟨by rw [hp1]; compute_degree!, by rw [hr1]; compute_degree!,
    by rw [hp2]; compute_degree!, by rw [hr2]; compute_degree!⟩

/-- **Example 2 matrix verification and errata witness**:
1. `G_{η_{g₁}} ⊙_{Tr} G_{η_{g₁*}}ᵀ` equals `example2ExpectedMatrix1`.
2. `η_{g₂} ≠ η_{g₂*}` (contra `acc_code.tex`, line 306).
3. `(G_{η_{g₂}} ⊙_{Tr} G_{η_{g₂*}}ᵀ)ᵀ = G_{η_{g₂*}} ⊙_{Tr} G_{η_{g₂}}ᵀ = example2ExpectedMatrix2`,
   which differs from `example2PrintedMatrix2` at entry `(5, 1)` where `0 ≠ 1`. -/
theorem example2_matrix_eq_and_errata
    (hF : Nat.card (GaloisField 2 2) = 4)
    {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    (hω_eq : ω = TauCeti.Hexacode.omega) :
    (∀ i j : Fin 6, traceMul (conjucyclicGenMatrix hF hω 7 example2Poly1)
        (conjucyclicGenMatrix hF hω 7 example2Poly1.reverse)ᵀ
          ⟨i, by have := example2_degs.1; omega⟩
          ⟨j, by have := example2_degs.2.1; omega⟩ =
        example2ExpectedMatrix1 i j) ∧
      psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example2Poly2) ≠
        psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example2Poly2.reverse) ∧
      (∀ i j : Fin 8, traceMul (conjucyclicGenMatrix hF hω 7 example2Poly2.reverse)
        (conjucyclicGenMatrix hF hω 7 example2Poly2)ᵀ
          ⟨i, by have := example2_degs.2.2.2; omega⟩
          ⟨j, by have := example2_degs.2.2.1; omega⟩ =
        example2ExpectedMatrix2 i j) ∧
      example2ExpectedMatrix2 5 1 = 0 ∧
      example2PrintedMatrix2 5 1 = 1 := by
  subst hω_eq
  obtain ⟨hv1, hvr1, hv2, hvr2⟩ := example2_codewords
  have htm_entry : ∀ (f₁ f₂ : (ZMod 2)[X]) (i : Fin (2 * 7 - f₁.natDegree))
      (j : Fin (2 * 7 - f₂.natDegree)),
      traceMul (conjucyclicGenMatrix hF hω 7 f₁)
          (conjucyclicGenMatrix hF hω 7 f₂)ᵀ i j =
        ((TauCeti.cyclicShiftEquiv (ZMod 2) 14 ^ (i : ℕ)) (TauCeti.polyToCodeword 14 f₁)) ⬝ᵥ
          ((TauCeti.cyclicShiftEquiv (ZMod 2) 14 ^ (j : ℕ)) (TauCeti.polyToCodeword 14 f₂)) := by
    intro f₁ f₂ i j
    rw [traceMul_apply_eq_traceInner, Matrix.col_transpose, conjucyclicGenMatrix_row,
      conjucyclicGenMatrix_row, cyclicGenMatrix_row, cyclicGenMatrix_row,
      traceInner_psiLinearEquiv]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro i j
    rw [htm_entry, hv1, hvr1]
    fin_cases i <;> fin_cases j <;> simp only [example2ExpectedMatrix1, Matrix.of_apply] <;> decide
  · obtain ⟨_, _, h2, hr2'⟩ := example2_eta_vectors hF hω
    intro heq
    rw [h2, hr2'] at heq
    have hcoord := congrFun heq 2
    simp only [Matrix.cons_val_two] at hcoord
    have hω0 : TauCeti.Hexacode.omega ≠ 0 := by
      rintro h0
      have h1 := TauCeti.Hexacode.omega_sq_add_omega_add_one
      rw [h0] at h1
      norm_num at h1
    exact absurd hcoord.symm (pow_ne_zero 2 hω0)
  · intro i j
    rw [htm_entry, hvr2, hv2]
    fin_cases i <;> fin_cases j <;> simp only [example2ExpectedMatrix2, Matrix.of_apply] <;> decide

end ExampleTwo

end Papers.arxiv_2309_01983
