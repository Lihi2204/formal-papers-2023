module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md Ajaharul Hossain and Ramakrishna Bandi, "Quaternary Conjucyclic Codes with an Application to
EAQEC Codes", arXiv:2309.01983 (v1, 2023-09-05), https://arxiv.org/abs/2309.01983. Original paper
copyright (c) 2023 Md Ajaharul Hossain and Ramakrishna Bandi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.LCD
public import Papers.arxiv_2309_01983.AdditiveComplementaryPairs

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Trace Hulls of Additive Conjucyclic Codes

This module formalizes the second half of Section 3 (`acc_code.tex`, lines 313–390) of
Md Ajaharul Hossain and Ramakrishna Bandi, *"Quaternary Conjucyclic Codes with an Application to
EAQEC Codes"* (`arXiv:2309.01983v1`), developing the Euclidean hull of linear codes, the trace
hull `H_{Tr} = C ⊓ C^{\perp_{Tr}}` of additive quaternary codes, generator polynomials and
additive generator matrices of trace hulls, and the rank formula relating `dim_{F₂}(H_{Tr})` to
`rank (G ⊙_{Tr} Gᵀ)`.

## Main declarations

* `Papers.«arxiv-2309.01983».euclideanHull`, `Papers.«arxiv-2309.01983».traceHull`: the Euclidean
  hull `D ⊓ D.euclideanDual` of a linear code and the trace hull `C ⊓ C.traceDual` of an additive
  quaternary code.
* `Papers.«arxiv-2309.01983».traceHull_map_psiLinearEquiv` (`\label{hulliso}`): isomorphism of
  hulls `traceHull (Ψ D) = Ψ (euclideanHull D)`.
* `Papers.«arxiv-2309.01983».euclideanHull_cyclicCodeOfGenPoly`,
  `Papers.«arxiv-2309.01983».finrank_and_isAdditiveGeneratorMatrix_traceHull` (`\label{hullg1}`):
  least-common-multiple generator polynomial `p = lcm g h*`, dimension `2 * n - deg p`, and
  additive generator matrix of the trace hull.
* `Papers.«arxiv-2309.01983».finrank_traceHull_add_rank_traceMul`,
  `Papers.«arxiv-2309.01983».finrank_traceHull_eq_iff_rank_traceMul_eq` (`\label{hulld}`): exact
  characterization `dim_{F₂}(C ⊓ C^{\perp_{Tr}}) = p ↔ rank (G ⊙_{Tr} Gᵀ) = k - p`.
* `Papers.«arxiv-2309.01983».example3Code`: concrete `(7, 2^9)` quaternary ACC code witness with
  `3`-dimensional trace hull and rank-`6` trace-product matrix (Example 3).

## Source correspondence

* `acc_code.tex` (`arXiv:2309.01983v1`), Section 3, lines 313–390:
  Propositions `\label{hulliso}` and `\label{hullg1}`, Theorem `\label{hulld}`, and Example 3.
-/

@[expose] public section

namespace Papers.arxiv_2309_01983

open Matrix Polynomial

/-! ### Euclidean hull and trace hull -/

noncomputable section HullDefs

/-- The Euclidean hull `D ⊓ D.euclideanDual` of a linear code `D`. -/
def euclideanHull {K ι : Type*} [Field K] [Fintype ι] (D : TauCeti.LinearCode K ι) :
    TauCeti.LinearCode K ι :=
  D ⊓ Submodule.euclideanDual D

/-- Defining equation for `euclideanHull`. -/
theorem euclideanHull_def {K ι : Type*} [Field K] [Fintype ι] (D : TauCeti.LinearCode K ι) :
    euclideanHull D = D ⊓ Submodule.euclideanDual D := rfl

/-- Membership characterization for `euclideanHull`. -/
@[simp, grind =]
theorem mem_euclideanHull {K ι : Type*} [Field K] [Fintype ι] {D : TauCeti.LinearCode K ι}
    {x : ι → K} :
    x ∈ euclideanHull D ↔ x ∈ D ∧ x ∈ Submodule.euclideanDual D := Iff.rfl

/-- The Euclidean hull is contained in the code. -/
theorem euclideanHull_le {K ι : Type*} [Field K] [Fintype ι] (D : TauCeti.LinearCode K ι) :
    euclideanHull D ≤ D := inf_le_left

/-- The Euclidean hull is contained in the Euclidean dual. -/
theorem euclideanHull_le_euclideanDual {K ι : Type*} [Field K] [Fintype ι]
    (D : TauCeti.LinearCode K ι) :
    euclideanHull D ≤ Submodule.euclideanDual D := inf_le_right

/-- A linear code is LCD if and only if its Euclidean hull is `⊥`. -/
theorem isLCD_iff_euclideanHull_eq_bot {K ι : Type*} [Field K] [Fintype ι]
    (D : TauCeti.LinearCode K ι) :
    D.IsLCD ↔ euclideanHull D = ⊥ :=
  Submodule.isLCD_iff_inf_eq_bot

/-- The trace hull `H_{Tr} = C ⊓ C^{\perp_{Tr}}` of an additive code `C` over `F`. -/
def traceHull {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) : Submodule (ZMod 2) (Fin n → F) :=
  C ⊓ traceDual C

/-- Defining equation for `traceHull`. -/
theorem traceHull_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    traceHull C = C ⊓ traceDual C := rfl

/-- Membership characterization for `traceHull`. -/
@[simp, grind =]
theorem mem_traceHull {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} {x : Fin n → F} :
    x ∈ traceHull C ↔ x ∈ C ∧ x ∈ traceDual C := Iff.rfl

/-- The trace hull is contained in the code. -/
theorem traceHull_le {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    traceHull C ≤ C := inf_le_left

/-- The trace hull is contained in the trace dual. -/
theorem traceHull_le_traceDual {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    traceHull C ≤ traceDual C := inf_le_right

/-- An additive code is ACD if and only if its trace hull is `⊥`. -/
theorem isACD_iff_traceHull_eq_bot {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) :
    IsACD C ↔ traceHull C = ⊥ := Iff.rfl

end HullDefs

/-! ### Hull isomorphism, generator matrix, and trace-product rank characterization -/

noncomputable section HullTheory

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- **Proposition (`\label{hulliso}`)**: The trace hull of `Ψ(D)` equals the `Ψ`-image of the
Euclidean hull of `D`: `traceHull (Ψ D) = Ψ (D ⊓ D^\perp)`. -/
theorem traceHull_map_psiLinearEquiv (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {n : ℕ} (D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n))) :
    traceHull (D.map (psiLinearEquiv hF hω n).toLinearMap) =
      (euclideanHull D).map (psiLinearEquiv hF hω n).toLinearMap := by
  rw [traceHull_def, traceDual_map_psiLinearEquiv hF hω,
    ← Submodule.map_inf (psiLinearEquiv hF hω n).toLinearMap (psiLinearEquiv hF hω n).injective,
    euclideanHull_def]

/-- **Proposition (`\label{hulliso}`, existential form)**: For every additive conjucyclic code
`C` of length `n`, there exists a binary cyclic code `D` of length `2 * n` such that `C = Ψ(D)`
and `traceHull C = Ψ (euclideanHull D)`. -/
theorem exists_isCyclicCode_traceHull_eq_map_euclideanHull (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    (hC : IsConjucyclicCode hF C) :
    ∃ D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n)),
      TauCeti.IsCyclicCode D ∧
        D.map (psiLinearEquiv hF hω n).toLinearMap = C ∧
        traceHull C = (euclideanHull D).map (psiLinearEquiv hF hω n).toLinearMap := by
  obtain ⟨D, hDcyc, rfl⟩ := exists_isCyclicCode_map_eq_of_isConjucyclicCode hF hω hC
  exact ⟨D, hDcyc, rfl, traceHull_map_psiLinearEquiv hF hω D⟩

/-- For any divisor `g ∣ X ^ m - 1` over a field `K` (`m ≠ 0`),
`lcm g ((X ^ m - 1) / g).reverse` divides `X ^ m - 1`. -/
theorem lcm_dvd_X_pow_sub_one_of_dvd {K : Type*} [Field K] [DecidableEq K] {m : ℕ} [NeZero m]
    {g : K[X]} (hg : g ∣ X ^ m - 1) :
    lcm g ((X ^ m - 1) / g).reverse ∣ X ^ m - 1 := by
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  have hmul : ((X ^ m - 1) / g) * g = X ^ m - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' hg0 hg
  exact lcm_dvd hg (TauCeti.reverse_dvd_X_pow_sub_one hmul)

/-- For a cyclic code `D = cyclicCodeOfGenPoly m g` over a field `K` (`m ≠ 0`, `g ∣ X ^ m - 1`),
its Euclidean hull is generated by `lcm g ((X ^ m - 1) / g).reverse`. -/
theorem euclideanHull_cyclicCodeOfGenPoly {K : Type*} [Field K] [DecidableEq K] {m : ℕ} [NeZero m]
    {g : K[X]} (hg : g ∣ X ^ m - 1) :
    euclideanHull (TauCeti.cyclicCodeOfGenPoly m g) =
      TauCeti.cyclicCodeOfGenPoly m (lcm g ((X ^ m - 1) / g).reverse) := by
  rw [euclideanHull_def, TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_dvd hg]
  ext v
  simp only [Submodule.mem_inf, TauCeti.mem_cyclicCodeOfGenPoly, lcm_dvd_iff]

/-- The dimension of the Euclidean hull of `cyclicCodeOfGenPoly m g` is
`m - (lcm g ((X ^ m - 1) / g).reverse).natDegree`. -/
theorem finrank_euclideanHull_cyclicCodeOfGenPoly {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    [NeZero m] {g : K[X]} (hg : g ∣ X ^ m - 1) :
    Module.finrank K (euclideanHull (TauCeti.cyclicCodeOfGenPoly m g)) =
      m - (lcm g ((X ^ m - 1) / g).reverse).natDegree := by
  rw [euclideanHull_cyclicCodeOfGenPoly hg]
  exact TauCeti.finrank_cyclicCodeOfGenPoly (lcm_dvd_X_pow_sub_one_of_dvd hg)

/-- **Proposition (`\label{hullg1}`)**: Let `C = Ψ(cyclicCodeOfGenPoly (2 * n) g)` with
`g ∣ X ^ (2 * n) - 1` (`n ≠ 0`), `h = (X ^ (2 * n) - 1) / g`, and `p = lcm g h.reverse`.
Then `dim_{F₂}(traceHull C) = 2 * n - p.natDegree`, and `conjucyclicGenMatrix hF hω n p` is an
additive generator matrix of `traceHull C`. -/
theorem finrank_and_isAdditiveGeneratorMatrix_traceHull (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} [NeZero n] {g : (ZMod 2)[X]} (hg : g ∣ X ^ (2 * n) - 1) :
    let p := lcm g ((X ^ (2 * n) - 1) / g).reverse
    let C := (TauCeti.cyclicCodeOfGenPoly (2 * n) g).map (psiLinearEquiv hF hω n).toLinearMap
    Module.finrank (ZMod 2) (traceHull C) = 2 * n - p.natDegree ∧
      IsAdditiveGeneratorMatrix (traceHull C) (conjucyclicGenMatrix hF hω n p) := by
  intro p C
  have hp_dvd : p ∣ X ^ (2 * n) - 1 := lcm_dvd_X_pow_sub_one_of_dvd hg
  have hhull : traceHull C =
      (TauCeti.cyclicCodeOfGenPoly (2 * n) p).map (psiLinearEquiv hF hω n).toLinearMap := by
    rw [traceHull_map_psiLinearEquiv hF hω, euclideanHull_cyclicCodeOfGenPoly hg]
  refine ⟨?_, ?_⟩
  · rw [hhull, LinearEquiv.finrank_map_eq, TauCeti.finrank_cyclicCodeOfGenPoly hp_dvd]
  · rw [hhull]
    exact isAdditiveGeneratorMatrix_conjucyclicGenMatrix hF hω hp_dvd

/-- Pullback of a quaternary `k × n` matrix across `Ψ⁻¹` to a binary `k × (2 * n)` matrix. -/
def psiInvMatrix (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Matrix (Fin k) (Fin (2 * n)) (ZMod 2) :=
  Matrix.of fun i ↦ (psiLinearEquiv hF hω n).symm (G.row i)

/-- Defining equation for `psiInvMatrix`. -/
theorem psiInvMatrix_def (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    psiInvMatrix hF hω G = Matrix.of fun i ↦ (psiLinearEquiv hF hω n).symm (G.row i) := rfl

/-- Row evaluation of `psiInvMatrix`. -/
@[simp, grind =]
theorem psiInvMatrix_row (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    (psiInvMatrix hF hω G).row i = (psiLinearEquiv hF hω n).symm (G.row i) := rfl

/-- For any quaternary matrix `G`, `G ⊙_{Tr} Gᵀ = (Ψ⁻¹ G) * (Ψ⁻¹ G)ᵀ`. -/
theorem traceMul_eq_psiInvMatrix_mul_transpose (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    traceMul G Gᵀ = psiInvMatrix hF hω G * (psiInvMatrix hF hω G)ᵀ := by
  ext i j
  rw [traceMul_apply_eq_traceInner, Matrix.col_transpose, Matrix.mul_apply]
  have hdot :
      ((psiInvMatrix hF hω G).row i) ⬝ᵥ ((psiInvMatrix hF hω G).row j) =
        ∑ x : Fin (2 * n), psiInvMatrix hF hω G i x * (psiInvMatrix hF hω G)ᵀ x j := rfl
  rw [← hdot, psiInvMatrix_row, psiInvMatrix_row, ← traceInner_psiLinearEquiv hF hω,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- For any additive code `C` of `ZMod 2`-dimension `k` with additive generator matrix `G`,
`dim_{F₂}(traceHull C) + rank (G ⊙_{Tr} Gᵀ) = k`. -/
theorem finrank_traceHull_add_rank_traceMul (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {k n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G) :
    Module.finrank (ZMod 2) (traceHull C) + (traceMul G Gᵀ).rank = k := by
  let D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n)) :=
    C.map (psiLinearEquiv hF hω n).symm.toLinearMap
  have hC_map : D.map (psiLinearEquiv hF hω n).toLinearMap = C := by
    ext x
    simp [D]
  have hhull_dim : Module.finrank (ZMod 2) (traceHull C) =
      Module.finrank (ZMod 2) (euclideanHull D) := by
    rw [← hC_map, traceHull_map_psiLinearEquiv hF hω D, LinearEquiv.finrank_map_eq]
  let G' := psiInvMatrix hF hω G
  have hG'_gen : G'.generatedBy = D := by
    rw [Matrix.generatedBy_eq_span_rows]
    have hrange : Set.range G'.row =
        (psiLinearEquiv hF hω n).symm.toLinearMap '' Set.range G.row := by
      ext y
      simp [G', psiInvMatrix_row]
    rw [hrange, ← Submodule.map_span, hG.1]
  have hrank := rank_mul_transpose_add_finrank_generatedBy_inf_checkedBy G' G'
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, hG'_gen, ← euclideanHull_def] at hrank
  have hD_dim : Module.finrank (ZMod 2) D = k := by
    dsimp only [D]
    rw [LinearEquiv.finrank_map_eq, hG.finrank_eq]
  rw [← traceMul_eq_psiInvMatrix_mul_transpose hF hω G] at hrank
  omega

/-- **Theorem 2 (`\label{hulld}`)**: Let `C` be an `(n, 2^k)` additive code (in particular, an
additive conjucyclic code) over `F` with additive generator matrix `G`. For any `p ≤ k`,
`dim_{F₂}(C ⊓ C^{\perp_{Tr}}) = p` if and only if `rank (G ⊙_{Tr} Gᵀ) = k - p`. -/
theorem finrank_traceHull_eq_iff_rank_traceMul_eq (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {k n p : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G) (hp : p ≤ k) :
    Module.finrank (ZMod 2) (traceHull C) = p ↔ (traceMul G Gᵀ).rank = k - p := by
  have hsum := finrank_traceHull_add_rank_traceMul hF hω hG
  omega

/-- **Theorem 2 (`\label{hulld}`, integer form)**: For any `p : ℤ`,
`(dim_{F₂}(C ⊓ C^{\perp_{Tr}}) : ℤ) = p ↔ (rank (G ⊙_{Tr} Gᵀ) : ℤ) = (k : ℤ) - p`. -/
theorem finrank_traceHull_eq_iff_rank_traceMul_eq_int (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {k n : ℕ} (p : ℤ) {C : Submodule (ZMod 2) (Fin n → F)}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsAdditiveGeneratorMatrix C G) :
    (Module.finrank (ZMod 2) (traceHull C) : ℤ) = p ↔
      ((traceMul G Gᵀ).rank : ℤ) = (k : ℤ) - p := by
  have hsum := finrank_traceHull_add_rank_traceMul hF hω hG
  omega

end HullTheory

/-! ### Example 3: Concrete `(7, 2^9)` quaternary ACC code with `3`-dimensional trace hull -/

noncomputable section ExampleThree

private lemma reverse_sq_eq_ex3 {R : Type*} [CommRing R] [NoZeroDivisors R] (p : R[X]) :
    (p ^ 2).reverse = p.reverse ^ 2 := by
  rw [sq, sq, Polynomial.reverse_mul_of_domain]

/-- Generating polynomial `g(x) = (x + 1)^2 (x^3 + x + 1)` in `(ZMod 2)[X]` for Example 3. -/
def example3Poly : (ZMod 2)[X] := (X + 1) ^ 2 * (X ^ 3 + X + 1)

/-- Length-`7` quaternary ACC code `C = Ψ(⟨(x + 1)^2 (x^3 + x + 1)⟩)` in Example 3. -/
def example3Code : Submodule (ZMod 2) (Fin 7 → GaloisField 2 2) :=
  (TauCeti.cyclicCodeOfGenPoly 14 example3Poly).map
    (psiLinearEquiv (GaloisField.card 2 2 (by decide))
      TauCeti.Hexacode.omega_sq_add_omega_add_one 7).toLinearMap

/-- Exact `9 × 9` trace-product matrix `G ⊙_{Tr} Gᵀ` displayed in Example 3 (`acc_code.tex`,
line 387). -/
def example3ExpectedMatrix : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 | 0, 3 | 0, 4 | 0, 5 => 1
    | 1, 3 | 1, 4 | 1, 5 | 1, 6 => 1
    | 2, 0 | 2, 4 | 2, 5 | 2, 6 | 2, 7 => 1
    | 3, 0 | 3, 1 | 3, 5 | 3, 6 | 3, 7 | 3, 8 => 1
    | 4, 0 | 4, 1 | 4, 2 | 4, 6 | 4, 7 | 4, 8 => 1
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 7 | 5, 8 => 1
    | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 8 => 1
    | 7, 2 | 7, 3 | 7, 4 | 7, 5 => 1
    | 8, 3 | 8, 4 | 8, 5 | 8, 6 => 1
    | _, _ => 0

private lemma example3_poly_facts :
    example3Poly = 1 + X + X ^ 2 + X ^ 5 ∧
      example3Poly ∣ X ^ 14 - 1 ∧
      example3Poly.natDegree = 5 ∧
      (lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse).natDegree = 11 := by
  have hchar : (2 : (ZMod 2)[X]) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2, h2, map_zero]
  have hp : example3Poly = 1 + X + X ^ 2 + X ^ 5 := by
    rw [example3Poly]
    calc
      (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X + 1)
          = 1 + X + X ^ 2 + X ^ 5 + 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
      _ = 1 + X + X ^ 2 + X ^ 5 := by rw [hchar, zero_mul, add_zero]
  have hcofac : example3Poly * ((X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) ^ 2) = X ^ 14 - 1 := by
    rw [example3Poly]
    have h1a : (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 3 + X ^ 2 + 1) =
        X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
      calc
        (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 3 + X ^ 2 + 1)
            = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 + 2 * X ^ 3 := by ring
        _ = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by rw [hchar, zero_mul, add_zero]
    have h1 : (X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) = X ^ 7 + 1 := by
      calc
        (X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1)
            = (X + 1) * ((X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1)) := by ring
        _ = (X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by rw [h1a]
        _ = X ^ 7 + 1 + 2 * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
        _ = X ^ 7 + 1 := by rw [hchar, zero_mul, add_zero]
    have h2 : (X ^ 7 + 1 : (ZMod 2)[X]) ^ 2 = X ^ 14 - 1 := by
      calc
        (X ^ 7 + 1 : (ZMod 2)[X]) ^ 2 = X ^ 14 - 1 + 2 * (X ^ 7 + 1) := by ring
        _ = X ^ 14 - 1 := by rw [hchar, zero_mul, add_zero]
    calc
      (X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X + 1) * ((X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) ^ 2)
          = ((X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1)) ^ 2 := by ring
      _ = (X ^ 7 + 1) ^ 2 := by rw [h1]
      _ = X ^ 14 - 1 := h2
  have hdvd : example3Poly ∣ X ^ 14 - 1 := ⟨_, hcofac.symm⟩
  have hdeg : example3Poly.natDegree = 5 := by
    rw [hp]
    compute_degree!
  have hg0 : example3Poly ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hdvd
  have hdiv : (X ^ 14 - 1) / example3Poly = (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) ^ 2 := by
    rw [← hcofac, mul_div_cancel_left₀ _ hg0]
  have hX3_1 : (X ^ 3 + X + 1 : (ZMod 2)[X]).reverse = X ^ 3 + X ^ 2 + 1 := by
    have hd : (X ^ 3 + X : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    have hsum : (X ^ 3 + X : (ZMod 2)[X]) = (X ^ 2 + 1) * X := by ring
    have hd2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    have hX2r : (X ^ 2 : (ZMod 2)[X]).reverse = 1 := by
      rw [← one_mul (X ^ 2), Polynomial.reverse_mul_X_pow, ← Polynomial.C_1,
        Polynomial.reverse_C, Polynomial.C_1]
    have hX3r : (X ^ 3 + X : (ZMod 2)[X]).reverse = X ^ 2 + 1 := by
      rw [hsum, Polynomial.reverse_mul_X, ← Polynomial.C_1, Polynomial.reverse_add_C, hd2, hX2r,
        Polynomial.C_1, one_mul, add_comm]
    rw [← Polynomial.C_1, Polynomial.reverse_add_C, hd, hX3r, Polynomial.C_1]
    ring
  have hX3_2 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).reverse = X ^ 3 + X + 1 := by
    have hrev := congrArg Polynomial.reverse hX3_1
    have hc0 : (X ^ 3 + X + 1 : (ZMod 2)[X]).coeff 0 ≠ 0 := by simp
    have hd : (X ^ 3 + X + 1 : (ZMod 2)[X]).reverse.natDegree =
        (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree := by
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
        Nat.sub_zero]
    have hrr : (X ^ 3 + X + 1 : (ZMod 2)[X]).reverse.reverse = X ^ 3 + X + 1 := by
      ext k
      rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hd, Polynomial.revAt_invol]
    exact hrr ▸ hrev.symm
  have hrev_h : ((X ^ 14 - 1) / example3Poly).reverse =
      (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X + 1) ^ 2 := by
    rw [hdiv, Polynomial.reverse_mul_of_domain, reverse_sq_eq_ex3, hX3_1, hX3_2]
  let q : (ZMod 2)[X] := (X + 1) ^ 2 * (X ^ 3 + X + 1) ^ 2 * (X ^ 3 + X ^ 2 + 1)
  have hq_dvd_lcm : q ∣ lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse := by
    have h1 : (X + 1 : (ZMod 2)[X]) ^ 2 ∣ lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse :=
      dvd_trans (dvd_mul_right _ _) (dvd_lcm_left _ _)
    have h2 : (X ^ 3 + X + 1 : (ZMod 2)[X]) ^ 2 ∣
        lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse := by
      rw [hrev_h]
      exact dvd_trans (dvd_mul_left _ _) (dvd_lcm_right _ _)
    have h3 : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∣
        lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse := by
      rw [hrev_h]
      exact dvd_trans (dvd_mul_right _ _) (dvd_lcm_right _ _)
    have hcop12 : IsCoprime ((X + 1 : (ZMod 2)[X]) ^ 2) ((X ^ 3 + X + 1) ^ 2) := by
      refine IsCoprime.pow_left (IsCoprime.pow_right ⟨X ^ 2 + X, 1, ?_⟩)
      calc
        (X ^ 2 + X : (ZMod 2)[X]) * (X + 1) + 1 * (X ^ 3 + X + 1)
            = 1 + 2 * (X ^ 3 + X ^ 2 + X) := by ring
        _ = 1 := by rw [hchar, zero_mul, add_zero]
    have hcop12_3 : IsCoprime ((X + 1 : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X + 1) ^ 2)
        (X ^ 3 + X ^ 2 + 1) := by
      refine IsCoprime.mul_left ?_ ?_
      · refine IsCoprime.pow_left ⟨X ^ 2, 1, ?_⟩
        calc
          (X ^ 2 : (ZMod 2)[X]) * (X + 1) + 1 * (X ^ 3 + X ^ 2 + 1)
              = 1 + 2 * (X ^ 3 + X ^ 2) := by ring
          _ = 1 := by rw [hchar, zero_mul, add_zero]
      · refine IsCoprime.pow_left ⟨X, X + 1, ?_⟩
        calc
          (X : (ZMod 2)[X]) * (X ^ 3 + X + 1) +
              (X + 1) * (X ^ 3 + X ^ 2 + 1)
              = 1 + 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
          _ = 1 := by rw [hchar, zero_mul, add_zero]
    exact hcop12_3.mul_dvd (hcop12.mul_dvd h1 h2) h3
  have hlcm_dvd_q : lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse ∣ q := by
    refine lcm_dvd ⟨(X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1), ?_⟩ ?_
    · rw [example3Poly]
      dsimp only [q]
      ring
    · rw [hrev_h]
      exact ⟨(X + 1) ^ 2, by dsimp only [q]; ring⟩
  have hdeg_lcm : (lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse).natDegree =
      q.natDegree := by
    have hq0 : q ≠ 0 := by
      dsimp only [q]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ?_) (pow_ne_zero 2 ?_)) ?_
      · exact X_add_C_ne_zero 1
      · intro h0
        have : (X ^ 3 + X + 1 : (ZMod 2)[X]).coeff 0 = 0 := by rw [h0]; simp
        simp at this
      · intro h0
        have : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).coeff 0 = 0 := by rw [h0]; simp
        simp at this
    have hlcm0 : lcm example3Poly ((X ^ 14 - 1) / example3Poly).reverse ≠ 0 :=
      ne_zero_of_dvd_ne_zero hq0 hlcm_dvd_q
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hlcm_dvd_q hq0)
      (Polynomial.natDegree_le_of_dvd hq_dvd_lcm hlcm0)
  have hdeg_q : q.natDegree = 11 := by
    dsimp only [q]
    compute_degree!
  exact ⟨hp, hdvd, hdeg, hdeg_lcm.trans hdeg_q⟩

/-- **Example 3**: `example3Code` has `ZMod 2`-dimension `9`, trace-hull dimension `3`, generator
vector `η_g = ![ω^2, ω^2, ω^2, 0, 0, ω^2, 0]`, and `9 × 9` trace-product matrix
`example3ExpectedMatrix` of rank `6`. -/
theorem example3_hull_dim_and_rank
    (hF : Nat.card (GaloisField 2 2) = 4)
    {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    (hω_eq : ω = TauCeti.Hexacode.omega) :
    let G := conjucyclicGenMatrix hF hω 7 example3Poly
    Module.finrank (ZMod 2) example3Code = 9 ∧
      Module.finrank (ZMod 2) (traceHull example3Code) = 3 ∧
      psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example3Poly) =
        ![ω ^ 2, ω ^ 2, ω ^ 2, 0, 0, ω ^ 2, 0] ∧
      (∀ (i j : Fin (2 * 7 - example3Poly.natDegree)) (hi : (i : ℕ) < 9) (hj : (j : ℕ) < 9),
        (traceMul G Gᵀ) i j = example3ExpectedMatrix ⟨i, hi⟩ ⟨j, hj⟩) ∧
      (traceMul G Gᵀ).rank = 6 := by
  subst hω_eq
  obtain ⟨hp, hdvd, hdeg, hdeg_lcm⟩ := example3_poly_facts
  have hC_eq : example3Code = (TauCeti.cyclicCodeOfGenPoly 14 example3Poly).map
      (psiLinearEquiv hF hω 7).toLinearMap := by
    rw [example3Code]
  have hdimC : Module.finrank (ZMod 2) example3Code = 9 := by
    rw [hC_eq, LinearEquiv.finrank_map_eq,
      TauCeti.finrank_cyclicCodeOfGenPoly hdvd, hdeg]
  have hdvd' : example3Poly ∣ X ^ (2 * 7) - 1 := hdvd
  obtain ⟨hdimHull, _⟩ := finrank_and_isAdditiveGeneratorMatrix_traceHull hF hω hdvd'
  have hdimHull3 : Module.finrank (ZMod 2) (traceHull example3Code) = 3 := by
    change Module.finrank (ZMod 2) (traceHull _) = 14 - _ at hdimHull
    rw [← hC_eq] at hdimHull
    rw [hdimHull, hdeg_lcm]
  have hv : TauCeti.polyToCodeword 14 example3Poly =
      ![1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by
    ext j
    rw [TauCeti.polyToCodeword_apply, hp]
    fin_cases j <;>
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue] <;>
      decide
  have h2 : (2 : GaloisField 2 2) = 0 := by
    have : Finite (GaloisField 2 2) := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  have hsq : TauCeti.Hexacode.omega ^ 2 = 1 + TauCeti.Hexacode.omega := by
    linear_combination hω - (1 + TauCeti.Hexacode.omega) * h2
  have hv_at : ∀ k : Fin 14,
      (![1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 14 → ZMod 2) k =
        if k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 5 then 1 else 0 := by decide
  have heta : psiLinearEquiv hF hω 7 (TauCeti.polyToCodeword 14 example3Poly) =
      ![TauCeti.Hexacode.omega ^ 2, TauCeti.Hexacode.omega ^ 2, TauCeti.Hexacode.omega ^ 2,
        0, 0, TauCeti.Hexacode.omega ^ 2, 0] := by
    rw [hv]
    ext i
    rw [psiLinearEquiv_apply, hv_at, hv_at]
    fin_cases i <;> simp [hsq]
  have hG : IsAdditiveGeneratorMatrix example3Code
      (conjucyclicGenMatrix hF hω 7 example3Poly) := by
    rw [hC_eq]
    exact isAdditiveGeneratorMatrix_conjucyclicGenMatrix hF hω hdvd'
  have hshift_pow : ∀ (m : ℕ) (w : Fin 14 → ZMod 2) (k : Fin 14),
      (TauCeti.cyclicShiftEquiv (ZMod 2) 14 ^ m) w k =
        w ⟨((k : ℕ) + 13 * m) % 14, Nat.mod_lt _ (by decide)⟩ := by
    intro m
    induction m with
    | zero =>
      intro w k
      change w k = _
      congr 1
      ext
      simp [Nat.mod_eq_of_lt k.2]
    | succ m ih =>
      intro w k
      rw [pow_succ', mul_apply_eq_comp, TauCeti.cyclicShiftEquiv_apply, ih]
      congr 1
      ext
      rw [TauCeti.cyclicShiftPerm_symm_apply_val]
      dsimp only
      omega
  have hmat_eval : ∀ (i j : Fin 9),
      (∑ k : Fin 14,
        (if (((k : ℕ) + 13 * (i : ℕ)) % 14 = 0 ∨ ((k : ℕ) + 13 * (i : ℕ)) % 14 = 1 ∨
            ((k : ℕ) + 13 * (i : ℕ)) % 14 = 2 ∨ ((k : ℕ) + 13 * (i : ℕ)) % 14 = 5)
          then (1 : ZMod 2) else 0) *
        (if (((k : ℕ) + 13 * (j : ℕ)) % 14 = 0 ∨ ((k : ℕ) + 13 * (j : ℕ)) % 14 = 1 ∨
            ((k : ℕ) + 13 * (j : ℕ)) % 14 = 2 ∨ ((k : ℕ) + 13 * (j : ℕ)) % 14 = 5)
          then (1 : ZMod 2) else 0)) =
        (match i.1, j.1 with
        | 0, 2 | 0, 3 | 0, 4 | 0, 5 => (1 : ZMod 2)
        | 1, 3 | 1, 4 | 1, 5 | 1, 6 => 1
        | 2, 0 | 2, 4 | 2, 5 | 2, 6 | 2, 7 => 1
        | 3, 0 | 3, 1 | 3, 5 | 3, 6 | 3, 7 | 3, 8 => 1
        | 4, 0 | 4, 1 | 4, 2 | 4, 6 | 4, 7 | 4, 8 => 1
        | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 7 | 5, 8 => 1
        | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 8 => 1
        | 7, 2 | 7, 3 | 7, 4 | 7, 5 => 1
        | 8, 3 | 8, 4 | 8, 5 | 8, 6 => 1
        | _, _ => 0) := by decide
  have hmat : ∀ (i j : Fin (2 * 7 - example3Poly.natDegree))
      (hi : (i : ℕ) < 9) (hj : (j : ℕ) < 9),
      (traceMul (conjucyclicGenMatrix hF hω 7 example3Poly)
        (conjucyclicGenMatrix hF hω 7 example3Poly)ᵀ) i j =
        example3ExpectedMatrix ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i j hi hj
    rw [traceMul_apply_eq_traceInner, Matrix.col_transpose, conjucyclicGenMatrix_row,
      conjucyclicGenMatrix_row, cyclicGenMatrix_row, cyclicGenMatrix_row,
      traceInner_psiLinearEquiv, hv, dotProduct]
    simp only [hshift_pow, hv_at]
    exact hmat_eval ⟨i, hi⟩ ⟨j, hj⟩
  have hrank : (traceMul (conjucyclicGenMatrix hF hω 7 example3Poly)
      (conjucyclicGenMatrix hF hω 7 example3Poly)ᵀ).rank = 6 := by
    have hsum := finrank_traceHull_add_rank_traceMul hF hω hG
    rw [hdimHull3] at hsum
    omega
  exact ⟨hdimC, hdimHull3, heta, hmat, hrank⟩

end ExampleThree

end Papers.arxiv_2309_01983
