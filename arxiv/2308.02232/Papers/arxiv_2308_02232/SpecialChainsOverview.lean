module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02232.AlternatingChain
public import Papers.arxiv_2308_02232.HermitianChain
public import Papers.arxiv_2308_02232.SymmetricChain

/-!
# Spectral Overview for Symmetric, Alternating, and Hermitian Markov Chains

This module formalizes the combined spectral overview theorem from Section 1.3 (lines 347--354)
of Xu and Zhu (*Error term in the Cohen-Lenstra heuristic via random matrix approach*,
`arXiv:2308.02232`) under standard Lean axioms, bundling compactness and exact eigenvalue
classifications (`HasEigenvalue` and `pointSpectrum`) for the four transition operators `symOp`,
`altOp`, `altEvenOp`, and `herOp`.

## Main declarations

* `thm_special_chains_spectra`: combined Section 1.3 spectral theorem (Parts (1)--(3)) for
  `symOp hq`, `altOp hq`, `altEvenOp hq`, and `herOp hq` valid for every real `q > 1`.
* `thm_special_chains_spectra_finiteField`: finite-field instantiation at `q = Fintype.card F`
  for `P_sym`, `P_alt`, `Q_alt`, and `P_her`.

## Source correspondence

* `Error_term.tex`, Section 1.3 (lines 347--354):
  `thm_special_chains_spectra`, `thm_special_chains_spectra_finiteField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

open Module.End

noncomputable section

section Overview

/-- **Combined Section 1.3 Spectral Theorem** (`Error_term.tex` lines 347--354): for every real
`q > 1`:
1. `symOp hq` (`P_sym`) is compact on `WeightedL2 (piSym_pos hq)` with eigenvalues
   `{± q^{-k} : k ≥ 0} \ {-1}`;
2. `altOp hq` (`P_alt`) and `altEvenOp hq` (`Q_alt`) are compact on `WeightedL2 (piAlt_pos hq)` and
   `WeightedL2 (piAltEven_pos hq)` with eigenvalues `{q^{-2k} : k ≥ 0}`;
3. `herOp hq` (`P_her`) is compact on `WeightedL2 (piHer_pos hq)` with eigenvalues
   `{(-q)^{-k} : k ≥ 0}`. -/
theorem thm_special_chains_spectra {q : ℝ} (hq : 1 < q) :
    (IsCompactOperator (symOp hq) ∧
      pointSpectrum (symOp hq) =
        {μ : ℂ | (∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) ∨ μ = -(q ^ (-(k : ℤ)) : ℂ)) ∧ μ ≠ -1} ∧
      ∀ μ : ℂ, HasEigenvalue (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) μ ↔
        (∃ k : ℕ, μ = (q ^ (-(k : ℤ)) : ℂ) ∨ μ = -(q ^ (-(k : ℤ)) : ℂ)) ∧ μ ≠ -1) ∧
    (IsCompactOperator (altOp hq) ∧ IsCompactOperator (altEvenOp hq) ∧
      pointSpectrum (altOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ)} ∧
      pointSpectrum (altEvenOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ)} ∧
      (∀ μ : ℂ, HasEigenvalue (altOp hq : Module.End ℂ (WeightedL2 (piAlt_pos hq))) μ ↔
        ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ)) ∧
      (∀ μ : ℂ, HasEigenvalue (altEvenOp hq : Module.End ℂ (WeightedL2 (piAltEven_pos hq))) μ ↔
        ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ))) ∧
    (IsCompactOperator (herOp hq) ∧
      pointSpectrum (herOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)} ∧
      ∀ μ : ℂ, HasEigenvalue (herOp hq : Module.End ℂ (WeightedL2 (piHer_pos hq))) μ ↔
        ∃ k : ℕ, μ = (((-q : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)) :=
  ⟨⟨symOp_isCompactOperator hq, pointSpectrum_symOp_eq hq, hasEigenvalue_symOp_iff hq⟩,
   ⟨altOp_isCompactOperator hq, altEvenOp_isCompactOperator hq, pointSpectrum_altOp_eq hq,
    pointSpectrum_altEvenOp_eq hq, hasEigenvalue_altOp_iff hq, hasEigenvalue_altEvenOp_iff hq⟩,
   ⟨herOp_isCompactOperator hq, pointSpectrum_herOp_eq hq, hasEigenvalue_herOp_iff hq⟩⟩

/-- Finite-field instantiation of `thm_special_chains_spectra` at `q = Fintype.card F` (or the
fixed-field cardinality for the Hermitian chain). -/
theorem thm_special_chains_spectra_finiteField (F : Type*) [Field F] [Fintype F] :
    let hq : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
    (IsCompactOperator (symOp hq) ∧
      pointSpectrum (symOp hq) =
        {μ : ℂ |
          (∃ k : ℕ,
            μ = (((Fintype.card F : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) ∨
              μ = -(((Fintype.card F : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ)) ∧ μ ≠ -1}) ∧
    (IsCompactOperator (altOp hq) ∧ IsCompactOperator (altEvenOp hq) ∧
      pointSpectrum (altOp hq) =
        {μ : ℂ | ∃ k : ℕ, μ = (((Fintype.card F : ℝ) ^ (-2 * (k : ℤ)) : ℝ) : ℂ)} ∧
      pointSpectrum (altEvenOp hq) =
        {μ : ℂ | ∃ k : ℕ, μ = (((Fintype.card F : ℝ) ^ (-2 * (k : ℤ)) : ℝ) : ℂ)}) ∧
    (IsCompactOperator (herOp hq) ∧
      pointSpectrum (herOp hq) =
        {μ : ℂ | ∃ k : ℕ, μ = (((-(Fintype.card F : ℝ)) ^ (-(k : ℤ)) : ℝ) : ℂ)}) := by
  intro hq
  obtain ⟨⟨hsym_c, hsym_p, _⟩, ⟨halt_c, halte_c, halt_p, halte_p, _⟩, ⟨hher_c, hher_p, _⟩⟩ :=
    thm_special_chains_spectra hq
  exact ⟨⟨hsym_c, by simpa only [Complex.ofReal_zpow] using hsym_p⟩,
    ⟨halt_c, halte_c, by simpa only [Complex.ofReal_zpow] using halt_p,
      by simpa only [Complex.ofReal_zpow] using halte_p⟩,
    ⟨hher_c, hher_p⟩⟩

end Overview

end
end Papers.arxiv_2308_02232
