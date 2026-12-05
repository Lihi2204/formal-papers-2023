module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola D'Aquino, Angus Macintyre,
   "Commutative unital rings elementarily equivalent to prescribed product rings",
   arXiv:2307.10465, https://arxiv.org/abs/2307.10465, DOI:
   https://doi.org/10.4064/fm232-8-2023. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10465.ArithmeticAxioms
public import Papers.arxiv_2307_10465.FefermanVaught

/-!
# Main Arithmetic Theorem: Elementary Equivalence of Residue Rings `M / nM`

This module combines the general Feferman–Vaught elementary equivalence theorem
(`FefermanVaught.lean`) with the verification of Axioms 1–5 and the stalk identification for
residue rings of models of Peano Arithmetic (`ResidueRing.lean`, `ArithmeticAxioms.lean`) to
establish Theorem `main` of Paola D'Aquino and Angus Macintyre, *Commutative unital rings
elementarily equivalent to prescribed product rings* (`arXiv:2307.10465`), strictly under standard
Lean axioms.

## Main declarations

- `theorem_paQuotRing_elementarilyEquivalent_prod`: for any compatible model `M ⊨ peanoTheory` and
  any nonzero `n : M`, `PAQuotRing M n` is elementarily equivalent in `Language.ring` to the full
  external product `∀ q : maxPrimePowers n, PAQuotRing M q.1`.
- `theorem_intervalResidue_elementarilyEquivalent_prod`: the corresponding elementary equivalence
  for the interval representation `IntervalResidue M n` on `[0, n - 1]`.
- `nat_paQuotRing_twelve_elementarilyEquivalent_prod`,
  `satisfiesFefermanVaughtAxioms_paQuotRing_nat_twelve`: non-vacuity witnesses on the standard model
  `ℕ` at the composite modulus `12`.
-/

public section

open scoped FirstOrder Papers.arxiv_2307_10465

namespace Papers.arxiv_2307_10465

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic

section MainArithmeticTheorem

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ FirstOrder.Arithmetic.peanoTheory]

private theorem elementarilyEquivalent_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Language.ring.ElementarilyEquivalent R S :=
  (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e).toElementaryEmbedding.elementarilyEquivalent

/-- **Theorem `main`**: for any compatible model `M` of Peano Arithmetic and any nonzero `n : M`,
the residue ring `PAQuotRing M n` (`M• / nM•`) is elementarily equivalent in `Language.ring` to
the full external product `∀ q : maxPrimePowers n, PAQuotRing M q.1` over the maximal prime powers
`q` dividing `n`. -/
theorem theorem_paQuotRing_elementarilyEquivalent_prod {n : M} (hn : n ≠ 0) :
    Language.ring.ElementarilyEquivalent (PAQuotRing M n)
      (∀ q : maxPrimePowers n, PAQuotRing M q.1) :=
  (corollary_elementarilyEquivalent_prod_stalks
      (satisfiesFefermanVaughtAxioms_paQuotRing hn)).trans
    (elementarilyEquivalent_of_ringEquiv (prodStalkEquivProdMaxPrimePowers hn))

/-- The corresponding elementary equivalence for the `[0, n - 1]` interval representation
`IntervalResidue M n` of `M / nM`. -/
theorem theorem_intervalResidue_elementarilyEquivalent_prod {n : M} [hn : Fact (n ≠ 0)] :
    Language.ring.ElementarilyEquivalent (IntervalResidue M n)
      (∀ q : maxPrimePowers n, PAQuotRing M q.1) :=
  (elementarilyEquivalent_of_ringEquiv (paQuotRingEquivInterval (M := M) (n := n)).symm).trans
    (theorem_paQuotRing_elementarilyEquivalent_prod hn.out)

end MainArithmeticTheorem

section NonVacuity

/-- Non-vacuity witness: `PAQuotRing ℕ 12` satisfies all five Feferman–Vaught axioms. -/
theorem satisfiesFefermanVaughtAxioms_paQuotRing_nat_twelve :
    SatisfiesFefermanVaughtAxioms (PAQuotRing ℕ (12 : ℕ)) :=
  satisfiesFefermanVaughtAxioms_paQuotRing (M := ℕ) (n := (12 : ℕ)) (by decide)

/-- Non-vacuity witness: Theorem `main` instantiated on `ℕ` at the composite modulus `12`. -/
theorem nat_paQuotRing_twelve_elementarilyEquivalent_prod :
    Language.ring.ElementarilyEquivalent (PAQuotRing ℕ (12 : ℕ))
      (∀ q : maxPrimePowers (12 : ℕ), PAQuotRing ℕ q.1) :=
  theorem_paQuotRing_elementarilyEquivalent_prod (M := ℕ) (n := (12 : ℕ)) (by decide)

end NonVacuity

end Papers.arxiv_2307_10465
