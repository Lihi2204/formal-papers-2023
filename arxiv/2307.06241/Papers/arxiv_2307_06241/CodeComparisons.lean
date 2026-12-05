module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cibele Cristina Trinca, Reginaldo Palazzo
   Jr., Ricardo Augusto Watanabe, Clarice Dias de Albuquerque, José Carmelo Interlando, Antônio
   Aparecido de Andrade, "New Three and Four-Dimensional Toric and Burst-Error-Correcting
   Quantum Codes", arXiv:2307.06241 (v1), https://arxiv.org/abs/2307.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06241.ThreeDimLattice
public import Papers.arxiv_2307_06241.FourDimLattice
public import Papers.arxiv_2307_06241.ThreeDimCode
public import Papers.arxiv_2307_06241.ThreeDimDistance
public import Papers.arxiv_2307_06241.FourDimCode
public import Papers.arxiv_2307_06241.FourDimDistance
public import Papers.arxiv_2307_06241.BurstCode

import Mathlib.Tactic.NormNum

/-!
# Code Rates, Coding Gains, and Tables 1–2 Comparisons

This module formalizes the code-rate and coding-gain comparisons of Section 6 (`Table 1` and
`Table 2`) of Trinca, Palazzo, Watanabe, de Albuquerque, Interlando, and de Andrade, *New Three
and Four-Dimensional Toric and Burst-Error-Correcting Quantum Codes* (`arXiv:2307.06241v1`), under
standard Lean axioms (see `Papers.arxiv_2307_06241.HilbertDimension` for CSS Hilbert-space
dimensions):

* Exact rational evaluations `quantumCodeRate` (`R = k / n`) and `quantumCodingGain`
  (`G = (k / n) * (t + 1)`) for the literature `[[1029, 3, t = 3]]` and `[[39366, 6, t = 40]]`
  codes, the new `[[21, 3, t = 1]]` and `[[54, 6, t = 1]]` quotient codes, and the
  `[[1029, 147, t_i = 7]]` and `[[39366, 4374, t_i = 9]]` interleaved codes, together with
  strict superiority inequalities (`table1_comparisons`, `table2_comparisons`).

## Main declarations

* `quantumCodeRate`, `quantumCodeRate_def`, `quantumCodingGain`, `quantumCodingGain_def`,
  `table1_comparisons`, `table2_comparisons`: exact rational code rates, coding gains, and
  Tables 1–2 comparisons.

## Source correspondence

* `Artigo_Quantum_Preprint.tex` (`arXiv:2307.06241v1`):
  * Section 6 (`\label{T1}`, lines 337–458): `quantumCodeRate`,
    `quantumCodingGain`, `table1_comparisons`, `table2_comparisons` (verifying exact rational
    values; see `Papers/arxiv_2307_06241/README.md` for Table 1–2 four-significant-figure decimal
    rounding notes).
-/

public section

open scoped Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

/-! ### Code Rates, Coding Gains, and Tables 1 & 2 Comparisons -/

section RatesAndTables

/-- Exact rational code rate `R = k / n` of an `[[n, k, d]]` quantum code. -/
def quantumCodeRate (n k : ℕ) : ℚ :=
  (k : ℚ) / n

/-- Definitional expansion of `quantumCodeRate`. -/
theorem quantumCodeRate_def (n k : ℕ) : quantumCodeRate n k = (k : ℚ) / n := by
  rfl

/-- Exact rational coding gain `G = (k / n) * (t + 1)` (`\cite{rates}`, line 337). -/
def quantumCodingGain (n k t : ℕ) : ℚ :=
  quantumCodeRate n k * ((t : ℚ) + 1)

/-- Definitional expansion of `quantumCodingGain`. -/
theorem quantumCodingGain_def (n k t : ℕ) :
    quantumCodingGain n k t = quantumCodeRate n k * ((t : ℚ) + 1) := by
  rfl

/-- Exact rational Table 1 values and strict superiority of the new `[[21, 3, 3]]`
and `[[54, 6, 3]]` quotient toric codes over the literature `[[3q^3, 3, q]]` (`q = 7`) and
`[[6q^4, 6, q^2]]` (`q = 9`) toric codes. -/
theorem table1_comparisons :
    quantumCodeRate (3 * 7 ^ 3) 3 = 1 / 343 ∧
      quantumCodingGain (3 * 7 ^ 3) 3 3 = 4 / 343 ∧
      quantumCodeRate (6 * 9 ^ 4) 6 = 1 / 6561 ∧
      quantumCodingGain (6 * 9 ^ 4) 6 40 = 41 / 6561 ∧
      quantumCodeRate (Fintype.card (Fin 3 × QuotientTorus3))
        quotientToricCode3D.logicalDim = 1 / 7 ∧
      quantumCodingGain (Fintype.card (Fin 3 × QuotientTorus3))
        quotientToricCode3D.logicalDim ((quotientToricCode3D.dist - 1) / 2) = 2 / 7 ∧
      quantumCodeRate (Fintype.card (Plaquette4 × QuotientTorus4))
        quotientToricCode4D.logicalDim = 1 / 9 ∧
      quantumCodingGain (Fintype.card (Plaquette4 × QuotientTorus4))
        quotientToricCode4D.logicalDim ((minMannheimDistance4 - 1) / 2) = 2 / 9 ∧
      quantumCodingGain (Fintype.card (Plaquette4 × QuotientTorus4))
        quotientToricCode4D.logicalDim ((quotientToricCode4D.dist - 1) / 2) = 1 / 3 ∧
      quantumCodeRate (3 * 7 ^ 3) 3 <
        quantumCodeRate (Fintype.card (Fin 3 × QuotientTorus3))
          quotientToricCode3D.logicalDim ∧
      quantumCodingGain (3 * 7 ^ 3) 3 3 <
        quantumCodingGain (Fintype.card (Fin 3 × QuotientTorus3))
          quotientToricCode3D.logicalDim ((quotientToricCode3D.dist - 1) / 2) ∧
      quantumCodeRate (6 * 9 ^ 4) 6 <
        quantumCodeRate (Fintype.card (Plaquette4 × QuotientTorus4))
          quotientToricCode4D.logicalDim ∧
      quantumCodingGain (6 * 9 ^ 4) 6 40 <
        quantumCodingGain (Fintype.card (Plaquette4 × QuotientTorus4))
          quotientToricCode4D.logicalDim ((minMannheimDistance4 - 1) / 2) := by
  rw [card_quotientToricCode3D_qubits, logicalDim_quotientToricCode3D, dist_quotientToricCode3D,
    card_quotientToricCode4D_qubits, logicalDim_quotientToricCode4D, minMannheimDistance4_eq_three,
    dist_quotientToricCode4D]
  simp only [quantumCodeRate_def, quantumCodingGain_def]
  norm_num

/-- Exact rational Table 2 values, code-rate invariance under interleaving, and
strict coding-gain improvements of the `[[1029, 147, t_i = 7]]` and `[[39366, 4374, t_i = 9]]`
interleaved quantum burst-error-correcting codes over both the quotient and literature codes. -/
theorem table2_comparisons :
    quantumCodeRate (Fintype.card (Fin 49 × (Fin 3 × QuotientTorus3)))
        interleavedToricCode3D.logicalDim = 1 / 7 ∧
      quantumCodingGain (Fintype.card (Fin 49 × (Fin 3 × QuotientTorus3)))
        interleavedToricCode3D.logicalDim heptacube.card = 8 / 7 ∧
      quantumCodeRate (Fintype.card (Fin 729 × (Plaquette4 × QuotientTorus4)))
        interleavedToricCode4D.logicalDim = 1 / 9 ∧
      quantumCodingGain (Fintype.card (Fin 729 × (Plaquette4 × QuotientTorus4)))
        interleavedToricCode4D.logicalDim leeSphere4.card = 10 / 9 ∧
      quantumCodeRate (Fintype.card (Fin 49 × (Fin 3 × QuotientTorus3)))
          interleavedToricCode3D.logicalDim =
        quantumCodeRate (Fintype.card (Fin 3 × QuotientTorus3))
          quotientToricCode3D.logicalDim ∧
      quantumCodeRate (Fintype.card (Fin 729 × (Plaquette4 × QuotientTorus4)))
          interleavedToricCode4D.logicalDim =
        quantumCodeRate (Fintype.card (Plaquette4 × QuotientTorus4))
          quotientToricCode4D.logicalDim ∧
      quantumCodingGain (Fintype.card (Fin 3 × QuotientTorus3))
          quotientToricCode3D.logicalDim ((quotientToricCode3D.dist - 1) / 2) <
        quantumCodingGain (Fintype.card (Fin 49 × (Fin 3 × QuotientTorus3)))
          interleavedToricCode3D.logicalDim heptacube.card ∧
      quantumCodingGain (Fintype.card (Plaquette4 × QuotientTorus4))
          quotientToricCode4D.logicalDim ((quotientToricCode4D.dist - 1) / 2) <
        quantumCodingGain (Fintype.card (Fin 729 × (Plaquette4 × QuotientTorus4)))
          interleavedToricCode4D.logicalDim leeSphere4.card ∧
      quantumCodingGain (3 * 7 ^ 3) 3 3 <
        quantumCodingGain (Fintype.card (Fin 49 × (Fin 3 × QuotientTorus3)))
          interleavedToricCode3D.logicalDim heptacube.card ∧
      quantumCodingGain (6 * 9 ^ 4) 6 40 <
        quantumCodingGain (Fintype.card (Fin 729 × (Plaquette4 × QuotientTorus4)))
          interleavedToricCode4D.logicalDim leeSphere4.card := by
  rw [card_interleavedToricCode3D_qubits, logicalDim_interleavedToricCode3D, card_heptacube,
    card_quotientToricCode3D_qubits, logicalDim_quotientToricCode3D, dist_quotientToricCode3D,
    card_interleavedToricCode4D_qubits, logicalDim_interleavedToricCode4D, card_leeSphere4,
    card_quotientToricCode4D_qubits, logicalDim_quotientToricCode4D, dist_quotientToricCode4D]
  simp only [quantumCodeRate_def, quantumCodingGain_def]
  norm_num

end RatesAndTables

end Papers.arxiv_2307_06241

end
