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

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.Codespace
public import PaperLib.InformationTheory.Coding.CSSCode.ToricCode
public import PaperLib.LinearAlgebra.QuantumInformation.CSSCode
public import Papers.arxiv_2307_06241.ThreeDimCode
public import Papers.arxiv_2307_06241.FourDimCode
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# CSS Hilbert-Space Codespace Dimensions (`2 ^ k`)

This module formalizes Section 3 (`\label{ToricCodes}`, line 152) of Trinca, Palazzo, Watanabe,
de Albuquerque, Interlando, and de Andrade, *New Three and Four-Dimensional Toric and
Burst-Error-Correcting Quantum Codes* (`arXiv:2307.06241v1`), under standard Lean axioms:

* `cssCodespace_eq_cssCodeSpace` identifies `QuantumCoding.CSSCode.cssCodespace` with
  `QuantumInformation.cssCodeSpace C.xStabilizerCode C.zStabilizerCode`.
* `finrank_cssCodespace_eq_two_pow_logicalDim` proves `Module.finrank ℂ C.cssCodespace =
  2 ^ C.logicalDim` for any commuting CSS code on `Fin n` qubits.
* Specializations to Kitaev's 2D toric code (`finrank_cssCodespace_toricCode2D = 4`), the
  `[[21, 3, 3]]` 3D quotient toric code (`finrank_cssCodespace_quotientToricCode3D = 8`), and
  the `[[54, 6, 3]]` 4D quotient toric code (`finrank_cssCodespace_quotientToricCode4D = 64`).

## Main declarations

* `cssCodespace_eq_cssCodeSpace`, `finrank_cssCodespace_eq_two_pow_logicalDim`,
  `qubitEquiv2D`, `toricCode2DReindexed`, `toricCode2DReindexed_def`,
  `commutes_toricCode2DReindexed`, `logicalDim_toricCode2DReindexed`,
  `finrank_cssCodespace_toricCode2D`, `finrank_cssCodespace_quotientToricCode3D`,
  `finrank_cssCodespace_quotientToricCode4D`: complex Hilbert-space codespace dimensions.

## Source correspondence

* `Artigo_Quantum_Preprint.tex` (`arXiv:2307.06241v1`):
  * Section 3 (`\label{ToricCodes}`, line 152): `finrank_cssCodespace_eq_two_pow_logicalDim`,
    `finrank_cssCodespace_toricCode2D`.
  * Sections 4–5: `finrank_cssCodespace_quotientToricCode3D`,
    `finrank_cssCodespace_quotientToricCode4D`.
-/

public section

open Finset Matrix
open scoped BigOperators Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

/-! ### Hilbert-Space Codespace Dimensions (`2 ^ k`) -/

section HilbertDimension

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma ite_sign_mul (u v : ZMod 2) :
    (if u = 0 then (1 : ℂ) else -1) * (if v = 0 then 1 else -1) =
      if u + v = 0 then 1 else -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp
  · simp [h10]
  · simp [h10]
  · simp [h10, h11]

private lemma toEuclideanLin_pauliX_eq_pauliXProd {n : ℕ} (v : Fin n → ZMod 2) :
    Matrix.toEuclideanLin (QuantumInformation.pauliX v).1 = QuantumInformation.pauliXProd v := by
  ext ψ a
  rw [QuantumInformation.toEuclideanLin_pauliX_apply, QuantumInformation.pauliXProd_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  rcases zmod2_cases (v i) with h0 | h1
  · rw [h0]; cases a i <;> decide
  · rw [h1]; cases a i <;> decide

private lemma prod_bitSpin_ite_eq {n : ℕ} (w : Fin n → ZMod 2) (a : Fin n → Bool)
    (s : Finset (Fin n)) :
    Complex.ofReal (∏ i ∈ s, if w i ≠ 0 then QuantumInformation.bitSpin (a i) else (1 : ℝ)) =
      if (∑ i ∈ s, w i * (if a i then (1 : ZMod 2) else 0)) = 0 then (1 : ℂ) else -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Complex.ofReal_mul, Finset.sum_insert hi, ih]
    have hfac :
        Complex.ofReal (if w i ≠ 0 then QuantumInformation.bitSpin (a i) else (1 : ℝ)) =
          if w i * (if a i then (1 : ZMod 2) else 0) = 0 then (1 : ℂ) else -1 := by
      rcases zmod2_cases (w i) with h0 | h1 <;> cases ha : a i
      · simp [h0]
      · simp [h0]
      · simp [h1, QuantumInformation.bitSpin_false]
      · simp [h1, QuantumInformation.bitSpin_true]
    rw [hfac]
    exact ite_sign_mul _ _

private lemma toEuclideanLin_pauliZ_eq_pauliZProd {n : ℕ} (w : Fin n → ZMod 2) :
    Matrix.toEuclideanLin (QuantumInformation.pauliZ w).1 = QuantumInformation.pauliZProd w := by
  ext ψ a
  rw [QuantumInformation.toEuclideanLin_pauliZ_apply, QuantumInformation.pauliZProd_apply]
  have hprod := prod_bitSpin_ite_eq w a Finset.univ
  change (if (∑ i : Fin n, w i * if a i then (1 : ZMod 2) else 0) = 0 then (1 : ℂ) else -1) *
      ψ.ofLp a =
    Complex.ofReal (∏ i : Fin n, if w i ≠ 0 then QuantumInformation.bitSpin (a i) else 1) *
      ψ.ofLp a
  rw [hprod]

/-- Exact equality between the CSS codespace `C.cssCodespace` (defined by check rows) and
`QuantumInformation.cssCodeSpace C.xStabilizerCode C.zStabilizerCode` (defined by the full
stabilizer submodules). -/
theorem cssCodespace_eq_cssCodeSpace {n : ℕ} {C_X C_Z : Type*} [Fintype C_X] [Fintype C_Z]
    (C : QuantumCoding.CSSCode (Fin n) C_X C_Z) :
    C.cssCodespace = QuantumInformation.cssCodeSpace C.xStabilizerCode C.zStabilizerCode := by
  ext ψ
  rw [QuantumCoding.CSSCode.mem_cssCodespace_iff, QuantumInformation.mem_cssCodeSpace_iff]
  constructor
  · intro hψ
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · rw [toEuclideanLin_pauliX_eq_pauliXProd]
      exact QuantumCoding.CSSCode.pauliXProd_eq_self_of_mem_cssCodespace C hψ hx
    · rw [toEuclideanLin_pauliZ_eq_pauliZProd]
      exact QuantumCoding.CSSCode.pauliZProd_eq_self_of_mem_cssCodespace C hψ hz
  · intro hψ
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · rw [← toEuclideanLin_pauliX_eq_pauliXProd]
      exact hψ.1 (C.hX.row j) (C.xStabilizerCode_def ▸ C.hX.row_mem_generatedBy j)
    · rw [← toEuclideanLin_pauliZ_eq_pauliZProd]
      exact hψ.2 (C.hZ.row k) (C.zStabilizerCode_def ▸ C.hZ.row_mem_generatedBy k)

/-- For any commuting CSS code on `Fin n` qubits with finite check sets, the complex
Hilbert-space dimension of `C.cssCodespace` equals `2 ^ C.logicalDim`. -/
theorem finrank_cssCodespace_eq_two_pow_logicalDim {n : ℕ} {C_X C_Z : Type*}
    [Finite C_X] [Finite C_Z] {C : QuantumCoding.CSSCode (Fin n) C_X C_Z}
    (hC : C.Commutes) :
    Module.finrank ℂ C.cssCodespace = 2 ^ C.logicalDim := by
  cases nonempty_fintype C_X
  cases nonempty_fintype C_Z
  have hOrth : C.xStabilizerCode ≤ C.zStabilizerCode.euclideanDual := by
    rw [← QuantumCoding.CSSCode.xNormalizerCode_eq_euclideanDual_zStabilizerCode]
    exact hC.xStabilizerCode_le_xNormalizerCode
  rw [cssCodespace_eq_cssCodeSpace, QuantumInformation.finrank_cssCodeSpace hOrth,
    QuantumCoding.CSSCode.xStabilizerCode_def, Matrix.finrank_generatedBy,
    QuantumCoding.CSSCode.zStabilizerCode_def, Matrix.finrank_generatedBy,
    QuantumCoding.CSSCode.logicalDim_def, Fintype.card_fin]

/-- Equivalence reindexing the `2 * q ^ 2` qubits of Kitaev's 2D toric code by
`Fin (2 * q ^ 2)`. -/
noncomputable def qubitEquiv2D (q : ℕ) [NeZero q] :
    Fin (2 * q ^ 2) ≃ (ZMod q × ZMod q) ⊕ (ZMod q × ZMod q) :=
  (Fintype.equivFinOfCardEq (QuantumCoding.CSSCode.card_toricCode2D_qubits q)).symm

/-- Kitaev's 2D toric code reindexed onto `Fin (2 * q ^ 2)`. -/
noncomputable def toricCode2DReindexed (q : ℕ) [NeZero q] :
    QuantumCoding.CSSCode (Fin (2 * q ^ 2)) (ZMod q × ZMod q) (ZMod q × ZMod q) where
  hX := (QuantumCoding.CSSCode.toricCode2D q).hX.submatrix id (qubitEquiv2D q)
  hZ := (QuantumCoding.CSSCode.toricCode2D q).hZ.submatrix id (qubitEquiv2D q)

/-- Definitional expansion of `toricCode2DReindexed`. -/
theorem toricCode2DReindexed_def (q : ℕ) [NeZero q] :
    toricCode2DReindexed q =
      { hX := (QuantumCoding.CSSCode.toricCode2D q).hX.submatrix id (qubitEquiv2D q)
        hZ := (QuantumCoding.CSSCode.toricCode2D q).hZ.submatrix id (qubitEquiv2D q) } := by
  rfl

/-- `toricCode2DReindexed q` satisfies CSS commutativity. -/
theorem commutes_toricCode2DReindexed (q : ℕ) [NeZero q] :
    (toricCode2DReindexed q).Commutes := by
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct]
  intro cx cz
  have h := (QuantumCoding.CSSCode.commutes_toricCode2D q).dotProduct_row_eq_zero cx cz
  have hsum : (toricCode2DReindexed q).hX.row cx ⬝ᵥ (toricCode2DReindexed q).hZ.row cz =
      (QuantumCoding.CSSCode.toricCode2D q).hX.row cx ⬝ᵥ
        (QuantumCoding.CSSCode.toricCode2D q).hZ.row cz := by
    simp only [toricCode2DReindexed_def, dotProduct, Matrix.row_apply, Matrix.submatrix_apply,
      id_eq]
    exact Equiv.sum_comp (qubitEquiv2D q) fun p ↦
      (QuantumCoding.CSSCode.toricCode2D q).hX cx p *
        (QuantumCoding.CSSCode.toricCode2D q).hZ cz p
  rw [hsum, h]

/-- For `2 ≤ q`, `toricCode2DReindexed q` has `logicalDim = 2`. -/
theorem logicalDim_toricCode2DReindexed (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (toricCode2DReindexed q).logicalDim = 2 := by
  have hcard : Fintype.card (Fin (2 * q ^ 2)) =
      Fintype.card ((ZMod q × ZMod q) ⊕ (ZMod q × ZMod q)) :=
    Fintype.card_congr (qubitEquiv2D q)
  have hrX : (toricCode2DReindexed q).hX.rank = (QuantumCoding.CSSCode.toricCode2D q).hX.rank := by
    rw [toricCode2DReindexed_def]
    exact Matrix.rank_submatrix _ (Equiv.refl _) (qubitEquiv2D q)
  have hrZ : (toricCode2DReindexed q).hZ.rank = (QuantumCoding.CSSCode.toricCode2D q).hZ.rank := by
    rw [toricCode2DReindexed_def]
    exact Matrix.rank_submatrix _ (Equiv.refl _) (qubitEquiv2D q)
  rw [QuantumCoding.CSSCode.logicalDim_def, hcard, hrX, hrZ,
    ← QuantumCoding.CSSCode.logicalDim_def, QuantumCoding.CSSCode.logicalDim_toricCode2D q hq]

/-- **Section 3 (line 152)**: the stabilizer codespace of Kitaev's 2D toric code has complex
Hilbert-space dimension `4 = 2 ^ 2` for every `q ≥ 2`. -/
theorem finrank_cssCodespace_toricCode2D (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Module.finrank ℂ (toricCode2DReindexed q).cssCodespace = 4 := by
  rw [finrank_cssCodespace_eq_two_pow_logicalDim (commutes_toricCode2DReindexed q),
    logicalDim_toricCode2DReindexed q hq]
  norm_num

/-- The stabilizer codespace of the `[[21, 3, 3]]` 3D quotient toric code in `QubitSpace 21` has
complex dimension `8 = 2 ^ 3`. -/
theorem finrank_cssCodespace_quotientToricCode3D :
    Module.finrank ℂ quotientToricCode3DReindexed.cssCodespace = 8 := by
  rw [finrank_cssCodespace_eq_two_pow_logicalDim commutes_quotientToricCode3DReindexed,
    logicalDim_quotientToricCode3DReindexed]
  norm_num

/-- The stabilizer codespace of the `[[54, 6, 3]]` 4D quotient toric code in `QubitSpace 54` has
complex dimension `64 = 2 ^ 6`. -/
theorem finrank_cssCodespace_quotientToricCode4D :
    Module.finrank ℂ quotientToricCode4DFin.cssCodespace = 64 := by
  rw [finrank_cssCodespace_eq_two_pow_logicalDim commutes_quotientToricCode4DFin,
    logicalDim_quotientToricCode4DFin]
  norm_num

end HilbertDimension

end Papers.arxiv_2307_06241

end
