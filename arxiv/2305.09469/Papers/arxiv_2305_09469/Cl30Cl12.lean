module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.GeneralProps
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Multivector Logarithms in `Cl(3, 0)` and `Cl(1, 2)`

Formalizes Sections 4, 4.1, 4.2, and 4.3 of `arXiv:2305.09469` uniformly over signatures
`(p, q)` satisfying `p + q = 3` and `sigWeight p q hpq 0 * sigWeight p q hpq 1 *
sigWeight p q hpq 2 = 1` (covering both `Cl(3, 0)` and `Cl(1, 2)`), together with exponential
transport under `cl30EquivCl12`, `cl30EquivMatComplex`, and `cl12EquivMatComplex`.

## Main declarations

* `hI_30`, `hI_12`, `exp_cl30EquivCl12`, `exp_cl30EquivMatComplex`, `exp_cl12EquivMatComplex`:
  signature characterization and exponential transport across isomorphisms.
* `vbvPart_sq_eq_aPM_sq`, `invZ30`, `unitVbv30`, `idemPlus30`, `idemMinus30`: fundamental
  square identity and idempotent splitting.
* `log30Generic`, `log30Full`, `log30Reg`, `freeMVCl30`: basis-free logarithm formulas and free
  multivector.
* `theoremCl30_generic`, `theoremCl30_antipolar`, `theoremCl30_nilp`,
  `cl30_12_mem_range_exp_iff`, `tendsto_log30Reg`, `exp_freeMVCl30`: main theorems.

## Source correspondence

Corresponds to Section 4 (`sec:Cl30`), Section 4.1 (`allCasesCl30`, Theorem `theoremCl30`),
Section 4.2 (Special cases), and Section 4.3 (`freeParametersCl30`) of A. Acus and A. Dargys,
`arXiv:2305.09469`.

## Formalization Notes

See `README.md#formalization-notes` for:
* Eq. `(log30GenericArctan)` (`logarithm3D.tex:933-934`): the paper's second argument
  `(a₊ - a₀)(a₋ + a₁₂₃) - (a₊ + a₀)(a₋ - a₁₂₃)` has opposite sign; the true imaginary part of
  `z₊ conj(z₋)` is `(a₊ + a₀)(a₋ - a₁₂₃) - (a₊ - a₀)(a₋ + a₁₂₃)`.
* Eq. `(log30AllI)` branch 1 (`logarithm3D.tex:1027`): `arctan(-a₋, a₊)` yields `-A` and is
  corrected to `Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A)` (`arctan(a₋, -a₊)`).
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Signature Characterization, Transport, and Central `ℂ` Subalgebra -/

section SignatureAndTransport

/-- `Cl(3, 0)` satisfies the positive-pseudoscalar-square condition `w₀ w₁ w₂ = 1`. -/
theorem hI_30 :
    let hpq : (3 : ℕ) + 0 = 3 := by decide
    sigWeight 3 0 hpq 0 * sigWeight 3 0 hpq 1 * sigWeight 3 0 hpq 2 = 1 := by
  intro hpq
  rw [sigWeight_of_lt hpq (by decide), sigWeight_of_lt hpq (by decide),
    sigWeight_of_lt hpq (by decide)]
  norm_num

/-- `Cl(1, 2)` satisfies the positive-pseudoscalar-square condition `w₀ w₁ w₂ = 1`. -/
theorem hI_12 :
    let hpq : (1 : ℕ) + 2 = 3 := by decide
    sigWeight 1 2 hpq 0 * sigWeight 1 2 hpq 1 * sigWeight 1 2 hpq 2 = 1 := by
  intro hpq
  rw [sigWeight_of_lt hpq (by decide), sigWeight_of_le hpq (by decide),
    sigWeight_of_le hpq (by decide)]
  norm_num

private theorem sigWeight_zero_of_hI {p q : ℕ} (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1) :
    sigWeight p q hpq 0 = 1 := by
  by_contra h0
  have hp0 : ¬((0 : ℕ) < p) := fun hlt ↦ h0 (sigWeight_of_lt hpq (by simpa using hlt))
  have hp : p = 0 := by omega
  subst hp
  rw [sigWeight_of_le hpq (by decide), sigWeight_of_le hpq (by decide),
    sigWeight_of_le hpq (by decide)] at hI
  norm_num at hI

/-- Whenever `w₀ w₁ w₂ = 1`, the pseudoscalar satisfies `volI * volI = -1`. -/
theorem volI_sq_neg_one {p q : ℕ} (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1) :
    volI hpq * volI hpq = -1 := by
  rw [volI_sq, hI, map_neg, map_one]

/-- Whenever `w₀ w₁ w₂ = 1`, the canonical bivector `e₂₃` satisfies `e₂₃ * e₂₃ = -1`. -/
theorem e23_sq_neg_one {p q : ℕ} (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1) :
    e23 hpq * e23 hpq = -1 := by
  have hw0 := sigWeight_zero_of_hI hpq hI
  have hw12 : sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1 := by
    rw [hw0, one_mul] at hI; exact hI
  rw [e23_sq, hw12, map_neg, map_one]

/-- `e₂₃` is pure grade 2 (`bivPart hpq (e23 hpq) = e23 hpq`). -/
theorem bivPart_e23 {p q : ℕ} (hpq : p + q = 3) :
    bivPart hpq (e23 hpq) = e23 hpq := by
  have h : e23 hpq = ofCoeffs hpq 0 0 0 0 0 0 1 0 := by simp [ofCoeffs_def]
  rw [h, bivPart_apply]
  simp only [coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, zero_smul, add_zero, zero_add,
    one_smul]
  exact h

/-- Exponential transport along `cl30EquivCl12 : Cl(3, 0) ≃ₐ[ℝ] Cl(1, 2)`. -/
theorem exp_cl30EquivCl12 (x : CliffordAlgebra (realCliffordForm 3 0)) :
    NormedSpace.exp (cl30EquivCl12 x) = cl30EquivCl12 (NormedSpace.exp x) :=
  (NormedSpace.map_exp cl30EquivCl12.toAlgHom
    cl30EquivCl12.toLinearMap.continuous_of_finiteDimensional x).symm

/-- Inverse exponential transport along `cl30EquivCl12.symm : Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)`. -/
theorem exp_cl30EquivCl12_symm (x : CliffordAlgebra (realCliffordForm 1 2)) :
    NormedSpace.exp (cl30EquivCl12.symm x) = cl30EquivCl12.symm (NormedSpace.exp x) :=
  (NormedSpace.map_exp cl30EquivCl12.symm.toAlgHom
    cl30EquivCl12.symm.toLinearMap.continuous_of_finiteDimensional x).symm

/-- Exponential transport along `cl30EquivMatComplex : Cl(3, 0) ≃ₐ[ℝ] M₂(ℂ)`. -/
theorem exp_cl30EquivMatComplex (x : CliffordAlgebra (realCliffordForm 3 0)) :
    (open scoped Matrix.Norms.Operator in NormedSpace.exp (cl30EquivMatComplex x)) =
      cl30EquivMatComplex (NormedSpace.exp x) := by
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp cl30EquivMatComplex.toAlgHom
    cl30EquivMatComplex.toLinearMap.continuous_of_finiteDimensional x).symm

/-- Exponential transport along `cl12EquivMatComplex : Cl(1, 2) ≃ₐ[ℝ] M₂(ℂ)`. -/
theorem exp_cl12EquivMatComplex (x : CliffordAlgebra (realCliffordForm 1 2)) :
    (open scoped Matrix.Norms.Operator in NormedSpace.exp (cl12EquivMatComplex x)) =
      cl12EquivMatComplex (NormedSpace.exp x) := by
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.map_exp cl12EquivMatComplex.toAlgHom
    cl12EquivMatComplex.toLinearMap.continuous_of_finiteDimensional x).symm

/-- Embedding of `ℂ` into the central subalgebra `ℝ + ℝ • volI` of `Cl(p, q)`. -/
noncomputable def ofComplex30 {p q : ℕ} (hpq : p + q = 3) (z : ℂ) :
    CliffordAlgebra (realCliffordForm p q) :=
  z.re • (1 : CliffordAlgebra (realCliffordForm p q)) + z.im • volI hpq

theorem ofComplex30_def {p q : ℕ} (hpq : p + q = 3) (z : ℂ) :
    ofComplex30 hpq z =
      z.re • (1 : CliffordAlgebra (realCliffordForm p q)) + z.im • volI hpq := (rfl)

@[simp]
theorem ofComplex30_zero {p q : ℕ} (hpq : p + q = 3) : ofComplex30 hpq 0 = 0 := by
  simp [ofComplex30_def]

@[simp]
theorem ofComplex30_one {p q : ℕ} (hpq : p + q = 3) : ofComplex30 hpq 1 = 1 := by
  simp [ofComplex30_def]

theorem ofComplex30_smul {p q : ℕ} (hpq : p + q = 3) (r : ℝ) (z : ℂ) :
    ofComplex30 hpq ((r : ℂ) * z) = r • ofComplex30 hpq z := by
  simp only [ofComplex30_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero, smul_add, smul_smul]

theorem commute_ofComplex30 {p q : ℕ} (hpq : p + q = 3) (z : ℂ)
    (x : CliffordAlgebra (realCliffordForm p q)) : Commute (ofComplex30 hpq z) x := by
  rw [ofComplex30_def]
  exact ((Commute.one_left x).smul_left z.re).add_left ((commute_volI hpq x).smul_left z.im)

/-- `NormedSpace.exp` on `ℝ + ℝ • volI` matches complex `Complex.exp`. -/
theorem exp_ofComplex30 {p q : ℕ} (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1) (r θ : ℝ) :
    NormedSpace.exp (ofComplex30 hpq ((r : ℂ) + (θ : ℂ) * Complex.I)) =
      ofComplex30 hpq ((Real.exp r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have h1 : ofComplex30 hpq ((r : ℂ) + (θ : ℂ) * Complex.I) =
      r • (1 : CliffordAlgebra (realCliffordForm p q)) + θ • volI hpq := by
    simp [ofComplex30_def]
  have hcomm : Commute (r • (1 : CliffordAlgebra (realCliffordForm p q))) (θ • volI hpq) :=
    ((Commute.one_left _).smul_left r).smul_right θ
  rw [h1, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one hpq hI), ofComplex30_smul,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ofComplex30_def]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_add, smul_smul]
  module

end SignatureAndTransport

/-! ### Fundamental Square Identity and Idempotent Decomposition -/

section IdempotentSplit

variable {p q : ℕ} (hpq : p + q = 3)

/-- Fundamental square identity `(ba + cA)^2 = (a₊ + a₋ I)^2` for `Cl(3, 0)` and `Cl(1, 2)`. -/
theorem vbvPart_sq_eq_aPM_sq
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vbvPart hpq A * vbvPart hpq A =
      (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
          aMinus30 hpq A • volI hpq) *
        (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
          aMinus30 hpq A • volI hpq) := by
  rw [vbvPart_sq, wedgePart_def, smul_smul, ← aPlus30_sq_sub_aMinus30_sq hpq A,
    ← two_mul_aPlus30_mul_aMinus30 hpq A]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    volI_sq_neg_one hpq hI, smul_neg, Algebra.algebraMap_eq_smul_one, sq]
  module

/-- Inverse `(a₊ + a₋ I)⁻¹ = (a₊² + a₋²)⁻¹ (a₊ - a₋ I)`. -/
noncomputable def invZ30 (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)⁻¹ •
    (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) - aMinus30 hpq A • volI hpq)

theorem invZ30_def (A : CliffordAlgebra (realCliffordForm p q)) :
    invZ30 hpq A =
      (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)⁻¹ •
        (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) -
          aMinus30 hpq A • volI hpq) := (rfl)

theorem commute_invZ30 (A x : CliffordAlgebra (realCliffordForm p q)) :
    Commute (invZ30 hpq A) x := by
  rw [invZ30_def]
  exact (((Commute.one_left x).smul_left _).sub_left
    ((commute_volI hpq x).smul_left _)).smul_left _

theorem invZ30_mul_aPM
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    invZ30 hpq A *
        (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
          aMinus30 hpq A • volI hpq) = 1 := by
  rw [invZ30_def, smul_mul_assoc]
  have hprod : (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) -
        aMinus30 hpq A • volI hpq) *
      (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
        aMinus30 hpq A • volI hpq) =
      (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2) •
        (1 : CliffordAlgebra (realCliffordForm p q)) := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      volI_sq_neg_one hpq hI, smul_neg, sq]
    module
  rw [hprod, smul_smul, inv_mul_cancel₀ ha, one_smul]

theorem aPM_mul_invZ30
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
          aMinus30 hpq A • volI hpq) * invZ30 hpq A = 1 := by
  rw [(commute_invZ30 hpq A _).symm.eq, invZ30_mul_aPM hpq hI ha]

/-- Normalized involution generator `u = (a₊ + a₋ I)⁻¹ (ba + cA)` satisfying `u^2 = 1`. -/
noncomputable def unitVbv30 (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  invZ30 hpq A * vbvPart hpq A

theorem unitVbv30_def (A : CliffordAlgebra (realCliffordForm p q)) :
    unitVbv30 hpq A = invZ30 hpq A * vbvPart hpq A := (rfl)

theorem unitVbv30_mul_self
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    unitVbv30 hpq A * unitVbv30 hpq A = 1 := by
  rw [unitVbv30_def]
  have hcomm : Commute (vbvPart hpq A) (invZ30 hpq A) := (commute_invZ30 hpq A _).symm
  calc (invZ30 hpq A * vbvPart hpq A) * (invZ30 hpq A * vbvPart hpq A)
      = (invZ30 hpq A * invZ30 hpq A) * (vbvPart hpq A * vbvPart hpq A) := by
        rw [mul_assoc, ← mul_assoc (vbvPart hpq A), hcomm.eq]; noncomm_ring
    _ = (invZ30 hpq A * invZ30 hpq A) *
          ((aPlus30 hpq A • 1 + aMinus30 hpq A • volI hpq) *
            (aPlus30 hpq A • 1 + aMinus30 hpq A • volI hpq)) := by
        rw [vbvPart_sq_eq_aPM_sq hpq hI A]
    _ = invZ30 hpq A * (invZ30 hpq A * (aPlus30 hpq A • 1 + aMinus30 hpq A • volI hpq)) *
          (aPlus30 hpq A • 1 + aMinus30 hpq A • volI hpq) := by noncomm_ring
    _ = 1 := by rw [invZ30_mul_aPM hpq hI ha, mul_one, invZ30_mul_aPM hpq hI ha]

theorem aPM_mul_unitVbv30
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
          aMinus30 hpq A • volI hpq) * unitVbv30 hpq A = vbvPart hpq A := by
  rw [unitVbv30_def, ← mul_assoc, aPM_mul_invZ30 hpq hI ha, one_mul]

/-- Positive idempotent `p₊ = (1 + u) / 2`. -/
noncomputable def idemPlus30 (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (2 : ℝ)⁻¹ • (1 + unitVbv30 hpq A)

/-- Negative idempotent `p₋ = (1 - u) / 2`. -/
noncomputable def idemMinus30 (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (2 : ℝ)⁻¹ • (1 - unitVbv30 hpq A)

theorem idemPlus30_def (A : CliffordAlgebra (realCliffordForm p q)) :
    idemPlus30 hpq A = (2 : ℝ)⁻¹ • (1 + unitVbv30 hpq A) := (rfl)

theorem idemMinus30_def (A : CliffordAlgebra (realCliffordForm p q)) :
    idemMinus30 hpq A = (2 : ℝ)⁻¹ • (1 - unitVbv30 hpq A) := (rfl)

theorem one_sub_idemPlus30 (A : CliffordAlgebra (realCliffordForm p q)) :
    1 - idemPlus30 hpq A = idemMinus30 hpq A := by
  rw [idemPlus30_def, idemMinus30_def, ← one_smul ℝ (1 : CliffordAlgebra (realCliffordForm p q))]
  module

theorem idemPlus30_mul_idemPlus30
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    idemPlus30 hpq A * idemPlus30 hpq A = idemPlus30 hpq A := by
  rw [idemPlus30_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hu : (1 + unitVbv30 hpq A) * (1 + unitVbv30 hpq A) =
      (2 : ℝ) • (1 + unitVbv30 hpq A) := by
    calc (1 + unitVbv30 hpq A) * (1 + unitVbv30 hpq A)
        = 1 + unitVbv30 hpq A + unitVbv30 hpq A + unitVbv30 hpq A * unitVbv30 hpq A := by
          noncomm_ring
      _ = (2 : ℝ) • (1 + unitVbv30 hpq A) := by
          rw [unitVbv30_mul_self hpq hI ha, two_smul]; abel
  rw [hu, smul_smul]; norm_num

theorem commute_idemPlus30_ofComplex30 (A : CliffordAlgebra (realCliffordForm p q)) (z : ℂ) :
    Commute (idemPlus30 hpq A) (ofComplex30 hpq z) :=
  (commute_ofComplex30 hpq z _).symm

private theorem mv_eq_idemPlus30_split
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    A = idemPlus30 hpq A * ofComplex30 hpq (((aPlus30 hpq A + coeff0 hpq A : ℝ) : ℂ) +
          ((aMinus30 hpq A + coeff123 hpq A : ℝ) : ℂ) * Complex.I) +
        idemMinus30 hpq A * ofComplex30 hpq (((coeff0 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
          ((coeff123 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I) := by
  have hA : A = (coeff0 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
        coeff123 hpq A • volI hpq) +
      (aPlus30 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
        aMinus30 hpq A • volI hpq) * unitVbv30 hpq A := by
    rw [aPM_mul_unitVbv30 hpq hI ha]
    conv_lhs => rw [grade_decomp hpq A]
    simp only [scalPart_apply, pseudoPart_apply, vbvPart_apply, Algebra.algebraMap_eq_smul_one]
    abel
  conv_lhs => rw [hA]
  simp only [idemPlus30_def, idemMinus30_def, ofComplex30_def, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  have h1 : (volI hpq) * unitVbv30 hpq A = unitVbv30 hpq A * volI hpq := commute_volI hpq _
  simp only [smul_mul_assoc, add_mul, sub_mul, mul_add, mul_smul_comm, one_mul, mul_one, h1,
    smul_add, smul_sub, smul_smul]
  module

private theorem exp_idemPlus30_split
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) (r0 r1 θ1 θ2 : ℝ) :
    NormedSpace.exp (r0 • (1 : CliffordAlgebra (realCliffordForm p q)) +
        r1 • unitVbv30 hpq A + θ1 • (volI hpq * unitVbv30 hpq A) + θ2 • volI hpq) =
      idemPlus30 hpq A * ofComplex30 hpq ((Real.exp (r0 + r1) : ℂ) *
          Complex.exp (((θ2 + θ1 : ℝ) : ℂ) * Complex.I)) +
        idemMinus30 hpq A * ofComplex30 hpq ((Real.exp (r0 - r1) : ℂ) *
          Complex.exp (((θ2 - θ1 : ℝ) : ℂ) * Complex.I)) := by
  let xP : CliffordAlgebra (realCliffordForm p q) :=
    ofComplex30 hpq (((r0 + r1 : ℝ) : ℂ) + ((θ2 + θ1 : ℝ) : ℂ) * Complex.I)
  let xM : CliffordAlgebra (realCliffordForm p q) :=
    ofComplex30 hpq (((r0 - r1 : ℝ) : ℂ) + ((θ2 - θ1 : ℝ) : ℂ) * Complex.I)
  have hsplit : r0 • (1 : CliffordAlgebra (realCliffordForm p q)) +
      r1 • unitVbv30 hpq A + θ1 • (volI hpq * unitVbv30 hpq A) + θ2 • volI hpq =
      idemPlus30 hpq A * xP + (1 - idemPlus30 hpq A) * xM := by
    rw [one_sub_idemPlus30]
    have hc1 : (volI hpq) * unitVbv30 hpq A = unitVbv30 hpq A * volI hpq := commute_volI hpq _
    simp only [xP, xM, idemPlus30_def, idemMinus30_def, ofComplex30_def, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
    simp only [smul_mul_assoc, add_mul, sub_mul, mul_add, mul_smul_comm, one_mul, mul_one, hc1,
      smul_add, smul_sub, smul_smul]
    module
  rw [hsplit, exp_idem_split (idemPlus30_mul_idemPlus30 hpq hI ha)
    (commute_idemPlus30_ofComplex30 hpq A _) (commute_idemPlus30_ofComplex30 hpq A _),
    one_sub_idemPlus30, exp_ofComplex30 hpq hI (r0 + r1) (θ2 + θ1),
    exp_ofComplex30 hpq hI (r0 - r1) (θ2 - θ1)]

end IdempotentSplit

/-! ### Basis-Free Logarithm Formulas and Free Multivector (`Cl(3, 0)` and `Cl(1, 2)`) -/

section Log30Definitions

variable {p q : ℕ} (hpq : p + q = 3)

/-- Magnitude `k₊ = √((a₊ + a₀)² + (a₋ + a₁₂₃)²)` in `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def kPlus30 (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  Real.sqrt (kPlusSq30 hpq A)

/-- Magnitude `k₋ = √((a₊ - a₀)² + (a₋ - a₁₂₃)²)` in `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def kMinus30 (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  Real.sqrt (kMinusSq30 hpq A)

theorem kPlus30_def (A : CliffordAlgebra (realCliffordForm p q)) :
    kPlus30 hpq A = Real.sqrt (kPlusSq30 hpq A) := (rfl)

theorem kMinus30_def (A : CliffordAlgebra (realCliffordForm p q)) :
    kMinus30 hpq A = Real.sqrt (kMinusSq30 hpq A) := (rfl)

/-- Scalar component `A₀` in Eq. `(log30GenericS)`. -/
noncomputable def log30GenericS (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  ((1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) + Real.log (kMinus30 hpq A))) •
    (1 : CliffordAlgebra (realCliffordForm p q))

/-- Logarithmic vector-bivector component `A_{1,2_log}` in Eq. `(log30GenericLog)`. -/
noncomputable def log30GenericLog (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  ((1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) - Real.log (kMinus30 hpq A))) • unitVbv30 hpq A

/-- First (`x`) argument of the double-angle arctangent in Eq. `(log30GenericArctan)`. -/
noncomputable def log30ArctanX (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  -(aPlus30 hpq A ^ 2 - coeff0 hpq A ^ 2) - (aMinus30 hpq A ^ 2 - coeff123 hpq A ^ 2)

/-- Corrected second (`y`) argument of the double-angle arctangent in Eq. `(log30GenericArctan)`:
`(a₊ + a₀)(a₋ - a₁₂₃) - (a₊ - a₀)(a₋ + a₁₂₃) = Im(w₊ conj(w₋))`. -/
noncomputable def log30ArctanY (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (aPlus30 hpq A + coeff0 hpq A) * (aMinus30 hpq A - coeff123 hpq A) -
    (aPlus30 hpq A - coeff0 hpq A) * (aMinus30 hpq A + coeff123 hpq A)

/-- Arctangent vector-bivector component `A_{1,2_arctan}` in Eq. `(log30GenericArctan)`. -/
noncomputable def log30GenericArctan (A : CliffordAlgebra (realCliffordForm p q)) (c1 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  ((1 / 2 : ℝ) * Real.arctan2 (log30ArctanY hpq A) (log30ArctanX hpq A) +
      2 * Real.pi * (c1 : ℝ)) • (volI hpq * unitVbv30 hpq A)

/-- First (`x`) argument of the bisector arctangent in Eq. `(log30GenericI)`. -/
noncomputable def log30BisectorX (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (aPlus30 hpq A + coeff0 hpq A) * kMinus30 hpq A -
    (aPlus30 hpq A - coeff0 hpq A) * kPlus30 hpq A

/-- Second (`y`) argument of the bisector arctangent in Eq. `(log30GenericI)`. -/
noncomputable def log30BisectorY (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (aMinus30 hpq A + coeff123 hpq A) * kMinus30 hpq A -
    (aMinus30 hpq A - coeff123 hpq A) * kPlus30 hpq A

/-- Pseudoscalar component `A_I` in Eq. `(log30GenericI)`. -/
noncomputable def log30GenericI (A : CliffordAlgebra (realCliffordForm p q)) (c2 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  (Real.arctan2 (log30BisectorY hpq A) (log30BisectorX hpq A) +
      2 * Real.pi * (c2 : ℝ)) • volI hpq

/-- Generic multivector logarithm in `Cl(3, 0)` and `Cl(1, 2)` (Theorem 4.1). -/
noncomputable def log30Generic (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  log30GenericS hpq A + log30GenericLog hpq A +
    log30GenericArctan hpq A c1 + log30GenericI hpq A c2

theorem log30GenericS_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30GenericS hpq A =
      ((1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) + Real.log (kMinus30 hpq A))) •
        (1 : CliffordAlgebra (realCliffordForm p q)) := (rfl)

theorem log30GenericLog_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30GenericLog hpq A =
      ((1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) - Real.log (kMinus30 hpq A))) •
        unitVbv30 hpq A := (rfl)

theorem log30ArctanX_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30ArctanX hpq A =
      -(aPlus30 hpq A ^ 2 - coeff0 hpq A ^ 2) - (aMinus30 hpq A ^ 2 - coeff123 hpq A ^ 2) := (rfl)

theorem log30ArctanY_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30ArctanY hpq A =
      (aPlus30 hpq A + coeff0 hpq A) * (aMinus30 hpq A - coeff123 hpq A) -
        (aPlus30 hpq A - coeff0 hpq A) * (aMinus30 hpq A + coeff123 hpq A) := (rfl)

theorem log30GenericArctan_def (A : CliffordAlgebra (realCliffordForm p q)) (c1 : ℤ) :
    log30GenericArctan hpq A c1 =
      ((1 / 2 : ℝ) * Real.arctan2 (log30ArctanY hpq A) (log30ArctanX hpq A) +
          2 * Real.pi * (c1 : ℝ)) • (volI hpq * unitVbv30 hpq A) := (rfl)

theorem log30BisectorX_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30BisectorX hpq A =
      (aPlus30 hpq A + coeff0 hpq A) * kMinus30 hpq A -
        (aPlus30 hpq A - coeff0 hpq A) * kPlus30 hpq A := (rfl)

theorem log30BisectorY_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30BisectorY hpq A =
      (aMinus30 hpq A + coeff123 hpq A) * kMinus30 hpq A -
        (aMinus30 hpq A - coeff123 hpq A) * kPlus30 hpq A := (rfl)

theorem log30GenericI_def (A : CliffordAlgebra (realCliffordForm p q)) (c2 : ℤ) :
    log30GenericI hpq A c2 =
      (Real.arctan2 (log30BisectorY hpq A) (log30BisectorX hpq A) +
          2 * Real.pi * (c2 : ℝ)) • volI hpq := (rfl)

theorem log30Generic_def (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    log30Generic hpq A c1 c2 =
      log30GenericS hpq A + log30GenericLog hpq A +
        log30GenericArctan hpq A c1 + log30GenericI hpq A c2 := (rfl)

/-- Full scalar component `A₀` including special cases (Eq. `log30AllS`). -/
noncomputable def log30FullS (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then log30GenericS hpq A
  else if coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0 then
    ((1 / 2 : ℝ) * Real.log (coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2)) •
      (1 : CliffordAlgebra (realCliffordForm p q))
  else 0

/-- Full logarithmic vector-bivector component `A_{1,2_log}` (Eq. `log30AllLog`). -/
noncomputable def log30FullLog (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then log30GenericLog hpq A else 0

/-- Full arctangent vector-bivector component `A_{1,2_arctan}` (Eq. `log30AllArctan`). -/
noncomputable def log30FullArctan (A Uhat : CliffordAlgebra (realCliffordForm p q)) (c1 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then
    if kMinus30 hpq A * kPlus30 hpq A ≠ 0 then log30GenericArctan hpq A c1
    else (Real.pi * (1 / 2 + 2 * (c1 : ℝ))) • (volI hpq * unitVbv30 hpq A)
  else if coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0 then
    ((coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2)⁻¹ •
      (coeff0 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) -
        coeff123 hpq A • volI hpq)) * vbvPart hpq A +
      @ite _ (vbvPart hpq A = 0) (Classical.propDecidable _)
        ((2 * Real.pi * (c1 : ℝ)) • Uhat) 0
  else 0

/-- Full pseudoscalar component `A_I` (Eq. `log30AllI`, fixing `arctan(a₋, -a₊)`). -/
noncomputable def log30FullI (A : CliffordAlgebra (realCliffordForm p q)) (c2 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then
    if log30BisectorX hpq A ≠ 0 ∨ log30BisectorY hpq A ≠ 0 then log30GenericI hpq A c2
    else (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) +
        2 * Real.pi * (c2 : ℝ)) • volI hpq
  else if coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0 then
    (Real.arctan2 (coeff123 hpq A) (coeff0 hpq A) + 2 * Real.pi * (c2 : ℝ)) • volI hpq
  else 0

/-- Complete multivector logarithm in `Cl(3, 0)` and `Cl(1, 2)`. -/
noncomputable def log30Full (A Uhat : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  log30FullS hpq A + log30FullLog hpq A +
    log30FullArctan hpq A Uhat c1 + log30FullI hpq A c2

theorem log30FullS_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30FullS hpq A =
      if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then log30GenericS hpq A
      else if coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0 then
        ((1 / 2 : ℝ) * Real.log (coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2)) •
          (1 : CliffordAlgebra (realCliffordForm p q))
      else 0 := (rfl)

theorem log30FullLog_def (A : CliffordAlgebra (realCliffordForm p q)) :
    log30FullLog hpq A =
      if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then log30GenericLog hpq A else 0 := (rfl)

theorem log30FullArctan_def (A Uhat : CliffordAlgebra (realCliffordForm p q)) (c1 : ℤ) :
    log30FullArctan hpq A Uhat c1 =
      if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then
        if kMinus30 hpq A * kPlus30 hpq A ≠ 0 then log30GenericArctan hpq A c1
        else (Real.pi * (1 / 2 + 2 * (c1 : ℝ))) • (volI hpq * unitVbv30 hpq A)
      else if coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0 then
        ((coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2)⁻¹ •
          (coeff0 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) -
            coeff123 hpq A • volI hpq)) * vbvPart hpq A +
          @ite _ (vbvPart hpq A = 0) (Classical.propDecidable _)
            ((2 * Real.pi * (c1 : ℝ)) • Uhat) 0
      else 0 := (rfl)

theorem log30FullI_def (A : CliffordAlgebra (realCliffordForm p q)) (c2 : ℤ) :
    log30FullI hpq A c2 =
      if aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0 then
        if log30BisectorX hpq A ≠ 0 ∨ log30BisectorY hpq A ≠ 0 then log30GenericI hpq A c2
        else (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) +
            2 * Real.pi * (c2 : ℝ)) • volI hpq
      else if coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0 then
        (Real.arctan2 (coeff123 hpq A) (coeff0 hpq A) + 2 * Real.pi * (c2 : ℝ)) • volI hpq
      else 0 := (rfl)

theorem log30Full_def (A Uhat : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    log30Full hpq A Uhat c1 c2 =
      log30FullS hpq A + log30FullLog hpq A +
        log30FullArctan hpq A Uhat c1 + log30FullI hpq A c2 := (rfl)

/-- Regularized logarithm `log30Reg hpq A c1 c2 x` replacing a vanishing `k₊` or `k₋` by `x > 0`
when `a₊² + a₋² ≠ 0` and `k₊ k₋ = 0`. -/
noncomputable def log30Reg (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) (x : ℝ) :
    CliffordAlgebra (realCliffordForm p q) :=
  let kp := if kPlusSq30 hpq A = 0 then x else kPlus30 hpq A
  let km := if kMinusSq30 hpq A = 0 then x else kMinus30 hpq A
  ((1 / 2 : ℝ) * (Real.log kp + Real.log km)) •
      (1 : CliffordAlgebra (realCliffordForm p q)) +
    ((1 / 2 : ℝ) * (Real.log kp - Real.log km)) • unitVbv30 hpq A +
    (Real.pi * (1 / 2 + 2 * (c1 : ℝ))) • (volI hpq * unitVbv30 hpq A) +
    (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) + 2 * Real.pi * (c2 : ℝ)) • volI hpq

theorem log30Reg_def (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) (x : ℝ) :
    log30Reg hpq A c1 c2 x =
      let kp := if kPlusSq30 hpq A = 0 then x else kPlus30 hpq A
      let km := if kMinusSq30 hpq A = 0 then x else kMinus30 hpq A
      ((1 / 2 : ℝ) * (Real.log kp + Real.log km)) •
          (1 : CliffordAlgebra (realCliffordForm p q)) +
        ((1 / 2 : ℝ) * (Real.log kp - Real.log km)) • unitVbv30 hpq A +
        (Real.pi * (1 / 2 + 2 * (c1 : ℝ))) • (volI hpq * unitVbv30 hpq A) +
        (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) + 2 * Real.pi * (c2 : ℝ)) •
          volI hpq := (rfl)

/-- Free periodic multivector `F` in Eq. `(periodicityCL30CL12)` (`Section 4.3`). -/
noncomputable def freeMVCl30 (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm p q) :=
  ((2 * Real.pi * (c1 : ℝ)) / (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)) •
      (aMinus30 hpq A • vbvPart hpq A + aPlus30 hpq A • (vbvPart hpq A * volI hpq)) +
    (2 * Real.pi * (c2 : ℝ)) • volI hpq

theorem freeMVCl30_def (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    freeMVCl30 hpq A c1 c2 =
      ((2 * Real.pi * (c1 : ℝ)) / (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)) •
          (aMinus30 hpq A • vbvPart hpq A + aPlus30 hpq A • (vbvPart hpq A * volI hpq)) +
        (2 * Real.pi * (c2 : ℝ)) • volI hpq := (rfl)

end Log30Definitions

/-! ### Main Theorems (`theoremCl30`, Range Characterization, Limits, and Periodicity) -/

section MainTheorems

variable {p q : ℕ} (hpq : p + q = 3)

private lemma kPlusSq30_nonneg (A : CliffordAlgebra (realCliffordForm p q)) :
    0 ≤ kPlusSq30 hpq A := by rw [kPlusSq30_def]; positivity

private lemma kMinusSq30_nonneg (A : CliffordAlgebra (realCliffordForm p q)) :
    0 ≤ kMinusSq30 hpq A := by rw [kMinusSq30_def]; positivity

private lemma kPlus30_pos {A : CliffordAlgebra (realCliffordForm p q)}
    (h : kPlusSq30 hpq A ≠ 0) : 0 < kPlus30 hpq A :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (kPlusSq30_nonneg hpq A) h.symm)

private lemma kMinus30_pos {A : CliffordAlgebra (realCliffordForm p q)}
    (h : kMinusSq30 hpq A ≠ 0) : 0 < kMinus30 hpq A :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (kMinusSq30_nonneg hpq A) h.symm)

private lemma norm_wPlus (A : CliffordAlgebra (realCliffordForm p q)) :
    ‖((aPlus30 hpq A + coeff0 hpq A : ℝ) : ℂ) +
        ((aMinus30 hpq A + coeff123 hpq A : ℝ) : ℂ) * Complex.I‖ = kPlus30 hpq A := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I, ← kPlusSq30_def, kPlus30_def]

private lemma norm_wMinus (A : CliffordAlgebra (realCliffordForm p q)) :
    ‖((coeff0 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
        ((coeff123 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I‖ = kMinus30 hpq A := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I, kMinus30_def, kMinusSq30_def]
  congr 1; ring

private lemma complex_exp_add_two_pi_int (θ : ℝ) (c : ℤ) :
    Complex.exp (((θ + 2 * Real.pi * (c : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  have h1 : (((θ + 2 * Real.pi * (c : ℝ) : ℝ) : ℂ) * Complex.I) =
      (θ : ℂ) * Complex.I + (c : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_mul_I_conj (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]
  simp

private lemma wPlus_mul_star_wMinus (A : CliffordAlgebra (realCliffordForm p q)) :
    (((aPlus30 hpq A + coeff0 hpq A : ℝ) : ℂ) +
        ((aMinus30 hpq A + coeff123 hpq A : ℝ) : ℂ) * Complex.I) *
      starRingEnd ℂ (((coeff0 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
        ((coeff123 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I) =
      (log30ArctanX hpq A : ℂ) + (log30ArctanY hpq A : ℂ) * Complex.I := by
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    log30ArctanX_def, log30ArctanY_def]
  apply Complex.ext <;> simp [pow_two] <;> ring

private lemma sin_two_pi_int (c : ℤ) : Real.sin (2 * Real.pi * (c : ℝ)) = 0 := by
  simpa [mul_comm (2 * Real.pi)] using Real.sin_add_int_mul_two_pi 0 c

private lemma cos_two_pi_int (c : ℤ) : Real.cos (2 * Real.pi * (c : ℝ)) = 1 := by
  simp [mul_comm (2 * Real.pi)]

/-- **Theorem 4.1 (Generic Case)** (`logarithm3D.tex:910-964`, corrected `log30ArctanY`). -/
theorem theoremCl30_generic
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0)
    (hkP : kPlusSq30 hpq A ≠ 0) (hkM : kMinusSq30 hpq A ≠ 0)
    (hbis : log30BisectorX hpq A ≠ 0 ∨ log30BisectorY hpq A ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (log30Generic hpq A c1 c2) = A := by
  let kP := kPlus30 hpq A
  let kM := kMinus30 hpq A
  have hkP_pos : 0 < kP := kPlus30_pos hpq hkP
  have hkM_pos : 0 < kM := kMinus30_pos hpq hkM
  let wP : ℂ := ((aPlus30 hpq A + coeff0 hpq A : ℝ) : ℂ) +
    ((aMinus30 hpq A + coeff123 hpq A : ℝ) : ℂ) * Complex.I
  let wM : ℂ := ((coeff0 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
    ((coeff123 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I
  have hnwP : ‖wP‖ = kP := norm_wPlus hpq A
  have hnwM : ‖wM‖ = kM := norm_wMinus hpq A
  let uP : ℂ := wP / (kP : ℂ)
  let uM : ℂ := wM / (kM : ℂ)
  have hnuP : ‖uP‖ = 1 := by
    rw [norm_div, hnwP, Complex.norm_of_nonneg hkP_pos.le, div_self hkP_pos.ne']
  have hnuM : ‖uM‖ = 1 := by
    rw [norm_div, hnwM, Complex.norm_of_nonneg hkM_pos.le, div_self hkM_pos.ne']
  have hstar_uP : uP * starRingEnd ℂ uP = 1 := by
    rw [Complex.mul_conj', hnuP]; simp
  have hstar_uM : starRingEnd ℂ uM * uM = 1 := by
    rw [mul_comm, Complex.mul_conj', hnuM]; simp
  let z1 : ℂ := wP * starRingEnd ℂ wM
  have hz1_eq : z1 = (log30ArctanX hpq A : ℂ) + (log30ArctanY hpq A : ℂ) * Complex.I :=
    wPlus_mul_star_wMinus hpq A
  let z2 : ℂ := (log30BisectorX hpq A : ℂ) + (log30BisectorY hpq A : ℂ) * Complex.I
  have hz2_eq : z2 = ((kP * kM : ℝ) : ℂ) * (uP + uM) := by
    simp only [z2, log30BisectorX_def, log30BisectorY_def, uP, uM, wP, wM, kP, kM]
    have hkPc : (kPlus30 hpq A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkP_pos.ne'
    have hkMc : (kMinus30 hpq A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkM_pos.ne'
    field_simp [hkPc, hkMc]; push_cast; ring
  have hz2_ne : z2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [z2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, mul_one, zero_add, Complex.zero_im] at hre him
    exact hbis.elim (fun hx ↦ hx hre) (fun hy ↦ hy him)
  have huPM_ne : uP + uM ≠ 0 := fun h ↦ hz2_ne (by rw [hz2_eq, h, mul_zero])
  have harg_z1_eq : Complex.arg z1 = Complex.arg (uP * starRingEnd ℂ uM) := by
    have hz1_scaled : z1 = ((kP * kM : ℝ) : ℂ) * (uP * starRingEnd ℂ uM) := by
      simp only [z1, uP, uM, map_div₀, Complex.conj_ofReal]
      have hkPc : (kP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkP_pos.ne'
      have hkMc : (kM : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkM_pos.ne'
      field_simp [hkPc, hkMc]; push_cast; ring
    rw [hz1_scaled, Complex.arg_real_mul _ (mul_pos hkP_pos hkM_pos)]
  have hu_mul_ne_neg_one : uP * starRingEnd ℂ uM ≠ -1 := by
    intro h
    have hmul := congrArg (· * uM) h
    rw [mul_assoc, hstar_uM, mul_one, neg_one_mul] at hmul
    exact huPM_ne (by rw [hmul, neg_add_cancel])
  have hnorm_uu : ‖uP * starRingEnd ℂ uM‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hnuP, hnuM, mul_one]
  have harg_ne_pi : Complex.arg (uP * starRingEnd ℂ uM) ≠ Real.pi := by
    intro hpi
    have h1 := Complex.norm_mul_exp_arg_mul_I (uP * starRingEnd ℂ uM)
    rw [hnorm_uu, hpi, Complex.exp_pi_mul_I, Complex.ofReal_one, one_mul] at h1
    exact hu_mul_ne_neg_one h1.symm
  have harg_Ioo : Complex.arg (uP * starRingEnd ℂ uM) ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨(Complex.arg_mem_Ioc _).1, lt_of_le_of_ne (Complex.arg_mem_Ioc _).2 harg_ne_pi⟩
  let θ10 : ℝ := Complex.arg (uP * starRingEnd ℂ uM) / 2
  have hcos_pos : 0 < Real.cos θ10 := by
    have hlo : -Real.pi < Complex.arg (uP * starRingEnd ℂ uM) := harg_Ioo.1
    have hhi : Complex.arg (uP * starRingEnd ℂ uM) < Real.pi := harg_Ioo.2
    exact Real.cos_pos_of_mem_Ioo
      ⟨by change -(Real.pi / 2) < Complex.arg (uP * starRingEnd ℂ uM) / 2; linarith,
       by change Complex.arg (uP * starRingEnd ℂ uM) / 2 < Real.pi / 2; linarith⟩
  let e1 : ℂ := Complex.exp ((θ10 : ℂ) * Complex.I)
  have he1_sq : e1 * e1 = uP * starRingEnd ℂ uM := by
    dsimp [e1]
    rw [← Complex.exp_add, show (θ10 : ℂ) * Complex.I + (θ10 : ℂ) * Complex.I =
      (Complex.arg (uP * starRingEnd ℂ uM) : ℂ) * Complex.I by dsimp [θ10]; push_cast; ring]
    have h1 := Complex.norm_mul_exp_arg_mul_I (uP * starRingEnd ℂ uM)
    rwa [hnorm_uu, Complex.ofReal_one, one_mul] at h1
  let v : ℂ := uP * starRingEnd ℂ e1
  have hstar_mul_e1 : starRingEnd ℂ e1 * e1 = 1 := by
    dsimp [e1]; rw [exp_mul_I_conj, ← Complex.exp_add]; simp
  have hv_e1 : v * e1 = uP := by dsimp [v]; rw [mul_assoc, hstar_mul_e1, mul_one]
  have hv_star_e1 : v * starRingEnd ℂ e1 = uM := by
    calc (uP * starRingEnd ℂ e1) * starRingEnd ℂ e1
        = uP * starRingEnd ℂ (e1 * e1) := by rw [mul_assoc, map_mul]
      _ = uP * starRingEnd ℂ (uP * starRingEnd ℂ uM) := by rw [he1_sq]
      _ = (uP * starRingEnd ℂ uP) * uM := by rw [map_mul, Complex.conj_conj]; ring
      _ = uM := by rw [hstar_uP, one_mul]
  have hz2_v : z2 = ((kP * kM * (2 * Real.cos θ10) : ℝ) : ℂ) * v := by
    have hadd : e1 + starRingEnd ℂ e1 = ((2 * Real.cos θ10 : ℝ) : ℂ) := by
      dsimp [e1]
      rw [exp_mul_I_conj, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      apply Complex.ext <;> simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one, zero_add] <;> ring
    calc z2 = ((kP * kM : ℝ) : ℂ) * (v * e1 + v * starRingEnd ℂ e1) := by
          rw [hz2_eq, hv_e1, hv_star_e1]
      _ = ((kP * kM * (2 * Real.cos θ10) : ℝ) : ℂ) * v := by
          rw [← mul_add, hadd]; push_cast; ring
  have hnv : ‖v‖ = 1 := by
    dsimp [v, e1]
    rw [norm_mul, Complex.norm_conj, hnuP, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpos_scale : 0 < kP * kM * (2 * Real.cos θ10) := by positivity
  have hexp_θ2 : Complex.exp ((Real.arctan2 (log30BisectorY hpq A)
      (log30BisectorX hpq A) : ℂ) * Complex.I) = v := by
    rw [Real.arctan2_def]
    change Complex.exp ((Complex.arg z2 : ℂ) * Complex.I) = v
    rw [hz2_v, Complex.arg_real_mul _ hpos_scale]
    have h := Complex.norm_mul_exp_arg_mul_I v
    rwa [hnv, Complex.ofReal_one, one_mul] at h
  have hθ1_eq : (1 / 2 : ℝ) * Real.arctan2 (log30ArctanY hpq A) (log30ArctanX hpq A) = θ10 := by
    rw [Real.arctan2_def, ← hz1_eq, harg_z1_eq]; dsimp [θ10]; ring
  let r0 := (1 / 2 : ℝ) * (Real.log kP + Real.log kM)
  let r1 := (1 / 2 : ℝ) * (Real.log kP - Real.log kM)
  let θ1 := (1 / 2 : ℝ) * Real.arctan2 (log30ArctanY hpq A) (log30ArctanX hpq A) +
    2 * Real.pi * (c1 : ℝ)
  let θ2 := Real.arctan2 (log30BisectorY hpq A) (log30BisectorX hpq A) +
    2 * Real.pi * (c2 : ℝ)
  have hlog_eq : log30Generic hpq A c1 c2 =
      r0 • (1 : CliffordAlgebra (realCliffordForm p q)) +
        r1 • unitVbv30 hpq A + θ1 • (volI hpq * unitVbv30 hpq A) + θ2 • volI hpq := by
    rw [log30Generic_def, log30GenericS_def, log30GenericLog_def,
      log30GenericArctan_def, log30GenericI_def]
  rw [hlog_eq, exp_idemPlus30_split hpq hI ha r0 r1 θ1 θ2]
  have hrP : Real.exp (r0 + r1) = kP := by
    rw [show r0 + r1 = Real.log kP by dsimp [r0, r1]; ring, Real.exp_log hkP_pos]
  have hrM : Real.exp (r0 - r1) = kM := by
    rw [show r0 - r1 = Real.log kM by dsimp [r0, r1]; ring, Real.exp_log hkM_pos]
  have hexpP : Complex.exp (((θ2 + θ1 : ℝ) : ℂ) * Complex.I) = uP := by
    rw [show θ2 + θ1 = (Real.arctan2 (log30BisectorY hpq A) (log30BisectorX hpq A) + θ10) +
        2 * Real.pi * ((c2 + c1 : ℤ) : ℝ) by dsimp [θ2, θ1]; rw [hθ1_eq]; push_cast; ring,
      complex_exp_add_two_pi_int, Complex.ofReal_add, add_mul, Complex.exp_add, hexp_θ2]
    exact hv_e1
  have hexpM : Complex.exp (((θ2 - θ1 : ℝ) : ℂ) * Complex.I) = uM := by
    rw [show θ2 - θ1 = (Real.arctan2 (log30BisectorY hpq A) (log30BisectorX hpq A) + (-θ10)) +
        2 * Real.pi * ((c2 - c1 : ℤ) : ℝ) by dsimp [θ2, θ1]; rw [hθ1_eq]; push_cast; ring,
      complex_exp_add_two_pi_int, Complex.ofReal_add, add_mul, Complex.exp_add, hexp_θ2,
      ← exp_mul_I_conj]
    exact hv_star_e1
  have hwP_val : ((Real.exp (r0 + r1) : ℂ) *
      Complex.exp (((θ2 + θ1 : ℝ) : ℂ) * Complex.I)) = wP := by
    rw [hrP, hexpP]
    exact mul_div_cancel₀ wP (Complex.ofReal_ne_zero.mpr hkP_pos.ne')
  have hwM_val : ((Real.exp (r0 - r1) : ℂ) *
      Complex.exp (((θ2 - θ1 : ℝ) : ℂ) * Complex.I)) = wM := by
    rw [hrM, hexpM]
    exact mul_div_cancel₀ wM (Complex.ofReal_ne_zero.mpr hkM_pos.ne')
  rw [hwP_val, hwM_val]
  exact (mv_eq_idemPlus30_split hpq hI ha).symm

private lemma bisector_zero_formulas {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0)
    (hkP : kPlusSq30 hpq A ≠ 0) (hkM : kMinusSq30 hpq A ≠ 0)
    (hbx : log30BisectorX hpq A = 0) (hby : log30BisectorY hpq A = 0) :
    let r := Real.sqrt (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)
    ((aPlus30 hpq A + coeff0 hpq A : ℝ) : ℂ) +
        ((aMinus30 hpq A + coeff123 hpq A : ℝ) : ℂ) * Complex.I =
      ((kPlus30 hpq A / r : ℝ) : ℂ) *
        ((aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I) ∧
    ((coeff0 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
        ((coeff123 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I =
      -((kMinus30 hpq A / r : ℝ) : ℂ) *
        ((aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I) ∧
    log30ArctanX hpq A < 0 ∧ log30ArctanY hpq A = 0 := by
  intro r
  let kP := kPlus30 hpq A
  let kM := kMinus30 hpq A
  have hkP_pos : 0 < kP := kPlus30_pos hpq hkP
  have hkM_pos : 0 < kM := kMinus30_pos hpq hkM
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ha.symm)
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let z : ℂ := (aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I
  let c : ℂ := (coeff0 hpq A : ℂ) + (coeff123 hpq A : ℂ) * Complex.I
  let wP : ℂ := z + c
  let wM : ℂ := -z + c
  have hwP_eq : wP = ((aPlus30 hpq A + coeff0 hpq A : ℝ) : ℂ) +
      ((aMinus30 hpq A + coeff123 hpq A : ℝ) : ℂ) * Complex.I := by
    dsimp [wP, z, c]; push_cast; ring
  have hwM_eq : wM = ((coeff0 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
      ((coeff123 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I := by
    dsimp [wM, z, c]; push_cast; ring
  have hrel : (kM : ℂ) * wP + (kP : ℂ) * wM = 0 := by
    rw [hwP_eq, hwM_eq]
    rw [log30BisectorX_def] at hbx
    rw [log30BisectorY_def] at hby
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.I_re, mul_zero, add_zero, Complex.zero_re]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.I_im, mul_one, zero_add, Complex.zero_im]
      linarith
  have hkPM_pos : 0 < kM + kP := by positivity
  have hsum_wP : ((kM + kP : ℝ) : ℂ) * wP = ((2 * kP : ℝ) : ℂ) * z := by
    have h1 : ((kM + kP : ℝ) : ℂ) * wP =
        ((kM : ℂ) * wP + (kP : ℂ) * wM) + (kP : ℂ) * (wP - wM) := by push_cast; ring
    rw [h1, hrel, zero_add, show wP - wM = 2 * z by dsimp [wP, wM]; ring]; push_cast; ring
  have hsum_wM : ((kM + kP : ℝ) : ℂ) * wM = -((2 * kM : ℝ) : ℂ) * z := by
    have h1 : ((kM + kP : ℝ) : ℂ) * wM =
        ((kM : ℂ) * wP + (kP : ℂ) * wM) - (kM : ℂ) * (wP - wM) := by push_cast; ring
    rw [h1, hrel, zero_sub, show wP - wM = 2 * z by dsimp [wP, wM]; ring]; push_cast; ring
  have hnwP : ‖wP‖ = kP := by rw [hwP_eq]; exact norm_wPlus hpq A
  have hnz : ‖z‖ = r := by rw [Complex.norm_def, Complex.normSq_add_mul_I]
  have hnorm_eq := congrArg norm hsum_wP
  simp only [norm_mul, Complex.norm_of_nonneg hkPM_pos.le,
    Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * kP), hnwP, hnz] at hnorm_eq
  have hkPM_2r : kM + kP = 2 * r := by nlinarith
  have h2r : ((2 * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hwP_val : wP = ((kP / r : ℝ) : ℂ) * z := by
    rw [hkPM_2r] at hsum_wP
    have h := congrArg (((2 * r : ℝ) : ℂ)⁻¹ * ·) hsum_wP
    rw [← mul_assoc, inv_mul_cancel₀ h2r, one_mul] at h
    rw [h]; push_cast; field_simp [hr_c]
  have hwM_val : wM = -((kM / r : ℝ) : ℂ) * z := by
    rw [hkPM_2r] at hsum_wM
    have h := congrArg (((2 * r : ℝ) : ℂ)⁻¹ * ·) hsum_wM
    rw [← mul_assoc, inv_mul_cancel₀ h2r, one_mul] at h
    rw [h]; push_cast; field_simp [hr_c]
  have hprod_z1 : wP * starRingEnd ℂ wM = -((kP * kM : ℝ) : ℂ) := by
    rw [hwP_val, hwM_val, map_mul, map_neg, Complex.conj_ofReal]
    have hzz : z * starRingEnd ℂ z = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', hnz, Complex.ofReal_pow]
    calc (((kP / r : ℝ) : ℂ) * z) * (-((kM / r : ℝ) : ℂ) * starRingEnd ℂ z)
        = -(((kP / r : ℝ) : ℂ) * ((kM / r : ℝ) : ℂ)) * (z * starRingEnd ℂ z) := by ring
      _ = -((kP * kM : ℝ) : ℂ) := by rw [hzz]; push_cast; field_simp [hr_c]
  have harctan : (log30ArctanX hpq A : ℂ) + (log30ArctanY hpq A : ℂ) * Complex.I =
      -((kP * kM : ℝ) : ℂ) := by
    rw [← hprod_z1, hwP_eq, hwM_eq, wPlus_mul_star_wMinus]
  have hax : log30ArctanX hpq A = -(kP * kM) := by simpa using congrArg Complex.re harctan
  have hay : log30ArctanY hpq A = 0 := by simpa using congrArg Complex.im harctan
  refine ⟨?_, ?_, ?_, hay⟩
  · simpa [hwP_eq] using hwP_val
  · simpa [hwM_eq] using hwM_val
  · rw [hax]; exact neg_lt_zero.mpr (mul_pos hkP_pos hkM_pos)

private lemma exp_phase_antipolar {p q : ℕ} (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q))
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) :
    let r := Real.sqrt (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)
    let θ2 := Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A)
    Complex.exp (((θ2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        ((r⁻¹ : ℝ) : ℂ) * ((aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I) ∧
      Complex.exp (((θ2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        -((r⁻¹ : ℝ) : ℂ) * ((aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I) := by
  intro r θ2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ha.symm)
  have hr_eq : r = Real.sqrt (aMinus30 hpq A ^ 2 + (-aPlus30 hpq A) ^ 2) := by
    dsimp [r]; congr 1; ring
  have hcos : Real.cos θ2 = aMinus30 hpq A / r :=
    eq_div_of_mul_eq hr_pos.ne' (by
      rw [mul_comm, hr_eq]; exact Real.norm_mul_cos_arctan2 (-aPlus30 hpq A) (aMinus30 hpq A))
  have hsin : Real.sin θ2 = -aPlus30 hpq A / r :=
    eq_div_of_mul_eq hr_pos.ne' (by
      rw [mul_comm, hr_eq]; exact Real.norm_mul_sin_arctan2 (-aPlus30 hpq A) (aMinus30 hpq A))
  constructor
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos, hsin]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add] <;> ring
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos, hsin]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.neg_im, Complex.mul_im, mul_one, zero_add] <;> ring

/-- **Theorem 4.1 (Antipolar Special Case)** (`logarithm3D.tex:1026-1031`, corrected Eq.
`(log30AllI)` branch 1 `arctan(a₋, -a₊)`). -/
theorem theoremCl30_antipolar
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (Uhat : CliffordAlgebra (realCliffordForm p q))
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0)
    (hkP : kPlusSq30 hpq A ≠ 0) (hkM : kMinusSq30 hpq A ≠ 0)
    (hbx : log30BisectorX hpq A = 0) (hby : log30BisectorY hpq A = 0) (c1 c2 : ℤ) :
    NormedSpace.exp (log30Full hpq A Uhat c1 c2) = A := by
  let kP := kPlus30 hpq A
  let kM := kMinus30 hpq A
  have hkP_pos : 0 < kP := kPlus30_pos hpq hkP
  have hkM_pos : 0 < kM := kMinus30_pos hpq hkM
  have hkMP' : kMinus30 hpq A * kPlus30 hpq A ≠ 0 := mul_ne_zero hkM_pos.ne' hkP_pos.ne'
  obtain ⟨hwP, hwM, hax, hay⟩ := bisector_zero_formulas hpq ha hkP hkM hbx hby
  have harc2 : Real.arctan2 (log30ArctanY hpq A) (log30ArctanX hpq A) = Real.pi :=
    Real.arctan2_eq_pi_iff.mpr ⟨hax, hay⟩
  let r := Real.sqrt (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ha.symm)
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let r0 := (1 / 2 : ℝ) * (Real.log kP + Real.log kM)
  let r1 := (1 / 2 : ℝ) * (Real.log kP - Real.log kM)
  let θ1 := Real.pi / 2 + 2 * Real.pi * (c1 : ℝ)
  let θ2 := Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) + 2 * Real.pi * (c2 : ℝ)
  have hS : log30FullS hpq A = r0 • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    rw [log30FullS_def]; simp only [eq_true ha, ↓reduceIte]; rfl
  have hL : log30FullLog hpq A = r1 • unitVbv30 hpq A := by
    rw [log30FullLog_def]; simp only [eq_true ha, ↓reduceIte]; rfl
  have hA : log30FullArctan hpq A Uhat c1 = θ1 • (volI hpq * unitVbv30 hpq A) := by
    rw [log30FullArctan_def]
    simp only [eq_true ha, eq_true hkMP', ↓reduceIte, log30GenericArctan_def, harc2]
    congr 1; dsimp [θ1]; ring
  have hnot_bis : ¬(log30BisectorX hpq A ≠ 0 ∨ log30BisectorY hpq A ≠ 0) :=
    fun h ↦ h.elim (· hbx) (· hby)
  have hI_part : log30FullI hpq A c2 = θ2 • volI hpq := by
    rw [log30FullI_def]; simp only [eq_true ha, eq_false hnot_bis, ↓reduceIte]; rfl
  rw [log30Full_def, hS, hL, hA, hI_part, exp_idemPlus30_split hpq hI ha r0 r1 θ1 θ2]
  have hrP : Real.exp (r0 + r1) = kP := by
    rw [show r0 + r1 = Real.log kP by dsimp [r0, r1]; ring, Real.exp_log hkP_pos]
  have hrM : Real.exp (r0 - r1) = kM := by
    rw [show r0 - r1 = Real.log kM by dsimp [r0, r1]; ring, Real.exp_log hkM_pos]
  obtain ⟨hp1, hp2⟩ := exp_phase_antipolar hpq A ha
  have hexpP : Complex.exp (((θ2 + θ1 : ℝ) : ℂ) * Complex.I) =
      ((r⁻¹ : ℝ) : ℂ) * ((aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I) := by
    rw [show θ2 + θ1 = (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) + Real.pi / 2) +
        2 * Real.pi * ((c2 + c1 : ℤ) : ℝ) by dsimp [θ2, θ1]; push_cast; ring,
      complex_exp_add_two_pi_int]
    exact hp1
  have hexpM : Complex.exp (((θ2 - θ1 : ℝ) : ℂ) * Complex.I) =
      -((r⁻¹ : ℝ) : ℂ) * ((aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I) := by
    rw [show θ2 - θ1 = (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) - Real.pi / 2) +
        2 * Real.pi * ((c2 - c1 : ℤ) : ℝ) by dsimp [θ2, θ1]; push_cast; ring,
      complex_exp_add_two_pi_int]
    exact hp2
  have hwP_val : ((Real.exp (r0 + r1) : ℂ) *
      Complex.exp (((θ2 + θ1 : ℝ) : ℂ) * Complex.I)) =
      ((aPlus30 hpq A + coeff0 hpq A : ℝ) : ℂ) +
        ((aMinus30 hpq A + coeff123 hpq A : ℝ) : ℂ) * Complex.I := by
    rw [hrP, hexpP, hwP]
    dsimp only [kP, r]
    push_cast; field_simp [hr_c]
  have hwM_val : ((Real.exp (r0 - r1) : ℂ) *
      Complex.exp (((θ2 - θ1 : ℝ) : ℂ) * Complex.I)) =
      ((coeff0 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
        ((coeff123 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I := by
    rw [hrM, hexpM, hwM]
    dsimp only [kM, r]
    push_cast; field_simp [hr_c]
  rw [hwP_val, hwM_val]
  exact (mv_eq_idemPlus30_split hpq hI ha).symm

/-- **Theorem 4.1 (Nilpotent Vector-Bivector Case)** (`logarithm3D.tex:995-1043`). -/
theorem theoremCl30_nilp
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A Uhat : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 = 0)
    (h0 : coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0)
    (hU : Uhat * Uhat = -1) (c1 c2 : ℤ) :
    NormedSpace.exp (log30Full hpq A Uhat c1 c2) = A := by
  have haP : aPlus30 hpq A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aMinus30 hpq A)])
  have haM : aMinus30 hpq A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aPlus30 hpq A)])
  have hVsq : vbvPart hpq A * vbvPart hpq A = 0 := by
    rw [vbvPart_sq_eq_aPM_sq hpq hI A, haP, haM, zero_smul, zero_smul, add_zero, mul_zero]
  let r02 := coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2
  let r0 := Real.sqrt r02
  have hr02_pos : 0 < r02 := lt_of_le_of_ne (by positivity) h0.symm
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hr02_pos
  let z0 : CliffordAlgebra (realCliffordForm p q) :=
    ofComplex30 hpq ((coeff0 hpq A : ℂ) + (coeff123 hpq A : ℂ) * Complex.I)
  let invz0 : CliffordAlgebra (realCliffordForm p q) :=
    r02⁻¹ • (coeff0 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) -
      coeff123 hpq A • volI hpq)
  have hz0_inv : z0 * invz0 = 1 := by
    have hz0' : z0 = coeff0 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
        coeff123 hpq A • volI hpq := by simp [z0, ofComplex30_def]
    rw [hz0', mul_smul_comm]
    have hmul : (coeff0 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) +
          coeff123 hpq A • volI hpq) *
        (coeff0 hpq A • (1 : CliffordAlgebra (realCliffordForm p q)) -
          coeff123 hpq A • volI hpq) =
        r02 • (1 : CliffordAlgebra (realCliffordForm p q)) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        volI_sq_neg_one hpq hI, smul_neg, sq, r02]
      module
    rw [hmul, smul_smul, inv_mul_cancel₀ h0, one_smul]
  let Lc : CliffordAlgebra (realCliffordForm p q) :=
    ((1 / 2 : ℝ) * Real.log r02) • (1 : CliffordAlgebra (realCliffordForm p q)) +
      (Real.arctan2 (coeff123 hpq A) (coeff0 hpq A) + 2 * Real.pi * (c2 : ℝ)) • volI hpq
  have hexp_Lc : NormedSpace.exp Lc = z0 := by
    have hlogr : (1 / 2 : ℝ) * Real.log r02 = Real.log r0 := by
      dsimp [r0]; rw [Real.sqrt_eq_rpow, Real.log_rpow hr02_pos]
    have hLc' : Lc = ofComplex30 hpq ((Real.log r0 : ℂ) +
        ((Real.arctan2 (coeff123 hpq A) (coeff0 hpq A) +
          2 * Real.pi * (c2 : ℝ) : ℝ) : ℂ) * Complex.I) := by
      simp only [Lc, ofComplex30_def, hlogr, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one, zero_add]
    rw [hLc', exp_ofComplex30 hpq hI, Real.exp_log hr0_pos, complex_exp_add_two_pi_int]
    have hc_val : ((r0 : ℂ) * Complex.exp ((Real.arctan2 (coeff123 hpq A)
        (coeff0 hpq A) : ℂ) * Complex.I)) =
        (coeff0 hpq A : ℂ) + (coeff123 hpq A : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, zero_mul]
        exact Real.norm_mul_cos_arctan2 (coeff123 hpq A) (coeff0 hpq A)
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.I_im, mul_one, zero_add, add_zero, zero_mul]
        exact Real.norm_mul_sin_arctan2 (coeff123 hpq A) (coeff0 hpq A)
    rw [hc_val]
  have hLc_comm : ∀ x : CliffordAlgebra (realCliffordForm p q), Commute Lc x := fun x ↦
    ((Commute.one_left x).smul_left _).add_left ((commute_volI hpq x).smul_left _)
  have hnot_a : ¬(aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) := not_not.mpr ha
  have hS : log30FullS hpq A = ((1 / 2 : ℝ) * Real.log r02) •
      (1 : CliffordAlgebra (realCliffordForm p q)) := by
    rw [log30FullS_def]; simp only [eq_false hnot_a, eq_true h0, ↓reduceIte]; rfl
  have hL : log30FullLog hpq A = 0 := by
    rw [log30FullLog_def]; simp only [eq_false hnot_a, ↓reduceIte]
  have hI_part : log30FullI hpq A c2 =
      (Real.arctan2 (coeff123 hpq A) (coeff0 hpq A) + 2 * Real.pi * (c2 : ℝ)) • volI hpq := by
    rw [log30FullI_def]; simp only [eq_false hnot_a, eq_true h0, ↓reduceIte]
  have hfull : log30Full hpq A Uhat c1 c2 = Lc + log30FullArctan hpq A Uhat c1 := by
    rw [log30Full_def, hS, hL, hI_part, add_zero]; dsimp [Lc]; abel
  rw [hfull]
  by_cases hV : vbvPart hpq A = 0
  · have hA_part : log30FullArctan hpq A Uhat c1 = (2 * Real.pi * (c1 : ℝ)) • Uhat := by
      rw [log30FullArctan_def]
      simp only [eq_false hnot_a, eq_true h0, hV, ↓reduceIte, mul_zero, zero_add]
    rw [hA_part, NormedSpace.exp_add_of_commute (hLc_comm _), hexp_Lc,
      exp_smul_of_sq_eq_neg_one hU, cos_two_pi_int, sin_two_pi_int, one_smul, zero_smul,
      add_zero, mul_one]
    conv_rhs =>
      rw [grade_decomp hpq A, add_assoc (scalPart hpq A), ← vbvPart_apply hpq A, hV, add_zero]
    simp only [z0, ofComplex30_def, scalPart_apply, pseudoPart_apply,
      Algebra.algebraMap_eq_smul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
  · have hA_part : log30FullArctan hpq A Uhat c1 = invz0 * vbvPart hpq A := by
      rw [log30FullArctan_def]
      simp only [eq_false hnot_a, eq_true h0, eq_false hV, ↓reduceIte, add_zero]; rfl
    have hNsq : (invz0 * vbvPart hpq A) * (invz0 * vbvPart hpq A) = 0 := by
      have hcomm : Commute (vbvPart hpq A) invz0 :=
        (((Commute.one_right _).smul_right _).sub_right
          ((commute_volI hpq _).symm.smul_right _)).smul_right _
      calc (invz0 * vbvPart hpq A) * (invz0 * vbvPart hpq A)
          = (invz0 * invz0) * (vbvPart hpq A * vbvPart hpq A) := by
            rw [mul_assoc, ← mul_assoc (vbvPart hpq A), hcomm.eq]; noncomm_ring
        _ = 0 := by rw [hVsq, mul_zero]
    rw [hA_part, NormedSpace.exp_add_of_commute (hLc_comm _), hexp_Lc,
      exp_of_sq_eq_zero hNsq, mul_add, mul_one, ← mul_assoc, hz0_inv, one_mul]
    conv_rhs => rw [grade_decomp hpq A, add_assoc (scalPart hpq A), ← vbvPart_apply hpq A]
    simp only [z0, ofComplex30_def, scalPart_apply, pseudoPart_apply,
      Algebra.algebraMap_eq_smul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    abel

/-- Complete characterization of `Set.range NormedSpace.exp` in `Cl(3, 0)` and `Cl(1, 2)`:
`A` admits a logarithm if and only if `detCoeff hpq A ≠ 0` (equivalently `k₊² ≠ 0 ∧ k₋² ≠ 0`). -/
theorem cl30_12_mem_range_exp_iff
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    A ∈ Set.range NormedSpace.exp ↔ detCoeff hpq A ≠ 0 := by
  constructor
  · rintro ⟨L, rfl⟩
    exact detCoeff_exp_ne_zero hpq L
  · intro hdet
    rw [cl30_12_detCoeff_eq_factorized hpq hI] at hdet
    obtain ⟨hkM, hkP⟩ := mul_ne_zero_iff.mp hdet
    by_cases ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 = 0
    · have haP : aPlus30 hpq A = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aMinus30 hpq A)])
      have haM : aMinus30 hpq A = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aPlus30 hpq A)])
      have h0 : coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 ≠ 0 := by
        rw [kPlusSq30_def, haP, haM, zero_add, zero_add] at hkP
        exact hkP
      exact ⟨log30Full hpq A (e23 hpq) 0 0,
        theoremCl30_nilp hpq hI ha h0 (e23_sq_neg_one hpq hI) 0 0⟩
    · by_cases hbis : log30BisectorX hpq A ≠ 0 ∨ log30BisectorY hpq A ≠ 0
      · exact ⟨log30Generic hpq A 0 0,
          theoremCl30_generic hpq hI ha hkP hkM hbis 0 0⟩
      · obtain ⟨hbx, hby⟩ := not_or.mp hbis
        exact ⟨log30Full hpq A (e23 hpq) 0 0,
          theoremCl30_antipolar hpq hI (e23 hpq) ha hkP hkM
            (not_not.mp hbx) (not_not.mp hby) 0 0⟩

/-- Multivectors with `a₊² + a₋² = 0` and `a₀² + a₁₂₃² = 0` admit no finite logarithm. -/
theorem cl30_12_not_mem_range_exp_of_nilp_zero
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 = 0)
    (h0 : coeff0 hpq A ^ 2 + coeff123 hpq A ^ 2 = 0) :
    A ∉ Set.range NormedSpace.exp := by
  have haP : aPlus30 hpq A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aMinus30 hpq A)])
  have haM : aMinus30 hpq A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aPlus30 hpq A)])
  have ha0 : coeff0 hpq A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (coeff123 hpq A)])
  have ha123 : coeff123 hpq A = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (coeff0 hpq A)])
  have hdet : detCoeff hpq A = 0 := by
    rw [cl30_12_detCoeff_eq_factorized hpq hI, kMinusSq30_def, haP, haM, ha0, ha123]; simp
  rw [cl30_12_mem_range_exp_iff hpq hI]
  exact not_not.mpr hdet

/-- Under `cl30EquivMatComplex`, `A ∈ Cl(3, 0)` has a matrix log in `M₂(ℂ)` iff `A.det ≠ 0`. -/
theorem cl30_matComplex_mem_range_exp_iff (A : CliffordAlgebra (realCliffordForm 3 0)) :
    cl30EquivMatComplex A ∈
        Set.range (open scoped Matrix.Norms.Operator in NormedSpace.exp) ↔
      (cl30EquivMatComplex A).det ≠ 0 := by
  have h1 : cl30EquivMatComplex A ∈
      Set.range (open scoped Matrix.Norms.Operator in NormedSpace.exp) ↔
      A ∈ Set.range NormedSpace.exp := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨cl30EquivMatComplex.symm M, ?_⟩
      apply cl30EquivMatComplex.injective
      rw [← exp_cl30EquivMatComplex, cl30EquivMatComplex.apply_symm_apply, hM]
    · rintro ⟨L, rfl⟩
      exact ⟨cl30EquivMatComplex L, exp_cl30EquivMatComplex L⟩
  have h2 : (cl30EquivMatComplex A).det ≠ 0 ↔
      detCoeff (p := 3) (q := 0) (by decide) A ≠ 0 := by
    rw [cl30_detCoeff_eq_normSq_det, ne_eq, ne_eq, Complex.normSq_eq_zero]
  exact h1.trans ((cl30_12_mem_range_exp_iff (by decide) hI_30 A).trans h2.symm)

/-- Under `cl12EquivMatComplex`, `A ∈ Cl(1, 2)` has a matrix log in `M₂(ℂ)` iff `A.det ≠ 0`. -/
theorem cl12_matComplex_mem_range_exp_iff (A : CliffordAlgebra (realCliffordForm 1 2)) :
    cl12EquivMatComplex A ∈
        Set.range (open scoped Matrix.Norms.Operator in NormedSpace.exp) ↔
      (cl12EquivMatComplex A).det ≠ 0 := by
  have h1 : cl12EquivMatComplex A ∈
      Set.range (open scoped Matrix.Norms.Operator in NormedSpace.exp) ↔
      A ∈ Set.range NormedSpace.exp := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨cl12EquivMatComplex.symm M, ?_⟩
      apply cl12EquivMatComplex.injective
      rw [← exp_cl12EquivMatComplex, cl12EquivMatComplex.apply_symm_apply, hM]
    · rintro ⟨L, rfl⟩
      exact ⟨cl12EquivMatComplex L, exp_cl12EquivMatComplex L⟩
  have h2 : (cl12EquivMatComplex A).det ≠ 0 ↔
      detCoeff (p := 1) (q := 2) (by decide) A ≠ 0 := by
    rw [cl12_detCoeff_eq_normSq_det, ne_eq, ne_eq, Complex.normSq_eq_zero]
  exact h1.trans ((cl30_12_mem_range_exp_iff (by decide) hI_12 A).trans h2.symm)

private lemma tendsto_add_smul_right (A err : CliffordAlgebra (realCliffordForm p q)) :
    Tendsto (fun x : ℝ ↦ A + x • err) (𝓝[>] 0) (𝓝 A) := by
  have hlim : Tendsto (fun x : ℝ ↦ A + x • err) (𝓝[>] 0) (𝓝 (A + (0 : ℝ) • err)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using hlim

/-- **Regularized Limit for `k₊ k₋ = 0` (`Det(A) = 0`, `a₊² + a₋² ≠ 0`)**
(`logarithm3D.tex:1055-1057`): `exp (log30Reg hpq A c1 c2 x) → A` as `x → 0₊`. -/
theorem tendsto_log30Reg
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0)
    (hk0 : kPlusSq30 hpq A = 0 ∨ kMinusSq30 hpq A = 0) (c1 c2 : ℤ) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (log30Reg hpq A c1 c2 x)) (𝓝[>] 0) (𝓝 A) := by
  let r := Real.sqrt (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ha.symm)
  obtain ⟨hp1, hp2⟩ := exp_phase_antipolar hpq A ha
  let z : ℂ := (aPlus30 hpq A : ℂ) + (aMinus30 hpq A : ℂ) * Complex.I
  let θ1 := Real.pi * (1 / 2 + 2 * (c1 : ℝ))
  let θ2 := Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) + 2 * Real.pi * (c2 : ℝ)
  have hexpP : Complex.exp (((θ2 + θ1 : ℝ) : ℂ) * Complex.I) = ((r⁻¹ : ℝ) : ℂ) * z := by
    rw [show θ2 + θ1 = (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) + Real.pi / 2) +
        2 * Real.pi * ((c2 + c1 : ℤ) : ℝ) by dsimp [θ2, θ1]; push_cast; ring,
      complex_exp_add_two_pi_int]
    exact hp1
  have hexpM : Complex.exp (((θ2 - θ1 : ℝ) : ℂ) * Complex.I) = -((r⁻¹ : ℝ) : ℂ) * z := by
    rw [show θ2 - θ1 = (Real.arctan2 (-aPlus30 hpq A) (aMinus30 hpq A) - Real.pi / 2) +
        2 * Real.pi * ((c2 - c1 : ℤ) : ℝ) by dsimp [θ2, θ1]; push_cast; ring,
      complex_exp_add_two_pi_int]
    exact hp2
  rcases hk0 with hkP0 | hkM0
  · have ha0 : coeff0 hpq A = -aPlus30 hpq A := by
      rw [kPlusSq30_def] at hkP0
      linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aMinus30 hpq A + coeff123 hpq A)] :
        (aPlus30 hpq A + coeff0 hpq A) ^ 2 = 0)]
    have ha123 : coeff123 hpq A = -aMinus30 hpq A := by
      rw [kPlusSq30_def] at hkP0
      linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aPlus30 hpq A + coeff0 hpq A)] :
        (aMinus30 hpq A + coeff123 hpq A) ^ 2 = 0)]
    have hkM_eq : kMinusSq30 hpq A = 4 * (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2) := by
      rw [kMinusSq30_def, ha0, ha123]; ring
    have hkM_ne : kMinusSq30 hpq A ≠ 0 := by rw [hkM_eq]; positivity
    have hkM_pos : 0 < kMinus30 hpq A := kMinus30_pos hpq hkM_ne
    have hkM_val : kMinus30 hpq A = 2 * r := by
      rw [kMinus30_def, hkM_eq, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hA_split : A = idemMinus30 hpq A * ofComplex30 hpq ((-2 : ℂ) * z) := by
      have hs := mv_eq_idemPlus30_split hpq hI ha
      rw [ha0, ha123] at hs
      have hzero : ((aPlus30 hpq A + -aPlus30 hpq A : ℝ) : ℂ) +
          ((aMinus30 hpq A + -aMinus30 hpq A : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      have hm : ((-aPlus30 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
          ((-aMinus30 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I = (-2 : ℂ) * z := by
        dsimp [z]; push_cast; ring
      rwa [hzero, hm, ofComplex30_zero, mul_zero, zero_add] at hs
    let err := idemPlus30 hpq A * ofComplex30 hpq (((r⁻¹ : ℝ) : ℂ) * z)
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        NormedSpace.exp (log30Reg hpq A c1 c2 x) = A + x • err := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x := hx
      rw [log30Reg_def]; simp only [hkP0, hkM_ne, ↓reduceIte]
      rw [exp_idemPlus30_split hpq hI ha,
        show (1 / 2 : ℝ) * (Real.log x + Real.log (kMinus30 hpq A)) +
          (1 / 2 : ℝ) * (Real.log x - Real.log (kMinus30 hpq A)) = Real.log x by ring,
        show (1 / 2 : ℝ) * (Real.log x + Real.log (kMinus30 hpq A)) -
          (1 / 2 : ℝ) * (Real.log x - Real.log (kMinus30 hpq A)) =
          Real.log (kMinus30 hpq A) by ring,
        Real.exp_log hx_pos, Real.exp_log hkM_pos, hexpP, hexpM, hkM_val,
        show (((2 * r : ℝ) : ℂ) * (-((r⁻¹ : ℝ) : ℂ) * z)) = (-2 : ℂ) * z by
          push_cast; field_simp [hr_pos.ne'],
        ← hA_split, ofComplex30_smul, mul_smul_comm]
      exact add_comm _ A
    exact Tendsto.congr' (EventuallyEq.symm hev) (tendsto_add_smul_right A err)
  · have ha0 : coeff0 hpq A = aPlus30 hpq A := by
      rw [kMinusSq30_def] at hkM0
      linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aMinus30 hpq A - coeff123 hpq A)] :
        (aPlus30 hpq A - coeff0 hpq A) ^ 2 = 0)]
    have ha123 : coeff123 hpq A = aMinus30 hpq A := by
      rw [kMinusSq30_def] at hkM0
      linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aPlus30 hpq A - coeff0 hpq A)] :
        (aMinus30 hpq A - coeff123 hpq A) ^ 2 = 0)]
    have hkP_eq : kPlusSq30 hpq A = 4 * (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2) := by
      rw [kPlusSq30_def, ha0, ha123]; ring
    have hkP_ne : kPlusSq30 hpq A ≠ 0 := by rw [hkP_eq]; positivity
    have hkP_pos : 0 < kPlus30 hpq A := kPlus30_pos hpq hkP_ne
    have hkP_val : kPlus30 hpq A = 2 * r := by
      rw [kPlus30_def, hkP_eq, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hA_split : A = idemPlus30 hpq A * ofComplex30 hpq ((2 : ℂ) * z) := by
      have hs := mv_eq_idemPlus30_split hpq hI ha
      rw [ha0, ha123] at hs
      have hzero : ((aPlus30 hpq A - aPlus30 hpq A : ℝ) : ℂ) +
          ((aMinus30 hpq A - aMinus30 hpq A : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      have hp : ((aPlus30 hpq A + aPlus30 hpq A : ℝ) : ℂ) +
          ((aMinus30 hpq A + aMinus30 hpq A : ℝ) : ℂ) * Complex.I = (2 : ℂ) * z := by
        dsimp [z]; push_cast; ring
      rwa [hp, hzero, ofComplex30_zero, mul_zero, add_zero] at hs
    let err := idemMinus30 hpq A * ofComplex30 hpq (-((r⁻¹ : ℝ) : ℂ) * z)
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        NormedSpace.exp (log30Reg hpq A c1 c2 x) = A + x • err := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x := hx
      rw [log30Reg_def]; simp only [hkP_ne, hkM0, ↓reduceIte]
      rw [exp_idemPlus30_split hpq hI ha,
        show (1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) + Real.log x) +
          (1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) - Real.log x) =
          Real.log (kPlus30 hpq A) by ring,
        show (1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) + Real.log x) -
          (1 / 2 : ℝ) * (Real.log (kPlus30 hpq A) - Real.log x) = Real.log x by ring,
        Real.exp_log hx_pos, Real.exp_log hkP_pos, hexpP, hexpM, hkP_val,
        show (((2 * r : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * z)) = (2 : ℂ) * z by
          push_cast; field_simp [hr_pos.ne'],
        ← hA_split, ofComplex30_smul, mul_smul_comm]
    exact Tendsto.congr' (EventuallyEq.symm hev) (tendsto_add_smul_right A err)

private lemma volI_mul_unitVbv30_eq
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    volI hpq * unitVbv30 hpq A =
      (aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2)⁻¹ •
        (aMinus30 hpq A • vbvPart hpq A + aPlus30 hpq A • (vbvPart hpq A * volI hpq)) := by
  rw [unitVbv30_def, invZ30_def, smul_mul_assoc, mul_smul_comm]
  congr 1
  have hc1 := (commute_volI hpq (vbvPart hpq A)).eq
  calc volI hpq * ((aPlus30 hpq A • 1 - aMinus30 hpq A • volI hpq) * vbvPart hpq A)
      = (aPlus30 hpq A • (volI hpq * 1) -
          aMinus30 hpq A • (volI hpq * volI hpq)) * vbvPart hpq A := by
        simp only [mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    _ = (aPlus30 hpq A • volI hpq + aMinus30 hpq A • 1) * vbvPart hpq A := by
        rw [mul_one, volI_sq_neg_one hpq hI, smul_neg, sub_neg_eq_add]
    _ = aMinus30 hpq A • vbvPart hpq A + aPlus30 hpq A • (vbvPart hpq A * volI hpq) := by
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hc1]; abel

private lemma freeMVCl30_eq_unitVbv_form
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    freeMVCl30 hpq A c1 c2 =
      (2 * Real.pi * (c1 : ℝ)) • (volI hpq * unitVbv30 hpq A) +
        (2 * Real.pi * (c2 : ℝ)) • volI hpq := by
  rw [freeMVCl30_def, volI_mul_unitVbv30_eq hpq hI A, smul_smul, div_eq_mul_inv]

/-- Relation `log30Generic hpq A c1 c2 = log30Generic hpq A 0 0 + freeMVCl30 hpq A c1 c2`. -/
theorem freeMVCl30_eq_log30Generic_sub
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    log30Generic hpq A c1 c2 = log30Generic hpq A 0 0 + freeMVCl30 hpq A c1 c2 := by
  rw [freeMVCl30_eq_unitVbv_form hpq hI A c1 c2, log30Generic_def, log30Generic_def,
    log30GenericArctan_def, log30GenericArctan_def, log30GenericI_def, log30GenericI_def]
  simp only [Int.cast_zero, mul_zero, add_zero, add_smul]
  abel

/-- Every free periodic multivector satisfies `exp (freeMVCl30 hpq A c1 c2) = 1` when
`a₊² + a₋² ≠ 0` (`Section 4.3`). -/
theorem exp_freeMVCl30
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {A : CliffordAlgebra (realCliffordForm p q)}
    (ha : aPlus30 hpq A ^ 2 + aMinus30 hpq A ^ 2 ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (freeMVCl30 hpq A c1 c2) = 1 := by
  have huI_sq : (volI hpq * unitVbv30 hpq A) * (volI hpq * unitVbv30 hpq A) = -1 := by
    have hcu : Commute (volI hpq) (unitVbv30 hpq A) := commute_volI hpq _
    calc (volI hpq * unitVbv30 hpq A) * (volI hpq * unitVbv30 hpq A)
        = (volI hpq * volI hpq) * (unitVbv30 hpq A * unitVbv30 hpq A) := by
          rw [mul_assoc, ← mul_assoc (unitVbv30 hpq A), ← hcu.eq, mul_assoc, ← mul_assoc]
      _ = -1 := by rw [volI_sq_neg_one hpq hI, unitVbv30_mul_self hpq hI ha, neg_one_mul]
  have hcomm : Commute ((2 * Real.pi * (c1 : ℝ)) • (volI hpq * unitVbv30 hpq A))
      ((2 * Real.pi * (c2 : ℝ)) • volI hpq) :=
    ((commute_volI hpq _).symm.smul_left _).smul_right _
  rw [freeMVCl30_eq_unitVbv_form hpq hI A c1 c2, NormedSpace.exp_add_of_commute hcomm,
    exp_smul_of_sq_eq_neg_one huI_sq, exp_smul_of_sq_eq_neg_one (volI_sq_neg_one hpq hI)]
  simp [cos_two_pi_int, sin_two_pi_int]

/-- `log30Generic hpq A 0 0` commutes with `freeMVCl30 hpq A c1 c2`. -/
theorem commute_log30Generic_freeMVCl30
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) (c1 c2 : ℤ) :
    Commute (log30Generic hpq A 0 0) (freeMVCl30 hpq A c1 c2) := by
  have hcu1 : Commute (unitVbv30 hpq A) (volI hpq * unitVbv30 hpq A) :=
    (commute_volI hpq _).symm.mul_right (Commute.refl _)
  have hcu2 : Commute (unitVbv30 hpq A) (volI hpq) := (commute_volI hpq _).symm
  have hcI1 : Commute (volI hpq) (volI hpq * unitVbv30 hpq A) :=
    (Commute.refl (volI hpq)).mul_right (commute_volI hpq _)
  have hcuI : Commute (volI hpq * unitVbv30 hpq A) (volI hpq) := by
    rw [Commute, SemiconjBy, mul_assoc, (commute_volI hpq (unitVbv30 hpq A)).eq, ← mul_assoc]
  rw [freeMVCl30_eq_unitVbv_form hpq hI A c1 c2, log30Generic_def, log30GenericS_def,
    log30GenericLog_def, log30GenericArctan_def, log30GenericI_def]
  exact (((((Commute.one_left _).smul_left _).add_left
    (((hcu1.smul_right _).add_right (hcu2.smul_right _)).smul_left _)).add_left
      ((((Commute.refl _).smul_right _).add_right (hcuI.smul_right _)).smul_left _)).add_left
        (((hcI1.smul_right _).add_right ((Commute.refl _).smul_right _)).smul_left _))

/-! ### Explicit Instantiations for `Cl(3, 0)` and `Cl(1, 2)` -/

/-- Exact exponential range characterization instantiated in `Cl(3, 0)`. -/
theorem cl30_mem_range_exp_iff (A : CliffordAlgebra (realCliffordForm 3 0)) :
    A ∈ Set.range NormedSpace.exp ↔
      detCoeff (p := 3) (q := 0) (by decide) A ≠ 0 :=
  cl30_12_mem_range_exp_iff (by decide) hI_30 A

/-- Exact exponential range characterization instantiated in `Cl(1, 2)`. -/
theorem cl12_mem_range_exp_iff (A : CliffordAlgebra (realCliffordForm 1 2)) :
    A ∈ Set.range NormedSpace.exp ↔
      detCoeff (p := 1) (q := 2) (by decide) A ≠ 0 :=
  cl30_12_mem_range_exp_iff (by decide) hI_12 A

/-- Paper example (`logarithm3D.tex:1791-1792`): `e₁ + e₁₂` and `e₁ - e₁₂` in `Cl(3, 0)` have
vanishing `a₊² + a₋²` and `a₀² + a₁₂₃²`, hence admit no logarithm. -/
theorem e1_add_e12_not_mem_range_exp_cl30 :
    let hpq30 : (3 : ℕ) + 0 = 3 := by decide
    e1 hpq30 + e12 hpq30 ∉ Set.range NormedSpace.exp ∧
      e1 hpq30 - e12 hpq30 ∉ Set.range NormedSpace.exp := by
  intro hpq30
  have hws : ∀ k : Fin 3, sigWeight 3 0 hpq30 k = 1 :=
    fun k ↦ sigWeight_of_lt hpq30 (by omega)
  have hcalc : ∀ s : ℝ, s = 1 ∨ s = -1 →
      let B := ofCoeffs hpq30 0 1 0 0 s 0 0 0
      aPlus30 hpq30 B ^ 2 + aMinus30 hpq30 B ^ 2 = 0 ∧
        coeff0 hpq30 B ^ 2 + coeff123 hpq30 B ^ 2 = 0 := by
    intro s hs B
    have hd : dotPart hpq30 B = 0 := by
      dsimp [B]; rw [dotPart_eq]
      simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
        coeff13_ofCoeffs, coeff23_ofCoeffs, hws]
      rcases hs with rfl | rfl <;> norm_num
    have hw : wedgeScalar hpq30 B = 0 := by
      dsimp [B]; rw [wedgeScalar_def]
      simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
        coeff13_ofCoeffs, coeff23_ofCoeffs]; ring
    have haP : aPlus30 hpq30 B = 0 := by simp [aPlus30_def, hd, hw]
    have haM : aMinus30 hpq30 B = 0 := by simp [aMinus30_def, hd, hw]
    refine ⟨by rw [haP, haM]; norm_num, ?_⟩
    dsimp [B]; rw [coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have h1 : e1 hpq30 + e12 hpq30 = ofCoeffs hpq30 0 1 0 0 1 0 0 0 := by simp [ofCoeffs_def]
  have h2 : e1 hpq30 - e12 hpq30 = ofCoeffs hpq30 0 1 0 0 (-1) 0 0 0 := by
    simp [ofCoeffs_def, sub_eq_add_neg]
  obtain ⟨ha1, h01⟩ := hcalc 1 (Or.inl rfl)
  obtain ⟨ha2, h02⟩ := hcalc (-1) (Or.inr rfl)
  rw [← h1] at ha1 h01; rw [← h2] at ha2 h02
  exact ⟨cl30_12_not_mem_range_exp_of_nilp_zero hpq30 hI_30 ha1 h01,
    cl30_12_not_mem_range_exp_of_nilp_zero hpq30 hI_30 ha2 h02⟩

/-- Free multivector periodicity instantiated in `Cl(1, 2)` via uniform signature handling. -/
theorem exp_freeMVCl30_cl12
    {A : CliffordAlgebra (realCliffordForm 1 2)}
    (ha : aPlus30 (by decide) A ^ 2 + aMinus30 (by decide) A ^ 2 ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (freeMVCl30 (by decide) A c1 c2) = 1 :=
  exp_freeMVCl30 (by decide) hI_12 ha c1 c2

end MainTheorems

end Papers.arxiv_2305_09469

end
