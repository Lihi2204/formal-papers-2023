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
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# `Cl(2, 1)` Multivector Logarithm, Idempotent Block Split, and Regularized Limits

Formalizes the constructive part of Section 5 (`sec:Cl21`, `theorem3`) of `arXiv:2305.09469`:
* Central orthogonal idempotents `pPlus21`, `pMinus21`, nilpotent collapse predicates `D_plus21`,
  `D_minus21` (and the paper's coupled `D_paper21`), block square identities, and parameterized
  unit bivectors `unitBiv21`.
* Exact `artanh`/`log` identity on `a_±^(2) < 0 ∧ s > 0 ∧ f_± > 0`, repaired piecewise logarithm
  `log21Full` (`log21_A0Plus`, `log21_A0Minus`, `log21_A12Plus`, `log21_A12Minus`), and the
  exponential inverse theorem `theorem51_exp_eq`.
* Regularized family `log21Reg` and limit theorem `theorem51_tendsto_zero` on `𝓝[>] 0` for
  boundary nilpotent blocks (`a_±^(2) = 0 ∧ a₀ ± a₁₂₃ = 0 ∧ D_±`).
* Square-root bridge identity for `bS21`, `bI21`, and `detCoeff`.

## Main declarations

* `pPlus21`, `pMinus21`, `D_plus21`, `D_minus21`, `D_paper21`, `unitBiv21`: `Cl(2, 1)` idempotent
  split, block nilpotency conditions, and unit bivectors.
* `cl21BlockExists`, `cl21Exists`, `cl21BlockRegExists`, `cl21RegExists`: exact existence and
  regularized existence predicates.
* `log21_A0Plus`, `log21_A0Minus`, `log21_A12Plus`, `log21_A12Minus`, `log21Full`: repaired
  piecewise logarithm in `Cl(2, 1)`.
* `theorem51_exp_eq`, `theorem51_tendsto_zero`: exact inversion and regularized `0₊` limit.
* `bS21`, `bI21`, `bS21_sub_sqrt_detCoeff`: square-root bridge identities.

## Source correspondence

Corresponds to Section 5 (`sec:Cl21`, `theorem3`, `LogCl21Full`, `apliusminuscl21`,
`B0ForCl21FullFnonzero`, `B12ForCl21FullFnonzero`) of A. Acus and A. Dargys, `arXiv:2305.09469`.

## Formalization Notes

* Eq. `(LogCl21Full)` (`logarithm3D.tex:1236`): states `f_± ≥ 0` instead of `f_± > 0`; no finite
  logarithm exists when `f_± = 0`.
* Eqs. `(B0ForCl21FullFnonzero)`/`(B12ForCl21FullFnonzero)` (`logarithm3D.tex:1251-1255`,
  `1269-1273`, `1280-1284`): applies `D_paper21` (`D_minus21 ∨ D_plus21`) uniformly to both
  blocks instead of `D_plus21` on `+` and `D_minus21` on `-`, and groups `a₀ ± a₁₂₃ = 0` into
  the finite `log(-s)` branch rather than a `log(0₊)` limit; also omits `a_±^(2) < 0 ∧ s = 0`
  from the excluded set (`1252, 1270`).
* Eqs. `(1263)/(1267)` (`logarithm3D.tex:1263, 1267`): tests `-a_±^(2) ≠ a₀ ± a₁₂₃` instead of
  `f_± > 0` (`artanh` and `half log` coincide whenever `a_±^(2) < 0 ∧ s > 0 ∧ f_± > 0`).
* Remark (`logarithm3D.tex:1336`): `|a_±^(2)| ≤ (a₀ ± a₁₂₃)²` fails when `a_±^(2) > 0`; `f_± ≥ 0`
  yields `-a_±^(2) ≤ (a₀ ± a₁₂₃)²`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Central Idempotents, Nilpotent Collapse `D_±`, and Unit Bivectors -/

section Cl21Idempotents

private lemma hpq21_eq : (2 : ℕ) + 1 = 3 := by decide

private lemma sigWeight21_0 : sigWeight 2 1 hpq21_eq 0 = 1 :=
  sigWeight_of_lt hpq21_eq (by decide)

private lemma sigWeight21_1 : sigWeight 2 1 hpq21_eq 1 = 1 :=
  sigWeight_of_lt hpq21_eq (by decide)

private lemma sigWeight21_2 : sigWeight 2 1 hpq21_eq 2 = -1 :=
  sigWeight_of_le hpq21_eq (by decide)

private lemma volI21_sq :
    volI hpq21_eq * volI hpq21_eq = (1 : CliffordAlgebra (realCliffordForm 2 1)) := by
  rw [volI_sq, sigWeight21_0, sigWeight21_1, sigWeight21_2]
  simp

private lemma e12_21_sq :
    e12 hpq21_eq * e12 hpq21_eq = -(1 : CliffordAlgebra (realCliffordForm 2 1)) := by
  rw [e12_sq, sigWeight21_0, sigWeight21_1]
  simp

private lemma e13_21_sq :
    e13 hpq21_eq * e13 hpq21_eq = (1 : CliffordAlgebra (realCliffordForm 2 1)) := by
  rw [e13_sq, sigWeight21_0, sigWeight21_2]
  simp

private lemma e23_21_sq :
    e23 hpq21_eq * e23 hpq21_eq = (1 : CliffordAlgebra (realCliffordForm 2 1)) := by
  rw [e23_sq, sigWeight21_1, sigWeight21_2]
  simp

/-- Positive central idempotent `p₊ = (1 + I) / 2` in `Cl(2, 1)`. -/
noncomputable def pPlus21 : CliffordAlgebra (realCliffordForm 2 1) :=
  (2 : ℝ)⁻¹ • (1 + volI (p := 2) (q := 1) (by decide))

/-- Negative central idempotent `p₋ = (1 - I) / 2` in `Cl(2, 1)`. -/
noncomputable def pMinus21 : CliffordAlgebra (realCliffordForm 2 1) :=
  (2 : ℝ)⁻¹ • (1 - volI (p := 2) (q := 1) (by decide))

/-- Definitional unfolding of `pPlus21`. -/
theorem pPlus21_def :
    pPlus21 = (2 : ℝ)⁻¹ • (1 + volI (p := 2) (q := 1) (by decide)) := (rfl)

/-- Definitional unfolding of `pMinus21`. -/
theorem pMinus21_def :
    pMinus21 = (2 : ℝ)⁻¹ • (1 - volI (p := 2) (q := 1) (by decide)) := (rfl)

theorem pPlus21_add_pMinus21 : pPlus21 + pMinus21 = 1 := by
  rw [pPlus21_def, pMinus21_def]
  module

theorem one_sub_pPlus21 : 1 - pPlus21 = pMinus21 := by
  rw [← pPlus21_add_pMinus21]; abel

theorem one_sub_pMinus21 : 1 - pMinus21 = pPlus21 := by
  rw [← pPlus21_add_pMinus21]; abel

theorem pPlus21_mul_self : pPlus21 * pPlus21 = pPlus21 := by
  rw [pPlus21_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [add_mul, mul_add, one_mul, mul_one, volI21_sq]
  module

theorem pMinus21_mul_self : pMinus21 * pMinus21 = pMinus21 := by
  rw [pMinus21_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one, volI21_sq]
  module

theorem pPlus21_mul_pMinus21 : pPlus21 * pMinus21 = 0 := by
  rw [pPlus21_def, pMinus21_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [add_mul, mul_sub, one_mul, mul_one, volI21_sq]
  module

theorem pMinus21_mul_pPlus21 : pMinus21 * pPlus21 = 0 := by
  rw [pPlus21_def, pMinus21_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [sub_mul, mul_add, one_mul, mul_one, volI21_sq]
  module

theorem commute_pPlus21 (x : CliffordAlgebra (realCliffordForm 2 1)) : Commute pPlus21 x := by
  rw [pPlus21_def]
  exact ((Commute.one_left x).add_left (commute_volI hpq21_eq x)).smul_left _

theorem commute_pMinus21 (x : CliffordAlgebra (realCliffordForm 2 1)) : Commute pMinus21 x := by
  rw [pMinus21_def]
  exact ((Commute.one_left x).sub_left (commute_volI hpq21_eq x)).smul_left _

theorem pPlus21_mul_volI :
    pPlus21 * volI (p := 2) (q := 1) (by decide) = pPlus21 := by
  rw [pPlus21_def, smul_mul_assoc, add_mul, one_mul, volI21_sq]
  module

theorem pMinus21_mul_volI :
    pMinus21 * volI (p := 2) (q := 1) (by decide) = -pMinus21 := by
  rw [pMinus21_def, smul_mul_assoc, sub_mul, one_mul, volI21_sq]
  module

theorem two_smul_pPlus21 :
    (2 : ℝ) • pPlus21 = 1 + volI (p := 2) (q := 1) (by decide) := by
  rw [pPlus21_def, smul_smul]; norm_num

theorem two_smul_pMinus21 :
    (2 : ℝ) • pMinus21 = 1 - volI (p := 2) (q := 1) (by decide) := by
  rw [pMinus21_def, smul_smul]; norm_num

@[simp]
theorem cl21EquivMatProd_pPlus21 :
    cl21EquivMatProd pPlus21 = ((1 : Matrix (Fin 2) (Fin 2) ℝ), 0) := by
  rw [pPlus21_def, map_smul, map_add, map_one, cl21EquivMatProd_volI]
  ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)

@[simp]
theorem cl21EquivMatProd_pMinus21 :
    cl21EquivMatProd pMinus21 = (0, (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [pMinus21_def, map_smul, map_sub, map_one, cl21EquivMatProd_volI]
  ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)

/-- Nilpotent collapse condition on the `+` block of `Cl(2, 1)`:
`a₁ = -a₂₃ ∧ a₂ = a₁₃ ∧ a₃ = a₁₂`. -/
def D_plus21 (A : CliffordAlgebra (realCliffordForm 2 1)) : Prop :=
  coeff1 (p := 2) (q := 1) (by decide) A = -coeff23 (p := 2) (q := 1) (by decide) A ∧
    coeff2 (p := 2) (q := 1) (by decide) A = coeff13 (p := 2) (q := 1) (by decide) A ∧
    coeff3 (p := 2) (q := 1) (by decide) A = coeff12 (p := 2) (q := 1) (by decide) A

/-- Nilpotent collapse condition on the `-` block of `Cl(2, 1)`:
`a₁ = a₂₃ ∧ a₂ = -a₁₃ ∧ a₃ = -a₁₂`. -/
def D_minus21 (A : CliffordAlgebra (realCliffordForm 2 1)) : Prop :=
  coeff1 (p := 2) (q := 1) (by decide) A = coeff23 (p := 2) (q := 1) (by decide) A ∧
    coeff2 (p := 2) (q := 1) (by decide) A = -coeff13 (p := 2) (q := 1) (by decide) A ∧
    coeff3 (p := 2) (q := 1) (by decide) A = -coeff12 (p := 2) (q := 1) (by decide) A

/-- Coupled nilpotency disjunction `D_minus21 A ∨ D_plus21 A` used in the source paper. -/
def D_paper21 (A : CliffordAlgebra (realCliffordForm 2 1)) : Prop :=
  D_minus21 A ∨ D_plus21 A

/-- Definitional unfolding of `D_plus21`. -/
theorem D_plus21_def (A : CliffordAlgebra (realCliffordForm 2 1)) :
    D_plus21 A ↔
      coeff1 (p := 2) (q := 1) (by decide) A = -coeff23 (p := 2) (q := 1) (by decide) A ∧
      coeff2 (p := 2) (q := 1) (by decide) A = coeff13 (p := 2) (q := 1) (by decide) A ∧
      coeff3 (p := 2) (q := 1) (by decide) A = coeff12 (p := 2) (q := 1) (by decide) A :=
  Iff.rfl

/-- Definitional unfolding of `D_minus21`. -/
theorem D_minus21_def (A : CliffordAlgebra (realCliffordForm 2 1)) :
    D_minus21 A ↔
      coeff1 (p := 2) (q := 1) (by decide) A = coeff23 (p := 2) (q := 1) (by decide) A ∧
      coeff2 (p := 2) (q := 1) (by decide) A = -coeff13 (p := 2) (q := 1) (by decide) A ∧
      coeff3 (p := 2) (q := 1) (by decide) A = -coeff12 (p := 2) (q := 1) (by decide) A :=
  Iff.rfl

/-- Definitional unfolding of `D_paper21`. -/
theorem D_paper21_def (A : CliffordAlgebra (realCliffordForm 2 1)) :
    D_paper21 A ↔ D_minus21 A ∨ D_plus21 A := Iff.rfl

noncomputable instance instDecidableDPlus21 (A : CliffordAlgebra (realCliffordForm 2 1)) :
    Decidable (D_plus21 A) :=
  decidable_of_iff _ (D_plus21_def A).symm

noncomputable instance instDecidableDMinus21 (A : CliffordAlgebra (realCliffordForm 2 1)) :
    Decidable (D_minus21 A) :=
  decidable_of_iff _ (D_minus21_def A).symm

private theorem one_add_volI_mul_vbvPart_eq (A : CliffordAlgebra (realCliffordForm 2 1)) :
    (1 + volI hpq21_eq) * vbvPart hpq21_eq A =
      ofCoeffs hpq21_eq 0
        (coeff1 hpq21_eq A + coeff23 hpq21_eq A)
        (coeff2 hpq21_eq A - coeff13 hpq21_eq A)
        (coeff3 hpq21_eq A - coeff12 hpq21_eq A)
        (coeff12 hpq21_eq A - coeff3 hpq21_eq A)
        (coeff13 hpq21_eq A - coeff2 hpq21_eq A)
        (coeff23 hpq21_eq A + coeff1 hpq21_eq A) 0 := by
  rw [vbvPart_apply, vecPart_apply, bivPart_apply, ofCoeffs_def]
  simp only [add_mul, mul_add, one_mul, mul_smul_comm, volI_mul_e1, volI_mul_e2, volI_mul_e3,
    volI_mul_e12, volI_mul_e13, volI_mul_e23, sigWeight21_0, sigWeight21_1, sigWeight21_2,
    map_zero, zero_add, add_zero, zero_smul]
  module

private theorem one_sub_volI_mul_vbvPart_eq (A : CliffordAlgebra (realCliffordForm 2 1)) :
    (1 - volI hpq21_eq) * vbvPart hpq21_eq A =
      ofCoeffs hpq21_eq 0
        (coeff1 hpq21_eq A - coeff23 hpq21_eq A)
        (coeff2 hpq21_eq A + coeff13 hpq21_eq A)
        (coeff3 hpq21_eq A + coeff12 hpq21_eq A)
        (coeff12 hpq21_eq A + coeff3 hpq21_eq A)
        (coeff13 hpq21_eq A + coeff2 hpq21_eq A)
        (coeff23 hpq21_eq A - coeff1 hpq21_eq A) 0 := by
  rw [vbvPart_apply, vecPart_apply, bivPart_apply, ofCoeffs_def]
  simp only [sub_mul, mul_add, one_mul, mul_smul_comm, volI_mul_e1, volI_mul_e2, volI_mul_e3,
    volI_mul_e12, volI_mul_e13, volI_mul_e23, sigWeight21_0, sigWeight21_1, sigWeight21_2,
    map_zero, zero_add, add_zero, zero_smul]
  module

private theorem ofCoeffs_zero_eq :
    ofCoeffs hpq21_eq 0 0 0 0 0 0 0 0 = (0 : CliffordAlgebra (realCliffordForm 2 1)) := by
  simp [ofCoeffs_def]

/-- `D_plus21 A` holds iff `(1 + I) * (ba + cA) = 0`. -/
theorem D_plus21_iff_mul_vbvPart_eq_zero (A : CliffordAlgebra (realCliffordForm 2 1)) :
    D_plus21 A ↔ (1 + volI (p := 2) (q := 1) (by decide)) *
      vbvPart (p := 2) (q := 1) (by decide) A = 0 := by
  rw [one_add_volI_mul_vbvPart_eq, ← ofCoeffs_zero_eq, ofCoeffs_inj, D_plus21_def]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> linarith
  · rintro ⟨_, h1, h2, h3, _⟩; refine ⟨by linarith, by linarith, by linarith⟩

/-- `D_minus21 A` holds iff `(1 - I) * (ba + cA) = 0`. -/
theorem D_minus21_iff_mul_vbvPart_eq_zero (A : CliffordAlgebra (realCliffordForm 2 1)) :
    D_minus21 A ↔ (1 - volI (p := 2) (q := 1) (by decide)) *
      vbvPart (p := 2) (q := 1) (by decide) A = 0 := by
  rw [one_sub_volI_mul_vbvPart_eq, ← ofCoeffs_zero_eq, ofCoeffs_inj, D_minus21_def]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> linarith
  · rintro ⟨_, h1, h2, h3, _⟩; refine ⟨by linarith, by linarith, by linarith⟩

theorem D_plus21_iff_pPlus21_mul_vbvPart_eq_zero (A : CliffordAlgebra (realCliffordForm 2 1)) :
    D_plus21 A ↔ pPlus21 * vbvPart (p := 2) (q := 1) (by decide) A = 0 := by
  rw [D_plus21_iff_mul_vbvPart_eq_zero, ← two_smul_pPlus21, smul_mul_assoc]
  constructor
  · intro h
    calc pPlus21 * vbvPart hpq21_eq A
        = (2 : ℝ)⁻¹ • ((2 : ℝ) • (pPlus21 * vbvPart hpq21_eq A)) := by
          rw [smul_smul]; norm_num
      _ = 0 := by rw [h, smul_zero]
  · intro h; rw [h, smul_zero]

theorem D_minus21_iff_pMinus21_mul_vbvPart_eq_zero (A : CliffordAlgebra (realCliffordForm 2 1)) :
    D_minus21 A ↔ pMinus21 * vbvPart (p := 2) (q := 1) (by decide) A = 0 := by
  rw [D_minus21_iff_mul_vbvPart_eq_zero, ← two_smul_pMinus21, smul_mul_assoc]
  constructor
  · intro h
    calc pMinus21 * vbvPart hpq21_eq A
        = (2 : ℝ)⁻¹ • ((2 : ℝ) • (pMinus21 * vbvPart hpq21_eq A)) := by
          rw [smul_smul]; norm_num
      _ = 0 := by rw [h, smul_zero]
  · intro h; rw [h, smul_zero]

theorem aPlusSq21_eq_zero_of_D_plus21 {A : CliffordAlgebra (realCliffordForm 2 1)}
    (h : D_plus21 A) : aPlusSq21 A = 0 := by
  rw [D_plus21_def] at h
  rw [aPlusSq21_eq]
  have h1 : coeff1 hpq21_eq A = -coeff23 hpq21_eq A := h.1
  have h2 : coeff2 hpq21_eq A = coeff13 hpq21_eq A := h.2.1
  have h3 : coeff3 hpq21_eq A = coeff12 hpq21_eq A := h.2.2
  rw [h1, h2, h3]; ring

theorem aMinusSq21_eq_zero_of_D_minus21 {A : CliffordAlgebra (realCliffordForm 2 1)}
    (h : D_minus21 A) : aMinusSq21 A = 0 := by
  rw [D_minus21_def] at h
  rw [aMinusSq21_eq]
  have h1 : coeff1 hpq21_eq A = coeff23 hpq21_eq A := h.1
  have h2 : coeff2 hpq21_eq A = -coeff13 hpq21_eq A := h.2.1
  have h3 : coeff3 hpq21_eq A = -coeff12 hpq21_eq A := h.2.2
  rw [h1, h2, h3]; ring

/-- Block square identity `(p₊ (ba + cA))² = (-a₊^(2)) • p₊`. -/
theorem pPlus21_mul_vbvPart_sq (A : CliffordAlgebra (realCliffordForm 2 1)) :
    (pPlus21 * vbvPart (p := 2) (q := 1) (by decide) A) ^ 2 = (-aPlusSq21 A) • pPlus21 := by
  have hc := commute_pPlus21 (vbvPart hpq21_eq A)
  calc (pPlus21 * vbvPart hpq21_eq A) ^ 2
      = (pPlus21 * vbvPart hpq21_eq A) * (pPlus21 * vbvPart hpq21_eq A) := pow_two _
    _ = (pPlus21 * pPlus21) * (vbvPart hpq21_eq A * vbvPart hpq21_eq A) := by
        rw [mul_assoc, ← mul_assoc (vbvPart hpq21_eq A), ← hc.eq, mul_assoc, ← mul_assoc]
    _ = pPlus21 * (algebraMap ℝ _ (dotPart hpq21_eq A) +
          (2 : ℝ) • wedgePart hpq21_eq A) := by
        rw [pPlus21_mul_self, vbvPart_sq]
    _ = (-aPlusSq21 A) • pPlus21 := by
        rw [wedgePart_def, mul_add, mul_smul_comm, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, mul_smul_comm, smul_smul, pPlus21_mul_volI, aPlusSq21_def]
        module

/-- Block square identity `(p₋ (ba + cA))² = (-a₋^(2)) • p₋`. -/
theorem pMinus21_mul_vbvPart_sq (A : CliffordAlgebra (realCliffordForm 2 1)) :
    (pMinus21 * vbvPart (p := 2) (q := 1) (by decide) A) ^ 2 = (-aMinusSq21 A) • pMinus21 := by
  have hc := commute_pMinus21 (vbvPart hpq21_eq A)
  calc (pMinus21 * vbvPart hpq21_eq A) ^ 2
      = (pMinus21 * vbvPart hpq21_eq A) * (pMinus21 * vbvPart hpq21_eq A) := pow_two _
    _ = (pMinus21 * pMinus21) * (vbvPart hpq21_eq A * vbvPart hpq21_eq A) := by
        rw [mul_assoc, ← mul_assoc (vbvPart hpq21_eq A), ← hc.eq, mul_assoc, ← mul_assoc]
    _ = pMinus21 * (algebraMap ℝ _ (dotPart hpq21_eq A) +
          (2 : ℝ) • wedgePart hpq21_eq A) := by
        rw [pMinus21_mul_self, vbvPart_sq]
    _ = (-aMinusSq21 A) • pMinus21 := by
        rw [wedgePart_def, mul_add, mul_smul_comm, Algebra.algebraMap_eq_smul_one,
          mul_smul_comm, mul_one, mul_smul_comm, smul_smul, pMinus21_mul_volI, aMinusSq21_def]
        module

/-- Parameterized unit bivector `(d₁₂ e₁₂ + d₁₃ e₁₃ + d₂₃ e₂₃) / √(d₁₂² - d₁₃² - d₂₃²)`
in `Cl(2, 1)`. -/
noncomputable def unitBiv21 (d12 d13 d23 : ℝ) : CliffordAlgebra (realCliffordForm 2 1) :=
  (Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ •
    (d12 • e12 (p := 2) (q := 1) (by decide) +
     d13 • e13 (p := 2) (q := 1) (by decide) +
     d23 • e23 (p := 2) (q := 1) (by decide))

/-- Definitional unfolding of `unitBiv21`. -/
theorem unitBiv21_def (d12 d13 d23 : ℝ) :
    unitBiv21 d12 d13 d23 =
      (Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ •
        (d12 • e12 (p := 2) (q := 1) (by decide) +
         d13 • e13 (p := 2) (q := 1) (by decide) +
         d23 • e23 (p := 2) (q := 1) (by decide)) := (rfl)

/-- When `d₁₂² - d₁₃² - d₂₃² > 0`, `unitBiv21 d12 d13 d23` squares to `-1`. -/
theorem unitBiv21_mul_self {d12 d13 d23 : ℝ} (hd : 0 < d12 ^ 2 - d13 ^ 2 - d23 ^ 2) :
    unitBiv21 d12 d13 d23 * unitBiv21 d12 d13 d23 = -1 := by
  have hsq :
      (d12 • e12 hpq21_eq + d13 • e13 hpq21_eq + d23 • e23 hpq21_eq) *
        (d12 • e12 hpq21_eq + d13 • e13 hpq21_eq + d23 • e23 hpq21_eq) =
      -(d12 ^ 2 - d13 ^ 2 - d23 ^ 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [e12_21_sq, e13_21_sq, e23_21_sq, e12_mul_e13, e13_mul_e12, e12_mul_e23,
      e23_mul_e12, e13_mul_e23, e23_mul_e13, sigWeight21_0, sigWeight21_1, sigWeight21_2]
    module
  rw [unitBiv21_def, smul_mul_assoc, mul_smul_comm, smul_smul, hsq, smul_smul]
  have hsqrt : Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2) ^ 2 = d12 ^ 2 - d13 ^ 2 - d23 ^ 2 :=
    Real.sq_sqrt hd.le
  have hne : d12 ^ 2 - d13 ^ 2 - d23 ^ 2 ≠ 0 := hd.ne'
  have hc : (Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ *
      (Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ *
      -(d12 ^ 2 - d13 ^ 2 - d23 ^ 2) = -1 := by
    calc (Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ *
          (Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ * -(d12 ^ 2 - d13 ^ 2 - d23 ^ 2)
        = -((Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2) ^ 2)⁻¹ *
            (d12 ^ 2 - d13 ^ 2 - d23 ^ 2)) := by ring
      _ = -((d12 ^ 2 - d13 ^ 2 - d23 ^ 2)⁻¹ * (d12 ^ 2 - d13 ^ 2 - d23 ^ 2)) := by rw [hsqrt]
      _ = -1 := by rw [inv_mul_cancel₀ hne]
  rw [hc, neg_smul, one_smul]

/-- `unitBiv21 d12 d13 d23` is a pure grade-2 bivector. -/
theorem bivPart_unitBiv21 (d12 d13 d23 : ℝ) :
    bivPart (p := 2) (q := 1) (by decide) (unitBiv21 d12 d13 d23) = unitBiv21 d12 d13 d23 := by
  have hcoe : unitBiv21 d12 d13 d23 = ofCoeffs hpq21_eq 0 0 0 0
      ((Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ * d12)
      ((Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ * d13)
      ((Real.sqrt (d12 ^ 2 - d13 ^ 2 - d23 ^ 2))⁻¹ * d23) 0 := by
    rw [unitBiv21_def, ofCoeffs_def]
    simp only [map_zero, zero_add, add_zero, zero_smul, smul_add, smul_smul]
  conv_lhs =>
    rw [hcoe, bivPart_apply]
    simp only [coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs]
  rw [unitBiv21_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul]

end Cl21Idempotents

/-! ### `artanh` Identity, Existence Predicates, and Piecewise Logarithm -/

section Cl21LogDefs

/-- On `α < 0 ∧ s > 0 ∧ s² + α > 0`,
`artanh (√(-α) / s) = (1/2) (log (s + √(-α)) - log (s - √(-α)))`. -/
theorem artanh_sqrt_neg_div_eq_half_log_diff {α s : ℝ} (hα : α < 0) (hs : 0 < s)
    (hf : 0 < s ^ 2 + α) :
    Real.artanh (Real.sqrt (-α) / s) =
      (1 / 2 : ℝ) * (Real.log (s + Real.sqrt (-α)) - Real.log (s - Real.sqrt (-α))) := by
  set r := Real.sqrt (-α)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hα)
  have hr_sq : r ^ 2 = -α := Real.sq_sqrt (neg_pos.mpr hα).le
  have hrs : r < s := by nlinarith [sq_nonneg (s - r)]
  have h1 : 0 < s + r := by linarith
  have h2 : 0 < s - r := by linarith
  have hmem : r / s ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · have : 0 < r / s := div_pos hr_pos hs
      linarith
    · exact (div_le_one hs).mpr hrs.le
  rw [Real.artanh_eq_half_log hmem]
  have hquot : (1 + r / s) / (1 - r / s) = (s + r) / (s - r) := by
    field_simp [hs.ne']
  rw [hquot, Real.log_div h1.ne' h2.ne']

private theorem half_log_add_eq_half_log_det {α s : ℝ} (hα : α < 0) (hs : 0 < s)
    (hf : 0 < s ^ 2 + α) :
    (1 / 2 : ℝ) * Real.log (s + Real.sqrt (-α)) +
        (1 / 2 : ℝ) * Real.log (s - Real.sqrt (-α)) =
      (1 / 2 : ℝ) * Real.log (s ^ 2 + α) := by
  set r := Real.sqrt (-α)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hα)
  have hr_sq : r ^ 2 = -α := Real.sq_sqrt (neg_pos.mpr hα).le
  have hrs : r < s := by nlinarith [sq_nonneg (s - r)]
  have h1 : 0 < s + r := by linarith
  have h2 : 0 < s - r := by linarith
  rw [← mul_add, ← Real.log_mul h1.ne' h2.ne']
  congr 2
  nlinarith [hr_sq]

/-- Single-block existence condition for a real logarithm on one idempotent component of
`Cl(2, 1)`: `α > 0`, or `α < 0 ∧ s > 0 ∧ s² + α > 0`, or `α = 0 ∧ (s > 0 ∨ (s < 0 ∧ D))`. -/
def cl21BlockExists (α s : ℝ) (D : Prop) : Prop :=
  0 < α ∨ (α < 0 ∧ 0 < s ∧ 0 < s ^ 2 + α) ∨ (α = 0 ∧ (0 < s ∨ (s < 0 ∧ D)))

/-- Definitional unfolding of `cl21BlockExists`. -/
theorem cl21BlockExists_def (α s : ℝ) (D : Prop) :
    cl21BlockExists α s D ↔
      0 < α ∨ (α < 0 ∧ 0 < s ∧ 0 < s ^ 2 + α) ∨ (α = 0 ∧ (0 < s ∨ (s < 0 ∧ D))) :=
  Iff.rfl

/-- Exact existence condition for a real logarithm in `Cl(2, 1)`: both idempotent blocks satisfy
`cl21BlockExists` with decoupled `D_plus21` on `+` and `D_minus21` on `-`. -/
def cl21Exists (A : CliffordAlgebra (realCliffordForm 2 1)) : Prop :=
  cl21BlockExists (aPlusSq21 A)
      (coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A)
      (D_plus21 A) ∧
    cl21BlockExists (aMinusSq21 A)
      (coeff0 (p := 2) (q := 1) (by decide) A - coeff123 (p := 2) (q := 1) (by decide) A)
      (D_minus21 A)

/-- Definitional unfolding of `cl21Exists`. -/
theorem cl21Exists_def (A : CliffordAlgebra (realCliffordForm 2 1)) :
    cl21Exists A ↔
      cl21BlockExists (aPlusSq21 A)
          (coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A)
          (D_plus21 A) ∧
        cl21BlockExists (aMinusSq21 A)
          (coeff0 (p := 2) (q := 1) (by decide) A - coeff123 (p := 2) (q := 1) (by decide) A)
          (D_minus21 A) :=
  Iff.rfl

/-- Single-block regularized existence condition allowing the `log(0₊)` boundary
`α = 0 ∧ s = 0 ∧ D`. -/
def cl21BlockRegExists (α s : ℝ) (D : Prop) : Prop :=
  cl21BlockExists α s D ∨ (α = 0 ∧ s = 0 ∧ D)

/-- Definitional unfolding of `cl21BlockRegExists`. -/
theorem cl21BlockRegExists_def (α s : ℝ) (D : Prop) :
    cl21BlockRegExists α s D ↔ cl21BlockExists α s D ∨ (α = 0 ∧ s = 0 ∧ D) :=
  Iff.rfl

/-- Regularized existence condition allowing `α = 0 ∧ s = 0 ∧ D_±` on either or both blocks. -/
def cl21RegExists (A : CliffordAlgebra (realCliffordForm 2 1)) : Prop :=
  cl21BlockRegExists (aPlusSq21 A)
      (coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A)
      (D_plus21 A) ∧
    cl21BlockRegExists (aMinusSq21 A)
      (coeff0 (p := 2) (q := 1) (by decide) A - coeff123 (p := 2) (q := 1) (by decide) A)
      (D_minus21 A)

/-- Definitional unfolding of `cl21RegExists`. -/
theorem cl21RegExists_def (A : CliffordAlgebra (realCliffordForm 2 1)) :
    cl21RegExists A ↔
      cl21BlockRegExists (aPlusSq21 A)
          (coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A)
          (D_plus21 A) ∧
        cl21BlockRegExists (aMinusSq21 A)
          (coeff0 (p := 2) (q := 1) (by decide) A - coeff123 (p := 2) (q := 1) (by decide) A)
          (D_minus21 A) :=
  Iff.rfl

theorem cl21RegExists_of_cl21Exists {A : CliffordAlgebra (realCliffordForm 2 1)}
    (h : cl21Exists A) : cl21RegExists A :=
  ⟨Or.inl h.1, Or.inl h.2⟩

private noncomputable def blockA0 (α s : ℝ) (D : Prop) [Decidable D]
    (c2 : ℤ) (U : CliffordAlgebra (realCliffordForm 2 1)) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  if 0 < α then
    algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (s ^ 2 + α))
  else if α < 0 then
    if 0 < s ∧ 0 < s ^ 2 + α then
      algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (s + Real.sqrt (-α)) +
        (1 / 2 : ℝ) * Real.log (s - Real.sqrt (-α)))
    else 0
  else
    if 0 < s then
      algebraMap ℝ _ (Real.log s) + if D then (2 * Real.pi * (c2 : ℝ)) • U else 0
    else if s < 0 ∧ D then
      algebraMap ℝ _ (Real.log (-s)) + (Real.pi + 2 * Real.pi * (c2 : ℝ)) • U
    else 0

private noncomputable def blockA12 (α s : ℝ) (c1 : ℤ)
    (BV : CliffordAlgebra (realCliffordForm 2 1)) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  if 0 < α then
    ((Real.sqrt α)⁻¹ * (Real.arctan2 (Real.sqrt α) s + 2 * Real.pi * (c1 : ℝ))) • BV
  else if α < 0 then
    if 0 < s ∧ 0 < s ^ 2 + α then
      ((Real.sqrt (-α))⁻¹ * Real.artanh (Real.sqrt (-α) / s)) • BV
    else 0
  else
    if 0 < s then s⁻¹ • BV else 0

private noncomputable def blockA0Reg (α s : ℝ) (D : Prop) [Decidable D]
    (c2 : ℤ) (U : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  if α = 0 ∧ s = 0 ∧ D then
    algebraMap ℝ _ (Real.log x) + (Real.pi + 2 * Real.pi * (c2 : ℝ)) • U
  else
    blockA0 α s D c2 U

/-- Repaired `A_{0_+}` block term of the `Cl(2, 1)` logarithm. -/
noncomputable def log21_A0Plus (A : CliffordAlgebra (realCliffordForm 2 1))
    (c2p : ℤ) (UP : CliffordAlgebra (realCliffordForm 2 1)) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  blockA0 (aPlusSq21 A)
    (coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A)
    (D_plus21 A) c2p UP

/-- Repaired `A_{0_-}` block term of the `Cl(2, 1)` logarithm. -/
noncomputable def log21_A0Minus (A : CliffordAlgebra (realCliffordForm 2 1))
    (c2m : ℤ) (UM : CliffordAlgebra (realCliffordForm 2 1)) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  blockA0 (aMinusSq21 A)
    (coeff0 (p := 2) (q := 1) (by decide) A - coeff123 (p := 2) (q := 1) (by decide) A)
    (D_minus21 A) c2m UM

/-- Repaired `A_{1,2_+}` block term of the `Cl(2, 1)` logarithm. -/
noncomputable def log21_A12Plus (A : CliffordAlgebra (realCliffordForm 2 1)) (c1p : ℤ) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  blockA12 (aPlusSq21 A)
    (coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A)
    c1p ((1 + volI (p := 2) (q := 1) (by decide)) *
      vbvPart (p := 2) (q := 1) (by decide) A)

/-- Repaired `A_{1,2_-}` block term of the `Cl(2, 1)` logarithm. -/
noncomputable def log21_A12Minus (A : CliffordAlgebra (realCliffordForm 2 1)) (c1m : ℤ) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  blockA12 (aMinusSq21 A)
    (coeff0 (p := 2) (q := 1) (by decide) A - coeff123 (p := 2) (q := 1) (by decide) A)
    c1m ((1 - volI (p := 2) (q := 1) (by decide)) *
      vbvPart (p := 2) (q := 1) (by decide) A)

/-- Repaired full `Cl(2, 1)` logarithm formula combining `log21_A0Plus`, `log21_A0Minus`,
`log21_A12Plus`, and `log21_A12Minus`. -/
noncomputable def log21Full (A : CliffordAlgebra (realCliffordForm 2 1))
    (c1p c1m c2p c2m : ℤ) (UP UM : CliffordAlgebra (realCliffordForm 2 1)) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  (2 : ℝ)⁻¹ • (log21_A0Plus A c2p UP + log21_A0Minus A c2m UM +
    log21_A12Plus A c1p + log21_A12Minus A c1m +
    (log21_A0Plus A c2p UP - log21_A0Minus A c2m UM) *
      volI (p := 2) (q := 1) (by decide))

/-- Regularized `A_{0_+}` block term replacing `log(0₊)` by `log x` when
`a₊^(2) = 0 ∧ a₀ + a₁₂₃ = 0 ∧ D_plus21 A`. -/
noncomputable def log21_A0PlusReg (A : CliffordAlgebra (realCliffordForm 2 1))
    (c2p : ℤ) (UP : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  blockA0Reg (aPlusSq21 A)
    (coeff0 (p := 2) (q := 1) (by decide) A + coeff123 (p := 2) (q := 1) (by decide) A)
    (D_plus21 A) c2p UP x

/-- Regularized `A_{0_-}` block term replacing `log(0₊)` by `log x` when
`a₋^(2) = 0 ∧ a₀ - a₁₂₃ = 0 ∧ D_minus21 A`. -/
noncomputable def log21_A0MinusReg (A : CliffordAlgebra (realCliffordForm 2 1))
    (c2m : ℤ) (UM : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  blockA0Reg (aMinusSq21 A)
    (coeff0 (p := 2) (q := 1) (by decide) A - coeff123 (p := 2) (q := 1) (by decide) A)
    (D_minus21 A) c2m UM x

/-- Regularized `Cl(2, 1)` logarithm family for boundary elements with `a_±^(2) = 0`,
`a₀ ± a₁₂₃ = 0`, and `D_±`. -/
noncomputable def log21Reg (A : CliffordAlgebra (realCliffordForm 2 1))
    (c1p c1m c2p c2m : ℤ) (UP UM : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 2 1) :=
  (2 : ℝ)⁻¹ • (log21_A0PlusReg A c2p UP x + log21_A0MinusReg A c2m UM x +
    log21_A12Plus A c1p + log21_A12Minus A c1m +
    (log21_A0PlusReg A c2p UP x - log21_A0MinusReg A c2m UM x) *
      volI (p := 2) (q := 1) (by decide))

/-- Definitional unfolding of `log21Full`. -/
theorem log21Full_def (A : CliffordAlgebra (realCliffordForm 2 1))
    (c1p c1m c2p c2m : ℤ) (UP UM : CliffordAlgebra (realCliffordForm 2 1)) :
    log21Full A c1p c1m c2p c2m UP UM =
      (2 : ℝ)⁻¹ • (log21_A0Plus A c2p UP + log21_A0Minus A c2m UM +
        log21_A12Plus A c1p + log21_A12Minus A c1m +
        (log21_A0Plus A c2p UP - log21_A0Minus A c2m UM) *
          volI (p := 2) (q := 1) (by decide)) := (rfl)

/-- Definitional unfolding of `log21Reg`. -/
theorem log21Reg_def (A : CliffordAlgebra (realCliffordForm 2 1))
    (c1p c1m c2p c2m : ℤ) (UP UM : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ) :
    log21Reg A c1p c1m c2p c2m UP UM x =
      (2 : ℝ)⁻¹ • (log21_A0PlusReg A c2p UP x + log21_A0MinusReg A c2m UM x +
        log21_A12Plus A c1p + log21_A12Minus A c1m +
        (log21_A0PlusReg A c2p UP x - log21_A0MinusReg A c2m UM x) *
          volI (p := 2) (q := 1) (by decide)) := (rfl)

theorem log21_A0Plus_of_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c2p : ℤ) (UP : CliffordAlgebra (realCliffordForm 2 1)) (h : 0 < aPlusSq21 A) :
    log21_A0Plus A c2p UP = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (fPlus21 A)) := by
  rw [log21_A0Plus, blockA0]
  simp only [h, ↓reduceIte, fPlus21_def]

theorem log21_A0Minus_of_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c2m : ℤ) (UM : CliffordAlgebra (realCliffordForm 2 1)) (h : 0 < aMinusSq21 A) :
    log21_A0Minus A c2m UM = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (fMinus21 A)) := by
  rw [log21_A0Minus, blockA0]
  simp only [h, ↓reduceIte, fMinus21_def]

theorem log21_A12Plus_of_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c1p : ℤ) (h : 0 < aPlusSq21 A) :
    log21_A12Plus A c1p =
      ((Real.sqrt (aPlusSq21 A))⁻¹ *
        (Real.arctan2 (Real.sqrt (aPlusSq21 A))
          (coeff0 (p := 2) (q := 1) (by decide) A +
            coeff123 (p := 2) (q := 1) (by decide) A) +
          2 * Real.pi * (c1p : ℝ))) •
        ((1 + volI (p := 2) (q := 1) (by decide)) *
          vbvPart (p := 2) (q := 1) (by decide) A) := by
  rw [log21_A12Plus, blockA12]
  simp only [h, ↓reduceIte]

theorem log21_A12Minus_of_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c1m : ℤ) (h : 0 < aMinusSq21 A) :
    log21_A12Minus A c1m =
      ((Real.sqrt (aMinusSq21 A))⁻¹ *
        (Real.arctan2 (Real.sqrt (aMinusSq21 A))
          (coeff0 (p := 2) (q := 1) (by decide) A -
            coeff123 (p := 2) (q := 1) (by decide) A) +
          2 * Real.pi * (c1m : ℝ))) •
        ((1 - volI (p := 2) (q := 1) (by decide)) *
          vbvPart (p := 2) (q := 1) (by decide) A) := by
  rw [log21_A12Minus, blockA12]
  simp only [h, ↓reduceIte]

theorem log21_A0Plus_of_zero_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c2p : ℤ) (UP : CliffordAlgebra (realCliffordForm 2 1))
    (h0 : aPlusSq21 A = 0)
    (hs : 0 < coeff0 (p := 2) (q := 1) (by decide) A +
      coeff123 (p := 2) (q := 1) (by decide) A) :
    log21_A0Plus A c2p UP =
      algebraMap ℝ _ (Real.log (coeff0 (p := 2) (q := 1) (by decide) A +
          coeff123 (p := 2) (q := 1) (by decide) A)) +
        if D_plus21 A then (2 * Real.pi * (c2p : ℝ)) • UP else 0 := by
  rw [log21_A0Plus, blockA0]
  simp only [h0, hs, lt_irrefl (0 : ℝ), ↓reduceIte]

theorem log21_A0Minus_of_zero_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c2m : ℤ) (UM : CliffordAlgebra (realCliffordForm 2 1))
    (h0 : aMinusSq21 A = 0)
    (hs : 0 < coeff0 (p := 2) (q := 1) (by decide) A -
      coeff123 (p := 2) (q := 1) (by decide) A) :
    log21_A0Minus A c2m UM =
      algebraMap ℝ _ (Real.log (coeff0 (p := 2) (q := 1) (by decide) A -
          coeff123 (p := 2) (q := 1) (by decide) A)) +
        if D_minus21 A then (2 * Real.pi * (c2m : ℝ)) • UM else 0 := by
  rw [log21_A0Minus, blockA0]
  simp only [h0, hs, lt_irrefl (0 : ℝ), ↓reduceIte]

theorem log21_A12Plus_of_zero_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c1p : ℤ) (h0 : aPlusSq21 A = 0)
    (hs : 0 < coeff0 (p := 2) (q := 1) (by decide) A +
      coeff123 (p := 2) (q := 1) (by decide) A) :
    log21_A12Plus A c1p =
      (coeff0 (p := 2) (q := 1) (by decide) A +
          coeff123 (p := 2) (q := 1) (by decide) A)⁻¹ •
        ((1 + volI (p := 2) (q := 1) (by decide)) *
          vbvPart (p := 2) (q := 1) (by decide) A) := by
  rw [log21_A12Plus, blockA12]
  simp only [h0, hs, lt_irrefl (0 : ℝ), ↓reduceIte]

theorem log21_A12Minus_of_zero_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c1m : ℤ) (h0 : aMinusSq21 A = 0)
    (hs : 0 < coeff0 (p := 2) (q := 1) (by decide) A -
      coeff123 (p := 2) (q := 1) (by decide) A) :
    log21_A12Minus A c1m =
      (coeff0 (p := 2) (q := 1) (by decide) A -
          coeff123 (p := 2) (q := 1) (by decide) A)⁻¹ •
        ((1 - volI (p := 2) (q := 1) (by decide)) *
          vbvPart (p := 2) (q := 1) (by decide) A) := by
  rw [log21_A12Minus, blockA12]
  simp only [h0, hs, lt_irrefl (0 : ℝ), ↓reduceIte]

theorem log21_A0MinusReg_of_zero_zero {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c2m : ℤ) (UM : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ)
    (h0 : aMinusSq21 A = 0)
    (hs : coeff0 (p := 2) (q := 1) (by decide) A -
      coeff123 (p := 2) (q := 1) (by decide) A = 0)
    (hD : D_minus21 A) :
    log21_A0MinusReg A c2m UM x =
      algebraMap ℝ _ (Real.log x) + (Real.pi + 2 * Real.pi * (c2m : ℝ)) • UM := by
  rw [log21_A0MinusReg, blockA0Reg]
  simp only [h0, hs, hD, and_self, ↓reduceIte]

theorem log21_A12Minus_of_zero_zero {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c1m : ℤ) (h0 : aMinusSq21 A = 0)
    (hs : coeff0 (p := 2) (q := 1) (by decide) A -
      coeff123 (p := 2) (q := 1) (by decide) A = 0) :
    log21_A12Minus A c1m = 0 := by
  rw [log21_A12Minus, blockA12]
  simp only [h0, hs, lt_irrefl (0 : ℝ), ↓reduceIte]

theorem log21_A0PlusReg_of_pos {A : CliffordAlgebra (realCliffordForm 2 1)}
    (c2p : ℤ) (UP : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ) (h : 0 < aPlusSq21 A) :
    log21_A0PlusReg A c2p UP x = log21_A0Plus A c2p UP := by
  rw [log21_A0PlusReg, blockA0Reg, log21_A0Plus]
  simp only [h.ne', false_and, ↓reduceIte]

end Cl21LogDefs

/-! ### Block Exponential and Limit Theorems -/

section Cl21MainTheorems

private lemma log21Full_eq_idem_split (A : CliffordAlgebra (realCliffordForm 2 1))
    (c1p c1m c2p c2m : ℤ) (UP UM : CliffordAlgebra (realCliffordForm 2 1)) :
    log21Full A c1p c1m c2p c2m UP UM =
      pPlus21 * (log21_A0Plus A c2p UP + (2 : ℝ)⁻¹ • log21_A12Plus A c1p) +
        pMinus21 * (log21_A0Minus A c2m UM + (2 : ℝ)⁻¹ • log21_A12Minus A c1m) := by
  have hp12 : pPlus21 * log21_A12Plus A c1p = log21_A12Plus A c1p := by
    rw [log21_A12Plus]
    have hmul : pPlus21 * ((1 + volI hpq21_eq) * vbvPart hpq21_eq A) =
        (1 + volI hpq21_eq) * vbvPart hpq21_eq A := by
      rw [← two_smul_pPlus21, smul_mul_assoc, mul_smul_comm, ← mul_assoc, pPlus21_mul_self]
    simp only [blockA12]
    split_ifs <;> simp [hmul]
  have hm12 : pMinus21 * log21_A12Minus A c1m = log21_A12Minus A c1m := by
    rw [log21_A12Minus]
    have hmul : pMinus21 * ((1 - volI hpq21_eq) * vbvPart hpq21_eq A) =
        (1 - volI hpq21_eq) * vbvPart hpq21_eq A := by
      rw [← two_smul_pMinus21, smul_mul_assoc, mul_smul_comm, ← mul_assoc, pMinus21_mul_self]
    simp only [blockA12]
    split_ifs <;> simp [hmul]
  rw [log21Full_def, mul_add, mul_add, mul_smul_comm, mul_smul_comm, hp12, hm12]
  rw [pPlus21_def, pMinus21_def, smul_mul_assoc, smul_mul_assoc]
  rw [← smul_add ((2 : ℝ)⁻¹) ((1 + volI hpq21_eq) * log21_A0Plus A c2p UP)
    (log21_A12Plus A c1p)]
  rw [← smul_add ((2 : ℝ)⁻¹) ((1 - volI hpq21_eq) * log21_A0Minus A c2m UM)
    (log21_A12Minus A c1m)]
  rw [← smul_add]
  congr 1
  have h1 := commute_volI hpq21_eq (log21_A0Plus A c2p UP)
  have h2 := commute_volI hpq21_eq (log21_A0Minus A c2m UM)
  calc (log21_A0Plus A c2p UP + log21_A0Minus A c2m UM + log21_A12Plus A c1p +
          log21_A12Minus A c1m + (log21_A0Plus A c2p UP - log21_A0Minus A c2m UM) * volI hpq21_eq)
      = (log21_A0Plus A c2p UP + volI hpq21_eq * log21_A0Plus A c2p UP) +
          (log21_A0Minus A c2m UM - volI hpq21_eq * log21_A0Minus A c2m UM) +
          (log21_A12Plus A c1p + log21_A12Minus A c1m) := by
          rw [sub_mul, ← h1.eq, ← h2.eq]; abel
    _ = ((1 + volI hpq21_eq) * log21_A0Plus A c2p UP + log21_A12Plus A c1p) +
          ((1 - volI hpq21_eq) * log21_A0Minus A c2m UM + log21_A12Minus A c1m) := by
          rw [add_mul, sub_mul, one_mul, one_mul]; abel

private lemma log21Reg_eq_idem_split (A : CliffordAlgebra (realCliffordForm 2 1))
    (c1p c1m c2p c2m : ℤ) (UP UM : CliffordAlgebra (realCliffordForm 2 1)) (x : ℝ) :
    log21Reg A c1p c1m c2p c2m UP UM x =
      pPlus21 * (log21_A0PlusReg A c2p UP x + (2 : ℝ)⁻¹ • log21_A12Plus A c1p) +
        pMinus21 * (log21_A0MinusReg A c2m UM x + (2 : ℝ)⁻¹ • log21_A12Minus A c1m) := by
  have hp12 : pPlus21 * log21_A12Plus A c1p = log21_A12Plus A c1p := by
    rw [log21_A12Plus]
    have hmul : pPlus21 * ((1 + volI hpq21_eq) * vbvPart hpq21_eq A) =
        (1 + volI hpq21_eq) * vbvPart hpq21_eq A := by
      rw [← two_smul_pPlus21, smul_mul_assoc, mul_smul_comm, ← mul_assoc, pPlus21_mul_self]
    simp only [blockA12]
    split_ifs <;> simp [hmul]
  have hm12 : pMinus21 * log21_A12Minus A c1m = log21_A12Minus A c1m := by
    rw [log21_A12Minus]
    have hmul : pMinus21 * ((1 - volI hpq21_eq) * vbvPart hpq21_eq A) =
        (1 - volI hpq21_eq) * vbvPart hpq21_eq A := by
      rw [← two_smul_pMinus21, smul_mul_assoc, mul_smul_comm, ← mul_assoc, pMinus21_mul_self]
    simp only [blockA12]
    split_ifs <;> simp [hmul]
  rw [log21Reg_def, mul_add, mul_add, mul_smul_comm, mul_smul_comm, hp12, hm12]
  rw [pPlus21_def, pMinus21_def, smul_mul_assoc, smul_mul_assoc]
  rw [← smul_add ((2 : ℝ)⁻¹) ((1 + volI hpq21_eq) * log21_A0PlusReg A c2p UP x)
    (log21_A12Plus A c1p)]
  rw [← smul_add ((2 : ℝ)⁻¹) ((1 - volI hpq21_eq) * log21_A0MinusReg A c2m UM x)
    (log21_A12Minus A c1m)]
  rw [← smul_add]
  congr 1
  have h1 := commute_volI hpq21_eq (log21_A0PlusReg A c2p UP x)
  have h2 := commute_volI hpq21_eq (log21_A0MinusReg A c2m UM x)
  calc (log21_A0PlusReg A c2p UP x + log21_A0MinusReg A c2m UM x + log21_A12Plus A c1p +
          log21_A12Minus A c1m +
          (log21_A0PlusReg A c2p UP x - log21_A0MinusReg A c2m UM x) * volI hpq21_eq)
      = (log21_A0PlusReg A c2p UP x + volI hpq21_eq * log21_A0PlusReg A c2p UP x) +
          (log21_A0MinusReg A c2m UM x - volI hpq21_eq * log21_A0MinusReg A c2m UM x) +
          (log21_A12Plus A c1p + log21_A12Minus A c1m) := by
          rw [sub_mul, ← h1.eq, ← h2.eq]; abel
    _ = ((1 + volI hpq21_eq) * log21_A0PlusReg A c2p UP x + log21_A12Plus A c1p) +
          ((1 - volI hpq21_eq) * log21_A0MinusReg A c2m UM x + log21_A12Minus A c1m) := by
          rw [add_mul, sub_mul, one_mul, one_mul]; abel

private lemma p_mul_exp_eq_p_mul_exp_p
    {p : CliffordAlgebra (realCliffordForm 2 1)}
    (hp : p * p = p) (hcomm : ∀ z, Commute p z)
    (X : CliffordAlgebra (realCliffordForm 2 1)) :
    p * NormedSpace.exp X = p * NormedSpace.exp (p * X) := by
  have h1mp : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have hsplit : X = p * (p * X) + (1 - p) * X := by
    rw [← mul_assoc, hp, ← add_mul, add_comm p (1 - p), sub_add_cancel, one_mul]
  conv_lhs => rw [hsplit, exp_idem_split hp (hcomm (p * X)) (hcomm X)]
  rw [mul_add, ← mul_assoc, hp, ← mul_assoc, h1mp, zero_mul, add_zero]

private lemma p_mul_exp_block
    {p V U : CliffordAlgebra (realCliffordForm 2 1)}
    (hp : p * p = p) (hcomm : ∀ z, Commute p z) (hU : U * U = -1)
    {α s : ℝ} {D : Prop} [Decidable D] (c1 c2 : ℤ)
    (hVp : p * V = V) (hVsq : V * V = (-α) • p) (hD : D → V = 0)
    (hex : cl21BlockExists α s D) :
    p * NormedSpace.exp (blockA0 α s D c2 U + (2 : ℝ)⁻¹ • blockA12 α s c1 ((2 : ℝ) • V)) =
      s • p + V := by
  have h1mp : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  have h1mp_l : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h1mp_sq : (1 - p) * (1 - p) = 1 - p := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hp]; abel
  have hVp_r : V * p = V := by rw [← (hcomm V).eq, hVp]
  have hV_1mp : V * (1 - p) = 0 := by rw [← hVp_r, mul_assoc, h1mp, mul_zero]
  have h1mp_V : (1 - p) * V = 0 := by rw [← hVp, ← mul_assoc, h1mp_l, zero_mul]
  have hkill_one_sub : ∀ r : ℝ,
      p * ((1 - p) + r • p) = r • p := fun r ↦ by
    rw [mul_add, h1mp, zero_add, mul_smul_comm, hp]
  have hkill_one_sub2 : ∀ r t : ℝ, ∀ w : CliffordAlgebra (realCliffordForm 2 1),
      p * ((1 - p) + r • p + t • (p * w)) = r • p + t • (p * w) := fun r t w ↦ by
    rw [mul_add, mul_add, h1mp, zero_add, mul_smul_comm, hp, mul_smul_comm, ← mul_assoc, hp]
  rw [p_mul_exp_eq_p_mul_exp_p hp hcomm]
  rcases hex with hα_pos | ⟨hα_neg, hs_pos, hf_pos⟩ | ⟨rfl, hs_pos | ⟨hs_neg, hD_true⟩⟩
  · have hA0 : blockA0 α s D c2 U = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (s ^ 2 + α)) := by
      simp [blockA0, hα_pos]
    have hA12 : (2 : ℝ)⁻¹ • blockA12 α s c1 ((2 : ℝ) • V) =
        ((Real.sqrt α)⁻¹ * (Real.arctan2 (Real.sqrt α) s + 2 * Real.pi * (c1 : ℝ))) • V := by
      simp only [blockA12, hα_pos, ↓reduceIte, smul_smul]
      congr 1; ring
    set a := Real.sqrt α
    set θ := Real.arctan2 a s + 2 * Real.pi * (c1 : ℝ)
    set r := (1 / 2 : ℝ) * Real.log (s ^ 2 + α)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hα_pos
    have ha_sq : a ^ 2 = α := Real.sq_sqrt hα_pos.le
    have hf_pos : 0 < s ^ 2 + α := by positivity
    let u := a⁻¹ • V + (1 - p) * e12 hpq21_eq
    have hu_sq : u * u = -1 := by
      dsimp only [u]
      have hcross : ((1 - p) * e12 hpq21_eq) * (a⁻¹ • V) = 0 := by
        rw [mul_smul_comm, ((Commute.one_left _).sub_left (hcomm _)).eq, mul_assoc, h1mp_V,
          mul_zero, smul_zero]
      have h2 : ((1 - p) * e12 hpq21_eq) * ((1 - p) * e12 hpq21_eq) = -(1 - p) := by
        calc ((1 - p) * e12 hpq21_eq) * ((1 - p) * e12 hpq21_eq)
            = ((1 - p) * (1 - p)) * (e12 hpq21_eq * e12 hpq21_eq) := by
              rw [mul_assoc, ← mul_assoc (e12 hpq21_eq),
                ← ((Commute.one_left _).sub_left (hcomm _)).eq, mul_assoc, ← mul_assoc]
          _ = -(1 - p) := by rw [h1mp_sq, e12_21_sq, mul_neg, mul_one]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hVsq,
        smul_mul_assoc, ← mul_assoc V, hV_1mp, zero_mul, smul_zero, add_zero, hcross, zero_add,
        h2, smul_smul]
      have hc : a⁻¹ * a⁻¹ * -α = -1 := by
        have h' : a * a = α := by rw [← pow_two, ha_sq]
        field_simp [ha_pos.ne']
        nlinarith [h']
      rw [hc, neg_smul, one_smul]
      abel
    have hpu : p * u = a⁻¹ • V := by
      dsimp only [u]
      rw [mul_add, mul_smul_comm, hVp, ← mul_assoc, h1mp, zero_mul, add_zero]
    have harg : p * (blockA0 α s D c2 U + (2 : ℝ)⁻¹ • blockA12 α s c1 ((2 : ℝ) • V)) =
        r • p + θ • (p * u) := by
      rw [hA0, hA12, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        mul_smul_comm, hVp, hpu, smul_smul]
      congr 1
      ring_nf
    rw [harg, exp_idem_neg_sq hp (hcomm u) hu_sq r θ, hkill_one_sub2]
    have hexp_r : Real.exp r = Real.sqrt (s ^ 2 + α) := by
      rw [show r = Real.log (Real.sqrt (s ^ 2 + α)) from by
        rw [Real.log_sqrt hf_pos.le]; ring, Real.exp_log (Real.sqrt_pos.mpr hf_pos)]
    have hcos : Real.cos θ = Real.cos (Real.arctan2 a s) := by
      rw [show θ = Real.arctan2 a s + (c1 : ℤ) * (2 * Real.pi) by dsimp [θ]; ring]
      exact Real.cos_add_int_mul_two_pi (Real.arctan2 a s) c1
    have hsin : Real.sin θ = Real.sin (Real.arctan2 a s) := by
      rw [show θ = Real.arctan2 a s + (c1 : ℤ) * (2 * Real.pi) by dsimp [θ]; ring]
      exact Real.sin_add_int_mul_two_pi (Real.arctan2 a s) c1
    have hrad : s ^ 2 + a ^ 2 = s ^ 2 + α := by rw [ha_sq]
    rw [hexp_r, hcos, hsin, ← hrad, Real.norm_mul_cos_arctan2 a s, Real.norm_mul_sin_arctan2 a s,
      hpu, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
  · have hA0 : blockA0 α s D c2 U = algebraMap ℝ _ ((1 / 2 : ℝ) * Real.log (s + Real.sqrt (-α)) +
        (1 / 2 : ℝ) * Real.log (s - Real.sqrt (-α))) := by
      simp [blockA0, hα_neg, hα_neg.not_gt, hs_pos, hf_pos]
    have hA12 : (2 : ℝ)⁻¹ • blockA12 α s c1 ((2 : ℝ) • V) =
        ((Real.sqrt (-α))⁻¹ * Real.artanh (Real.sqrt (-α) / s)) • V := by
      simp only [blockA12, hα_neg, hα_neg.not_gt, hs_pos, hf_pos, ↓reduceIte, and_self, smul_smul]
      congr 1; ring
    set a := Real.sqrt (-α)
    set θ := Real.artanh (a / s)
    set r := (1 / 2 : ℝ) * Real.log (s + a) + (1 / 2 : ℝ) * Real.log (s - a)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hα_neg)
    have ha_sq : a ^ 2 = -α := Real.sq_sqrt (neg_pos.mpr hα_neg).le
    have has : a < s := by nlinarith [sq_nonneg (s - a)]
    have hmem : a / s ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by have : 0 < a / s := div_pos ha_pos hs_pos; linarith, (div_lt_one hs_pos).mpr has⟩
    let u := a⁻¹ • V + (1 - p) * e13 hpq21_eq
    have hu_sq : u * u = 1 := by
      dsimp only [u]
      have hcross : ((1 - p) * e13 hpq21_eq) * (a⁻¹ • V) = 0 := by
        rw [mul_smul_comm, ((Commute.one_left _).sub_left (hcomm _)).eq, mul_assoc, h1mp_V,
          mul_zero, smul_zero]
      have h2 : ((1 - p) * e13 hpq21_eq) * ((1 - p) * e13 hpq21_eq) = 1 - p := by
        calc ((1 - p) * e13 hpq21_eq) * ((1 - p) * e13 hpq21_eq)
            = ((1 - p) * (1 - p)) * (e13 hpq21_eq * e13 hpq21_eq) := by
              rw [mul_assoc, ← mul_assoc (e13 hpq21_eq),
                ← ((Commute.one_left _).sub_left (hcomm _)).eq, mul_assoc, ← mul_assoc]
          _ = 1 - p := by rw [h1mp_sq, e13_21_sq, mul_one]
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hVsq,
        smul_mul_assoc, ← mul_assoc V, hV_1mp, zero_mul, smul_zero, add_zero, hcross, zero_add,
        h2, smul_smul]
      have hc : a⁻¹ * a⁻¹ * -α = 1 := by
        have h' : a * a = -α := by rw [← pow_two, ha_sq]
        field_simp [ha_pos.ne']
        nlinarith [h']
      rw [hc, one_smul]
      abel
    have hpu : p * u = a⁻¹ • V := by
      dsimp only [u]
      rw [mul_add, mul_smul_comm, hVp, ← mul_assoc, h1mp, zero_mul, add_zero]
    have harg : p * (blockA0 α s D c2 U + (2 : ℝ)⁻¹ • blockA12 α s c1 ((2 : ℝ) • V)) =
        r • p + θ • (p * u) := by
      rw [hA0, hA12, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        mul_smul_comm, hVp, hpu, smul_smul]
      congr 1
      ring_nf
    rw [harg, exp_idem_pos_sq hp (hcomm u) hu_sq r θ, hkill_one_sub2]
    have hr_eq : r = (1 / 2 : ℝ) * Real.log (s ^ 2 + α) :=
      half_log_add_eq_half_log_det hα_neg hs_pos hf_pos
    have hexp_r : Real.exp r = Real.sqrt (s ^ 2 + α) := by
      rw [hr_eq, show (1 / 2 : ℝ) * Real.log (s ^ 2 + α) =
        Real.log (Real.sqrt (s ^ 2 + α)) from by
        rw [Real.log_sqrt hf_pos.le]; ring, Real.exp_log (Real.sqrt_pos.mpr hf_pos)]
    have h1sub : Real.sqrt (1 - (a / s) ^ 2) = Real.sqrt (s ^ 2 + α) / s := by
      have heq : 1 - (a / s) ^ 2 = (s ^ 2 + α) / s ^ 2 := by
        field_simp [hs_pos.ne']
        nlinarith [ha_sq]
      rw [heq, Real.sqrt_div hf_pos.le, Real.sqrt_sq hs_pos.le]
    have hne_f : Real.sqrt (s ^ 2 + α) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
    rw [hexp_r, Real.cosh_artanh hmem, Real.sinh_artanh hmem, h1sub, hpu, smul_smul]
    congr 1
    · congr 1; field_simp [hne_f, hs_pos.ne']
    · have hsc : Real.sqrt (s ^ 2 + α) * (a / s / (Real.sqrt (s ^ 2 + α) / s)) * a⁻¹ = 1 := by
        field_simp [hne_f, hs_pos.ne', ha_pos.ne']
      rw [hsc, one_smul]
  · by_cases hD_true : D
    · have hV0 : V = 0 := hD hD_true
      have hA0 : blockA0 0 s D c2 U = algebraMap ℝ _ (Real.log s) +
          (2 * Real.pi * (c2 : ℝ)) • U := by
        simp [blockA0, hs_pos, hD_true]
      have hA12 : (2 : ℝ)⁻¹ • blockA12 0 s c1 ((2 : ℝ) • V) = 0 := by
        simp [hV0, blockA12]
      have harg : p * (blockA0 0 s D c2 U + (2 : ℝ)⁻¹ • blockA12 0 s c1 ((2 : ℝ) • V)) =
          Real.log s • p + (2 * Real.pi * (c2 : ℝ)) • (p * U) := by
        rw [hA0, hA12, add_zero, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          mul_smul_comm]
      rw [harg, exp_idem_neg_sq hp (hcomm U) hU, hkill_one_sub2, Real.exp_log hs_pos]
      have hc : Real.cos (2 * Real.pi * (c2 : ℝ)) = 1 := by
        rw [show 2 * Real.pi * (c2 : ℝ) = 0 + (c2 : ℤ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
      have hs' : Real.sin (2 * Real.pi * (c2 : ℝ)) = 0 := by
        rw [show 2 * Real.pi * (c2 : ℝ) = 0 + (c2 : ℤ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_zero]
      rw [hc, hs', mul_one, mul_zero, zero_smul, add_zero, hV0, add_zero]
    · have hA0 : blockA0 0 s D c2 U = algebraMap ℝ _ (Real.log s) := by
        simp [blockA0, hs_pos, hD_true]
      have hA12 : (2 : ℝ)⁻¹ • blockA12 0 s c1 ((2 : ℝ) • V) = s⁻¹ • V := by
        simp only [blockA12, lt_irrefl (0 : ℝ), ↓reduceIte, hs_pos, smul_smul]
        congr 1; ring
      have harg : p * (blockA0 0 s D c2 U + (2 : ℝ)⁻¹ • blockA12 0 s c1 ((2 : ℝ) • V)) =
          Real.log s • p + s⁻¹ • V := by
        rw [hA0, hA12, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          mul_smul_comm, hVp]
      have hpn : p * (s⁻¹ • V) = s⁻¹ • V := by rw [mul_smul_comm, hVp]
      have hnp : (s⁻¹ • V) * p = s⁻¹ • V := by rw [smul_mul_assoc, hVp_r]
      have hn : (s⁻¹ • V) * (s⁻¹ • V) = 0 := by
        rw [smul_mul_assoc, mul_smul_comm, hVsq, neg_zero, zero_smul, smul_zero, smul_zero]
      rw [harg, exp_idem_zero_sq hp hpn hnp hn (Real.log s), Real.exp_log hs_pos, smul_add,
        mul_add, mul_add, h1mp, zero_add, mul_smul_comm, hp, mul_smul_comm, hpn, smul_smul,
        mul_inv_cancel₀ hs_pos.ne', one_smul]
  · have hV0 : V = 0 := hD hD_true
    have hA0 : blockA0 0 s D c2 U =
        algebraMap ℝ _ (Real.log (-s)) + (Real.pi + 2 * Real.pi * (c2 : ℝ)) • U := by
      simp [blockA0, hs_neg, hs_neg.not_gt, hD_true]
    have hA12 : (2 : ℝ)⁻¹ • blockA12 0 s c1 ((2 : ℝ) • V) = 0 := by
      simp [hV0, blockA12]
    have harg : p * (blockA0 0 s D c2 U + (2 : ℝ)⁻¹ • blockA12 0 s c1 ((2 : ℝ) • V)) =
        Real.log (-s) • p + (Real.pi + 2 * Real.pi * (c2 : ℝ)) • (p * U) := by
      rw [hA0, hA12, add_zero, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        mul_smul_comm]
    rw [harg, exp_idem_neg_sq hp (hcomm U) hU, hkill_one_sub2, Real.exp_log (neg_pos.mpr hs_neg)]
    have hc : Real.cos (Real.pi + 2 * Real.pi * (c2 : ℝ)) = -1 := by
      rw [show Real.pi + 2 * Real.pi * (c2 : ℝ) = Real.pi + (c2 : ℤ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
    have hs' : Real.sin (Real.pi + 2 * Real.pi * (c2 : ℝ)) = 0 := by
      rw [show Real.pi + 2 * Real.pi * (c2 : ℝ) = Real.pi + (c2 : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi]
    rw [hc, hs', mul_neg_one, neg_neg, mul_zero, zero_smul, add_zero, hV0, add_zero]

private lemma pPlus21_mul_A (A : CliffordAlgebra (realCliffordForm 2 1)) :
    pPlus21 * A = (coeff0 hpq21_eq A + coeff123 hpq21_eq A) • pPlus21 +
      pPlus21 * vbvPart hpq21_eq A := by
  conv_lhs => rw [grade_decomp hpq21_eq A]
  rw [scalPart_apply, pseudoPart_apply,
    add_assoc (algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) (coeff0 hpq21_eq A)),
    ← vbvPart_apply, mul_add, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    mul_smul_comm, pPlus21_mul_volI, add_smul]
  abel

private lemma pMinus21_mul_A (A : CliffordAlgebra (realCliffordForm 2 1)) :
    pMinus21 * A = (coeff0 hpq21_eq A - coeff123 hpq21_eq A) • pMinus21 +
      pMinus21 * vbvPart hpq21_eq A := by
  conv_lhs => rw [grade_decomp hpq21_eq A]
  rw [scalPart_apply, pseudoPart_apply,
    add_assoc (algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 1)) (coeff0 hpq21_eq A)),
    ← vbvPart_apply, mul_add, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    mul_smul_comm, pMinus21_mul_volI, smul_neg, sub_smul]
  abel

/-- Exponentiation of `log21Full` recovers `A` whenever `cl21Exists A` holds and
`UP² = UM² = -1`. -/
theorem theorem51_exp_eq {A UP UM : CliffordAlgebra (realCliffordForm 2 1)}
    (hA : cl21Exists A) (hUP : UP * UP = -1) (hUM : UM * UM = -1)
    (c1p c1m c2p c2m : ℤ) :
    NormedSpace.exp (log21Full A c1p c1m c2p c2m UP UM) = A := by
  rw [log21Full_eq_idem_split, ← one_sub_pPlus21]
  rw [exp_idem_split pPlus21_mul_self (commute_pPlus21 _) (commute_pPlus21 _), one_sub_pPlus21]
  have h1 : (1 + volI hpq21_eq) * vbvPart hpq21_eq A =
      (2 : ℝ) • (pPlus21 * vbvPart hpq21_eq A) := by
    rw [← two_smul_pPlus21, smul_mul_assoc]
  have h2 : (1 - volI hpq21_eq) * vbvPart hpq21_eq A =
      (2 : ℝ) • (pMinus21 * vbvPart hpq21_eq A) := by
    rw [← two_smul_pMinus21, smul_mul_assoc]
  have hp_sq : (pPlus21 * vbvPart hpq21_eq A) * (pPlus21 * vbvPart hpq21_eq A) =
      (-aPlusSq21 A) • pPlus21 := by
    rw [← pow_two, pPlus21_mul_vbvPart_sq]
  have hm_sq : (pMinus21 * vbvPart hpq21_eq A) * (pMinus21 * vbvPart hpq21_eq A) =
      (-aMinusSq21 A) • pMinus21 := by
    rw [← pow_two, pMinus21_mul_vbvPart_sq]
  have hp_bv : pPlus21 * (pPlus21 * vbvPart hpq21_eq A) = pPlus21 * vbvPart hpq21_eq A := by
    rw [← mul_assoc, pPlus21_mul_self]
  have hm_bv : pMinus21 * (pMinus21 * vbvPart hpq21_eq A) = pMinus21 * vbvPart hpq21_eq A := by
    rw [← mul_assoc, pMinus21_mul_self]
  have hp_exp := p_mul_exp_block pPlus21_mul_self commute_pPlus21 hUP c1p c2p hp_bv hp_sq
    (fun h ↦ (D_plus21_iff_pPlus21_mul_vbvPart_eq_zero A).mp h) hA.1
  have hm_exp := p_mul_exp_block pMinus21_mul_self commute_pMinus21 hUM c1m c2m hm_bv hm_sq
    (fun h ↦ (D_minus21_iff_pMinus21_mul_vbvPart_eq_zero A).mp h) hA.2
  rw [← log21_A0Plus, ← h1, ← log21_A12Plus] at hp_exp
  rw [← log21_A0Minus, ← h2, ← log21_A12Minus] at hm_exp
  rw [hp_exp, hm_exp, ← pPlus21_mul_A, ← pMinus21_mul_A, ← add_mul, pPlus21_add_pMinus21, one_mul]

private lemma tendsto_p_mul_exp_blockReg
    {p V U : CliffordAlgebra (realCliffordForm 2 1)}
    (hp : p * p = p) (hcomm : ∀ z, Commute p z) (hU : U * U = -1)
    {α s : ℝ} {D : Prop} [Decidable D] (c1 c2 : ℤ)
    (hVp : p * V = V) (hVsq : V * V = (-α) • p) (hD : D → V = 0)
    (hex : cl21BlockRegExists α s D) :
    Tendsto (fun x : ℝ ↦
        p * NormedSpace.exp (blockA0Reg α s D c2 U x +
          (2 : ℝ)⁻¹ • blockA12 α s c1 ((2 : ℝ) • V)))
      (𝓝[>] 0) (𝓝 (s • p + V)) := by
  by_cases hzero : α = 0 ∧ s = 0 ∧ D
  · rcases hzero with ⟨rfl, rfl, hD_true⟩
    have hV0 : V = 0 := hD hD_true
    have h1mp : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    have hEq : ∀ᶠ x : ℝ in 𝓝[>] 0,
        p * NormedSpace.exp (blockA0Reg 0 0 D c2 U x +
            (2 : ℝ)⁻¹ • blockA12 0 0 c1 ((2 : ℝ) • V)) =
          x • (Real.cos (Real.pi + 2 * Real.pi * (c2 : ℝ)) • p +
            Real.sin (Real.pi + 2 * Real.pi * (c2 : ℝ)) • (p * U)) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hA0 : blockA0Reg 0 0 D c2 U x =
          algebraMap ℝ _ (Real.log x) + (Real.pi + 2 * Real.pi * (c2 : ℝ)) • U := by
        simp [blockA0Reg, hD_true]
      have hA12 : (2 : ℝ)⁻¹ • blockA12 0 0 c1 ((2 : ℝ) • V) = 0 := by
        simp [blockA12]
      set X := blockA0Reg 0 0 D c2 U x + (2 : ℝ)⁻¹ • blockA12 0 0 c1 ((2 : ℝ) • V)
      have harg : p * X =
          Real.log x • p + (Real.pi + 2 * Real.pi * (c2 : ℝ)) • (p * U) := by
        dsimp only [X]
        rw [hA0, hA12, add_zero, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          mul_smul_comm]
      rw [p_mul_exp_eq_p_mul_exp_p hp hcomm X, harg, exp_idem_neg_sq hp (hcomm U) hU,
        mul_add, mul_add, h1mp, zero_add, mul_smul_comm, hp, mul_smul_comm, ← mul_assoc, hp,
        Real.exp_log hx, smul_add, smul_smul, smul_smul]
    have hcont : Continuous fun x : ℝ ↦
        x • (Real.cos (Real.pi + 2 * Real.pi * (c2 : ℝ)) • p +
          Real.sin (Real.pi + 2 * Real.pi * (c2 : ℝ)) • (p * U)) :=
      continuous_id.smul continuous_const
    have hlim : Tendsto (fun x : ℝ ↦
        x • (Real.cos (Real.pi + 2 * Real.pi * (c2 : ℝ)) • p +
          Real.sin (Real.pi + 2 * Real.pi * (c2 : ℝ)) • (p * U))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htarget : (0 : ℝ) • p + V = 0 := by rw [zero_smul, zero_add, hV0]
    rw [htarget]
    exact hlim.congr' (EventuallyEq.symm hEq)
  · have hex' : cl21BlockExists α s D := by
      rcases hex with h1 | h2
      · exact h1
      · exact absurd h2 hzero
    have hconst : ∀ x : ℝ,
        p * NormedSpace.exp (blockA0Reg α s D c2 U x +
          (2 : ℝ)⁻¹ • blockA12 α s c1 ((2 : ℝ) • V)) = s • p + V := fun x ↦ by
      have hreg : blockA0Reg α s D c2 U x = blockA0 α s D c2 U := by
        simp [blockA0Reg, hzero]
      rw [hreg]
      exact p_mul_exp_block hp hcomm hU c1 c2 hVp hVsq hD hex'
    simp_rw [hconst]
    exact tendsto_const_nhds

/-- Regularized `log(0₊)` limit theorem: for boundary nilpotent blocks
(`a_±^(2) = 0 ∧ s = 0 ∧ D_±`), `exp (log21Reg A ... x) → A` as `x → 0⁺`. -/
theorem theorem51_tendsto_zero {A UP UM : CliffordAlgebra (realCliffordForm 2 1)}
    (hA : cl21RegExists A) (hUP : UP * UP = -1) (hUM : UM * UM = -1)
    (c1p c1m c2p c2m : ℤ) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (log21Reg A c1p c1m c2p c2m UP UM x))
      (𝓝[>] 0) (𝓝 A) := by
  have h1 : (1 + volI hpq21_eq) * vbvPart hpq21_eq A =
      (2 : ℝ) • (pPlus21 * vbvPart hpq21_eq A) := by
    rw [← two_smul_pPlus21, smul_mul_assoc]
  have h2 : (1 - volI hpq21_eq) * vbvPart hpq21_eq A =
      (2 : ℝ) • (pMinus21 * vbvPart hpq21_eq A) := by
    rw [← two_smul_pMinus21, smul_mul_assoc]
  have hp_sq : (pPlus21 * vbvPart hpq21_eq A) * (pPlus21 * vbvPart hpq21_eq A) =
      (-aPlusSq21 A) • pPlus21 := by
    rw [← pow_two, pPlus21_mul_vbvPart_sq]
  have hm_sq : (pMinus21 * vbvPart hpq21_eq A) * (pMinus21 * vbvPart hpq21_eq A) =
      (-aMinusSq21 A) • pMinus21 := by
    rw [← pow_two, pMinus21_mul_vbvPart_sq]
  have hp_bv : pPlus21 * (pPlus21 * vbvPart hpq21_eq A) = pPlus21 * vbvPart hpq21_eq A := by
    rw [← mul_assoc, pPlus21_mul_self]
  have hm_bv : pMinus21 * (pMinus21 * vbvPart hpq21_eq A) = pMinus21 * vbvPart hpq21_eq A := by
    rw [← mul_assoc, pMinus21_mul_self]
  have hp_lim := tendsto_p_mul_exp_blockReg pPlus21_mul_self commute_pPlus21 hUP c1p c2p hp_bv
    hp_sq (fun h ↦ (D_plus21_iff_pPlus21_mul_vbvPart_eq_zero A).mp h) hA.1
  have hm_lim := tendsto_p_mul_exp_blockReg pMinus21_mul_self commute_pMinus21 hUM c1m c2m hm_bv
    hm_sq (fun h ↦ (D_minus21_iff_pMinus21_mul_vbvPart_eq_zero A).mp h) hA.2
  have hp_lim' : Tendsto (fun x : ℝ ↦
      pPlus21 * NormedSpace.exp (log21_A0PlusReg A c2p UP x + (2 : ℝ)⁻¹ • log21_A12Plus A c1p))
      (𝓝[>] 0) (𝓝 ((coeff0 hpq21_eq A + coeff123 hpq21_eq A) • pPlus21 +
        pPlus21 * vbvPart hpq21_eq A)) := by
    simpa only [log21_A0PlusReg, log21_A12Plus, h1] using hp_lim
  have hm_lim' : Tendsto (fun x : ℝ ↦
      pMinus21 * NormedSpace.exp
        (log21_A0MinusReg A c2m UM x + (2 : ℝ)⁻¹ • log21_A12Minus A c1m))
      (𝓝[>] 0) (𝓝 ((coeff0 hpq21_eq A - coeff123 hpq21_eq A) • pMinus21 +
        pMinus21 * vbvPart hpq21_eq A)) := by
    simpa only [log21_A0MinusReg, log21_A12Minus, h2] using hm_lim
  have hsum := hp_lim'.add hm_lim'
  have hA_eq : (coeff0 hpq21_eq A + coeff123 hpq21_eq A) • pPlus21 +
        pPlus21 * vbvPart hpq21_eq A +
      ((coeff0 hpq21_eq A - coeff123 hpq21_eq A) • pMinus21 +
        pMinus21 * vbvPart hpq21_eq A) = A := by
    rw [← pPlus21_mul_A, ← pMinus21_mul_A, ← add_mul, pPlus21_add_pMinus21, one_mul]
  rw [hA_eq] at hsum
  refine hsum.congr fun x ↦ ?_
  rw [log21Reg_eq_idem_split, ← one_sub_pPlus21,
    exp_idem_split pPlus21_mul_self (commute_pPlus21 _) (commute_pPlus21 _), one_sub_pPlus21]

end Cl21MainTheorems

/-! ### Square-Root Bridge Quantities `b_S`, `b_I` -/

section Cl21SqrtBridge

/-- Symmetric mean `b_S = (1/2)(f₊ + f₋)` of the `Cl(2, 1)` determinant factors. -/
noncomputable def bS21 (A : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  (1 / 2 : ℝ) * (fPlus21 A + fMinus21 A)

/-- Antisymmetric half-difference `b_I = (1/2)(f₊ - f₋)` of the `Cl(2, 1)` determinant factors. -/
noncomputable def bI21 (A : CliffordAlgebra (realCliffordForm 2 1)) : ℝ :=
  (1 / 2 : ℝ) * (fPlus21 A - fMinus21 A)

/-- Definitional unfolding of `bS21`. -/
theorem bS21_def (A : CliffordAlgebra (realCliffordForm 2 1)) :
    bS21 A = (1 / 2 : ℝ) * (fPlus21 A + fMinus21 A) := (rfl)

/-- Definitional unfolding of `bI21`. -/
theorem bI21_def (A : CliffordAlgebra (realCliffordForm 2 1)) :
    bI21 A = (1 / 2 : ℝ) * (fPlus21 A - fMinus21 A) := (rfl)

/-- Square-root bridge identity: when `f₊ ≥ 0` and `f₋ ≥ 0`,
`b_S - √(Det A) = (1/2)(√f₋ - √f₊)²`. -/
theorem bS21_sub_sqrt_detCoeff {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hp : 0 ≤ fPlus21 A) (hm : 0 ≤ fMinus21 A) :
    bS21 A - Real.sqrt (detCoeff (p := 2) (q := 1) (by decide) A) =
      (1 / 2 : ℝ) * (Real.sqrt (fMinus21 A) - Real.sqrt (fPlus21 A)) ^ 2 := by
  rw [bS21_def, cl21_detCoeff_eq_factorized, Real.sqrt_mul hp]
  have hsp : Real.sqrt (fPlus21 A) ^ 2 = fPlus21 A := Real.sq_sqrt hp
  have hsm : Real.sqrt (fMinus21 A) ^ 2 = fMinus21 A := Real.sq_sqrt hm
  nlinarith [hsp, hsm]

/-- Whenever `f₊ ≥ 0` and `f₋ ≥ 0`, the square-root condition `b_S - √(Det A) ≥ 0` holds. -/
theorem bS21_sub_sqrt_detCoeff_nonneg {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hp : 0 ≤ fPlus21 A) (hm : 0 ≤ fMinus21 A) :
    0 ≤ bS21 A - Real.sqrt (detCoeff (p := 2) (q := 1) (by decide) A) := by
  rw [bS21_sub_sqrt_detCoeff hp hm]
  positivity

/-- Equality `b_S - √(Det A) = 0` holds iff `f₊ = f₋` (assuming `f₊ ≥ 0, f₋ ≥ 0`). -/
theorem bS21_sub_sqrt_detCoeff_eq_zero_iff {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hp : 0 ≤ fPlus21 A) (hm : 0 ≤ fMinus21 A) :
    bS21 A - Real.sqrt (detCoeff (p := 2) (q := 1) (by decide) A) = 0 ↔
      fPlus21 A = fMinus21 A := by
  rw [bS21_sub_sqrt_detCoeff hp hm, mul_eq_zero, or_iff_right (by norm_num),
    sq_eq_zero_iff, sub_eq_zero, Real.sqrt_inj hm hp, eq_comm]

/-- Corrected bound from `f₊ ≥ 0`: `-a₊^(2) ≤ (a₀ + a₁₂₃)²`. -/
theorem neg_aPlusSq21_le_sq_of_fPlus21_nonneg {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hp : 0 ≤ fPlus21 A) :
    -aPlusSq21 A ≤ (coeff0 (p := 2) (q := 1) (by decide) A +
      coeff123 (p := 2) (q := 1) (by decide) A) ^ 2 := by
  rw [fPlus21_def] at hp; linarith

/-- Corrected bound from `f₋ ≥ 0`: `-a₋^(2) ≤ (a₀ - a₁₂₃)²`. -/
theorem neg_aMinusSq21_le_sq_of_fMinus21_nonneg {A : CliffordAlgebra (realCliffordForm 2 1)}
    (hm : 0 ≤ fMinus21 A) :
    -aMinusSq21 A ≤ (coeff0 (p := 2) (q := 1) (by decide) A -
      coeff123 (p := 2) (q := 1) (by decide) A) ^ 2 := by
  rw [fMinus21_def] at hm; linarith

/-- Determinant bridge identity `b_S² - b_I² = Det A`. -/
theorem bS21_sq_sub_bI21_sq (A : CliffordAlgebra (realCliffordForm 2 1)) :
    bS21 A ^ 2 - bI21 A ^ 2 = detCoeff (p := 2) (q := 1) (by decide) A := by
  rw [bS21_def, bI21_def, cl21_detCoeff_eq_factorized]
  ring

end Cl21SqrtBridge

end Papers.arxiv_2305_09469

end
