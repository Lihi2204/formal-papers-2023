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
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Multivector Logarithm in `Cl(0, 3)`: Generic Formula, Special Cases, and Periodicity

Formalizes Sections 3.1–3.3 of `arXiv:2305.09469` for the anti-Euclidean algebra `Cl(0, 3)`:
* Idempotent split `pPlus03 = (1 + I) / 2`, `pMinus03 = (1 - I) / 2` and quaternion-block
  squaring identities for `(1 ± I)(ba + cA)`.
* Theorem 3.1 (`theoremCl03_generic`): coordinate-free generic logarithm `log03Generic` for
  `a₊ ≠ 0` and `a₋ ≠ 0`.
* Special cases (`theoremCl03_full`, `cl03_mem_range_exp_iff`, `tendsto_log03Reg`): piecewise
  formula `log03Full` covering `a₊ = 0` / `a₋ = 0` (`a₀ ± a₁₂₃ ⋛ 0`), exact characterization of
  `Set.range NormedSpace.exp` as `detCoeff ≠ 0`, regularized `log(0₊)` limit `tendsto_log03Reg`,
  and the `arctan2(a, s) / a → 1 / s` limit.
* Section 3.3 (`freeParameters`): discrete periodicity multivector `freeMVCl03`,
  `exp (freeMVCl03 A c₁₊ c₁₋) = 1`, and `[log03Generic A 0 0, freeMVCl03 A c₁₊ c₁₋] = 0`.

## Main declarations

* `pPlus03`, `pMinus03`, `exp_cl03_idem_split`: orthogonal central idempotents and exponential.
* `unitVec03`, `unitBiv03`: parameterized unit vectors and unit bivectors in `Cl(0, 3)`.
* `log03_A0Plus`, `log03_A0Minus`, `log03_A12Plus`, `log03_A12Minus`, `log03Generic`,
  `theoremCl03_generic`: generic logarithm formula and proof.
* `log03Full`, `log03Reg`, `theoremCl03_full`, `cl03_mem_range_exp_iff`, `tendsto_log03Reg`,
  `tendsto_arctan2_div_self`: full logarithm formula, exponential image, and limits.
* `freeMVCl03`, `freeMVCl03_exp_eq_one`, `commute_log03Generic_freeMVCl03`,
  `log03Generic_eq_add_freeMVCl03`: multivaluedness and free multivector.

## Source correspondence

Corresponds to Sections 3.1–3.3 (`sec:Cl03`, `allCasesCl03`, `spacialCL04`, `freeParameters`) of
A. Acus and A. Dargys, `arXiv:2305.09469`.

## Formalization Notes

* Footnotes / prose (`logarithm3D.tex:505-506, 515-517`): claims `Det A = 0` occurs only for
  `A = 0` and that every `Cl(0, 3)` multivector has a logarithm; `1 + I ≠ 0` has `detCoeff = 0`
  and lies outside `Set.range NormedSpace.exp` (`one_add_volI_cl03_notMem_range_exp`).
* Section 3.2 (`logarithm3D.tex:579`): writes `u₂³` for `u₃²` in the denominator of `û`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology
open scoped Quaternion

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Idempotent Split and Quaternion-Block Identities in `Cl(0, 3)` -/

section IdempotentSplit

/-- Central idempotent `p₊ = (1 + I) / 2` projecting onto the `(a₀ + a₁₂₃, a₊)` block. -/
noncomputable def pPlus03 : CliffordAlgebra (realCliffordForm 0 3) :=
  (2 : ℝ)⁻¹ • (1 + volI (p := 0) (q := 3) rfl)

/-- Central idempotent `p₋ = (1 - I) / 2` projecting onto the `(a₀ - a₁₂₃, a₋)` block. -/
noncomputable def pMinus03 : CliffordAlgebra (realCliffordForm 0 3) :=
  (2 : ℝ)⁻¹ • (1 - volI (p := 0) (q := 3) rfl)

/-- Definitional unfolding of `pPlus03`. -/
theorem pPlus03_def :
    pPlus03 = (2 : ℝ)⁻¹ • (1 + volI (p := 0) (q := 3) rfl) :=
  (rfl)

/-- Definitional unfolding of `pMinus03`. -/
theorem pMinus03_def :
    pMinus03 = (2 : ℝ)⁻¹ • (1 - volI (p := 0) (q := 3) rfl) :=
  (rfl)

@[simp]
theorem cl03EquivQuatProd_pPlus03 : cl03EquivQuatProd pPlus03 = (0, 1) := by
  rw [pPlus03_def, map_smul, map_add, map_one, cl03EquivQuatProd_volI]
  ext <;> simp; norm_num

@[simp]
theorem cl03EquivQuatProd_pMinus03 : cl03EquivQuatProd pMinus03 = (1, 0) := by
  rw [pMinus03_def, map_smul, map_sub, map_one, cl03EquivQuatProd_volI]
  ext <;> simp; norm_num

@[simp]
theorem pPlus03_mul_self : pPlus03 * pPlus03 = pPlus03 := by
  apply cl03EquivQuatProd.injective
  simp

@[simp]
theorem pMinus03_mul_self : pMinus03 * pMinus03 = pMinus03 := by
  apply cl03EquivQuatProd.injective
  simp

@[simp]
theorem pPlus03_add_pMinus03 : pPlus03 + pMinus03 = 1 := by
  apply cl03EquivQuatProd.injective
  ext <;> simp

@[simp]
theorem one_sub_pPlus03 : 1 - pPlus03 = pMinus03 := by
  apply cl03EquivQuatProd.injective
  ext <;> simp

@[simp]
theorem one_sub_pMinus03 : 1 - pMinus03 = pPlus03 := by
  apply cl03EquivQuatProd.injective
  ext <;> simp

@[simp]
theorem pPlus03_mul_pMinus03 : pPlus03 * pMinus03 = 0 := by
  apply cl03EquivQuatProd.injective
  simp

@[simp]
theorem pMinus03_mul_pPlus03 : pMinus03 * pPlus03 = 0 := by
  apply cl03EquivQuatProd.injective
  simp

/-- `pPlus03` commutes with every element of `Cl(0, 3)`. -/
theorem commute_pPlus03 (x : CliffordAlgebra (realCliffordForm 0 3)) :
    Commute pPlus03 x := by
  rw [pPlus03_def]
  exact ((Commute.one_left x).add_left (commute_volI rfl x)).smul_left _

/-- `pMinus03` commutes with every element of `Cl(0, 3)`. -/
theorem commute_pMinus03 (x : CliffordAlgebra (realCliffordForm 0 3)) :
    Commute pMinus03 x := by
  rw [pMinus03_def]
  exact ((Commute.one_left x).sub_left (commute_volI rfl x)).smul_left _

private theorem cl03EquivQuatProd_vbvPart (A : CliffordAlgebra (realCliffordForm 0 3)) :
    cl03EquivQuatProd (vbvPart (p := 0) (q := 3) rfl A) =
      (⟨0, coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A,
          coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A,
          coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A⟩,
       ⟨0, coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A,
          coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A,
          -coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A⟩) := by
  have he12 : cl03EquivQuatProd (e12 (p := 0) (q := 3) rfl) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
    rw [e12_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2]; ext <;> simp
  have he13 : cl03EquivQuatProd (e13 (p := 0) (q := 3) rfl) =
      (⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩) := by
    rw [e13_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e3]; ext <;> simp
  have he23 : cl03EquivQuatProd (e23 (p := 0) (q := 3) rfl) =
      (⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩) := by
    rw [e23_def, map_mul, cl03EquivQuatProd_e2, cl03EquivQuatProd_e3]; ext <;> simp
  rw [vbvPart_apply, vecPart_apply, bivPart_apply]
  simp only [map_add, map_smul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2,
    cl03EquivQuatProd_e3, he12, he13, he23]
  ext <;> simp <;> ring

private theorem aPlus03_sq_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 A ^ 2 =
      (coeff3 (p := 0) (q := 3) rfl A - coeff12 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A) ^ 2 := by
  convert (aPlus03_sq A).trans (aPlusSq03_eq A)

private theorem aMinus03_sq_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinus03 A ^ 2 =
      (coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A) ^ 2 +
      (coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A) ^ 2 := by
  convert (aMinus03_sq A).trans (aMinusSq03_eq A)

/-- Fundamental `+` block square identity: `(p₊ * (ba + cA))² = -a₊² • p₊`. -/
theorem pPlus03_mul_vbvPart_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) *
      (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) =
        -(aPlus03 A ^ 2) • pPlus03 := by
  apply cl03EquivQuatProd.injective
  simp only [map_mul, map_smul, cl03EquivQuatProd_pPlus03, cl03EquivQuatProd_vbvPart,
    aPlus03_sq_eq]
  ext <;> simp <;> ring

/-- Fundamental `-` block square identity: `(p₋ * (ba + cA))² = -a₋² • p₋`. -/
theorem pMinus03_mul_vbvPart_sq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) *
      (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) =
        -(aMinus03 A ^ 2) • pMinus03 := by
  apply cl03EquivQuatProd.injective
  simp only [map_mul, map_smul, cl03EquivQuatProd_pMinus03, cl03EquivQuatProd_vbvPart,
    aMinus03_sq_eq]
  ext <;> simp <;> ring

/-- `a₊(A) = 0` if and only if `(1 + I)(ba + cA) = 0`. -/
theorem aPlus03_eq_zero_iff (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aPlus03 A = 0 ↔
      (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A = 0 := by
  have h1 : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pPlus03_def, smul_mul_assoc, smul_smul]; norm_num
  rw [h1, smul_eq_zero]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  simp only [h2ne, false_or]
  have hp_iff : pPlus03 * vbvPart (p := 0) (q := 3) rfl A = 0 ↔
      cl03EquivQuatProd (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; exact cl03EquivQuatProd.injective (by simpa using h)
  rw [hp_iff, map_mul, cl03EquivQuatProd_pPlus03, cl03EquivQuatProd_vbvPart]
  have ha_iff : aPlus03 A = 0 ↔ aPlus03 A ^ 2 = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; exact sq_eq_zero_iff.mp h
  rw [ha_iff, aPlus03_sq_eq]
  constructor
  · intro h
    have h1' : (coeff3 (p := 0) (q := 3) rfl A - coeff12 (p := 0) (q := 3) rfl A) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A),
        sq_nonneg (coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A)]
    have h2' : (coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coeff3 (p := 0) (q := 3) rfl A - coeff12 (p := 0) (q := 3) rfl A),
        sq_nonneg (coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A)]
    have h3' : (coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coeff3 (p := 0) (q := 3) rfl A - coeff12 (p := 0) (q := 3) rfl A),
        sq_nonneg (coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A)]
    have c1 : coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A = 0 :=
      sq_eq_zero_iff.mp h3'
    have c2 : coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A = 0 :=
      sq_eq_zero_iff.mp h2'
    have c3 : coeff3 (p := 0) (q := 3) rfl A - coeff12 (p := 0) (q := 3) rfl A = 0 :=
      sq_eq_zero_iff.mp h1'
    ext <;> simp [c1, c2]
    linarith [c3]
  · intro h
    have h1' : coeff1 (p := 0) (q := 3) rfl A - coeff23 (p := 0) (q := 3) rfl A = 0 := by
      simpa using congrArg (fun p : ℍ[ℝ] × ℍ[ℝ] ↦ p.2.imI) h
    have h2' : coeff2 (p := 0) (q := 3) rfl A + coeff13 (p := 0) (q := 3) rfl A = 0 := by
      simpa using congrArg (fun p : ℍ[ℝ] × ℍ[ℝ] ↦ p.2.imJ) h
    have h3' : -coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A = 0 := by
      simpa using congrArg (fun p : ℍ[ℝ] × ℍ[ℝ] ↦ p.2.imK) h
    have h3'' : coeff3 (p := 0) (q := 3) rfl A - coeff12 (p := 0) (q := 3) rfl A = 0 := by
      linarith
    rw [h1', h2', h3'']; norm_num

/-- `a₋(A) = 0` if and only if `(1 - I)(ba + cA) = 0`. -/
theorem aMinus03_eq_zero_iff (A : CliffordAlgebra (realCliffordForm 0 3)) :
    aMinus03 A = 0 ↔
      (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A = 0 := by
  have h1 : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pMinus03_def, smul_mul_assoc, smul_smul]; norm_num
  rw [h1, smul_eq_zero]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  simp only [h2ne, false_or]
  have hp_iff : pMinus03 * vbvPart (p := 0) (q := 3) rfl A = 0 ↔
      cl03EquivQuatProd (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; exact cl03EquivQuatProd.injective (by simpa using h)
  rw [hp_iff, map_mul, cl03EquivQuatProd_pMinus03, cl03EquivQuatProd_vbvPart]
  have ha_iff : aMinus03 A = 0 ↔ aMinus03 A ^ 2 = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; exact sq_eq_zero_iff.mp h
  rw [ha_iff, aMinus03_sq_eq]
  constructor
  · intro h
    have h1' : (coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A),
        sq_nonneg (coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A)]
    have h2' : (coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A),
        sq_nonneg (coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A)]
    have h3' : (coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A),
        sq_nonneg (coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A)]
    have c1 : coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A = 0 :=
      sq_eq_zero_iff.mp h3'
    have c2 : coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A = 0 :=
      sq_eq_zero_iff.mp h2'
    have c3 : coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A = 0 :=
      sq_eq_zero_iff.mp h1'
    ext <;> simp [c1, c2, c3]
  · intro h
    have h1' : coeff1 (p := 0) (q := 3) rfl A + coeff23 (p := 0) (q := 3) rfl A = 0 := by
      simpa using congrArg (fun p : ℍ[ℝ] × ℍ[ℝ] ↦ p.1.imI) h
    have h2' : coeff2 (p := 0) (q := 3) rfl A - coeff13 (p := 0) (q := 3) rfl A = 0 := by
      simpa using congrArg (fun p : ℍ[ℝ] × ℍ[ℝ] ↦ p.1.imJ) h
    have h3' : coeff3 (p := 0) (q := 3) rfl A + coeff12 (p := 0) (q := 3) rfl A = 0 := by
      simpa using congrArg (fun p : ℍ[ℝ] × ℍ[ℝ] ↦ p.1.imK) h
    rw [h1', h2', h3']; norm_num

/-- `a₊(A) = 0` if and only if `p₊ * (ba + cA) = 0`. -/
theorem pPlus03_mul_vbvPart_eq_zero_iff (A : CliffordAlgebra (realCliffordForm 0 3)) :
    pPlus03 * vbvPart (p := 0) (q := 3) rfl A = 0 ↔ aPlus03 A = 0 := by
  rw [aPlus03_eq_zero_iff]
  have h : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pPlus03_def, smul_mul_assoc, smul_smul]; norm_num
  rw [h, smul_eq_zero]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  simp [h2ne]

/-- `a₋(A) = 0` if and only if `p₋ * (ba + cA) = 0`. -/
theorem pMinus03_mul_vbvPart_eq_zero_iff (A : CliffordAlgebra (realCliffordForm 0 3)) :
    pMinus03 * vbvPart (p := 0) (q := 3) rfl A = 0 ↔ aMinus03 A = 0 := by
  rw [aMinus03_eq_zero_iff]
  have h : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pMinus03_def, smul_mul_assoc, smul_smul]; norm_num
  rw [h, smul_eq_zero]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  simp [h2ne]

/-- If `u * u = -1` in `Cl(0, 3)`, then `p₊ * u` is a `-p₊`-squaring element in the `+` block. -/
theorem pPlus03_mul_sq_of_sq_eq_neg_one {u : CliffordAlgebra (realCliffordForm 0 3)}
    (hu : u * u = -1) :
    (pPlus03 * u) * (pPlus03 * u) = -pPlus03 := by
  calc (pPlus03 * u) * (pPlus03 * u)
      = pPlus03 * (u * pPlus03) * u := by noncomm_ring
    _ = pPlus03 * (pPlus03 * u) * u := by rw [(commute_pPlus03 u).eq]
    _ = (pPlus03 * pPlus03) * (u * u) := by noncomm_ring
    _ = -pPlus03 := by rw [pPlus03_mul_self, hu, mul_neg_one]

/-- If `u * u = -1` in `Cl(0, 3)`, then `p₋ * u` is a `-p₋`-squaring element in the `-` block. -/
theorem pMinus03_mul_sq_of_sq_eq_neg_one {u : CliffordAlgebra (realCliffordForm 0 3)}
    (hu : u * u = -1) :
    (pMinus03 * u) * (pMinus03 * u) = -pMinus03 := by
  calc (pMinus03 * u) * (pMinus03 * u)
      = pMinus03 * (u * pMinus03) * u := by noncomm_ring
    _ = pMinus03 * (pMinus03 * u) * u := by rw [(commute_pMinus03 u).eq]
    _ = (pMinus03 * pMinus03) * (u * u) := by noncomm_ring
    _ = -pMinus03 := by rw [pMinus03_mul_self, hu, mul_neg_one]

/-- Closed-form exponential in `Cl(0, 3)` split along the orthogonal idempotents `p₊`, `p₋`. -/
theorem exp_cl03_idem_split (rP θP rM θM : ℝ)
    {wP wM : CliffordAlgebra (realCliffordForm 0 3)}
    (hwP_mul : pPlus03 * wP = wP) (hwP_sq : wP * wP = -pPlus03)
    (hwM_mul : pMinus03 * wM = wM) (hwM_sq : wM * wM = -pMinus03) :
    NormedSpace.exp (rP • pPlus03 + θP • wP + (rM • pMinus03 + θM • wM)) =
      (Real.exp rP * Real.cos θP) • pPlus03 + (Real.exp rP * Real.sin θP) • wP +
        ((Real.exp rM * Real.cos θM) • pMinus03 + (Real.exp rM * Real.sin θM) • wM) := by
  have he1sq : e1 (p := 0) (q := 3) rfl * e1 (p := 0) (q := 3) rfl = -1 := by
    rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  let uP : CliffordAlgebra (realCliffordForm 0 3) := wP + pMinus03 * e1 (p := 0) (q := 3) rfl
  let uM : CliffordAlgebra (realCliffordForm 0 3) := wM + pPlus03 * e1 (p := 0) (q := 3) rfl
  have hwP_pM : wP * pMinus03 = 0 := by
    rw [← hwP_mul, mul_assoc, (commute_pMinus03 wP).symm.eq, ← mul_assoc,
      pPlus03_mul_pMinus03, zero_mul]
  have hpM_wP : pMinus03 * wP = 0 := by
    rw [← hwP_mul, ← mul_assoc, pMinus03_mul_pPlus03, zero_mul]
  have hwM_pP : wM * pPlus03 = 0 := by
    rw [← hwM_mul, mul_assoc, (commute_pPlus03 wM).symm.eq, ← mul_assoc,
      pMinus03_mul_pPlus03, zero_mul]
  have hpP_wM : pPlus03 * wM = 0 := by
    rw [← hwM_mul, ← mul_assoc, pPlus03_mul_pMinus03, zero_mul]
  have huP_sq : uP * uP = -1 := by
    have hcross1 : wP * (pMinus03 * e1 (p := 0) (q := 3) rfl) = 0 := by
      rw [← mul_assoc, hwP_pM, zero_mul]
    have hcross2 : (pMinus03 * e1 (p := 0) (q := 3) rfl) * wP = 0 := by
      calc (pMinus03 * e1 (p := 0) (q := 3) rfl) * wP
          = (e1 (p := 0) (q := 3) rfl * pMinus03) * wP := by
              rw [(commute_pMinus03 (e1 (p := 0) (q := 3) rfl)).eq]
        _ = e1 (p := 0) (q := 3) rfl * (pMinus03 * wP) := mul_assoc _ _ _
        _ = 0 := by rw [hpM_wP, mul_zero]
    rw [show uP * uP = wP * wP + wP * (pMinus03 * e1 (p := 0) (q := 3) rfl) +
        (pMinus03 * e1 (p := 0) (q := 3) rfl) * wP +
        (pMinus03 * e1 (p := 0) (q := 3) rfl) * (pMinus03 * e1 (p := 0) (q := 3) rfl) by
      dsimp [uP]; noncomm_ring]
    rw [hwP_sq, hcross1, hcross2, pMinus03_mul_sq_of_sq_eq_neg_one he1sq]
    have hsum := pPlus03_add_pMinus03
    rw [add_zero, add_zero, ← neg_add, hsum]
  have huM_sq : uM * uM = -1 := by
    have hcross1 : wM * (pPlus03 * e1 (p := 0) (q := 3) rfl) = 0 := by
      rw [← mul_assoc, hwM_pP, zero_mul]
    have hcross2 : (pPlus03 * e1 (p := 0) (q := 3) rfl) * wM = 0 := by
      calc (pPlus03 * e1 (p := 0) (q := 3) rfl) * wM
          = (e1 (p := 0) (q := 3) rfl * pPlus03) * wM := by
              rw [(commute_pPlus03 (e1 (p := 0) (q := 3) rfl)).eq]
        _ = e1 (p := 0) (q := 3) rfl * (pPlus03 * wM) := mul_assoc _ _ _
        _ = 0 := by rw [hpP_wM, mul_zero]
    rw [show uM * uM = wM * wM + wM * (pPlus03 * e1 (p := 0) (q := 3) rfl) +
        (pPlus03 * e1 (p := 0) (q := 3) rfl) * wM +
        (pPlus03 * e1 (p := 0) (q := 3) rfl) * (pPlus03 * e1 (p := 0) (q := 3) rfl) by
      dsimp [uM]; noncomm_ring]
    rw [hwM_sq, hcross1, hcross2, pPlus03_mul_sq_of_sq_eq_neg_one he1sq]
    have hsum := pPlus03_add_pMinus03
    rw [add_zero, add_zero, add_comm (-pMinus03), ← neg_add, hsum]
  have hpP_uP : pPlus03 * uP = wP := by
    dsimp [uP]; rw [mul_add, hwP_mul, ← mul_assoc, pPlus03_mul_pMinus03, zero_mul, add_zero]
  have hpM_uM : pMinus03 * uM = wM := by
    dsimp [uM]; rw [mul_add, hwM_mul, ← mul_assoc, pMinus03_mul_pPlus03, zero_mul, add_zero]
  have hsplit : pPlus03 * (rP • (1 : CliffordAlgebra (realCliffordForm 0 3)) + θP • uP) +
      (1 - pPlus03) * (rM • (1 : CliffordAlgebra (realCliffordForm 0 3)) + θM • uM) =
      rP • pPlus03 + θP • wP + (rM • pMinus03 + θM • wM) := by
    rw [one_sub_pPlus03, mul_add, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hpP_uP,
      mul_smul_comm, mul_one, mul_smul_comm, hpM_uM]
  have hcP : Commute pPlus03 (rP • (1 : CliffordAlgebra (realCliffordForm 0 3)) + θP • uP) :=
    commute_pPlus03 _
  have hcM : Commute pPlus03 (rM • (1 : CliffordAlgebra (realCliffordForm 0 3)) + θM • uM) :=
    commute_pPlus03 _
  have hcruP : Commute (rP • (1 : CliffordAlgebra (realCliffordForm 0 3))) (θP • uP) :=
    ((Commute.one_left uP).smul_left rP).smul_right θP
  have hcruM : Commute (rM • (1 : CliffordAlgebra (realCliffordForm 0 3))) (θM • uM) :=
    ((Commute.one_left uM).smul_left rM).smul_right θM
  rw [← hsplit, exp_idem_split pPlus03_mul_self hcP hcM, one_sub_pPlus03,
    NormedSpace.exp_add_of_commute hcruP, NormedSpace.exp_add_of_commute hcruM,
    NormedSpace.exp_real_smul_one, NormedSpace.exp_real_smul_one,
    exp_smul_of_sq_eq_neg_one huP_sq θP, exp_smul_of_sq_eq_neg_one huM_sq θM]
  simp only [smul_mul_assoc, one_mul, mul_add, mul_smul_comm, mul_one, hpP_uP, hpM_uM, smul_smul]
  congr 1
  · congr 1 <;> congr 1 <;> ring
  · congr 1 <;> congr 1 <;> ring

end IdempotentSplit

/-! ### Parameterized Unit Vectors and Unit Bivectors in `Cl(0, 3)` -/

section UnitBlades03

/-- Parameterized unit vector `û = (u₁ e₁ + u₂ e₂ + u₃ e₃) / √(u₁² + u₂² + u₃²)` in `Cl(0, 3)`
(correcting the `u₂³` typo for `u₃²` in `logarithm3D.tex:579`). -/
noncomputable def unitVec03 (u1 u2 u3 : ℝ) : CliffordAlgebra (realCliffordForm 0 3) :=
  (Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2))⁻¹ •
    (u1 • e1 (p := 0) (q := 3) rfl + u2 • e2 (p := 0) (q := 3) rfl +
      u3 • e3 (p := 0) (q := 3) rfl)

/-- Parameterized unit bivector `Û = (u₁₂ e₁₂ + u₁₃ e₁₃ + u₂₃ e₂₃) / √(u₁₂² + u₁₃² + u₂₃²)`
in `Cl(0, 3)`. -/
noncomputable def unitBiv03 (u12 u13 u23 : ℝ) : CliffordAlgebra (realCliffordForm 0 3) :=
  (Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2))⁻¹ •
    (u12 • e12 (p := 0) (q := 3) rfl + u13 • e13 (p := 0) (q := 3) rfl +
      u23 • e23 (p := 0) (q := 3) rfl)

/-- Definitional unfolding of `unitVec03`. -/
theorem unitVec03_def (u1 u2 u3 : ℝ) :
    unitVec03 u1 u2 u3 =
      (Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2))⁻¹ •
        (u1 • e1 (p := 0) (q := 3) rfl + u2 • e2 (p := 0) (q := 3) rfl +
          u3 • e3 (p := 0) (q := 3) rfl) :=
  (rfl)

/-- Definitional unfolding of `unitBiv03`. -/
theorem unitBiv03_def (u12 u13 u23 : ℝ) :
    unitBiv03 u12 u13 u23 =
      (Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2))⁻¹ •
        (u12 • e12 (p := 0) (q := 3) rfl + u13 • e13 (p := 0) (q := 3) rfl +
          u23 • e23 (p := 0) (q := 3) rfl) :=
  (rfl)

/-- Every nonzero `unitVec03 u1 u2 u3` satisfies `û² = -1` and lies in the grade-1 subspace. -/
theorem unitVec03_sq_eq_neg_one {u1 u2 u3 : ℝ} (hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 ≠ 0) :
    unitVec03 u1 u2 u3 * unitVec03 u1 u2 u3 = -1 ∧
      vecPart (p := 0) (q := 3) rfl (unitVec03 u1 u2 u3) = unitVec03 u1 u2 u3 := by
  have hpos : 0 < u1 ^ 2 + u2 ^ 2 + u3 ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hu)
  have hsq : Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) ^ 2 = u1 ^ 2 + u2 ^ 2 + u3 ^ 2 :=
    Real.sq_sqrt hpos.le
  have hinv : (Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2))⁻¹ *
      (Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2))⁻¹ = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)⁻¹ := by
    rw [← pow_two, inv_pow, hsq]
  have h1 : unitVec03 u1 u2 u3 * unitVec03 u1 u2 u3 = -1 := by
    rw [unitVec03_def, smul_mul_assoc, mul_smul_comm, smul_smul, hinv]
    have hmul :
        (u1 • e1 (p := 0) (q := 3) rfl + u2 • e2 (p := 0) (q := 3) rfl +
            u3 • e3 (p := 0) (q := 3) rfl) *
          (u1 • e1 (p := 0) (q := 3) rfl + u2 • e2 (p := 0) (q := 3) rfl +
            u3 • e3 (p := 0) (q := 3) rfl) =
          (-(u1 ^ 2 + u2 ^ 2 + u3 ^ 2)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) := by
      apply cl03EquivQuatProd.injective
      simp only [map_add, map_mul, map_smul, map_one, cl03EquivQuatProd_e1,
        cl03EquivQuatProd_e2, cl03EquivQuatProd_e3]
      ext <;> simp <;> ring
    rw [hmul, smul_smul, mul_neg, inv_mul_cancel₀ hu, neg_smul, one_smul]
  have h2 : vecPart (p := 0) (q := 3) rfl (unitVec03 u1 u2 u3) = unitVec03 u1 u2 u3 := by
    have hcoeff : unitVec03 u1 u2 u3 =
        ofCoeffs rfl 0 ((Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2))⁻¹ * u1)
          ((Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2))⁻¹ * u2)
          ((Real.sqrt (u1 ^ 2 + u2 ^ 2 + u3 ^ 2))⁻¹ * u3) 0 0 0 0 := by
      simp [unitVec03_def, ofCoeffs_def, smul_add, smul_smul]
    rw [hcoeff, vecPart_apply, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs]
    simp [ofCoeffs_def]
  exact ⟨h1, h2⟩

/-- Every nonzero `unitBiv03 u12 u13 u23` satisfies `Û² = -1` and lies in the grade-2 subspace. -/
theorem unitBiv03_sq_eq_neg_one {u12 u13 u23 : ℝ} (hu : u12 ^ 2 + u13 ^ 2 + u23 ^ 2 ≠ 0) :
    unitBiv03 u12 u13 u23 * unitBiv03 u12 u13 u23 = -1 ∧
      bivPart (p := 0) (q := 3) rfl (unitBiv03 u12 u13 u23) = unitBiv03 u12 u13 u23 := by
  have hpos : 0 < u12 ^ 2 + u13 ^ 2 + u23 ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hu)
  have hsq : Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2) ^ 2 = u12 ^ 2 + u13 ^ 2 + u23 ^ 2 :=
    Real.sq_sqrt hpos.le
  have hinv : (Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2))⁻¹ *
      (Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2))⁻¹ = (u12 ^ 2 + u13 ^ 2 + u23 ^ 2)⁻¹ := by
    rw [← pow_two, inv_pow, hsq]
  have h1 : unitBiv03 u12 u13 u23 * unitBiv03 u12 u13 u23 = -1 := by
    rw [unitBiv03_def, smul_mul_assoc, mul_smul_comm, smul_smul, hinv]
    have he12 : cl03EquivQuatProd (e12 (p := 0) (q := 3) rfl) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
      rw [e12_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2]; ext <;> simp
    have he13 : cl03EquivQuatProd (e13 (p := 0) (q := 3) rfl) =
        (⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩) := by
      rw [e13_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e3]; ext <;> simp
    have he23 : cl03EquivQuatProd (e23 (p := 0) (q := 3) rfl) =
        (⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩) := by
      rw [e23_def, map_mul, cl03EquivQuatProd_e2, cl03EquivQuatProd_e3]; ext <;> simp
    have hmul :
        (u12 • e12 (p := 0) (q := 3) rfl + u13 • e13 (p := 0) (q := 3) rfl +
            u23 • e23 (p := 0) (q := 3) rfl) *
          (u12 • e12 (p := 0) (q := 3) rfl + u13 • e13 (p := 0) (q := 3) rfl +
            u23 • e23 (p := 0) (q := 3) rfl) =
          (-(u12 ^ 2 + u13 ^ 2 + u23 ^ 2)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) := by
      apply cl03EquivQuatProd.injective
      simp only [map_add, map_mul, map_smul, map_one, he12, he13, he23]
      ext <;> simp <;> ring
    rw [hmul, smul_smul, mul_neg, inv_mul_cancel₀ hu, neg_smul, one_smul]
  have h2 : bivPart (p := 0) (q := 3) rfl (unitBiv03 u12 u13 u23) = unitBiv03 u12 u13 u23 := by
    have hcoeff : unitBiv03 u12 u13 u23 =
        ofCoeffs rfl 0 0 0 0
          ((Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2))⁻¹ * u12)
          ((Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2))⁻¹ * u13)
          ((Real.sqrt (u12 ^ 2 + u13 ^ 2 + u23 ^ 2))⁻¹ * u23) 0 := by
      simp [unitBiv03_def, ofCoeffs_def, smul_add, smul_smul]
    rw [hcoeff, bivPart_apply, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs]
    simp [ofCoeffs_def]
  exact ⟨h1, h2⟩

end UnitBlades03

/-! ### Theorem 3.1: Generic and Full Logarithm Formulas in `Cl(0, 3)` -/

section Theorem31

/-- Generic `A₀₊` scalar component `(1/2) log((a₀ + a₁₂₃)² + a₊²)` (Eq. `generic03allterms1`). -/
noncomputable def log03_A0Plus (A : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  algebraMap ℝ _
    ((1 / 2 : ℝ) *
      Real.log ((coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) ^ 2 +
        aPlus03 A ^ 2))

/-- Generic `A₀₋` scalar component `(1/2) log((a₀ - a₁₂₃)² + a₋²)` (Eq. `generic03allterms2`). -/
noncomputable def log03_A0Minus (A : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  algebraMap ℝ _
    ((1 / 2 : ℝ) *
      Real.log ((coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) ^ 2 +
        aMinus03 A ^ 2))

/-- Generic `A₁,₂₊` component (Eq. `generic03allterms3`). -/
noncomputable def log03_A12Plus (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  ((Real.arctan2 (aPlus03 A)
      (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) +
      2 * Real.pi * (c1p : ℝ)) / aPlus03 A) •
    ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)

/-- Generic `A₁,₂₋` component (Eq. `generic03allterms4`). -/
noncomputable def log03_A12Minus (A : CliffordAlgebra (realCliffordForm 0 3)) (c1m : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  ((Real.arctan2 (aMinus03 A)
      (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) +
      2 * Real.pi * (c1m : ℝ)) / aMinus03 A) •
    ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)

/-- Generic coordinate-free `Cl(0, 3)` logarithm (Theorem 3.1, Eq. `log03coordfree`). -/
noncomputable def log03Generic (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p c1m : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  (1 / 2 : ℝ) •
    (log03_A0Plus A + log03_A0Minus A + log03_A12Plus A c1p + log03_A12Minus A c1m +
      (log03_A0Plus A - log03_A0Minus A) * volI (p := 0) (q := 3) rfl)

/-- Definitional unfolding of `log03_A0Plus`. -/
theorem log03_A0Plus_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    log03_A0Plus A =
      algebraMap ℝ _
        ((1 / 2 : ℝ) *
          Real.log ((coeff0 (p := 0) (q := 3) rfl A +
            coeff123 (p := 0) (q := 3) rfl A) ^ 2 + aPlus03 A ^ 2)) :=
  (rfl)

/-- Definitional unfolding of `log03_A0Minus`. -/
theorem log03_A0Minus_def (A : CliffordAlgebra (realCliffordForm 0 3)) :
    log03_A0Minus A =
      algebraMap ℝ _
        ((1 / 2 : ℝ) *
          Real.log ((coeff0 (p := 0) (q := 3) rfl A -
            coeff123 (p := 0) (q := 3) rfl A) ^ 2 + aMinus03 A ^ 2)) :=
  (rfl)

/-- Definitional unfolding of `log03_A12Plus`. -/
theorem log03_A12Plus_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p : ℤ) :
    log03_A12Plus A c1p =
      ((Real.arctan2 (aPlus03 A)
          (coeff0 (p := 0) (q := 3) rfl A +
            coeff123 (p := 0) (q := 3) rfl A) +
          2 * Real.pi * (c1p : ℝ)) / aPlus03 A) •
        ((1 + volI (p := 0) (q := 3) rfl) *
          vbvPart (p := 0) (q := 3) rfl A) :=
  (rfl)

/-- Definitional unfolding of `log03_A12Minus`. -/
theorem log03_A12Minus_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1m : ℤ) :
    log03_A12Minus A c1m =
      ((Real.arctan2 (aMinus03 A)
          (coeff0 (p := 0) (q := 3) rfl A -
            coeff123 (p := 0) (q := 3) rfl A) +
          2 * Real.pi * (c1m : ℝ)) / aMinus03 A) •
        ((1 - volI (p := 0) (q := 3) rfl) *
          vbvPart (p := 0) (q := 3) rfl A) :=
  (rfl)

/-- Definitional unfolding of `log03Generic`. -/
theorem log03Generic_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p c1m : ℤ) :
    log03Generic A c1p c1m =
      (1 / 2 : ℝ) •
        (log03_A0Plus A + log03_A0Minus A + log03_A12Plus A c1p + log03_A12Minus A c1m +
          (log03_A0Plus A - log03_A0Minus A) * volI (p := 0) (q := 3) rfl) :=
  (rfl)

/-- Regularized `A₀₊` component substituting `Real.log x` for `log(0₊)` when
`a₊ = 0 ∧ a₀ + a₁₂₃ = 0` (Eqs. `generic03allterms1`, `B0ForCl03FullAplus`). -/
noncomputable def log03Reg_A0Plus (A : CliffordAlgebra (realCliffordForm 0 3))
    (c2p : ℤ) (uP UP : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let sP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
  if aPlus03 A ≠ 0 then log03_A0Plus A
  else if 0 < sP then algebraMap ℝ _ (Real.log sP) + (2 * Real.pi * (c2p : ℝ)) • UP
  else if sP < 0 then algebraMap ℝ _ (Real.log (-sP)) + (Real.pi + 2 * Real.pi * (c2p : ℝ)) • uP
  else algebraMap ℝ _ (Real.log x)

/-- Regularized `A₀₋` component substituting `Real.log x` for `log(0₊)` when
`a₋ = 0 ∧ a₀ - a₁₂₃ = 0` (Eqs. `generic03allterms2`, `B0ForCl03FullAminus`). -/
noncomputable def log03Reg_A0Minus (A : CliffordAlgebra (realCliffordForm 0 3))
    (c2m : ℤ) (uM UM : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let sM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
  if aMinus03 A ≠ 0 then log03_A0Minus A
  else if 0 < sM then algebraMap ℝ _ (Real.log sM) + (2 * Real.pi * (c2m : ℝ)) • UM
  else if sM < 0 then algebraMap ℝ _ (Real.log (-sM)) + (Real.pi + 2 * Real.pi * (c2m : ℝ)) • uM
  else algebraMap ℝ _ (Real.log x)

/-- Full piecewise `A₁,₂₊` component (Eqs. `generic03allterms3`, `B12ForCl03FullPlus`). -/
noncomputable def log03Full_A12Plus (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let sP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
  if aPlus03 A ≠ 0 then log03_A12Plus A c1p
  else if 0 < sP then
    (1 / sP + 2 * Real.pi * (c1p : ℝ)) •
      ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
  else if sP < 0 then
    (Real.pi + 2 * Real.pi * (c1p : ℝ)) •
      ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
  else 0

/-- Full piecewise `A₁,₂₋` component (Eqs. `generic03allterms4`, `B12ForCl03FullMinus`). -/
noncomputable def log03Full_A12Minus (A : CliffordAlgebra (realCliffordForm 0 3)) (c1m : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let sM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
  if aMinus03 A ≠ 0 then log03_A12Minus A c1m
  else if 0 < sM then
    (1 / sM + 2 * Real.pi * (c1m : ℝ)) •
      ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
  else if sM < 0 then
    (Real.pi + 2 * Real.pi * (c1m : ℝ)) •
      ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
  else 0

/-- Regularized `Cl(0, 3)` logarithm substituting `Real.log x` for `log(0₊)`. -/
noncomputable def log03Reg (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m c2p c2m : ℤ) (uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  let a0p := log03Reg_A0Plus A c2p uP UP x
  let a0m := log03Reg_A0Minus A c2m uM UM x
  let a12p := log03Full_A12Plus A c1p
  let a12m := log03Full_A12Minus A c1m
  (1 / 2 : ℝ) • (a0p + a0m + a12p + a12m + (a0p - a0m) * volI (p := 0) (q := 3) rfl)

/-- Full piecewise `Cl(0, 3)` logarithm covering generic and `a₊ = 0` / `a₋ = 0` branches. -/
noncomputable def log03Full (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m c2p c2m : ℤ) (uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  log03Reg A c1p c1m c2p c2m uP uM UP UM 1

/-- Definitional unfolding of `log03Reg_A0Plus`. -/
theorem log03Reg_A0Plus_def (A : CliffordAlgebra (realCliffordForm 0 3))
    (c2p : ℤ) (uP UP : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    log03Reg_A0Plus A c2p uP UP x =
      let sP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
      if aPlus03 A ≠ 0 then log03_A0Plus A
      else if 0 < sP then algebraMap ℝ _ (Real.log sP) + (2 * Real.pi * (c2p : ℝ)) • UP
      else if sP < 0 then
        algebraMap ℝ _ (Real.log (-sP)) + (Real.pi + 2 * Real.pi * (c2p : ℝ)) • uP
      else algebraMap ℝ _ (Real.log x) :=
  (rfl)

/-- Definitional unfolding of `log03Reg_A0Minus`. -/
theorem log03Reg_A0Minus_def (A : CliffordAlgebra (realCliffordForm 0 3))
    (c2m : ℤ) (uM UM : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    log03Reg_A0Minus A c2m uM UM x =
      let sM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
      if aMinus03 A ≠ 0 then log03_A0Minus A
      else if 0 < sM then algebraMap ℝ _ (Real.log sM) + (2 * Real.pi * (c2m : ℝ)) • UM
      else if sM < 0 then
        algebraMap ℝ _ (Real.log (-sM)) + (Real.pi + 2 * Real.pi * (c2m : ℝ)) • uM
      else algebraMap ℝ _ (Real.log x) :=
  (rfl)

/-- Definitional unfolding of `log03Full_A12Plus`. -/
theorem log03Full_A12Plus_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p : ℤ) :
    log03Full_A12Plus A c1p =
      let sP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
      if aPlus03 A ≠ 0 then log03_A12Plus A c1p
      else if 0 < sP then
        (1 / sP + 2 * Real.pi * (c1p : ℝ)) •
          ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
      else if sP < 0 then
        (Real.pi + 2 * Real.pi * (c1p : ℝ)) •
          ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
      else 0 :=
  (rfl)

/-- Definitional unfolding of `log03Full_A12Minus`. -/
theorem log03Full_A12Minus_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1m : ℤ) :
    log03Full_A12Minus A c1m =
      let sM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
      if aMinus03 A ≠ 0 then log03_A12Minus A c1m
      else if 0 < sM then
        (1 / sM + 2 * Real.pi * (c1m : ℝ)) •
          ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
      else if sM < 0 then
        (Real.pi + 2 * Real.pi * (c1m : ℝ)) •
          ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)
      else 0 :=
  (rfl)

/-- Definitional unfolding of `log03Reg`. -/
theorem log03Reg_def (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m c2p c2m : ℤ) (uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    log03Reg A c1p c1m c2p c2m uP uM UP UM x =
      (1 / 2 : ℝ) •
        (log03Reg_A0Plus A c2p uP UP x + log03Reg_A0Minus A c2m uM UM x +
          log03Full_A12Plus A c1p + log03Full_A12Minus A c1m +
          (log03Reg_A0Plus A c2p uP UP x - log03Reg_A0Minus A c2m uM UM x) *
            volI (p := 0) (q := 3) rfl) :=
  (rfl)

/-- Definitional unfolding of `log03Full`. -/
theorem log03Full_def (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m c2p c2m : ℤ) (uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)) :
    log03Full A c1p c1m c2p c2m uP uM UP UM =
      log03Reg A c1p c1m c2p c2m uP uM UP UM 1 :=
  (rfl)

/-- In the generic case `a₊ ≠ 0` and `a₋ ≠ 0`, `log03Full` agrees with `log03Generic`. -/
theorem log03Full_eq_log03Generic {A : CliffordAlgebra (realCliffordForm 0 3)}
    (haP : aPlus03 A ≠ 0) (haM : aMinus03 A ≠ 0)
    (c1p c1m c2p c2m : ℤ) (uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)) :
    log03Full A c1p c1m c2p c2m uP uM UP UM = log03Generic A c1p c1m := by
  rw [log03Full_def, log03Reg_def, log03Reg_A0Plus_def, log03Reg_A0Minus_def,
    log03Full_A12Plus_def, log03Full_A12Minus_def, log03Generic_def]
  simp only [haP, haM, ne_eq, not_false_eq_true, ↓reduceIte]

/-- For non-singular `detCoeff A ≠ 0`, `log03Reg ... x` is independent of `x` and equals
`log03Full`. -/
theorem log03Reg_eq_log03Full {A : CliffordAlgebra (realCliffordForm 0 3)}
    (hdet : detCoeff (p := 0) (q := 3) rfl A ≠ 0)
    (c1p c1m c2p c2m : ℤ) (uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    log03Reg A c1p c1m c2p c2m uP uM UP UM x =
      log03Full A c1p c1m c2p c2m uP uM UP UM := by
  have hdet' :
      (aMinus03 A ^ 2 +
          (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) ^ 2) *
        (aPlus03 A ^ 2 +
          (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) ^ 2) ≠ 0 := by
    convert hdet using 1; exact (cl03_detCoeff_eq_factorized A).symm
  have hM : aMinus03 A ^ 2 +
      (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) ^ 2 ≠ 0 :=
    left_ne_zero_of_mul hdet'
  have hP : aPlus03 A ^ 2 +
      (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) ^ 2 ≠ 0 :=
    right_ne_zero_of_mul hdet'
  have hp_eq : log03Reg_A0Plus A c2p uP UP x = log03Reg_A0Plus A c2p uP UP 1 := by
    rw [log03Reg_A0Plus_def, log03Reg_A0Plus_def]
    dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · rfl
    · exfalso; apply hP
      have h3' : coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0 :=
        le_antisymm (not_lt.mp h2) (not_lt.mp h3)
      rw [not_not.mp h1, h3']; norm_num
  have hm_eq : log03Reg_A0Minus A c2m uM UM x = log03Reg_A0Minus A c2m uM UM 1 := by
    rw [log03Reg_A0Minus_def, log03Reg_A0Minus_def]
    dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · rfl
    · exfalso; apply hM
      have h3' : coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0 :=
        le_antisymm (not_lt.mp h2) (not_lt.mp h3)
      rw [not_not.mp h1, h3']; norm_num
  rw [log03Full_def, log03Reg_def, log03Reg_def, hp_eq, hm_eq]

private theorem decomp_pPlus_pMinus (A : CliffordAlgebra (realCliffordForm 0 3)) :
    pPlus03 * A + pMinus03 * A = A := by
  rw [← add_mul, pPlus03_add_pMinus03, one_mul]

private theorem pPlus_mul_A_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    pPlus03 * A =
      (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) • pPlus03 +
        pPlus03 * vbvPart (p := 0) (q := 3) rfl A := by
  have hdecomp : A = algebraMap ℝ _ (coeff0 (p := 0) (q := 3) rfl A) +
      coeff123 (p := 0) (q := 3) rfl A • volI (p := 0) (q := 3) rfl +
      vbvPart (p := 0) (q := 3) rfl A := by
    conv_lhs => rw [grade_decomp rfl A]
    simp only [scalPart_apply, pseudoPart_apply, vbvPart_apply]; abel
  conv_lhs => rw [hdecomp]
  have hpI : pPlus03 * volI (p := 0) (q := 3) rfl = pPlus03 := by
    apply cl03EquivQuatProd.injective; simp
  rw [mul_add, mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm, hpI, ← add_smul]

private theorem pMinus_mul_A_eq (A : CliffordAlgebra (realCliffordForm 0 3)) :
    pMinus03 * A =
      (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) • pMinus03 +
        pMinus03 * vbvPart (p := 0) (q := 3) rfl A := by
  have hdecomp : A = algebraMap ℝ _ (coeff0 (p := 0) (q := 3) rfl A) +
      coeff123 (p := 0) (q := 3) rfl A • volI (p := 0) (q := 3) rfl +
      vbvPart (p := 0) (q := 3) rfl A := by
    conv_lhs => rw [grade_decomp rfl A]
    simp only [scalPart_apply, pseudoPart_apply, vbvPart_apply]; abel
  conv_lhs => rw [hdecomp]
  have hmI : pMinus03 * volI (p := 0) (q := 3) rfl = -pMinus03 := by
    apply cl03EquivQuatProd.injective; simp
  rw [mul_add, mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm, hmI,
    smul_neg, ← neg_smul, ← add_smul, ← sub_eq_add_neg]

private theorem log03Reg_split_eq (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m c2p c2m : ℤ) (uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)) (x : ℝ) :
    log03Reg A c1p c1m c2p c2m uP uM UP UM x =
      pPlus03 * log03Reg_A0Plus A c2p uP UP x + (1 / 2 : ℝ) • log03Full_A12Plus A c1p +
        (pMinus03 * log03Reg_A0Minus A c2m uM UM x +
          (1 / 2 : ℝ) • log03Full_A12Minus A c1m) := by
  rw [log03Reg_def]
  have hp : (1 / 2 : ℝ) • (log03Reg_A0Plus A c2p uP UP x +
      log03Reg_A0Plus A c2p uP UP x * volI (p := 0) (q := 3) rfl) =
      pPlus03 * log03Reg_A0Plus A c2p uP UP x := by
    rw [pPlus03_def, smul_mul_assoc, one_add_mul, (commute_volI rfl _).eq]
    congr 1; norm_num
  have hm : (1 / 2 : ℝ) • (log03Reg_A0Minus A c2m uM UM x -
      log03Reg_A0Minus A c2m uM UM x * volI (p := 0) (q := 3) rfl) =
      pMinus03 * log03Reg_A0Minus A c2m uM UM x := by
    rw [pMinus03_def, smul_mul_assoc, sub_mul, one_mul, (commute_volI rfl _).eq]
    congr 1; norm_num
  rw [← hp, ← hm]
  simp only [sub_mul, smul_add, smul_sub]
  abel

private theorem exp_log03Reg_piece_pos (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c2p : ℤ) {uP UP : CliffordAlgebra (realCliffordForm 0 3)}
    (huP : uP * uP = -1) (hUP : UP * UP = -1) {x : ℝ} (hx : 0 < x) :
    ∃ rP θP wP,
      pPlus03 * wP = wP ∧ wP * wP = -pPlus03 ∧
      pPlus03 * log03Reg_A0Plus A c2p uP UP x + (1 / 2 : ℝ) • log03Full_A12Plus A c1p =
        rP • pPlus03 + θP • wP ∧
      (Real.exp rP * Real.cos θP) • pPlus03 + (Real.exp rP * Real.sin θP) • wP =
        if aPlus03 A = 0 ∧
            coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0
          then x • pPlus03
          else pPlus03 * A := by
  set sP := coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A
  have he1sq : e1 (p := 0) (q := 3) rfl * e1 (p := 0) (q := 3) rfl = -1 := by
    rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  by_cases haP : aPlus03 A = 0
  · have hvbv0 : pPlus03 * vbvPart (p := 0) (q := 3) rfl A = 0 :=
      (pPlus03_mul_vbvPart_eq_zero_iff A).mpr haP
    have h1I : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A = 0 :=
      (aPlus03_eq_zero_iff A).mp haP
    rcases lt_trichotomy sP 0 with hlt | heq | hgt
    · refine ⟨Real.log (-sP), Real.pi + 2 * Real.pi * (c2p : ℝ), pPlus03 * uP,
        by rw [← mul_assoc, pPlus03_mul_self], pPlus03_mul_sq_of_sq_eq_neg_one huP, ?_, ?_⟩
      · rw [log03Reg_A0Plus_def, log03Full_A12Plus_def]
        dsimp only
        dsimp only [sP] at hlt
        simp only [haP, ne_eq, not_true_eq_false, ↓reduceIte, hlt.not_gt, hlt, h1I, smul_zero,
          add_zero]
        rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm]
      · have hsne : ¬ (aPlus03 A = 0 ∧ sP = 0) := fun h ↦ hlt.ne h.2
        simp only [hsne, ↓reduceIte]
        rw [pPlus_mul_A_eq A, hvbv0, add_zero]
        have hcos : Real.cos (Real.pi + 2 * Real.pi * (c2p : ℝ)) = -1 := by
          rw [show Real.pi + 2 * Real.pi * (c2p : ℝ) =
              Real.pi + (c2p : ℤ) * (2 * Real.pi) by ring,
            Real.cos_add_int_mul_two_pi, Real.cos_pi]
        have hsin : Real.sin (Real.pi + 2 * Real.pi * (c2p : ℝ)) = 0 := by
          rw [show Real.pi + 2 * Real.pi * (c2p : ℝ) =
              Real.pi + (c2p : ℤ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_pi]
        rw [Real.exp_log (neg_pos.mpr hlt), hcos, hsin, mul_zero, zero_smul, add_zero]
        congr 1; dsimp [sP]; ring
    · refine ⟨Real.log x, 0, pPlus03 * e1 (p := 0) (q := 3) rfl,
        by rw [← mul_assoc, pPlus03_mul_self], pPlus03_mul_sq_of_sq_eq_neg_one he1sq, ?_, ?_⟩
      · rw [log03Reg_A0Plus_def, log03Full_A12Plus_def]
        dsimp only
        dsimp only [sP] at heq
        simp only [haP, heq, ne_eq, not_true_eq_false, lt_irrefl, ↓reduceIte, smul_zero, add_zero]
        rw [← Algebra.commutes, ← Algebra.smul_def, zero_smul, add_zero]
      · simp only [haP, heq, and_self, ↓reduceIte, Real.exp_log hx, Real.cos_zero, Real.sin_zero,
          mul_one, mul_zero, zero_smul, add_zero]
    · refine ⟨Real.log sP, 2 * Real.pi * (c2p : ℝ), pPlus03 * UP,
        by rw [← mul_assoc, pPlus03_mul_self], pPlus03_mul_sq_of_sq_eq_neg_one hUP, ?_, ?_⟩
      · rw [log03Reg_A0Plus_def, log03Full_A12Plus_def]
        dsimp only
        dsimp only [sP] at hgt
        simp only [haP, ne_eq, not_true_eq_false, ↓reduceIte, hgt, h1I, smul_zero, add_zero]
        rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm]
      · have hsne : ¬ (aPlus03 A = 0 ∧ sP = 0) := fun h ↦ hgt.ne' h.2
        simp only [hsne, ↓reduceIte]
        rw [pPlus_mul_A_eq A, hvbv0, add_zero]
        have hcos : Real.cos (2 * Real.pi * (c2p : ℝ)) = 1 := by
          rw [show (2 * Real.pi * (c2p : ℝ) : ℝ) = 0 + (c2p : ℤ) * (2 * Real.pi) by ring,
            Real.cos_add_int_mul_two_pi, Real.cos_zero]
        have hsin : Real.sin (2 * Real.pi * (c2p : ℝ)) = 0 := by
          rw [show (2 * Real.pi * (c2p : ℝ) : ℝ) = 0 + (c2p : ℤ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_zero]
        rw [Real.exp_log hgt, hcos, hsin, mul_one, mul_zero, zero_smul, add_zero]
  · have ha_pos : 0 < aPlus03 A := lt_of_le_of_ne (aPlus03_nonneg A) (Ne.symm haP)
    set r0 := Real.sqrt (sP ^ 2 + aPlus03 A ^ 2)
    have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (by positivity)
    set wP := (aPlus03 A)⁻¹ • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A)
    have hwP_mul : pPlus03 * wP = wP := by
      dsimp [wP]; rw [mul_smul_comm, ← mul_assoc, pPlus03_mul_self]
    have hwP_sq : wP * wP = -pPlus03 := by
      dsimp [wP]
      rw [smul_mul_assoc, mul_smul_comm, pPlus03_mul_vbvPart_sq, smul_smul, smul_smul,
        ← neg_one_smul ℝ pPlus03]
      congr 1
      field_simp [haP]
    refine ⟨Real.log r0, Real.arctan2 (aPlus03 A) sP + 2 * Real.pi * (c1p : ℝ), wP,
      hwP_mul, hwP_sq, ?_, ?_⟩
    · rw [log03Reg_A0Plus_def, log03Full_A12Plus_def]
      dsimp only
      simp only [haP, ne_eq, not_false_eq_true, ↓reduceIte, log03_A0Plus_def, log03_A12Plus_def]
      rw [← Algebra.commutes, ← Algebra.smul_def,
        show (1 / 2 : ℝ) * Real.log (sP ^ 2 + aPlus03 A ^ 2) = Real.log r0 by
          dsimp [r0]; rw [Real.log_sqrt (by positivity)]; ring]
      have h1I : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
          (2 : ℝ) • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) := by
        rw [pPlus03_def, smul_mul_assoc, smul_smul]; norm_num
      rw [h1I, smul_smul, smul_smul]
      congr 1
      dsimp [wP, sP]; rw [smul_smul]
      congr 1; ring
    · have hsne : ¬ (aPlus03 A = 0 ∧ sP = 0) := fun h ↦ haP h.1
      simp only [hsne, ↓reduceIte]
      rw [pPlus_mul_A_eq A]
      have hcos : Real.cos (Real.arctan2 (aPlus03 A) sP + 2 * Real.pi * (c1p : ℝ)) =
          Real.cos (Real.arctan2 (aPlus03 A) sP) := by
        rw [show Real.arctan2 (aPlus03 A) sP + 2 * Real.pi * (c1p : ℝ) =
            Real.arctan2 (aPlus03 A) sP + (c1p : ℤ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      have hsin : Real.sin (Real.arctan2 (aPlus03 A) sP + 2 * Real.pi * (c1p : ℝ)) =
          Real.sin (Real.arctan2 (aPlus03 A) sP) := by
        rw [show Real.arctan2 (aPlus03 A) sP + 2 * Real.pi * (c1p : ℝ) =
            Real.arctan2 (aPlus03 A) sP + (c1p : ℤ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      rw [Real.exp_log hr0_pos, hcos, hsin, Real.norm_mul_cos_arctan2,
        Real.norm_mul_sin_arctan2]
      dsimp [wP]; rw [smul_smul, mul_inv_cancel₀ haP, one_smul]

private theorem exp_log03Reg_piece_neg (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1m c2m : ℤ) {uM UM : CliffordAlgebra (realCliffordForm 0 3)}
    (huM : uM * uM = -1) (hUM : UM * UM = -1) {x : ℝ} (hx : 0 < x) :
    ∃ rM θM wM,
      pMinus03 * wM = wM ∧ wM * wM = -pMinus03 ∧
      pMinus03 * log03Reg_A0Minus A c2m uM UM x + (1 / 2 : ℝ) • log03Full_A12Minus A c1m =
        rM • pMinus03 + θM • wM ∧
      (Real.exp rM * Real.cos θM) • pMinus03 + (Real.exp rM * Real.sin θM) • wM =
        if aMinus03 A = 0 ∧
            coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0
          then x • pMinus03
          else pMinus03 * A := by
  set sM := coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A
  have he1sq : e1 (p := 0) (q := 3) rfl * e1 (p := 0) (q := 3) rfl = -1 := by
    rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  by_cases haM : aMinus03 A = 0
  · have hvbv0 : pMinus03 * vbvPart (p := 0) (q := 3) rfl A = 0 :=
      (pMinus03_mul_vbvPart_eq_zero_iff A).mpr haM
    have h1I : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A = 0 :=
      (aMinus03_eq_zero_iff A).mp haM
    rcases lt_trichotomy sM 0 with hlt | heq | hgt
    · refine ⟨Real.log (-sM), Real.pi + 2 * Real.pi * (c2m : ℝ), pMinus03 * uM,
        by rw [← mul_assoc, pMinus03_mul_self], pMinus03_mul_sq_of_sq_eq_neg_one huM, ?_, ?_⟩
      · rw [log03Reg_A0Minus_def, log03Full_A12Minus_def]
        dsimp only
        dsimp only [sM] at hlt
        simp only [haM, ne_eq, not_true_eq_false, ↓reduceIte, hlt.not_gt, hlt, h1I, smul_zero,
          add_zero]
        rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm]
      · have hsne : ¬ (aMinus03 A = 0 ∧ sM = 0) := fun h ↦ hlt.ne h.2
        simp only [hsne, ↓reduceIte]
        rw [pMinus_mul_A_eq A, hvbv0, add_zero]
        have hcos : Real.cos (Real.pi + 2 * Real.pi * (c2m : ℝ)) = -1 := by
          rw [show Real.pi + 2 * Real.pi * (c2m : ℝ) =
              Real.pi + (c2m : ℤ) * (2 * Real.pi) by ring,
            Real.cos_add_int_mul_two_pi, Real.cos_pi]
        have hsin : Real.sin (Real.pi + 2 * Real.pi * (c2m : ℝ)) = 0 := by
          rw [show Real.pi + 2 * Real.pi * (c2m : ℝ) =
              Real.pi + (c2m : ℤ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_pi]
        rw [Real.exp_log (neg_pos.mpr hlt), hcos, hsin, mul_zero, zero_smul, add_zero]
        congr 1; dsimp [sM]; ring
    · refine ⟨Real.log x, 0, pMinus03 * e1 (p := 0) (q := 3) rfl,
        by rw [← mul_assoc, pMinus03_mul_self], pMinus03_mul_sq_of_sq_eq_neg_one he1sq, ?_, ?_⟩
      · rw [log03Reg_A0Minus_def, log03Full_A12Minus_def]
        dsimp only
        dsimp only [sM] at heq
        simp only [haM, heq, ne_eq, not_true_eq_false, lt_irrefl, ↓reduceIte, smul_zero, add_zero]
        rw [← Algebra.commutes, ← Algebra.smul_def, zero_smul, add_zero]
      · simp only [haM, heq, and_self, ↓reduceIte, Real.exp_log hx, Real.cos_zero, Real.sin_zero,
          mul_one, mul_zero, zero_smul, add_zero]
    · refine ⟨Real.log sM, 2 * Real.pi * (c2m : ℝ), pMinus03 * UM,
        by rw [← mul_assoc, pMinus03_mul_self], pMinus03_mul_sq_of_sq_eq_neg_one hUM, ?_, ?_⟩
      · rw [log03Reg_A0Minus_def, log03Full_A12Minus_def]
        dsimp only
        dsimp only [sM] at hgt
        simp only [haM, ne_eq, not_true_eq_false, ↓reduceIte, hgt, h1I, smul_zero, add_zero]
        rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm]
      · have hsne : ¬ (aMinus03 A = 0 ∧ sM = 0) := fun h ↦ hgt.ne' h.2
        simp only [hsne, ↓reduceIte]
        rw [pMinus_mul_A_eq A, hvbv0, add_zero]
        have hcos : Real.cos (2 * Real.pi * (c2m : ℝ)) = 1 := by
          rw [show (2 * Real.pi * (c2m : ℝ) : ℝ) = 0 + (c2m : ℤ) * (2 * Real.pi) by ring,
            Real.cos_add_int_mul_two_pi, Real.cos_zero]
        have hsin : Real.sin (2 * Real.pi * (c2m : ℝ)) = 0 := by
          rw [show (2 * Real.pi * (c2m : ℝ) : ℝ) = 0 + (c2m : ℤ) * (2 * Real.pi) by ring,
            Real.sin_add_int_mul_two_pi, Real.sin_zero]
        rw [Real.exp_log hgt, hcos, hsin, mul_one, mul_zero, zero_smul, add_zero]
  · have ha_pos : 0 < aMinus03 A := lt_of_le_of_ne (aMinus03_nonneg A) (Ne.symm haM)
    set r0 := Real.sqrt (sM ^ 2 + aMinus03 A ^ 2)
    have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (by positivity)
    set wM := (aMinus03 A)⁻¹ • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A)
    have hwM_mul : pMinus03 * wM = wM := by
      dsimp [wM]; rw [mul_smul_comm, ← mul_assoc, pMinus03_mul_self]
    have hwM_sq : wM * wM = -pMinus03 := by
      dsimp [wM]
      rw [smul_mul_assoc, mul_smul_comm, pMinus03_mul_vbvPart_sq, smul_smul, smul_smul,
        ← neg_one_smul ℝ pMinus03]
      congr 1
      field_simp [haM]
    refine ⟨Real.log r0, Real.arctan2 (aMinus03 A) sM + 2 * Real.pi * (c1m : ℝ), wM,
      hwM_mul, hwM_sq, ?_, ?_⟩
    · rw [log03Reg_A0Minus_def, log03Full_A12Minus_def]
      dsimp only
      simp only [haM, ne_eq, not_false_eq_true, ↓reduceIte, log03_A0Minus_def, log03_A12Minus_def]
      rw [← Algebra.commutes, ← Algebra.smul_def,
        show (1 / 2 : ℝ) * Real.log (sM ^ 2 + aMinus03 A ^ 2) = Real.log r0 by
          dsimp [r0]; rw [Real.log_sqrt (by positivity)]; ring]
      have h1I : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
          (2 : ℝ) • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) := by
        rw [pMinus03_def, smul_mul_assoc, smul_smul]; norm_num
      rw [h1I, smul_smul, smul_smul]
      congr 1
      dsimp [wM, sM]; rw [smul_smul]
      congr 1; ring
    · have hsne : ¬ (aMinus03 A = 0 ∧ sM = 0) := fun h ↦ haM h.1
      simp only [hsne, ↓reduceIte]
      rw [pMinus_mul_A_eq A]
      have hcos : Real.cos (Real.arctan2 (aMinus03 A) sM + 2 * Real.pi * (c1m : ℝ)) =
          Real.cos (Real.arctan2 (aMinus03 A) sM) := by
        rw [show Real.arctan2 (aMinus03 A) sM + 2 * Real.pi * (c1m : ℝ) =
            Real.arctan2 (aMinus03 A) sM + (c1m : ℤ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      have hsin : Real.sin (Real.arctan2 (aMinus03 A) sM + 2 * Real.pi * (c1m : ℝ)) =
          Real.sin (Real.arctan2 (aMinus03 A) sM) := by
        rw [show Real.arctan2 (aMinus03 A) sM + 2 * Real.pi * (c1m : ℝ) =
            Real.arctan2 (aMinus03 A) sM + (c1m : ℤ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      rw [Real.exp_log hr0_pos, hcos, hsin, Real.norm_mul_cos_arctan2,
        Real.norm_mul_sin_arctan2]
      dsimp [wM]; rw [smul_smul, mul_inv_cancel₀ haM, one_smul]

private theorem exp_log03Reg_eq (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m c2p c2m : ℤ) {uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)}
    (huP : uP * uP = -1) (huM : uM * uM = -1) (hUP : UP * UP = -1) (hUM : UM * UM = -1)
    {x : ℝ} (hx : 0 < x) :
    NormedSpace.exp (log03Reg A c1p c1m c2p c2m uP uM UP UM x) =
      (if aPlus03 A = 0 ∧
          coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0
        then x • pPlus03
        else pPlus03 * A) +
      (if aMinus03 A = 0 ∧
          coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0
        then x • pMinus03
        else pMinus03 * A) := by
  obtain ⟨rP, θP, wP, hwPm, hwPs, hLP, hEP⟩ :=
    exp_log03Reg_piece_pos A c1p c2p huP hUP hx
  obtain ⟨rM, θM, wM, hwMm, hwMs, hLM, hEM⟩ :=
    exp_log03Reg_piece_neg A c1m c2m huM hUM hx
  rw [log03Reg_split_eq, hLP, hLM, exp_cl03_idem_split rP θP rM θM hwPm hwPs hwMm hwMs, hEP, hEM]

/-- **Theorem 3.1 (generic `Cl(0, 3)` logarithm)**: for `a₊(A) ≠ 0` and `a₋(A) ≠ 0`,
`NormedSpace.exp (log03Generic A c₁₊ c₁₋) = A`. -/
theorem theoremCl03_generic (A : CliffordAlgebra (realCliffordForm 0 3))
    (haP : aPlus03 A ≠ 0) (haM : aMinus03 A ≠ 0) (c1p c1m : ℤ) :
    NormedSpace.exp (log03Generic A c1p c1m) = A := by
  have he1 : e1 (p := 0) (q := 3) rfl * e1 (p := 0) (q := 3) rfl = -1 := by
    rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  have hnP : ¬ (aPlus03 A = 0 ∧
      coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0) :=
    fun h ↦ haP h.1
  have hnM : ¬ (aMinus03 A = 0 ∧
      coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0) :=
    fun h ↦ haM h.1
  rw [← log03Full_eq_log03Generic haP haM c1p c1m 0 0
      (e1 rfl) (e1 rfl) (e1 rfl) (e1 rfl),
    log03Full_def, exp_log03Reg_eq A c1p c1m 0 0 he1 he1 he1 he1 zero_lt_one]
  simp only [hnP, hnM, ↓reduceIte, decomp_pPlus_pMinus]

/-- **Full `Cl(0, 3)` logarithm** covering both generic and special (`a₊ = 0` or `a₋ = 0`)
cases whenever `detCoeff A ≠ 0`: `exp (log03Full A c₁₊ c₁₋ c₂₊ c₂₋ u₊ u₋ U₊ U₋) = A`. -/
theorem theoremCl03_full (A : CliffordAlgebra (realCliffordForm 0 3))
    (hdet : detCoeff (p := 0) (q := 3) rfl A ≠ 0)
    (c1p c1m c2p c2m : ℤ) {uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)}
    (huP : uP * uP = -1) (huM : uM * uM = -1) (hUP : UP * UP = -1) (hUM : UM * UM = -1) :
    NormedSpace.exp (log03Full A c1p c1m c2p c2m uP uM UP UM) = A := by
  have hdet' :
      (aMinus03 A ^ 2 +
          (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) ^ 2) *
        (aPlus03 A ^ 2 +
          (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) ^ 2) ≠ 0 := by
    convert hdet using 1; exact (cl03_detCoeff_eq_factorized A).symm
  have hM : aMinus03 A ^ 2 +
      (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) ^ 2 ≠ 0 :=
    left_ne_zero_of_mul hdet'
  have hP : aPlus03 A ^ 2 +
      (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) ^ 2 ≠ 0 :=
    right_ne_zero_of_mul hdet'
  have hnP : ¬ (aPlus03 A = 0 ∧
      coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0) := by
    rintro ⟨h1, h2⟩; apply hP; rw [h1, h2]; norm_num
  have hnM : ¬ (aMinus03 A = 0 ∧
      coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0) := by
    rintro ⟨h1, h2⟩; apply hM; rw [h1, h2]; norm_num
  rw [log03Full_def, exp_log03Reg_eq A c1p c1m c2p c2m huP huM hUP hUM zero_lt_one]
  simp only [hnP, hnM, ↓reduceIte, decomp_pPlus_pMinus]

/-- Exact characterization of the exponential image in `Cl(0, 3)`:
`A ∈ Set.range NormedSpace.exp ↔ detCoeff A ≠ 0`. -/
theorem cl03_mem_range_exp_iff (A : CliffordAlgebra (realCliffordForm 0 3)) :
    A ∈ Set.range (NormedSpace.exp :
      CliffordAlgebra (realCliffordForm 0 3) → CliffordAlgebra (realCliffordForm 0 3)) ↔
      detCoeff (p := 0) (q := 3) rfl A ≠ 0 := by
  constructor
  · rintro ⟨L, rfl⟩
    exact detCoeff_exp_ne_zero rfl L
  · intro hdet
    have he1 : e1 (p := 0) (q := 3) rfl * e1 (p := 0) (q := 3) rfl = -1 := by
      rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
    exact ⟨log03Full A 0 0 0 0 (e1 rfl) (e1 rfl) (e1 rfl) (e1 rfl),
      theoremCl03_full A hdet 0 0 0 0 he1 he1 he1 he1⟩

/-- Source erratum witness (`logarithm3D.tex:505-506, 515-517`): `1 + I ≠ 0` in `Cl(0, 3)` has
`detCoeff (1 + I) = 0` and therefore does not belong to `Set.range NormedSpace.exp`. -/
theorem one_add_volI_cl03_notMem_range_exp :
    let z : CliffordAlgebra (realCliffordForm 0 3) := 1 + volI (p := 0) (q := 3) rfl
    z ≠ 0 ∧ detCoeff (p := 0) (q := 3) rfl z = 0 ∧
      z ∉ Set.range (NormedSpace.exp :
        CliffordAlgebra (realCliffordForm 0 3) → CliffordAlgebra (realCliffordForm 0 3)) := by
  intro z
  have hz_eq : cl03EquivQuatProd z = (0, ⟨2, 0, 0, 0⟩) := by
    simp only [z, map_add, map_one, cl03EquivQuatProd_volI]
    ext <;> simp; norm_num
  have hne : z ≠ 0 := by
    intro h0
    have hq := congrArg (fun x ↦ (cl03EquivQuatProd x).2.re) h0
    rw [hz_eq, map_zero] at hq
    dsimp only at hq
    norm_num at hq
  have hdet : detCoeff (p := 0) (q := 3) rfl z = 0 := by
    rw [cl03_detCoeff_eq_normSq_mul, hz_eq]
    simp
  have hnmem : z ∉ Set.range (NormedSpace.exp :
      CliffordAlgebra (realCliffordForm 0 3) → CliffordAlgebra (realCliffordForm 0 3)) := by
    rw [cl03_mem_range_exp_iff]
    exact not_not.mpr hdet
  exact ⟨hne, hdet, hnmem⟩

/-- Regularized `log(0₊)` convergence (`logarithm3D.tex:584-586`, Example 6):
as `x → 0⁺`, `exp (log03Reg A ... x)` converges to `A` (including when `detCoeff A = 0`). -/
theorem tendsto_log03Reg (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m c2p c2m : ℤ) {uP uM UP UM : CliffordAlgebra (realCliffordForm 0 3)}
    (huP : uP * uP = -1) (huM : uM * uM = -1) (hUP : UP * UP = -1) (hUM : UM * UM = -1) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (log03Reg A c1p c1m c2p c2m uP uM UP UM x))
      (𝓝[>] 0) (𝓝 A) := by
  let g : ℝ → CliffordAlgebra (realCliffordForm 0 3) := fun x ↦
    (if aPlus03 A = 0 ∧
        coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0
      then x • pPlus03
      else pPlus03 * A) +
    (if aMinus03 A = 0 ∧
        coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0
      then x • pMinus03
      else pMinus03 * A)
  have hev : (fun x : ℝ ↦ NormedSpace.exp (log03Reg A c1p c1m c2p c2m uP uM UP UM x)) =ᶠ[𝓝[>] 0]
      g := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact exp_log03Reg_eq A c1p c1m c2p c2m huP huM hUP hUM hx
  have hg_cont : Continuous g := by
    dsimp [g]
    refine Continuous.add ?_ ?_
    · by_cases h : aPlus03 A = 0 ∧
          coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0
      · simp only [h]; exact continuous_id.smul continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_const
    · by_cases h : aMinus03 A = 0 ∧
          coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0
      · simp only [h]; exact continuous_id.smul continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_const
  have hg0 : g 0 = A := by
    dsimp [g]
    have hp0 : (if aPlus03 A = 0 ∧
          coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A = 0
        then (0 : ℝ) • pPlus03
        else pPlus03 * A) = pPlus03 * A := by
      split_ifs with h
      · simp only [zero_smul, pPlus_mul_A_eq A, h.2,
          (pPlus03_mul_vbvPart_eq_zero_iff A).mpr h.1, add_zero]
      · rfl
    have hm0 : (if aMinus03 A = 0 ∧
          coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A = 0
        then (0 : ℝ) • pMinus03
        else pMinus03 * A) = pMinus03 * A := by
      split_ifs with h
      · simp only [zero_smul, pMinus_mul_A_eq A, h.2,
          (pMinus03_mul_vbvPart_eq_zero_iff A).mpr h.1, add_zero]
      · rfl
    rw [hp0, hm0, decomp_pPlus_pMinus]
  refine Tendsto.congr' hev.symm ?_
  rw [← hg0]
  exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Limit formula (`logarithm3D.tex:582`): `lim_{a → 0⁺} arctan2 a s / a = 1 / s` for `0 < s`. -/
theorem tendsto_arctan2_div_self {s : ℝ} (hs : 0 < s) :
    Tendsto (fun a : ℝ ↦ Real.arctan2 a s / a) (𝓝[>] 0) (𝓝 (1 / s)) := by
  have hd : HasDerivAt (fun a : ℝ ↦ Real.arctan (a / s)) (1 / s) 0 := by
    convert (Real.hasDerivAt_arctan ((0 : ℝ) / s)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).div_const s) using 1
    · ext a; simp only [Function.comp_apply, id_eq]
    · simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        div_one, one_mul]
  have hslope : Tendsto (fun a : ℝ ↦ Real.arctan (a / s) / a) (𝓝[≠] 0) (𝓝 (1 / s)) := by
    simpa [sub_zero, Real.arctan_zero, smul_eq_mul, div_eq_inv_mul] using
      hd.tendsto_slope_zero
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx
  have heq : ∀ a : ℝ, Real.arctan2 a s / a = Real.arctan (a / s) / a := by
    intro a; rw [Real.arctan2_of_pos hs]
  simp_rw [heq]
  exact hslope.mono_left hsub

end Theorem31

/-! ### Section 3.3: Multivaluedness and Free Multivector (`freeParameters`) -/

section FreeParameters

/-- Discrete free multivector `F` in `Cl(0, 3)` (Eq. `periodicityCL03`). -/
noncomputable def freeMVCl03 (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p c1m : ℤ) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  ((Real.pi * (c1p : ℝ)) / aPlus03 A) •
      ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) +
    ((Real.pi * (c1m : ℝ)) / aMinus03 A) •
      ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A)

/-- Definitional unfolding of `freeMVCl03`. -/
theorem freeMVCl03_def (A : CliffordAlgebra (realCliffordForm 0 3)) (c1p c1m : ℤ) :
    freeMVCl03 A c1p c1m =
      ((Real.pi * (c1p : ℝ)) / aPlus03 A) •
          ((1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) +
        ((Real.pi * (c1m : ℝ)) / aMinus03 A) •
          ((1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A) :=
  (rfl)

/-- Every generic discrete period satisfies `NormedSpace.exp (freeMVCl03 A c₁₊ c₁₋) = 1`. -/
theorem freeMVCl03_exp_eq_one (A : CliffordAlgebra (realCliffordForm 0 3))
    (haP : aPlus03 A ≠ 0) (haM : aMinus03 A ≠ 0) (c1p c1m : ℤ) :
    NormedSpace.exp (freeMVCl03 A c1p c1m) = 1 := by
  let wP := (aPlus03 A)⁻¹ • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A)
  let wM := (aMinus03 A)⁻¹ • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A)
  have hwP_mul : pPlus03 * wP = wP := by
    dsimp [wP]; rw [mul_smul_comm, ← mul_assoc, pPlus03_mul_self]
  have hwM_mul : pMinus03 * wM = wM := by
    dsimp [wM]; rw [mul_smul_comm, ← mul_assoc, pMinus03_mul_self]
  have hwP_sq : wP * wP = -pPlus03 := by
    dsimp [wP]
    rw [smul_mul_assoc, mul_smul_comm, pPlus03_mul_vbvPart_sq, smul_smul, smul_smul,
      ← neg_one_smul ℝ pPlus03]
    congr 1; field_simp [haP]
  have hwM_sq : wM * wM = -pMinus03 := by
    dsimp [wM]
    rw [smul_mul_assoc, mul_smul_comm, pMinus03_mul_vbvPart_sq, smul_smul, smul_smul,
      ← neg_one_smul ℝ pMinus03]
    congr 1; field_simp [haM]
  have h1Ip : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pPlus03_def, smul_mul_assoc, smul_smul]; norm_num
  have h1Im : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pMinus03_def, smul_mul_assoc, smul_smul]; norm_num
  have hF : freeMVCl03 A c1p c1m =
      (0 : ℝ) • pPlus03 + (2 * Real.pi * (c1p : ℝ)) • wP +
        ((0 : ℝ) • pMinus03 + (2 * Real.pi * (c1m : ℝ)) • wM) := by
    rw [freeMVCl03_def]
    simp only [h1Ip, h1Im, zero_smul, zero_add]
    dsimp [wP, wM]
    simp only [smul_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hF, exp_cl03_idem_split 0 (2 * Real.pi * (c1p : ℝ)) 0 (2 * Real.pi * (c1m : ℝ))
    hwP_mul hwP_sq hwM_mul hwM_sq]
  have hcP : Real.cos (2 * Real.pi * (c1p : ℝ)) = 1 := by
    rw [show (2 * Real.pi * (c1p : ℝ) : ℝ) = 0 + (c1p : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hsP : Real.sin (2 * Real.pi * (c1p : ℝ)) = 0 := by
    rw [show (2 * Real.pi * (c1p : ℝ) : ℝ) = 0 + (c1p : ℤ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcM : Real.cos (2 * Real.pi * (c1m : ℝ)) = 1 := by
    rw [show (2 * Real.pi * (c1m : ℝ) : ℝ) = 0 + (c1m : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hsM : Real.sin (2 * Real.pi * (c1m : ℝ)) = 0 := by
    rw [show (2 * Real.pi * (c1m : ℝ) : ℝ) = 0 + (c1m : ℤ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  rw [Real.exp_zero, hcP, hsP, hcM, hsM]
  simp only [mul_one, mul_zero, zero_smul, add_zero, one_smul, pPlus03_add_pMinus03]

/-- The principal generic logarithm commutes with `freeMVCl03 A c₁₊ c₁₋`. -/
theorem commute_log03Generic_freeMVCl03 (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m : ℤ) :
    Commute (log03Generic A 0 0) (freeMVCl03 A c1p c1m) := by
  have h1Ip : (1 + volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pPlus03_def, smul_mul_assoc, smul_smul]; norm_num
  have h1Im : (1 - volI (p := 0) (q := 3) rfl) * vbvPart (p := 0) (q := 3) rfl A =
      (2 : ℝ) • (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [pMinus03_def, smul_mul_assoc, smul_smul]; norm_num
  have hcomm_vbv : Commute (pPlus03 * vbvPart (p := 0) (q := 3) rfl A)
      (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) := by
    rw [Commute, SemiconjBy]
    have h1 : (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) *
        (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) = 0 := by
      calc (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) *
            (pMinus03 * vbvPart (p := 0) (q := 3) rfl A)
          = pPlus03 * (vbvPart (p := 0) (q := 3) rfl A * pMinus03) *
              vbvPart (p := 0) (q := 3) rfl A := by noncomm_ring
        _ = pPlus03 * (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) *
              vbvPart (p := 0) (q := 3) rfl A := by
              rw [(commute_pMinus03 _).eq]
        _ = (pPlus03 * pMinus03) *
              (vbvPart (p := 0) (q := 3) rfl A * vbvPart (p := 0) (q := 3) rfl A) := by
              noncomm_ring
        _ = 0 := by rw [pPlus03_mul_pMinus03, zero_mul]
    have h2 : (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) *
        (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) = 0 := by
      calc (pMinus03 * vbvPart (p := 0) (q := 3) rfl A) *
            (pPlus03 * vbvPart (p := 0) (q := 3) rfl A)
          = pMinus03 * (vbvPart (p := 0) (q := 3) rfl A * pPlus03) *
              vbvPart (p := 0) (q := 3) rfl A := by noncomm_ring
        _ = pMinus03 * (pPlus03 * vbvPart (p := 0) (q := 3) rfl A) *
              vbvPart (p := 0) (q := 3) rfl A := by
              rw [(commute_pPlus03 _).eq]
        _ = (pMinus03 * pPlus03) *
              (vbvPart (p := 0) (q := 3) rfl A * vbvPart (p := 0) (q := 3) rfl A) := by
              noncomm_ring
        _ = 0 := by rw [pMinus03_mul_pPlus03, zero_mul]
    rw [h1, h2]
  have hcomm_F : ∀ X ∈ [log03_A0Plus A, log03_A0Minus A,
      (log03_A0Plus A - log03_A0Minus A) * volI (p := 0) (q := 3) rfl,
      pPlus03 * vbvPart (p := 0) (q := 3) rfl A,
      pMinus03 * vbvPart (p := 0) (q := 3) rfl A],
      Commute X (freeMVCl03 A c1p c1m) := by
    intro X hX
    rw [freeMVCl03_def, h1Ip, h1Im]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl
    · exact Algebra.commutes _ _
    · exact Algebra.commutes _ _
    · rw [log03_A0Plus_def, log03_A0Minus_def, ← map_sub, ← Algebra.smul_def]
      exact ((commute_volI rfl _).smul_left _)
    · exact (((Commute.refl _).smul_right _).smul_right _).add_right
        ((hcomm_vbv.smul_right _).smul_right _)
    · exact ((hcomm_vbv.symm.smul_right _).smul_right _).add_right
        (((Commute.refl _).smul_right _).smul_right _)
  rw [log03Generic_def, log03_A12Plus_def, log03_A12Minus_def, h1Ip, h1Im]
  refine ((((((hcomm_F _ (by simp)).add_left (hcomm_F _ (by simp))).add_left
    (((hcomm_F _ (by simp)).smul_left _).smul_left _)).add_left
    (((hcomm_F _ (by simp)).smul_left _).smul_left _)).add_left
    (hcomm_F _ (by simp))).smul_left _)

/-- Shifting the generic logarithm by `(c₁₊, c₁₋)` adds `freeMVCl03 A c₁₊ c₁₋`
(Eq. `periodicityCL03`). -/
theorem log03Generic_eq_add_freeMVCl03 (A : CliffordAlgebra (realCliffordForm 0 3))
    (c1p c1m : ℤ) :
    log03Generic A c1p c1m = log03Generic A 0 0 + freeMVCl03 A c1p c1m := by
  rw [log03Generic_def, log03Generic_def, freeMVCl03_def,
    log03_A12Plus_def, log03_A12Plus_def, log03_A12Minus_def, log03_A12Minus_def]
  simp only [Int.cast_zero, mul_zero, add_zero]
  have hp : (1 / 2 : ℝ) * ((Real.arctan2 (aPlus03 A)
      (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) +
      2 * Real.pi * (c1p : ℝ)) / aPlus03 A) =
      (1 / 2 : ℝ) * (Real.arctan2 (aPlus03 A)
        (coeff0 (p := 0) (q := 3) rfl A + coeff123 (p := 0) (q := 3) rfl A) /
        aPlus03 A) + Real.pi * (c1p : ℝ) / aPlus03 A := by ring
  have hm : (1 / 2 : ℝ) * ((Real.arctan2 (aMinus03 A)
      (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) +
      2 * Real.pi * (c1m : ℝ)) / aMinus03 A) =
      (1 / 2 : ℝ) * (Real.arctan2 (aMinus03 A)
        (coeff0 (p := 0) (q := 3) rfl A - coeff123 (p := 0) (q := 3) rfl A) /
        aMinus03 A) + Real.pi * (c1m : ℝ) / aMinus03 A := by ring
  simp only [smul_add, smul_smul, hp, hm, add_smul]
  abel

end FreeParameters

end Papers.arxiv_2305_09469

end
