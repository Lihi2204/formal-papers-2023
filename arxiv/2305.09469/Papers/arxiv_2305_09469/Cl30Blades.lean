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

public import Papers.arxiv_2305_09469.Cl30Cl12
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Examples 7–9 and Individual Blade Logarithms in `Cl(3, 0)` and `Cl(1, 2)`

Formalizes Examples 7, 8, and 9 (`logarithm3D.tex:1074-1154`) and Section 4.4 (`individualcl30`,
`logarithm3D.tex:1155-1219`) for `Cl(3, 0)`, together with algebraic isomorphism transport to
`Cl(1, 2)` via `cl30EquivCl12`.

## Main declarations

* `example7A`, `example7Log`, `arctan_golden_ratio`, `example7_cl30`: generic MV example.
* `example8A`, `example8Log`, `example8_cl30`: center MV example (`1 - 2 I`).
* `example9A`, `example9LogReg`, `example9_cl30`: singular `Det(A) = 0` regularized `0₊` limit.
* `vecNorm30`, `bivNorm30`, `rotorNorm30`, `centerNorm30`, `paravecNormSq30`: grade norms.
* `logVecCl30`, `logBivCl30`, `logRotorCl30`, `logRotorReg`, `logCenterCl30`, `logCenterReg`:
  individual blade and combination logarithms and exponential inverse theorems.
* `example7_cl12`, `example8_cl12`, `example9_cl12`, `exp_cl30EquivCl12_vec`,
  `exp_cl30EquivCl12_biv`, `exp_cl30EquivCl12_rotor_branch1`, `exp_cl30EquivCl12_center`:
  `Cl(1, 2)` transport theorems.

## Source correspondence

Corresponds to Examples 7–9 and Section 4.4 (`individualcl30`) of A. Acus and A. Dargys,
`arXiv:2305.09469`.

## Formalization Notes

See `README.md#formalization-notes` for:
* Example 9 (`logarithm3D.tex:1130-1141`): the arctangent term drops `-π` in `arctan(-6, -13)`
  (`-π + arctan(6/13)`), writes `(-6 + 13 e₁₂₃)` instead of `(-13 + 6 e₁₂₃)` in `A_{1,2_arctan}`,
  and includes stray `+ 6(ba + cA)` terms in intermediate equations (`1131`, `1133`).
* `RotorCl30` (`logarithm3D.tex:1195-1197`): branch 2 includes `a₀ = 0` (where no finite log
  exists; only a `log(0₊)` limit exists), and branch 3 (`a₀ < 0`) writes `2π(c₁ + 1)I` instead
  of `π(2c₁ + 1)I`.
* Section 4.4 (`logarithm3D.tex:1168`): writes Clifford conjugate (`star`) instead of reversion
  (`reverse`) in the center norm formula (`1206` uses `\widetilde`, i.e., `reverse`).
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal

private lemma cos_pi_div_two_add_int (c : ℤ) :
    Real.cos (Real.pi * (1 / 2 + 2 * (c : ℝ))) = 0 := by
  rw [show Real.pi * (1 / 2 + 2 * (c : ℝ)) = Real.pi / 2 + (c : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]

private lemma sin_pi_div_two_add_int (c : ℤ) :
    Real.sin (Real.pi * (1 / 2 + 2 * (c : ℝ))) = 1 := by
  rw [show Real.pi * (1 / 2 + 2 * (c : ℝ)) = Real.pi / 2 + (c : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]

private lemma cos_pi_add_int (c : ℤ) :
    Real.cos (Real.pi * (1 + 2 * (c : ℝ))) = -1 := by
  rw [show Real.pi * (1 + 2 * (c : ℝ)) = (c : ℤ) * (2 * Real.pi) + Real.pi by ring,
    Real.cos_int_mul_two_pi_add_pi]

private lemma sin_pi_add_int (c : ℤ) :
    Real.sin (Real.pi * (1 + 2 * (c : ℝ))) = 0 := by
  rw [show Real.pi * (1 + 2 * (c : ℝ)) = Real.pi + (c : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi]

private lemma cos_two_pi_mul_int (c : ℤ) :
    Real.cos (2 * Real.pi * (c : ℝ)) = 1 := by
  rw [show 2 * Real.pi * (c : ℝ) = (c : ℤ) * (2 * Real.pi) by ring, Real.cos_int_mul_two_pi]

private lemma sin_two_pi_mul_int (c : ℤ) :
    Real.sin (2 * Real.pi * (c : ℝ)) = 0 := by
  simpa [mul_comm (2 * Real.pi)] using Real.sin_add_int_mul_two_pi 0 c

private lemma half_log_sq (r : ℝ) : (1 / 2 : ℝ) * Real.log (r ^ 2) = Real.log r := by
  rw [Real.log_pow, Nat.cast_ofNat]; ring

/-! ### Examples 7, 8, and 9 in `Cl(3, 0)` -/

section Examples789

/-- Multivector `A = -2 + e₁ + e₂₃ - 3 I` from Example 7 (`logarithm3D.tex:1076`). -/
noncomputable def example7A : CliffordAlgebra (realCliffordForm 3 0) :=
  ofCoeffs rfl (-2) 1 0 0 0 0 1 (-3)

theorem example7A_def :
    example7A = ofCoeffs rfl (-2) 1 0 0 0 0 1 (-3) := (rfl)

theorem example7A_eq :
    example7A = (-2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      e1 (p := 3) (q := 0) rfl + e23 (p := 3) (q := 0) rfl -
      (3 : ℝ) • volI (p := 3) (q := 0) rfl := by
  rw [example7A_def, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  simp only [one_smul, zero_smul, add_zero, neg_smul]
  abel

/-- Closed-form logarithm of `example7A` (`logarithm3D.tex:1087-1090`), with `c₁, c₂ ∈ ℤ`. -/
noncomputable def example7Log (c1 c2 : ℤ) : CliffordAlgebra (realCliffordForm 3 0) :=
  (Real.log 5 / 4) • ((3 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
      e1 (p := 3) (q := 0) rfl) +
    ((1 / 2 : ℝ) * Real.arctan (2 / 11)) • e23 (p := 3) (q := 0) rfl +
    (-Real.pi + Real.arctan ((1 + Real.sqrt 5) / 2)) • volI (p := 3) (q := 0) rfl +
    (2 * Real.pi) • ((c1 : ℝ) • volI (p := 3) (q := 0) rfl -
      (c2 : ℝ) • e23 (p := 3) (q := 0) rfl)

theorem example7Log_def (c1 c2 : ℤ) :
    example7Log c1 c2 =
      (Real.log 5 / 4) • ((3 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
          e1 (p := 3) (q := 0) rfl) +
        ((1 / 2 : ℝ) * Real.arctan (2 / 11)) • e23 (p := 3) (q := 0) rfl +
        (-Real.pi + Real.arctan ((1 + Real.sqrt 5) / 2)) • volI (p := 3) (q := 0) rfl +
        (2 * Real.pi) • ((c1 : ℝ) • volI (p := 3) (q := 0) rfl -
          (c2 : ℝ) • e23 (p := 3) (q := 0) rfl) := (rfl)

/-- Golden-ratio arctangent identity `arctan((1 + √5) / 2) = π / 2 - arctan(2) / 2`. -/
theorem arctan_golden_ratio :
    Real.arctan ((1 + Real.sqrt 5) / 2) = Real.pi / 2 - Real.arctan 2 / 2 := by
  let y : ℝ := (Real.sqrt 5 - 1) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1_lt : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_lt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hy_lt : y < 1 := by dsimp [y]; linarith
  have hy_sq_lt : y * y < 1 := by nlinarith
  have hden_ne : 1 - y * y ≠ 0 := by linarith
  have hmul : y + y = 2 * (1 - y * y) := by dsimp [y]; ring_nf; rw [h5]; ring
  have hfrac : (y + y) / (1 - y * y) = 2 := by rw [hmul, mul_div_cancel_right₀ _ hden_ne]
  have hinv_mul : y * ((1 + Real.sqrt 5) / 2) = 1 := by dsimp [y]; ring_nf; rw [h5]; ring
  have hinv : y⁻¹ = (1 + Real.sqrt 5) / 2 := inv_eq_of_mul_eq_one_right hinv_mul
  rw [← hinv, Real.arctan_inv_of_pos hy_pos]
  have h2 : 2 * Real.arctan y = Real.arctan 2 := by
    calc 2 * Real.arctan y = Real.arctan y + Real.arctan y := two_mul _
      _ = Real.arctan ((y + y) / (1 - y * y)) := Real.arctan_add hy_sq_lt
      _ = Real.arctan 2 := by rw [hfrac]
  linarith

/-- Verified invariants of `example7A`: `a₊ = 1`, `a₋ = 1`, `k₊² = 5`, `k₋² = 25`, `u = e₁`,
and `I * u = e₂₃`. -/
theorem example7A_invariants :
    aPlus30 (p := 3) (q := 0) rfl example7A = 1 ∧
      aMinus30 (p := 3) (q := 0) rfl example7A = 1 ∧
      kPlusSq30 (p := 3) (q := 0) rfl example7A = 5 ∧
      kMinusSq30 (p := 3) (q := 0) rfl example7A = 25 ∧
      unitVbv30 (p := 3) (q := 0) rfl example7A = e1 (p := 3) (q := 0) rfl ∧
      volI (p := 3) (q := 0) rfl * unitVbv30 (p := 3) (q := 0) rfl example7A =
        e23 (p := 3) (q := 0) rfl := by
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have hd : dotPart (p := 3) (q := 0) rfl example7A = 0 := by
    rw [example7A_def, dotPart_eq]
    simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs, hw]
    norm_num
  have hwedge : wedgeScalar (p := 3) (q := 0) rfl example7A = 1 := by
    rw [example7A_def, wedgeScalar_def]
    simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have hw_ne : (2 : ℝ) * 1 ≠ 0 := by norm_num
  have haP : aPlus30 (p := 3) (q := 0) rfl example7A = 1 := by
    rw [aPlus30_def]; dsimp only; rw [hd, hwedge]
    simp only [hw_ne, ↓reduceIte, zero_add]
    rw [show (0 : ℝ) ^ 2 + (2 * 1) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have haM : aMinus30 (p := 3) (q := 0) rfl example7A = 1 := by
    rw [aMinus30_def]; dsimp only; rw [hd, hwedge]
    simp only [hw_ne, ↓reduceIte, zero_add]
    rw [show (0 : ℝ) ^ 2 + (2 * 1) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      ← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hkPsq : kPlusSq30 (p := 3) (q := 0) rfl example7A = 5 := by
    rw [kPlusSq30_def, haP, haM, example7A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hkMsq : kMinusSq30 (p := 3) (q := 0) rfl example7A = 25 := by
    rw [kMinusSq30_def, haP, haM, example7A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hunit : unitVbv30 (p := 3) (q := 0) rfl example7A = e1 (p := 3) (q := 0) rfl := by
    rw [unitVbv30_def, invZ30_def, haP, haM, example7A_def, vbvPart_ofCoeffs]
    simp only [zero_smul, add_zero, zero_add, one_smul]
    rw [smul_mul_assoc, sub_mul, one_mul, mul_add, volI_mul_e1, volI_mul_e23]
    simp only [hw, one_smul, mul_one, neg_smul]
    rw [show ((1 : ℝ) ^ 2 + 1 ^ 2)⁻¹ •
        (e1 (p := 3) (q := 0) rfl + e23 (p := 3) (q := 0) rfl -
          (e23 (p := 3) (q := 0) rfl + -e1 (p := 3) (q := 0) rfl)) =
        (2⁻¹ : ℝ) • ((2 : ℝ) • e1 (p := 3) (q := 0) rfl) by module, smul_smul]
    norm_num
  have hIu : volI (p := 3) (q := 0) rfl * unitVbv30 (p := 3) (q := 0) rfl example7A =
      e23 (p := 3) (q := 0) rfl := by
    rw [hunit, volI_mul_e1, hw, one_smul]
  exact ⟨haP, haM, hkPsq, hkMsq, hunit, hIu⟩

/-- Equivalence of `example7Log c1 c2` and `log30Generic rfl example7A (-c2) c1`. -/
theorem example7Log_eq_log30Generic (c1 c2 : ℤ) :
    example7Log c1 c2 = log30Generic (p := 3) (q := 0) rfl example7A (-c2) c1 := by
  obtain ⟨haP, haM, hkPsq, hkMsq, hunit, hIu⟩ := example7A_invariants
  have hkP : kPlus30 (p := 3) (q := 0) rfl example7A = Real.sqrt 5 := by rw [kPlus30_def, hkPsq]
  have hkM : kMinus30 (p := 3) (q := 0) rfl example7A = 5 := by
    rw [kMinus30_def, hkMsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hax : log30ArctanX (p := 3) (q := 0) rfl example7A = 11 := by
    rw [log30ArctanX_def, haP, haM, example7A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hay : log30ArctanY (p := 3) (q := 0) rfl example7A = 2 := by
    rw [log30ArctanY_def, haP, haM, example7A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hbx : log30BisectorX (p := 3) (q := 0) rfl example7A = -5 - 3 * Real.sqrt 5 := by
    rw [log30BisectorX_def, haP, hkP, hkM, example7A_def, coeff0_ofCoeffs]; ring
  have hby : log30BisectorY (p := 3) (q := 0) rfl example7A = -10 - 4 * Real.sqrt 5 := by
    rw [log30BisectorY_def, haM, hkP, hkM, example7A_def, coeff123_ofCoeffs]; ring
  have hbx_neg : log30BisectorX (p := 3) (q := 0) rfl example7A < 0 := by
    have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    rw [hbx]; linarith
  have hby_neg : log30BisectorY (p := 3) (q := 0) rfl example7A < 0 := by
    have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    rw [hby]; linarith
  have hratio : (-10 - 4 * Real.sqrt 5) / (-5 - 3 * Real.sqrt 5) = (1 + Real.sqrt 5) / 2 := by
    have hne : (-5 - 3 * Real.sqrt 5 : ℝ) ≠ 0 := by rw [← hbx]; exact hbx_neg.ne
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff hne]
    ring_nf; rw [h5]; ring
  have harc2 : Real.arctan2 (log30BisectorY (p := 3) (q := 0) rfl example7A)
      (log30BisectorX (p := 3) (q := 0) rfl example7A) =
      -Real.pi + Real.arctan ((1 + Real.sqrt 5) / 2) := by
    rw [arctan2_of_neg_of_neg hbx_neg hby_neg, hbx, hby, hratio]; ring
  have harc1 : Real.arctan2 (log30ArctanY (p := 3) (q := 0) rfl example7A)
      (log30ArctanX (p := 3) (q := 0) rfl example7A) =
      Real.arctan (2 / 11) := by
    rw [hax, hay, Real.arctan2_of_pos (by norm_num)]
  have hsqrt5 : Real.log (Real.sqrt 5) = Real.log 5 / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
  rw [log30Generic_def, log30GenericS_def, log30GenericLog_def, log30GenericArctan_def,
    log30GenericI_def, hkP, hkM, hsqrt5, hIu, hunit, harc1, harc2, example7Log_def]
  push_cast
  simp only [smul_sub, smul_smul, add_smul]
  module

/-- **Example 7** (`logarithm3D.tex:1074-1094`): `exp (example7Log c₁ c₂) = example7A`. -/
theorem example7_cl30 (c1 c2 : ℤ) :
    NormedSpace.exp (example7Log c1 c2) = example7A := by
  obtain ⟨haP, haM, hkPsq, hkMsq, _, _⟩ := example7A_invariants
  have ha : aPlus30 (p := 3) (q := 0) rfl example7A ^ 2 +
      aMinus30 (p := 3) (q := 0) rfl example7A ^ 2 ≠ 0 := by
    rw [haP, haM]; norm_num
  have hkP : kPlusSq30 (p := 3) (q := 0) rfl example7A ≠ 0 := by rw [hkPsq]; norm_num
  have hkM : kMinusSq30 (p := 3) (q := 0) rfl example7A ≠ 0 := by rw [hkMsq]; norm_num
  have hbis : log30BisectorX (p := 3) (q := 0) rfl example7A ≠ 0 ∨
      log30BisectorY (p := 3) (q := 0) rfl example7A ≠ 0 := by
    left
    rw [log30BisectorX_def, haP, kPlus30_def, hkPsq, kMinus30_def, hkMsq,
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      example7A_def, coeff0_ofCoeffs]
    have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  rw [example7Log_eq_log30Generic]
  exact theoremCl30_generic rfl hI_30 ha hkP hkM hbis (-c2) c1

/-- Center multivector `A = 1 - 2 I` from Example 8 (`logarithm3D.tex:1098`). -/
noncomputable def example8A : CliffordAlgebra (realCliffordForm 3 0) :=
  ofCoeffs rfl 1 0 0 0 0 0 0 (-2)

theorem example8A_def :
    example8A = ofCoeffs rfl 1 0 0 0 0 0 0 (-2) := (rfl)

/-- Closed-form logarithm of `example8A` (`logarithm3D.tex:1109-1110`) with free `Û` (`Û^2 = -1`)
and integers `c₁, c₂`. -/
noncomputable def example8Log (Uhat : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  (Real.log 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    (-Real.arctan 2 + 2 * Real.pi * (c2 : ℝ)) • volI (p := 3) (q := 0) rfl +
    (2 * Real.pi * (c1 : ℝ)) • Uhat

theorem example8Log_def (Uhat : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    example8Log Uhat c1 c2 =
      (Real.log 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (-Real.arctan 2 + 2 * Real.pi * (c2 : ℝ)) • volI (p := 3) (q := 0) rfl +
        (2 * Real.pi * (c1 : ℝ)) • Uhat := (rfl)

/-- **Example 8** (`logarithm3D.tex:1097-1113`): `exp (example8Log Û c₁ c₂) = 1 - 2 I` whenever
`Û * Û = -1`, matching complex `log(1 - 2i)` at `c₁ = c₂ = 0`. -/
theorem example8_cl30 {Uhat : CliffordAlgebra (realCliffordForm 3 0)} (hU : Uhat * Uhat = -1)
    (c1 c2 : ℤ) :
    NormedSpace.exp (example8Log Uhat c1 c2) = example8A ∧
      example8Log Uhat 0 0 =
        ofComplex30 (p := 3) (q := 0) rfl
          (((Real.log 5 / 2 : ℝ) : ℂ) - (Real.arctan 2 : ℂ) * Complex.I) := by
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have hd : dotPart (p := 3) (q := 0) rfl example8A = 0 := by
    rw [example8A_def, dotPart_eq]
    simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs, hw]
    norm_num
  have hwedge : wedgeScalar (p := 3) (q := 0) rfl example8A = 0 := by
    rw [example8A_def, wedgeScalar_def]
    simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have haP : aPlus30 (p := 3) (q := 0) rfl example8A = 0 := by simp [aPlus30_def, hd, hwedge]
  have haM : aMinus30 (p := 3) (q := 0) rfl example8A = 0 := by simp [aMinus30_def, hd, hwedge]
  have ha : aPlus30 (p := 3) (q := 0) rfl example8A ^ 2 +
      aMinus30 (p := 3) (q := 0) rfl example8A ^ 2 = 0 := by
    rw [haP, haM]; norm_num
  have h0 : coeff0 (p := 3) (q := 0) rfl example8A ^ 2 +
      coeff123 (p := 3) (q := 0) rfl example8A ^ 2 ≠ 0 := by
    rw [example8A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hV : vbvPart (p := 3) (q := 0) rfl example8A = 0 := by
    rw [example8A_def, vbvPart_ofCoeffs]; simp
  have hlog_eq :
      example8Log Uhat c1 c2 = log30Full (p := 3) (q := 0) rfl example8A Uhat c1 c2 := by
    have hnot_a : ¬(aPlus30 (p := 3) (q := 0) rfl example8A ^ 2 +
        aMinus30 (p := 3) (q := 0) rfl example8A ^ 2 ≠ 0) :=
      not_not.mpr ha
    rw [log30Full_def, log30FullS_def, log30FullLog_def, log30FullArctan_def, log30FullI_def]
    simp only [eq_false hnot_a, eq_true h0, hV, ↓reduceIte, mul_zero, zero_add, add_zero]
    rw [example8A_def, coeff0_ofCoeffs, coeff123_ofCoeffs, Real.arctan2_of_pos (by norm_num),
      show (-2 : ℝ) / 1 = -2 by norm_num, Real.arctan_neg,
      show (1 : ℝ) ^ 2 + (-2) ^ 2 = 5 by norm_num, example8Log_def]
    module
  refine ⟨?_, ?_⟩
  · rw [hlog_eq]
    exact theoremCl30_nilp rfl hI_30 ha h0 hU c1 c2
  · rw [example8Log_def, ofComplex30_def]
    simp only [Int.cast_zero, mul_zero, zero_smul, add_zero, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, sub_zero, Complex.sub_im,
      Complex.mul_im, mul_one, zero_sub]

/-- Singular multivector `A = 6 + (-8e₁ - 2e₃) + (-e₁₂ + 10e₁₃ + 10e₂₃) - 13I` from Example 9
(`logarithm3D.tex:1123-1124`). -/
noncomputable def example9A : CliffordAlgebra (realCliffordForm 3 0) :=
  ofCoeffs rfl 6 (-8) 0 (-2) (-1) 10 10 (-13)

theorem example9A_def :
    example9A = ofCoeffs rfl 6 (-8) 0 (-2) (-1) 10 10 (-13) := (rfl)

/-- Corrected regularized logarithm family `L₉(x)` for Example 9 (`logarithm3D.tex:1138-1141`):
fixes `(-6 + 13 I)` to `(-13 + 6 I)` and restores `-π` in `arctan(6/13) - π`. -/
noncomputable def example9LogReg (c1 c2 : ℤ) (x : ℝ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  let vbv := vbvPart (p := 3) (q := 0) rfl example9A
  ((1 / 2 : ℝ) * (Real.log (2 * Real.sqrt 205) + Real.log x)) •
      (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    (((1 / 410 : ℝ) * (Real.log (2 * Real.sqrt 205) - Real.log x)) •
        ((6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl) +
      ((Real.pi / 205 : ℝ) * (1 / 2 + 2 * (c1 : ℝ))) •
        ((-13 : ℝ) • 1 + (6 : ℝ) • volI (p := 3) (q := 0) rfl)) * vbv +
    (Real.arctan (6 / 13) - Real.pi + 2 * Real.pi * (c2 : ℝ)) • volI (p := 3) (q := 0) rfl

theorem example9LogReg_def (c1 c2 : ℤ) (x : ℝ) :
    let vbv := vbvPart (p := 3) (q := 0) rfl example9A
    example9LogReg c1 c2 x =
      ((1 / 2 : ℝ) * (Real.log (2 * Real.sqrt 205) + Real.log x)) •
          (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (((1 / 410 : ℝ) * (Real.log (2 * Real.sqrt 205) - Real.log x)) •
            ((6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl) +
          ((Real.pi / 205 : ℝ) * (1 / 2 + 2 * (c1 : ℝ))) •
            ((-13 : ℝ) • 1 + (6 : ℝ) • volI (p := 3) (q := 0) rfl)) * vbv +
        (Real.arctan (6 / 13) - Real.pi + 2 * Real.pi * (c2 : ℝ)) •
          volI (p := 3) (q := 0) rfl := (rfl)

/-- Verified invariants of `example9A`: `a₊ = 6`, `a₋ = -13`, `k₊² = 820`, `k₋² = 0`. -/
theorem example9A_invariants :
    aPlus30 (p := 3) (q := 0) rfl example9A = 6 ∧
      aMinus30 (p := 3) (q := 0) rfl example9A = -13 ∧
      kPlusSq30 (p := 3) (q := 0) rfl example9A = 820 ∧
      kMinusSq30 (p := 3) (q := 0) rfl example9A = 0 := by
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have hd : dotPart (p := 3) (q := 0) rfl example9A = -133 := by
    rw [example9A_def, dotPart_eq]
    simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs, hw]
    norm_num
  have hwedge : wedgeScalar (p := 3) (q := 0) rfl example9A = -78 := by
    rw [example9A_def, wedgeScalar_def]
    simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
      coeff13_ofCoeffs, coeff23_ofCoeffs]
    norm_num
  have hw_ne : (2 : ℝ) * (-78) ≠ 0 := by norm_num
  have haP : aPlus30 (p := 3) (q := 0) rfl example9A = 6 := by
    rw [aPlus30_def]; dsimp only; rw [hd, hwedge]
    simp only [hw_ne, ↓reduceIte]
    rw [show (-133 : ℝ) ^ 2 + (2 * -78) ^ 2 = 205 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (-133 + 205 : ℝ) / 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have haM : aMinus30 (p := 3) (q := 0) rfl example9A = -13 := by
    rw [aMinus30_def]; dsimp only; rw [hd, hwedge]
    simp only [hw_ne, ↓reduceIte]
    rw [show (-133 : ℝ) ^ 2 + (2 * -78) ^ 2 = 205 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (-133 + 205 : ℝ) = 72 by norm_num, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) * 72 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hkPsq : kPlusSq30 (p := 3) (q := 0) rfl example9A = 820 := by
    rw [kPlusSq30_def, haP, haM, example9A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hkMsq : kMinusSq30 (p := 3) (q := 0) rfl example9A = 0 := by
    rw [kMinusSq30_def, haP, haM, example9A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  exact ⟨haP, haM, hkPsq, hkMsq⟩

/-- **Example 9** (`logarithm3D.tex:1116-1153`, corrected): `exp (example9LogReg c₁ c₂ x)`
converges to `example9A` as `x → 0₊`. -/
theorem example9_cl30 (c1 c2 : ℤ) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (example9LogReg c1 c2 x)) (𝓝[>] 0) (𝓝 example9A) := by
  obtain ⟨haP, haM, hkPsq, hkMsq⟩ := example9A_invariants
  have ha : aPlus30 (p := 3) (q := 0) rfl example9A ^ 2 +
      aMinus30 (p := 3) (q := 0) rfl example9A ^ 2 ≠ 0 := by
    rw [haP, haM]; norm_num
  have hkP : kPlus30 (p := 3) (q := 0) rfl example9A = 2 * Real.sqrt 205 := by
    rw [kPlus30_def, hkPsq, show (820 : ℝ) = 2 ^ 2 * 205 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hunit : unitVbv30 (p := 3) (q := 0) rfl example9A =
      (205⁻¹ : ℝ) • ((6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl) *
        vbvPart (p := 3) (q := 0) rfl example9A := by
    rw [unitVbv30_def, invZ30_def, haP, haM]
    rw [show ((6 : ℝ) ^ 2 + (-13) ^ 2)⁻¹ = (205⁻¹ : ℝ) by norm_num,
      show (6 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
          (-13 : ℝ) • volI (p := 3) (q := 0) rfl =
        (6 : ℝ) • 1 + (13 : ℝ) • volI (p := 3) (q := 0) rfl by module]
  have hIunit : volI (p := 3) (q := 0) rfl * unitVbv30 (p := 3) (q := 0) rfl example9A =
      (205⁻¹ : ℝ) • ((-13 : ℝ) • 1 + (6 : ℝ) • volI (p := 3) (q := 0) rfl) *
        vbvPart (p := 3) (q := 0) rfl example9A := by
    rw [hunit, ← mul_assoc, mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
      volI_sq_neg_one rfl hI_30]
    congr 2
    module
  have harc : Real.arctan2 (-aPlus30 (p := 3) (q := 0) rfl example9A)
      (aMinus30 (p := 3) (q := 0) rfl example9A) =
      Real.arctan (6 / 13) - Real.pi := by
    rw [haP, haM, arctan2_of_neg_of_neg (by norm_num) (by norm_num)]
    norm_num
  have hreg : ∀ x : ℝ, example9LogReg c1 c2 x = log30Reg rfl example9A c1 c2 x := by
    intro x
    rw [example9LogReg_def, log30Reg_def]; dsimp only
    have hkP_ne : kPlusSq30 (p := 3) (q := 0) rfl example9A ≠ 0 := by rw [hkPsq]; norm_num
    simp only [eq_false hkP_ne, hkMsq, ↓reduceIte, hkP, harc]
    rw [hIunit, hunit]
    simp only [add_mul, smul_mul_assoc, smul_smul]
    rw [show (1 / 410 : ℝ) * (Real.log (2 * Real.sqrt 205) - Real.log x) =
        1 / 2 * (Real.log (2 * Real.sqrt 205) - Real.log x) * 205⁻¹ by ring,
      show (Real.pi / 205 : ℝ) * (1 / 2 + 2 * (c1 : ℝ)) =
        Real.pi * (1 / 2 + 2 * (c1 : ℝ)) * 205⁻¹ by ring]
    abel
  simp_rw [hreg]
  exact tendsto_log30Reg rfl hI_30 ha (Or.inr hkMsq) c1 c2

end Examples789

/-! ### Section 4.4: Grade Norms and Individual Blade Logarithms (`individualcl30`) -/

section IndividualBladesCl30

/-- Vector norm `‖ba‖ = √(a₁² + a₂² + a₃²)` in `Cl(3, 0)` (`logarithm3D.tex:1160`). -/
noncomputable def vecNorm30 (A : CliffordAlgebra (realCliffordForm 3 0)) : ℝ :=
  Real.sqrt (coeff1 (p := 3) (q := 0) rfl A ^ 2 +
    coeff2 (p := 3) (q := 0) rfl A ^ 2 + coeff3 (p := 3) (q := 0) rfl A ^ 2)

/-- Bivector norm `‖cA‖ = √(a₁₂² + a₁₃² + a₂₃²)` in `Cl(3, 0)` (`logarithm3D.tex:1161-1162`). -/
noncomputable def bivNorm30 (A : CliffordAlgebra (realCliffordForm 3 0)) : ℝ :=
  Real.sqrt (coeff12 (p := 3) (q := 0) rfl A ^ 2 +
    coeff13 (p := 3) (q := 0) rfl A ^ 2 + coeff23 (p := 3) (q := 0) rfl A ^ 2)

/-- Rotor norm `‖a₀ + cA‖ = √(a₀² + a₁₂² + a₁₃² + a₂₃²)` (`logarithm3D.tex:1163-1165`). -/
noncomputable def rotorNorm30 (A : CliffordAlgebra (realCliffordForm 3 0)) : ℝ :=
  Real.sqrt (coeff0 (p := 3) (q := 0) rfl A ^ 2 + coeff12 (p := 3) (q := 0) rfl A ^ 2 +
    coeff13 (p := 3) (q := 0) rfl A ^ 2 + coeff23 (p := 3) (q := 0) rfl A ^ 2)

/-- Center norm `‖a₀ + a₁₂₃ I‖ = √(a₀² + a₁₂₃²)` (`logarithm3D.tex:1166-1168, 1206`). -/
noncomputable def centerNorm30 (A : CliffordAlgebra (realCliffordForm 3 0)) : ℝ :=
  Real.sqrt (coeff0 (p := 3) (q := 0) rfl A ^ 2 + coeff123 (p := 3) (q := 0) rfl A ^ 2)

/-- Indefinite paravector norm-square `a₀² - a₁² - a₂² - a₃²` (`logarithm3D.tex:1214-1216`). -/
noncomputable def paravecNormSq30 (A : CliffordAlgebra (realCliffordForm 3 0)) : ℝ :=
  coeff0 (p := 3) (q := 0) rfl A ^ 2 - coeff1 (p := 3) (q := 0) rfl A ^ 2 -
    coeff2 (p := 3) (q := 0) rfl A ^ 2 - coeff3 (p := 3) (q := 0) rfl A ^ 2

theorem vecNorm30_def (A : CliffordAlgebra (realCliffordForm 3 0)) :
    vecNorm30 A = Real.sqrt (coeff1 (p := 3) (q := 0) rfl A ^ 2 +
      coeff2 (p := 3) (q := 0) rfl A ^ 2 + coeff3 (p := 3) (q := 0) rfl A ^ 2) := (rfl)

theorem bivNorm30_def (A : CliffordAlgebra (realCliffordForm 3 0)) :
    bivNorm30 A = Real.sqrt (coeff12 (p := 3) (q := 0) rfl A ^ 2 +
      coeff13 (p := 3) (q := 0) rfl A ^ 2 + coeff23 (p := 3) (q := 0) rfl A ^ 2) := (rfl)

theorem rotorNorm30_def (A : CliffordAlgebra (realCliffordForm 3 0)) :
    rotorNorm30 A = Real.sqrt
      (coeff0 (p := 3) (q := 0) rfl A ^ 2 + coeff12 (p := 3) (q := 0) rfl A ^ 2 +
        coeff13 (p := 3) (q := 0) rfl A ^ 2 + coeff23 (p := 3) (q := 0) rfl A ^ 2) := (rfl)

theorem centerNorm30_def (A : CliffordAlgebra (realCliffordForm 3 0)) :
    centerNorm30 A =
      Real.sqrt (coeff0 (p := 3) (q := 0) rfl A ^ 2 +
        coeff123 (p := 3) (q := 0) rfl A ^ 2) := (rfl)

theorem paravecNormSq30_def (A : CliffordAlgebra (realCliffordForm 3 0)) :
    paravecNormSq30 A = coeff0 (p := 3) (q := 0) rfl A ^ 2 -
      coeff1 (p := 3) (q := 0) rfl A ^ 2 - coeff2 (p := 3) (q := 0) rfl A ^ 2 -
      coeff3 (p := 3) (q := 0) rfl A ^ 2 := (rfl)

theorem vecNorm30_nonneg (A : CliffordAlgebra (realCliffordForm 3 0)) : 0 ≤ vecNorm30 A :=
  Real.sqrt_nonneg _

theorem bivNorm30_nonneg (A : CliffordAlgebra (realCliffordForm 3 0)) : 0 ≤ bivNorm30 A :=
  Real.sqrt_nonneg _

theorem rotorNorm30_nonneg (A : CliffordAlgebra (realCliffordForm 3 0)) : 0 ≤ rotorNorm30 A :=
  Real.sqrt_nonneg _

theorem centerNorm30_nonneg (A : CliffordAlgebra (realCliffordForm 3 0)) : 0 ≤ centerNorm30 A :=
  Real.sqrt_nonneg _

@[simp]
theorem vecNorm30_sq (A : CliffordAlgebra (realCliffordForm 3 0)) :
    vecNorm30 A ^ 2 = coeff1 (p := 3) (q := 0) rfl A ^ 2 +
      coeff2 (p := 3) (q := 0) rfl A ^ 2 + coeff3 (p := 3) (q := 0) rfl A ^ 2 := by
  rw [vecNorm30_def, Real.sq_sqrt (by positivity)]

@[simp]
theorem bivNorm30_sq (A : CliffordAlgebra (realCliffordForm 3 0)) :
    bivNorm30 A ^ 2 = coeff12 (p := 3) (q := 0) rfl A ^ 2 +
      coeff13 (p := 3) (q := 0) rfl A ^ 2 + coeff23 (p := 3) (q := 0) rfl A ^ 2 := by
  rw [bivNorm30_def, Real.sq_sqrt (by positivity)]

@[simp]
theorem rotorNorm30_sq (A : CliffordAlgebra (realCliffordForm 3 0)) :
    rotorNorm30 A ^ 2 =
      coeff0 (p := 3) (q := 0) rfl A ^ 2 + coeff12 (p := 3) (q := 0) rfl A ^ 2 +
        coeff13 (p := 3) (q := 0) rfl A ^ 2 + coeff23 (p := 3) (q := 0) rfl A ^ 2 := by
  rw [rotorNorm30_def, Real.sq_sqrt (by positivity)]

@[simp]
theorem centerNorm30_sq (A : CliffordAlgebra (realCliffordForm 3 0)) :
    centerNorm30 A ^ 2 =
      coeff0 (p := 3) (q := 0) rfl A ^ 2 + coeff123 (p := 3) (q := 0) rfl A ^ 2 := by
  rw [centerNorm30_def, Real.sq_sqrt (by positivity)]

/-- Vector square identity `ba * ba = algebraMap ℝ _ (‖ba‖²)` in `Cl(3, 0)`. -/
theorem vecPart_mul_self (A : CliffordAlgebra (realCliffordForm 3 0)) :
    vecPart (p := 3) (q := 0) rfl A * vecPart (p := 3) (q := 0) rfl A =
      algebraMap ℝ _ (vecNorm30 A ^ 2) := by
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have h12 : e1 (p := 3) (q := 0) rfl * e2 (p := 3) (q := 0) rfl =
      e12 (p := 3) (q := 0) rfl := (e12_def rfl).symm
  have h13 : e1 (p := 3) (q := 0) rfl * e3 (p := 3) (q := 0) rfl =
      e13 (p := 3) (q := 0) rfl := (e13_def rfl).symm
  have h23 : e2 (p := 3) (q := 0) rfl * e3 (p := 3) (q := 0) rfl =
      e23 (p := 3) (q := 0) rfl := (e23_def rfl).symm
  rw [vecPart_apply, vecNorm30_sq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e1_sq, e2_sq, e3_sq, hw, map_one,
    h12, h13, h23, e2_mul_e1, e3_mul_e1, e3_mul_e2, Algebra.algebraMap_eq_smul_one, smul_neg,
    sq, map_add]
  module

/-- Bivector reverse product `cA * reverse cA = algebraMap ℝ _ (‖cA‖²)` and
`cA * cA = algebraMap ℝ _ (-‖cA‖²)` in `Cl(3, 0)`. -/
theorem bivPart_mul_reverse_and_self (A : CliffordAlgebra (realCliffordForm 3 0)) :
    bivPart (p := 3) (q := 0) rfl A * reverse (bivPart (p := 3) (q := 0) rfl A) =
        algebraMap ℝ _ (bivNorm30 A ^ 2) ∧
      bivPart (p := 3) (q := 0) rfl A * bivPart (p := 3) (q := 0) rfl A =
        algebraMap ℝ _ (-(bivNorm30 A ^ 2)) := by
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have hself : bivPart (p := 3) (q := 0) rfl A * bivPart (p := 3) (q := 0) rfl A =
      algebraMap ℝ _ (-(bivNorm30 A ^ 2)) := by
    rw [bivPart_apply, bivNorm30_sq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e12_sq, e13_sq, e23_sq,
      e12_mul_e13, e13_mul_e12, e12_mul_e23, e23_mul_e12, e13_mul_e23, e23_mul_e13, hw,
      mul_one, map_neg, map_one, Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul, sq]
    module
  have hrev : reverse (bivPart (p := 3) (q := 0) rfl A) = -(bivPart (p := 3) (q := 0) rfl A) := by
    rw [bivPart_apply]
    simp only [map_add, map_smul, reverse_e12, reverse_e13, reverse_e23, smul_neg]
    abel
  refine ⟨?_, hself⟩
  rw [hrev, mul_neg, hself, map_neg, neg_neg]

/-- Rotor norm identity `M₀,₂ * reverse M₀,₂ = algebraMap ℝ _ (‖M₀,₂‖²)` in `Cl(3, 0)`. -/
theorem rotor_mul_reverse (A : CliffordAlgebra (realCliffordForm 3 0)) :
    let R := scalPart (p := 3) (q := 0) rfl A + bivPart (p := 3) (q := 0) rfl A
    R * reverse R = algebraMap ℝ _ (rotorNorm30 A ^ 2) := by
  intro R
  have hrev : reverse (bivPart (p := 3) (q := 0) rfl A) =
      -(bivPart (p := 3) (q := 0) rfl A) := by
    rw [bivPart_apply]
    simp only [map_add, map_smul, reverse_e12, reverse_e13, reverse_e23, smul_neg]
    abel
  have hrevR :
      reverse R = scalPart (p := 3) (q := 0) rfl A - bivPart (p := 3) (q := 0) rfl A := by
    dsimp [R]
    rw [map_add, scalPart_apply, reverse.commutes, hrev, sub_eq_add_neg]
  dsimp [R]
  rw [hrevR, scalPart_apply, add_mul, mul_sub, mul_sub,
    Algebra.commutes _ (bivPart (p := 3) (q := 0) rfl A),
    (bivPart_mul_reverse_and_self A).2, sub_add_sub_cancel, ← map_mul, ← map_sub,
    rotorNorm30_sq, bivNorm30_sq]
  congr 1; ring

/-- Center norm identity `M₀,₃ * reverse M₀,₃ = algebraMap ℝ _ (‖M₀,₃‖²)` in `Cl(3, 0)`.
(Note `logarithm3D.tex:1168` writes Clifford conjugation instead of reversion; `1206` uses
reversion.) -/
theorem center_mul_reverse (A : CliffordAlgebra (realCliffordForm 3 0)) :
    let Z := scalPart (p := 3) (q := 0) rfl A + pseudoPart (p := 3) (q := 0) rfl A
    Z * reverse Z = algebraMap ℝ _ (centerNorm30 A ^ 2) := by
  intro Z
  have hrevZ : reverse Z =
      scalPart (p := 3) (q := 0) rfl A - pseudoPart (p := 3) (q := 0) rfl A := by
    dsimp [Z]
    rw [map_add, scalPart_apply, reverse.commutes, pseudoPart_apply, map_smul,
      reverse_volI (p := 3) (q := 0) rfl, smul_neg, sub_eq_add_neg]
  dsimp [Z]
  rw [hrevZ, scalPart_apply, pseudoPart_apply, centerNorm30_sq]
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
    one_mul, mul_one, volI_sq_neg_one rfl hI_30, smul_neg, sq]
  module

/-- Paravector norm identity `M₀,₁ * star M₀,₁ = algebraMap ℝ _ (paravecNormSq30 A)` together
with indefinite sign-split witnesses `1` (`> 0`), `1 + e₁` (`= 0`), `e₁` (`< 0`). -/
theorem paravec_mul_star_and_signs (A : CliffordAlgebra (realCliffordForm 3 0)) :
    let P := scalPart (p := 3) (q := 0) rfl A + vecPart (p := 3) (q := 0) rfl A
    P * star P = algebraMap ℝ _ (paravecNormSq30 A) ∧
      0 < paravecNormSq30 (1 : CliffordAlgebra (realCliffordForm 3 0)) ∧
      paravecNormSq30 (1 + e1 (p := 3) (q := 0) rfl) = 0 ∧
      paravecNormSq30 (e1 (p := 3) (q := 0) rfl) < 0 := by
  intro P
  have hstar : star P = scalPart (p := 3) (q := 0) rfl A - vecPart (p := 3) (q := 0) rfl A := by
    dsimp [P]
    rw [star_add, scalPart_apply, Algebra.algebraMap_eq_smul_one, CliffordAlgebra.star_smul,
      star_one, vecPart_apply]
    have hsi : ∀ k : Fin 3,
        star (basisVec (p := 3) (q := 0) rfl k) = -(basisVec (p := 3) (q := 0) rfl k) := by
      intro k; rw [CliffordAlgebra.star_def, basisVec_def]; simp
    have hs1 : star (e1 (p := 3) (q := 0) rfl) = -(e1 (p := 3) (q := 0) rfl) := by
      rw [e1_def]; exact hsi 0
    have hs2 : star (e2 (p := 3) (q := 0) rfl) = -(e2 (p := 3) (q := 0) rfl) := by
      rw [e2_def]; exact hsi 1
    have hs3 : star (e3 (p := 3) (q := 0) rfl) = -(e3 (p := 3) (q := 0) rfl) := by
      rw [e3_def]; exact hsi 2
    simp only [star_add, CliffordAlgebra.star_smul, hs1, hs2, hs3, smul_neg]
    abel
  have hmul : P * star P = algebraMap ℝ _ (paravecNormSq30 A) := by
    dsimp [P]
    rw [hstar, scalPart_apply, add_mul, mul_sub, mul_sub,
      Algebra.commutes _ (vecPart (p := 3) (q := 0) rfl A),
      vecPart_mul_self A, sub_add_sub_cancel, ← map_mul, ← map_sub, paravecNormSq30_def,
      vecNorm30_sq]
    congr 1; ring
  have h1 : (1 : CliffordAlgebra (realCliffordForm 3 0)) =
      ofCoeffs rfl 1 0 0 0 0 0 0 0 := by simp [ofCoeffs_def]
  have h1e1 : 1 + e1 (p := 3) (q := 0) rfl = ofCoeffs rfl 1 1 0 0 0 0 0 0 := by
    simp [ofCoeffs_def]
  have he1 : e1 (p := 3) (q := 0) rfl = ofCoeffs rfl 0 1 0 0 0 0 0 0 := by
    simp [ofCoeffs_def]
  refine ⟨hmul, ?_, ?_, ?_⟩
  · rw [paravecNormSq30_def, h1, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
      coeff3_ofCoeffs]; norm_num
  · rw [paravecNormSq30_def, h1e1, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
      coeff3_ofCoeffs]; norm_num
  · rw [paravecNormSq30_def, he1, coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs,
      coeff3_ofCoeffs]; norm_num

/-- Logarithm of a pure vector in `Cl(3, 0)` (Eq. `VecForCl30`, `logarithm3D.tex:1172-1176`). -/
noncomputable def logVecCl30 (A : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  ((1 / 2 : ℝ) * Real.log (vecNorm30 A ^ 2)) •
      (1 : CliffordAlgebra (realCliffordForm 3 0)) -
    (Real.pi * (1 / 2 + 2 * (c2 : ℝ)) / vecNorm30 A) •
      (vecPart (p := 3) (q := 0) rfl A * volI (p := 3) (q := 0) rfl) +
    (Real.pi * (1 / 2 + 2 * (c1 : ℝ))) • volI (p := 3) (q := 0) rfl

theorem logVecCl30_def (A : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    logVecCl30 A c1 c2 =
      ((1 / 2 : ℝ) * Real.log (vecNorm30 A ^ 2)) •
          (1 : CliffordAlgebra (realCliffordForm 3 0)) -
        (Real.pi * (1 / 2 + 2 * (c2 : ℝ)) / vecNorm30 A) •
          (vecPart (p := 3) (q := 0) rfl A * volI (p := 3) (q := 0) rfl) +
        (Real.pi * (1 / 2 + 2 * (c1 : ℝ))) • volI (p := 3) (q := 0) rfl := (rfl)

/-- For a pure vector `A = vecPart A` with `‖A‖² ≠ 0`, `exp (logVecCl30 A c₁ c₂) = A`. -/
theorem exp_logVecCl30 {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = vecPart (p := 3) (q := 0) rfl A) (hn : vecNorm30 A ^ 2 ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logVecCl30 A c1 c2) = A := by
  have hv_ne : vecNorm30 A ≠ 0 := fun h ↦ hn (by rw [h]; norm_num)
  have hv_pos : 0 < vecNorm30 A := lt_of_le_of_ne (vecNorm30_nonneg A) hv_ne.symm
  let w : CliffordAlgebra (realCliffordForm 3 0) :=
    ((vecNorm30 A)⁻¹ • vecPart (p := 3) (q := 0) rfl A) * volI (p := 3) (q := 0) rfl
  have hw_sq : w * w = -1 := by
    have hcomm := (commute_volI rfl ((vecNorm30 A)⁻¹ • vecPart (p := 3) (q := 0) rfl A)).eq
    calc w * w = (((vecNorm30 A)⁻¹ • vecPart (p := 3) (q := 0) rfl A) *
            ((vecNorm30 A)⁻¹ • vecPart (p := 3) (q := 0) rfl A)) *
          (volI (p := 3) (q := 0) rfl * volI (p := 3) (q := 0) rfl) := by
          dsimp [w]; rw [mul_assoc, ← mul_assoc (volI (p := 3) (q := 0) rfl), hcomm]; noncomm_ring
      _ = -1 := by
          rw [smul_mul_assoc, mul_smul_comm, vecPart_mul_self A, smul_smul,
            Algebra.algebraMap_eq_smul_one, smul_smul, volI_sq_neg_one rfl hI_30]
          have h1 : (vecNorm30 A)⁻¹ * (vecNorm30 A)⁻¹ * vecNorm30 A ^ 2 = 1 := by
            field_simp [hv_ne]
          rw [h1, one_smul, mul_neg_one]
  let θ1 : ℝ := -(Real.pi * (1 / 2 + 2 * (c2 : ℝ)))
  let θ2 : ℝ := Real.pi * (1 / 2 + 2 * (c1 : ℝ))
  have hmid : -(Real.pi * (1 / 2 + 2 * (c2 : ℝ)) / vecNorm30 A) •
      (vecPart (p := 3) (q := 0) rfl A * volI (p := 3) (q := 0) rfl) = θ1 • w := by
    dsimp [θ1, w]; rw [smul_mul_assoc, smul_smul]; congr 1; ring
  have hlog_eq : logVecCl30 A c1 c2 =
      (Real.log (vecNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)) + θ1 • w) +
        θ2 • volI (p := 3) (q := 0) rfl := by
    rw [logVecCl30_def, half_log_sq, sub_eq_add_neg, ← neg_smul, hmid]
  have hcomm1 : Commute (Real.log (vecNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      (θ1 • w) := ((Commute.one_left w).smul_left _).smul_right _
  have hcomm2 : Commute (Real.log (vecNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      θ1 • w) (θ2 • volI (p := 3) (q := 0) rfl) :=
    (((Commute.one_left _).smul_left _).add_left
      ((commute_volI rfl _).symm.smul_left _)).smul_right _
  rw [hlog_eq, NormedSpace.exp_add_of_commute hcomm2, NormedSpace.exp_add_of_commute hcomm1,
    NormedSpace.exp_real_smul_one, Real.exp_log hv_pos, exp_smul_of_sq_eq_neg_one hw_sq θ1,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30) θ2]
  have hc1 : Real.cos θ1 = 0 := by dsimp [θ1]; rw [Real.cos_neg]; exact cos_pi_div_two_add_int c2
  have hs1 : Real.sin θ1 = -1 := by dsimp [θ1]; rw [Real.sin_neg, sin_pi_div_two_add_int]
  have hc2 : Real.cos θ2 = 0 := cos_pi_div_two_add_int c1
  have hs2 : Real.sin θ2 = 1 := sin_pi_div_two_add_int c1
  rw [hc1, hs1, hc2, hs2]
  simp only [zero_smul, zero_add, neg_one_smul, one_smul, one_mul, smul_mul_assoc,
    mul_neg, neg_mul]
  dsimp [w]
  rw [mul_assoc, volI_sq_neg_one rfl hI_30, mul_neg_one, smul_neg, neg_neg,
    smul_smul, mul_inv_cancel₀ hv_ne, one_smul, ← hA]

/-- Logarithm of a pure bivector in `Cl(3, 0)` (Eq. `BivForCl30`, `logarithm3D.tex:1180-1184`). -/
noncomputable def logBivCl30 (A : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  ((1 / 2 : ℝ) * Real.log (bivNorm30 A ^ 2)) •
      (1 : CliffordAlgebra (realCliffordForm 3 0)) -
    (Real.pi * (1 / 2 + 2 * (c2 : ℝ)) / bivNorm30 A) • bivPart (p := 3) (q := 0) rfl A +
    (Real.pi * (1 + 2 * (c1 : ℝ))) • volI (p := 3) (q := 0) rfl

theorem logBivCl30_def (A : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    logBivCl30 A c1 c2 =
      ((1 / 2 : ℝ) * Real.log (bivNorm30 A ^ 2)) •
          (1 : CliffordAlgebra (realCliffordForm 3 0)) -
        (Real.pi * (1 / 2 + 2 * (c2 : ℝ)) / bivNorm30 A) • bivPart (p := 3) (q := 0) rfl A +
        (Real.pi * (1 + 2 * (c1 : ℝ))) • volI (p := 3) (q := 0) rfl := (rfl)

/-- For a pure bivector `A = bivPart A` with `‖A‖² ≠ 0`, `exp (logBivCl30 A c₁ c₂) = A`. -/
theorem exp_logBivCl30 {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = bivPart (p := 3) (q := 0) rfl A) (hn : bivNorm30 A ^ 2 ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logBivCl30 A c1 c2) = A := by
  have hb_ne : bivNorm30 A ≠ 0 := fun h ↦ hn (by rw [h]; norm_num)
  have hb_pos : 0 < bivNorm30 A := lt_of_le_of_ne (bivNorm30_nonneg A) hb_ne.symm
  let u : CliffordAlgebra (realCliffordForm 3 0) :=
    (bivNorm30 A)⁻¹ • bivPart (p := 3) (q := 0) rfl A
  have hu_sq : u * u = -1 := by
    dsimp [u]
    rw [smul_mul_assoc, mul_smul_comm, (bivPart_mul_reverse_and_self A).2, smul_smul,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    have h1 : (bivNorm30 A)⁻¹ * (bivNorm30 A)⁻¹ * -(bivNorm30 A ^ 2) = -1 := by
      field_simp [hb_ne]
    rw [h1, neg_one_smul]
  let θ1 : ℝ := -(Real.pi * (1 / 2 + 2 * (c2 : ℝ)))
  let θ2 : ℝ := Real.pi * (1 + 2 * (c1 : ℝ))
  have hmid : -(Real.pi * (1 / 2 + 2 * (c2 : ℝ)) / bivNorm30 A) •
      bivPart (p := 3) (q := 0) rfl A = θ1 • u := by
    dsimp [θ1, u]; rw [smul_smul]; congr 1; ring
  have hlog_eq : logBivCl30 A c1 c2 =
      (Real.log (bivNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)) + θ1 • u) +
        θ2 • volI (p := 3) (q := 0) rfl := by
    rw [logBivCl30_def, half_log_sq, sub_eq_add_neg, ← neg_smul, hmid]
  have hcomm1 : Commute (Real.log (bivNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      (θ1 • u) := ((Commute.one_left u).smul_left _).smul_right _
  have hcomm2 : Commute (Real.log (bivNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      θ1 • u) (θ2 • volI (p := 3) (q := 0) rfl) :=
    (((Commute.one_left _).smul_left _).add_left
      ((commute_volI rfl _).symm.smul_left _)).smul_right _
  rw [hlog_eq, NormedSpace.exp_add_of_commute hcomm2, NormedSpace.exp_add_of_commute hcomm1,
    NormedSpace.exp_real_smul_one, Real.exp_log hb_pos, exp_smul_of_sq_eq_neg_one hu_sq θ1,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30) θ2]
  have hc1 : Real.cos θ1 = 0 := by dsimp [θ1]; rw [Real.cos_neg]; exact cos_pi_div_two_add_int c2
  have hs1 : Real.sin θ1 = -1 := by dsimp [θ1]; rw [Real.sin_neg, sin_pi_div_two_add_int]
  have hc2 : Real.cos θ2 = -1 := cos_pi_add_int c1
  have hs2 : Real.sin θ2 = 0 := sin_pi_add_int c1
  rw [hc1, hs1, hc2, hs2]
  simp only [zero_smul, zero_add, add_zero, neg_one_smul, one_mul, mul_neg, neg_neg,
    smul_mul_assoc, mul_one]
  dsimp [u]
  rw [smul_smul, mul_inv_cancel₀ hb_ne, one_smul, ← hA]

/-- Corrected rotor logarithm in `Cl(3, 0)` (Eq. `RotorCl30`, `logarithm3D.tex:1187-1201`):
restricts branch 2 to `0 < a₀` (as `0` has no finite log) and corrects branch 3 (`a₀ < 0`)
from `2π(c₁ + 1)I` to `π(2c₁ + 1)I`. -/
noncomputable def logRotorCl30 (A : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  let a0 := coeff0 (p := 3) (q := 0) rfl A
  let b := bivNorm30 A
  if b ≠ 0 ∧ a0 ≠ 0 then
    ((1 / 2 : ℝ) * Real.log (rotorNorm30 A ^ 2)) •
        (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      (Real.arctan2 0 a0 + 2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl +
      ((2 * Real.pi * (c2 : ℝ) -
          (1 / 2 : ℝ) * Real.arctan2 (-2 * a0 * b) (a0 ^ 2 - b ^ 2)) / b) •
        bivPart (p := 3) (q := 0) rfl A
  else if b = 0 ∧ 0 < a0 then
    Real.log a0 • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      (2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl
  else if b = 0 ∧ a0 < 0 then
    Real.log (-a0) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      (Real.pi * (2 * (c1 : ℝ) + 1)) • volI (p := 3) (q := 0) rfl
  else if b ≠ 0 ∧ a0 = 0 then
    logBivCl30 A c1 c2
  else 0

theorem logRotorCl30_def (A : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    let a0 := coeff0 (p := 3) (q := 0) rfl A
    let b := bivNorm30 A
    logRotorCl30 A c1 c2 =
      if b ≠ 0 ∧ a0 ≠ 0 then
        ((1 / 2 : ℝ) * Real.log (rotorNorm30 A ^ 2)) •
            (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          (Real.arctan2 0 a0 + 2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl +
          ((2 * Real.pi * (c2 : ℝ) -
              (1 / 2 : ℝ) * Real.arctan2 (-2 * a0 * b) (a0 ^ 2 - b ^ 2)) / b) •
            bivPart (p := 3) (q := 0) rfl A
      else if b = 0 ∧ 0 < a0 then
        Real.log a0 • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          (2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl
      else if b = 0 ∧ a0 < 0 then
        Real.log (-a0) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          (Real.pi * (2 * (c1 : ℝ) + 1)) • volI (p := 3) (q := 0) rfl
      else if b ≠ 0 ∧ a0 = 0 then
        logBivCl30 A c1 c2
      else 0 := (rfl)

/-- Regularized scalar `0₊` family for the zero rotor `a₀ = 0, ‖cA‖ = 0`. -/
noncomputable def logRotorReg (c1 : ℤ) (x : ℝ) : CliffordAlgebra (realCliffordForm 3 0) :=
  Real.log x • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    (2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl

theorem logRotorReg_def (c1 : ℤ) (x : ℝ) :
    logRotorReg c1 x = Real.log x • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      (2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl := (rfl)

/-- **Rotor Logarithm (Generic Rotor Branch 1)**: when `A = a₀ + cA`, `‖cA‖ ≠ 0`, and `a₀ ≠ 0`,
`exp (logRotorCl30 A c₁ c₂) = A` (holds for both `a₀ > 0` and `a₀ < 0`). -/
theorem exp_logRotorCl30_branch1 {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = scalPart (p := 3) (q := 0) rfl A + bivPart (p := 3) (q := 0) rfl A)
    (hb : bivNorm30 A ≠ 0) (ha0 : coeff0 (p := 3) (q := 0) rfl A ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logRotorCl30 A c1 c2) = A := by
  let a0 := coeff0 (p := 3) (q := 0) rfl A
  let b := bivNorm30 A
  let r := rotorNorm30 A
  have hb_pos : 0 < b := lt_of_le_of_ne (bivNorm30_nonneg A) (Ne.symm hb)
  have hr_sq : r ^ 2 = a0 ^ 2 + b ^ 2 := by
    dsimp [r, b, a0]; rw [rotorNorm30_sq, bivNorm30_sq]; ring
  have hr_pos : 0 < r := by
    dsimp [r]; rw [rotorNorm30_def]; exact Real.sqrt_pos.mpr (by positivity)
  let s : ℝ := if 0 < a0 then 1 else -1
  have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsa_pos : 0 < s * a0 := by
    dsimp [s, a0]
    rcases lt_or_gt_of_ne ha0 with h | h
    · simp only [h.not_gt, ↓reduceIte]; linarith
    · simp only [h, ↓reduceIte]; linarith
  let w : ℂ := ((s * a0 : ℝ) : ℂ) + ((s * b : ℝ) : ℂ) * Complex.I
  have hw_norm : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I,
      show (s * a0) ^ 2 + (s * b) ^ 2 = (s * s) * (a0 ^ 2 + b ^ 2) by ring,
      hs_sq, one_mul, ← hr_sq, Real.sqrt_sq hr_pos.le]
  let φ : ℝ := Complex.arg w
  have hw_arg : Complex.arg w = Real.arctan2 (s * b) (s * a0) := by
    simpa [w] using (Real.arctan2_def (s * b) (s * a0)).symm
  have hφ_eq : φ = Real.arctan ((s * b) / (s * a0)) := by
    dsimp [φ]; rw [hw_arg, Real.arctan2_of_pos hsa_pos]
  have hφ_neg_half : -(Real.pi / 2) < φ := by rw [hφ_eq]; exact Real.neg_pi_div_two_lt_arctan _
  have hφ_pos_half : φ < Real.pi / 2 := by rw [hφ_eq]; exact Real.arctan_lt_pi_div_two _
  have h2φ_mem : -2 * φ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hw_conj_sq : starRingEnd ℂ (w * w) =
      ((a0 ^ 2 - b ^ 2 : ℝ) : ℂ) + ((-2 * a0 * b : ℝ) : ℂ) * Complex.I := by
    dsimp [w]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    have hs2 : s ^ 2 = 1 := by rw [sq, hs_sq]
    apply Complex.ext
    · simp [pow_two]; ring_nf; rw [hs2]; ring
    · simp [pow_two]; ring_nf; rw [hs2]; ring
  have hw_polar : starRingEnd ℂ (w * w) =
      ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((-2 * φ : ℝ) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm] at h
    have hc : starRingEnd ℂ w = (r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← h]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [φ]
    rw [map_mul, hc]
    calc ((r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) *
          ((r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I))
        = ((r ^ 2 : ℝ) : ℂ) *
            (Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      _ = ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((-2 * φ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  have harctan_dbl : Real.arctan2 (-2 * a0 * b) (a0 ^ 2 - b ^ 2) = -2 * φ := by
    rw [Real.arctan2_def, ← hw_conj_sq, hw_polar, Complex.arg_real_mul _ (sq_pos_of_pos hr_pos),
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Real.arctan2_def]
    exact Real.arctan2_sin_cos h2φ_mem
  have hr_sq' : r = Real.sqrt ((s * a0) ^ 2 + (s * b) ^ 2) := by
    rw [show (s * a0) ^ 2 + (s * b) ^ 2 = (s * s) * (a0 ^ 2 + b ^ 2) by ring,
      hs_sq, one_mul, ← hr_sq, Real.sqrt_sq hr_pos.le]
  have hcos_φ : r * Real.cos φ = s * a0 := by
    dsimp [φ]; rw [hw_arg, hr_sq']; exact Real.norm_mul_cos_arctan2 (s * b) (s * a0)
  have hsin_φ : r * Real.sin φ = s * b := by
    dsimp [φ]; rw [hw_arg, hr_sq']; exact Real.norm_mul_sin_arctan2 (s * b) (s * a0)
  let u : CliffordAlgebra (realCliffordForm 3 0) := b⁻¹ • bivPart (p := 3) (q := 0) rfl A
  have hu_sq : u * u = -1 := by
    dsimp [u]
    rw [smul_mul_assoc, mul_smul_comm, (bivPart_mul_reverse_and_self A).2, smul_smul,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    have h1 : b⁻¹ * b⁻¹ * -(b ^ 2) = -1 := by field_simp [hb]
    rw [h1, neg_one_smul]
  let θ1 : ℝ := φ + 2 * Real.pi * (c2 : ℝ)
  let θ2 : ℝ := Real.arctan2 0 a0 + 2 * Real.pi * (c1 : ℝ)
  have hlog_eq : logRotorCl30 A c1 c2 =
      (Real.log r • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          θ2 • volI (p := 3) (q := 0) rfl) +
        θ1 • u := by
    rw [logRotorCl30_def]
    simp only [hb, ha0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have h1 : ((1 / 2 : ℝ) * Real.log (rotorNorm30 A ^ 2)) = Real.log r := half_log_sq r
    have h2 : ((2 * Real.pi * (c2 : ℝ) -
        (1 / 2 : ℝ) * Real.arctan2 (-2 * a0 * b) (a0 ^ 2 - b ^ 2)) / b) •
          bivPart (p := 3) (q := 0) rfl A = θ1 • u := by
      dsimp only [θ1, u]; rw [harctan_dbl, smul_smul]; congr 1; ring
    rw [h1]; change _ = _; rw [h2]
  have hcomm1 : Commute (Real.log r • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      (θ2 • volI (p := 3) (q := 0) rfl) := ((Commute.one_left _).smul_left _).smul_right _
  have hcomm2 : Commute (Real.log r • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      θ2 • volI (p := 3) (q := 0) rfl) (θ1 • u) :=
    (((Commute.one_left _).smul_left _).add_left
      ((commute_volI rfl _).smul_left _)).smul_right _
  have hcos_θ2 : Real.cos θ2 = s := by
    dsimp [θ2, s, a0]
    rcases lt_or_gt_of_ne ha0 with h | h
    · have hpi : Real.arctan2 0 (coeff0 (p := 3) (q := 0) rfl A) = Real.pi :=
        Real.arctan2_eq_pi_iff.mpr ⟨h, rfl⟩
      simp only [h.not_gt, ↓reduceIte]
      rw [hpi, show Real.pi + 2 * Real.pi * (c1 : ℝ) =
        (c1 : ℤ) * (2 * Real.pi) + Real.pi by ring, Real.cos_int_mul_two_pi_add_pi]
    · simp only [h, ↓reduceIte, Real.arctan2_of_pos h, zero_div, Real.arctan_zero, zero_add]
      exact cos_two_pi_mul_int c1
  have hsin_θ2 : Real.sin θ2 = 0 := by
    dsimp [θ2, a0]
    rcases lt_or_gt_of_ne ha0 with h | h
    · have hpi : Real.arctan2 0 (coeff0 (p := 3) (q := 0) rfl A) = Real.pi :=
        Real.arctan2_eq_pi_iff.mpr ⟨h, rfl⟩
      rw [hpi, show Real.pi + 2 * Real.pi * (c1 : ℝ) =
        Real.pi + (c1 : ℤ) * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi, Real.sin_pi]
    · rw [Real.arctan2_of_pos h, zero_div, Real.arctan_zero, zero_add]
      exact sin_two_pi_mul_int c1
  have hcos_θ1 : Real.cos θ1 = Real.cos φ := by
    dsimp [θ1]
    rw [show φ + 2 * Real.pi * (c2 : ℝ) = φ + (c2 : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  have hsin_θ1 : Real.sin θ1 = Real.sin φ := by
    dsimp [θ1]
    rw [show φ + 2 * Real.pi * (c2 : ℝ) = φ + (c2 : ℤ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  rw [hlog_eq, NormedSpace.exp_add_of_commute hcomm2, NormedSpace.exp_add_of_commute hcomm1,
    NormedSpace.exp_real_smul_one, Real.exp_log hr_pos,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30) θ2,
    exp_smul_of_sq_eq_neg_one hu_sq θ1, hcos_θ2, hsin_θ2, hcos_θ1, hsin_θ1]
  simp only [zero_smul, add_zero, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add,
    smul_smul]
  have h1 : Real.cos φ * (s * r) = a0 := by
    calc Real.cos φ * (s * r) = s * (r * Real.cos φ) := by ring
      _ = s * (s * a0) := by rw [hcos_φ]
      _ = (s * s) * a0 := by ring
      _ = a0 := by rw [hs_sq, one_mul]
  have h2 : (Real.sin φ * (s * r)) • u = bivPart (p := 3) (q := 0) rfl A := by
    have hb_eq : Real.sin φ * (s * r) = b := by
      calc Real.sin φ * (s * r) = s * (r * Real.sin φ) := by ring
        _ = s * (s * b) := by rw [hsin_φ]
        _ = (s * s) * b := by ring
        _ = b := by rw [hs_sq, one_mul]
    dsimp [u]
    rw [hb_eq, smul_smul, mul_inv_cancel₀ hb, one_smul]
  rw [h1, h2]
  conv_rhs => rw [hA, scalPart_apply, Algebra.algebraMap_eq_smul_one]

/-- **Rotor Logarithm (Positive Scalar Branch 2)**: for `0 < a₀` (`cA = 0`),
`exp (logRotorCl30 A c₁ c₂) = A`. -/
theorem exp_logRotorCl30_pos_scalar {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = scalPart (p := 3) (q := 0) rfl A) (hb : bivNorm30 A = 0)
    (ha0 : 0 < coeff0 (p := 3) (q := 0) rfl A) (c1 c2 : ℤ) :
    NormedSpace.exp (logRotorCl30 A c1 c2) = A := by
  rw [logRotorCl30_def]
  simp only [hb, ha0, ne_eq, not_true_eq_false, false_and, and_self, ↓reduceIte]
  have hcomm : Commute (Real.log (coeff0 (p := 3) (q := 0) rfl A) •
      (1 : CliffordAlgebra (realCliffordForm 3 0)))
      ((2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl) :=
    ((Commute.one_left _).smul_left _).smul_right _
  rw [NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one, Real.exp_log ha0,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30), cos_two_pi_mul_int,
    sin_two_pi_mul_int]
  simp only [one_smul, zero_smul, add_zero, mul_one]
  conv_rhs => rw [hA, scalPart_apply, Algebra.algebraMap_eq_smul_one]

/-- **Rotor Logarithm (Negative Scalar Branch 3, corrected)**: for `a₀ < 0` (`cA = 0`),
using `π(2c₁ + 1)I` (not `2π(c₁ + 1)I`), `exp (logRotorCl30 A c₁ c₂) = A`. -/
theorem exp_logRotorCl30_neg_scalar {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = scalPart (p := 3) (q := 0) rfl A) (hb : bivNorm30 A = 0)
    (ha0 : coeff0 (p := 3) (q := 0) rfl A < 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logRotorCl30 A c1 c2) = A := by
  rw [logRotorCl30_def]
  simp only [hb, ha0, ha0.not_gt, ne_eq, not_true_eq_false, false_and, and_false, and_self,
    ↓reduceIte]
  have hcomm : Commute (Real.log (-coeff0 (p := 3) (q := 0) rfl A) •
      (1 : CliffordAlgebra (realCliffordForm 3 0)))
      ((Real.pi * (2 * (c1 : ℝ) + 1)) • volI (p := 3) (q := 0) rfl) :=
    ((Commute.one_left _).smul_left _).smul_right _
  have hcos : Real.cos (Real.pi * (2 * (c1 : ℝ) + 1)) = -1 := by
    rw [show Real.pi * (2 * (c1 : ℝ) + 1) = Real.pi * (1 + 2 * (c1 : ℝ)) by ring]
    exact cos_pi_add_int c1
  have hsin : Real.sin (Real.pi * (2 * (c1 : ℝ) + 1)) = 0 := by
    rw [show Real.pi * (2 * (c1 : ℝ) + 1) = Real.pi * (1 + 2 * (c1 : ℝ)) by ring]
    exact sin_pi_add_int c1
  rw [NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
    Real.exp_log (neg_pos.mpr ha0), exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30),
    hcos, hsin]
  simp only [zero_smul, add_zero, one_smul, neg_smul, mul_neg, neg_neg, mul_one]
  conv_rhs => rw [hA, scalPart_apply, Algebra.algebraMap_eq_smul_one]

/-- **Rotor Logarithm (Pure Bivector Branch 4)**: when `‖cA‖ ≠ 0` and `a₀ = 0`, `logRotorCl30`
delegates to `logBivCl30` and satisfies `exp (logRotorCl30 A c₁ c₂) = A`. -/
theorem exp_logRotorCl30_biv {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = bivPart (p := 3) (q := 0) rfl A) (hb : bivNorm30 A ≠ 0)
    (ha0 : coeff0 (p := 3) (q := 0) rfl A = 0) (c1 c2 : ℤ) :
    NormedSpace.exp (logRotorCl30 A c1 c2) = A := by
  rw [logRotorCl30_def]
  simp only [hb, ha0, ne_eq, not_false_eq_true, not_true_eq_false, and_false, false_and,
    and_self, ↓reduceIte]
  exact exp_logBivCl30 hA (pow_ne_zero 2 hb) c1 c2

/-- Erratum guard for `RotorCl30` branch 2 (`logarithm3D.tex:1195`): `0` admits no finite
logarithm (`0 ∉ Set.range exp`), while `exp (logRotorReg c₁ x) → 0` as `x → 0₊`. -/
theorem zero_notMem_range_exp_and_tendsto_logRotorReg (c1 : ℤ) :
    (0 : CliffordAlgebra (realCliffordForm 3 0)) ∉ Set.range NormedSpace.exp ∧
      Tendsto (fun x : ℝ ↦ NormedSpace.exp (logRotorReg c1 x)) (𝓝[>] 0) (𝓝 0) := by
  have hnot : (0 : CliffordAlgebra (realCliffordForm 3 0)) ∉ Set.range NormedSpace.exp := by
    rw [cl30_mem_range_exp_iff, detCoeff_def, det3D_def]
    simp
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0,
      NormedSpace.exp (logRotorReg c1 x) =
        x • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hcomm : Commute (Real.log x • (1 : CliffordAlgebra (realCliffordForm 3 0)))
        ((2 * Real.pi * (c1 : ℝ)) • volI (p := 3) (q := 0) rfl) :=
      ((Commute.one_left _).smul_left _).smul_right _
    rw [logRotorReg_def, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
      Real.exp_log hx, exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30),
      cos_two_pi_mul_int, sin_two_pi_mul_int]
    simp only [one_smul, zero_smul, add_zero, mul_one]
  have hlim : Tendsto (fun x : ℝ ↦ x • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      (𝓝[>] 0) (𝓝 ((0 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)))) := by
    have hc : Continuous (fun x : ℝ ↦ x • (1 : CliffordAlgebra (realCliffordForm 3 0))) :=
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
        (1 : CliffordAlgebra (realCliffordForm 3 0))).continuous_of_finiteDimensional
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_smul] at hlim
  exact ⟨hnot, Tendsto.congr' (EventuallyEq.symm hev) hlim⟩

/-- Logarithm of a center element in `Cl(3, 0)` (Eq. `CenterForCl30`,
`logarithm3D.tex:1208-1210`). -/
noncomputable def logCenterCl30 (A Uhat : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    CliffordAlgebra (realCliffordForm 3 0) :=
  ((1 / 2 : ℝ) * Real.log (centerNorm30 A ^ 2)) •
      (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    (2 * Real.pi * (c2 : ℝ)) • Uhat +
    (Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A)
        (coeff0 (p := 3) (q := 0) rfl A) + 4 * Real.pi * (c1 : ℝ)) •
      volI (p := 3) (q := 0) rfl

theorem logCenterCl30_def (A Uhat : CliffordAlgebra (realCliffordForm 3 0)) (c1 c2 : ℤ) :
    logCenterCl30 A Uhat c1 c2 =
      ((1 / 2 : ℝ) * Real.log (centerNorm30 A ^ 2)) •
          (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (2 * Real.pi * (c2 : ℝ)) • Uhat +
        (Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A)
            (coeff0 (p := 3) (q := 0) rfl A) + 4 * Real.pi * (c1 : ℝ)) •
          volI (p := 3) (q := 0) rfl := (rfl)

/-- Regularized `log(0₊)` family for a vanishing center element `‖M₀,₃‖ = 0`
(`logarithm3D.tex:1211`). -/
noncomputable def logCenterReg (Uhat : CliffordAlgebra (realCliffordForm 3 0)) (c2 : ℤ)
    (x : ℝ) : CliffordAlgebra (realCliffordForm 3 0) :=
  Real.log x • (1 : CliffordAlgebra (realCliffordForm 3 0)) + (2 * Real.pi * (c2 : ℝ)) • Uhat

theorem logCenterReg_def (Uhat : CliffordAlgebra (realCliffordForm 3 0)) (c2 : ℤ) (x : ℝ) :
    logCenterReg Uhat c2 x =
      Real.log x • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (2 * Real.pi * (c2 : ℝ)) • Uhat := (rfl)

/-- For a nonzero center element `A = a₀ + a₁₂₃ I` and unit bivector `Û` (`Û^2 = -1`),
`exp (logCenterCl30 A Û c₁ c₂) = A`. -/
theorem exp_logCenterCl30 {A Uhat : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = scalPart (p := 3) (q := 0) rfl A + pseudoPart (p := 3) (q := 0) rfl A)
    (hn : centerNorm30 A ^ 2 ≠ 0) (hU : Uhat * Uhat = -1) (c1 c2 : ℤ) :
    NormedSpace.exp (logCenterCl30 A Uhat c1 c2) = A := by
  have hc_ne : centerNorm30 A ≠ 0 := fun h ↦ hn (by rw [h]; norm_num)
  have hc_pos : 0 < centerNorm30 A := lt_of_le_of_ne (centerNorm30_nonneg A) hc_ne.symm
  let θ : ℝ := Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A)
      (coeff0 (p := 3) (q := 0) rfl A) + 4 * Real.pi * (c1 : ℝ)
  have hlog_eq : logCenterCl30 A Uhat c1 c2 =
      (Real.log (centerNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          θ • volI (p := 3) (q := 0) rfl) +
        (2 * Real.pi * (c2 : ℝ)) • Uhat := by
    rw [logCenterCl30_def, half_log_sq]
    dsimp [θ]; abel
  have hcomm1 : Commute (Real.log (centerNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      (θ • volI (p := 3) (q := 0) rfl) := ((Commute.one_left _).smul_left _).smul_right _
  have hcomm2 : Commute
      (Real.log (centerNorm30 A) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        θ • volI (p := 3) (q := 0) rfl)
      ((2 * Real.pi * (c2 : ℝ)) • Uhat) :=
    (((Commute.one_left _).smul_left _).add_left
      ((commute_volI rfl _).smul_left _)).smul_right _
  have hcos : Real.cos θ = Real.cos (Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A)
      (coeff0 (p := 3) (q := 0) rfl A)) := by
    dsimp [θ]
    rw [show Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A) (coeff0 (p := 3) (q := 0) rfl A) +
        4 * Real.pi * (c1 : ℝ) =
      Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A) (coeff0 (p := 3) (q := 0) rfl A) +
        (2 * c1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin θ = Real.sin (Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A)
      (coeff0 (p := 3) (q := 0) rfl A)) := by
    dsimp [θ]
    rw [show Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A) (coeff0 (p := 3) (q := 0) rfl A) +
        4 * Real.pi * (c1 : ℝ) =
      Real.arctan2 (coeff123 (p := 3) (q := 0) rfl A) (coeff0 (p := 3) (q := 0) rfl A) +
        (2 * c1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  rw [hlog_eq, NormedSpace.exp_add_of_commute hcomm2, NormedSpace.exp_add_of_commute hcomm1,
    NormedSpace.exp_real_smul_one, Real.exp_log hc_pos,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30), exp_smul_of_sq_eq_neg_one hU,
    cos_two_pi_mul_int, sin_two_pi_mul_int]
  simp only [one_smul, zero_smul, add_zero, mul_one]
  rw [hcos, hsin]
  simp only [mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
  have hnorm_eq : centerNorm30 A =
      Real.sqrt (coeff0 (p := 3) (q := 0) rfl A ^ 2 +
        coeff123 (p := 3) (q := 0) rfl A ^ 2) := rfl
  rw [hnorm_eq]
  simp_rw [mul_comm (Real.cos _) (Real.sqrt _), mul_comm (Real.sin _) (Real.sqrt _)]
  rw [Real.norm_mul_cos_arctan2, Real.norm_mul_sin_arctan2]
  conv_rhs => rw [hA, scalPart_apply, pseudoPart_apply, Algebra.algebraMap_eq_smul_one]

/-- Regularized center `0₊` limit (`logarithm3D.tex:1211`):
`exp (logCenterReg Û c₂ x) → 0` as `x → 0₊` whenever `Û * Û = -1`. -/
theorem tendsto_logCenterReg {Uhat : CliffordAlgebra (realCliffordForm 3 0)}
    (hU : Uhat * Uhat = -1) (c2 : ℤ) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (logCenterReg Uhat c2 x)) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ x : ℝ in 𝓝[>] 0,
      NormedSpace.exp (logCenterReg Uhat c2 x) =
        x • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hcomm : Commute (Real.log x • (1 : CliffordAlgebra (realCliffordForm 3 0)))
        ((2 * Real.pi * (c2 : ℝ)) • Uhat) :=
      ((Commute.one_left _).smul_left _).smul_right _
    rw [logCenterReg_def, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
      Real.exp_log hx, exp_smul_of_sq_eq_neg_one hU, cos_two_pi_mul_int, sin_two_pi_mul_int]
    simp only [one_smul, zero_smul, add_zero, mul_one]
  have hlim : Tendsto (fun x : ℝ ↦ x • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      (𝓝[>] 0) (𝓝 ((0 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)))) := by
    have hc : Continuous (fun x : ℝ ↦ x • (1 : CliffordAlgebra (realCliffordForm 3 0))) :=
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
        (1 : CliffordAlgebra (realCliffordForm 3 0))).continuous_of_finiteDimensional
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_smul] at hlim
  exact Tendsto.congr' (EventuallyEq.symm hev) hlim

end IndividualBladesCl30

/-! ### Transport to `Cl(1, 2)` via `cl30EquivCl12` -/

section Cl12Transport

/-- Transported Example 7 in `Cl(1, 2)` via `cl30EquivCl12`. -/
theorem example7_cl12 (c1 c2 : ℤ) :
    NormedSpace.exp (cl30EquivCl12 (example7Log c1 c2)) = cl30EquivCl12 example7A := by
  rw [exp_cl30EquivCl12, example7_cl30]

/-- Transported Example 8 in `Cl(1, 2)` via `cl30EquivCl12`. -/
theorem example8_cl12 {Uhat : CliffordAlgebra (realCliffordForm 3 0)} (hU : Uhat * Uhat = -1)
    (c1 c2 : ℤ) :
    NormedSpace.exp (cl30EquivCl12 (example8Log Uhat c1 c2)) = cl30EquivCl12 example8A := by
  rw [exp_cl30EquivCl12, (example8_cl30 hU c1 c2).1]

/-- Transported Example 9 limit in `Cl(1, 2)` via `cl30EquivCl12`. -/
theorem example9_cl12 (c1 c2 : ℤ) :
    Tendsto (fun x : ℝ ↦ NormedSpace.exp (cl30EquivCl12 (example9LogReg c1 c2 x)))
      (𝓝[>] 0) (𝓝 (cl30EquivCl12 example9A)) := by
  simp_rw [exp_cl30EquivCl12]
  exact (cl30EquivCl12.toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto).comp
    (example9_cl30 c1 c2)

/-- Transported vector logarithm in `Cl(1, 2)` via `cl30EquivCl12`. -/
theorem exp_cl30EquivCl12_vec {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = vecPart (p := 3) (q := 0) rfl A) (hn : vecNorm30 A ^ 2 ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (cl30EquivCl12 (logVecCl30 A c1 c2)) = cl30EquivCl12 A := by
  rw [exp_cl30EquivCl12, exp_logVecCl30 hA hn c1 c2]

/-- Transported bivector logarithm in `Cl(1, 2)` via `cl30EquivCl12`. -/
theorem exp_cl30EquivCl12_biv {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = bivPart (p := 3) (q := 0) rfl A) (hn : bivNorm30 A ^ 2 ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (cl30EquivCl12 (logBivCl30 A c1 c2)) = cl30EquivCl12 A := by
  rw [exp_cl30EquivCl12, exp_logBivCl30 hA hn c1 c2]

/-- Transported rotor logarithm (Branch 1) in `Cl(1, 2)` via `cl30EquivCl12`. -/
theorem exp_cl30EquivCl12_rotor_branch1 {A : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = scalPart (p := 3) (q := 0) rfl A + bivPart (p := 3) (q := 0) rfl A)
    (hb : bivNorm30 A ≠ 0) (ha0 : coeff0 (p := 3) (q := 0) rfl A ≠ 0) (c1 c2 : ℤ) :
    NormedSpace.exp (cl30EquivCl12 (logRotorCl30 A c1 c2)) = cl30EquivCl12 A := by
  rw [exp_cl30EquivCl12, exp_logRotorCl30_branch1 hA hb ha0 c1 c2]

/-- Transported center logarithm in `Cl(1, 2)` via `cl30EquivCl12`. -/
theorem exp_cl30EquivCl12_center {A Uhat : CliffordAlgebra (realCliffordForm 3 0)}
    (hA : A = scalPart (p := 3) (q := 0) rfl A + pseudoPart (p := 3) (q := 0) rfl A)
    (hn : centerNorm30 A ^ 2 ≠ 0) (hU : Uhat * Uhat = -1) (c1 c2 : ℤ) :
    NormedSpace.exp (cl30EquivCl12 (logCenterCl30 A Uhat c1 c2)) = cl30EquivCl12 A := by
  rw [exp_cl30EquivCl12, exp_logCenterCl30 hA hn hU c1 c2]

end Cl12Transport

end Papers.arxiv_2305_09469

end
