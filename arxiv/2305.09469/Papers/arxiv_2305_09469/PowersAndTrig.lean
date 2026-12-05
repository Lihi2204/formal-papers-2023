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

public import Papers.arxiv_2305_09469.Cl03Coords
public import Papers.arxiv_2305_09469.Cl30Blades
public import Papers.arxiv_2305_09469.Cl21Cases
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Fractional Powers, Roots, and Worked Examples 12–18

Formalizes Section 6 (`sec:ArbitraryPowers`, `logarithm3D.tex:1410-1528`) of `arXiv:2305.09469`:
* Arbitrary power operator `gaPow r L := NormedSpace.exp (r • L)` together with integer, rational,
  and `1 / n` root power laws.
* Worked Examples 12–15 in `Cl(3, 0)` (including non-existence of square root and logarithm for
  `e₁ + e₁₂`).
* Worked Examples 16–17 in `Cl(0, 3)` (including the parameterized free unit vector `û` and the
  concrete witness `u₀`).
* Worked Example 18 in `Cl(2, 1)` (non-existence for `e₁ - 2 e₂₃` and repaired square root for
  `2 + e₁ + e₁₃`).
* Cubic root of `e₁`: valid `Cl(0, 3)` computation, `Cl(3, 0)` erratum refutation, and true
  `Cl(3, 0)` cube root via `(π / 2)(I - e₂₃)`.

## Main declarations

* `gaPow`, `gaPow_add`, `gaPow_nsmul`, `gaPow_zsmul`, `gaPow_inv_nat_pow`, `gaPow_rat_pow`,
  `gaPow_rat_zpow`: multivector power operator and power laws.
* `example12_cl30`, `example13_cl30`, `example14_cl30`, `example15_cl30`: `Cl(3, 0)` roots.
* `example16_cl03`, `example17_cl03`, `example17_u0_valid`, `example17_cl03_u0`: `Cl(0, 3)` roots.
* `example18_cl21_none`, `example18_cl21`: `Cl(2, 1)` non-existence and square root.
* `cubicRootE1_cl03`, `cubicRootE1_cl30_counterexample`, `cubicRootE1_cl30_repaired`: cube roots
  of `e₁`.

## Source correspondence

Corresponds to Section 6 (`sec:ArbitraryPowers`, Examples 12–18) of A. Acus and A. Dargys,
`arXiv:2305.09469`.

## Formalization Notes

* Example 12 (`logarithm3D.tex:1434`): prints `e₁ - 2 e₁₂` whereas the given logarithm, square
  root `A₃`, and cross-check are for `e₁ - 2 e₂₃` (`example12_typo_ne`).
* Example 18 (`logarithm3D.tex:1513`): prints `-(1 / √2) artanh(1 / √2) (e₁ + e₁₃)` with `-`
  instead of `+(1 / √2) artanh(1 / √2) (e₁ + e₁₃)` (`example18_typo_ne`).
* Cubic root of `e₁` (`logarithm3D.tex:1523-1527`): asserts `log e₁ = (π / 2) e₁` and
  `((√3 + e₁) / 2)^3 = e₁` in `Cl(3, 0)` (where `e₁² = +1`); those identities hold in `Cl(0, 3)`
  (`cubicRootE1_cl03`) and fail in `Cl(3, 0)` (`cubicRootE1_cl30_counterexample`), where the
  true logarithm and cube root use `(π / 2)(I - e₂₃)` (`cubicRootE1_cl30_repaired`).
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### Shared Scalar Helpers -/

private lemma exp_log_div_two {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [div_eq_mul_inv, Real.exp_mul, Real.exp_log hx, Real.sqrt_eq_rpow, one_div]

private lemma exp_log_div_four {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x / 4) = x ^ ((1 : ℝ) / 4) := by
  rw [div_eq_mul_inv, Real.exp_mul, Real.exp_log hx, one_div]

private lemma cos_pi_div_four_inv : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [Real.cos_pi_div_four]; field_simp [h2]; rw [Real.sq_sqrt (by norm_num)]

private lemma sin_pi_div_four_inv : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [Real.sin_pi_div_four]; field_simp [h2]; rw [Real.sq_sqrt (by norm_num)]

private lemma cos_arctan_half : Real.cos (Real.arctan (1 / 2)) = 2 / Real.sqrt 5 := by
  rw [Real.cos_arctan, show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 2 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private lemma sin_arctan_half : Real.sin (Real.arctan (1 / 2)) = 1 / Real.sqrt 5 := by
  rw [Real.sin_arctan, show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 2 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private lemma cos_half_arctan_half :
    Real.cos ((1 / 2 : ℝ) * Real.arctan (1 / 2)) ^ 2 = (1 + 2 / Real.sqrt 5) / 2 := by
  have h2 : Real.cos (Real.arctan (1 / 2)) =
      2 * Real.cos ((1 / 2 : ℝ) * Real.arctan (1 / 2)) ^ 2 - 1 := by
    simpa [show 2 * ((1 / 2 : ℝ) * Real.arctan (1 / 2)) = Real.arctan (1 / 2) by ring] using
      Real.cos_two_mul ((1 / 2 : ℝ) * Real.arctan (1 / 2))
  linarith [cos_arctan_half]

private lemma sin_half_arctan_half :
    Real.sin ((1 / 2 : ℝ) * Real.arctan (1 / 2)) ^ 2 = (1 - 2 / Real.sqrt 5) / 2 := by
  linarith [Real.sin_sq_add_cos_sq ((1 / 2 : ℝ) * Real.arctan (1 / 2)), cos_half_arctan_half]

/-! ### Multivector Power Operator and Power Laws -/

section PowerLaws

variable {p q : ℕ}

/-- Arbitrary real power `A^r = exp (r • L)` determined by a logarithm `L` of `A`
(`logarithm3D.tex:1414`). -/
noncomputable def gaPow (r : ℝ) (L : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  NormedSpace.exp (r • L)

/-- Definitional unfolding of `gaPow`. -/
theorem gaPow_def (r : ℝ) (L : CliffordAlgebra (realCliffordForm p q)) :
    gaPow r L = NormedSpace.exp (r • L) := (rfl)

theorem gaPow_zero (L : CliffordAlgebra (realCliffordForm p q)) : gaPow 0 L = 1 := by
  rw [gaPow_def, zero_smul, NormedSpace.exp_zero]

theorem gaPow_one (L : CliffordAlgebra (realCliffordForm p q)) :
    gaPow 1 L = NormedSpace.exp L := by
  rw [gaPow_def, one_smul]

theorem gaPow_add (r s : ℝ) (L : CliffordAlgebra (realCliffordForm p q)) :
    gaPow (r + s) L = gaPow r L * gaPow s L := by
  rw [gaPow_def, gaPow_def, gaPow_def, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl L).smul_left r).smul_right s)

theorem gaPow_nat_mul (n : ℕ) (r : ℝ) (L : CliffordAlgebra (realCliffordForm p q)) :
    gaPow ((n : ℝ) * r) L = gaPow r L ^ n := by
  rw [gaPow_def, gaPow_def, mul_smul, Nat.cast_smul_eq_nsmul ℝ n (r • L),
    NormedSpace.exp_nsmul]

theorem gaPow_nsmul (n : ℕ) (L : CliffordAlgebra (realCliffordForm p q)) :
    gaPow (n : ℝ) L = NormedSpace.exp L ^ n := by
  simpa [gaPow_one] using gaPow_nat_mul n 1 L

theorem gaPow_nsmul_eq {n : ℕ} {A L : CliffordAlgebra (realCliffordForm p q)}
    (hL : NormedSpace.exp L = A) : gaPow (n : ℝ) L = A ^ n := by
  rw [gaPow_nsmul, hL]

theorem gaPow_neg_mul (r : ℝ) (L : CliffordAlgebra (realCliffordForm p q)) :
    gaPow (-r) L * gaPow r L = 1 ∧ gaPow r L * gaPow (-r) L = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← gaPow_add, neg_add_cancel, gaPow_zero]
  · rw [← gaPow_add, add_neg_cancel, gaPow_zero]

theorem gaPow_zsmul (k : ℤ) {V : (CliffordAlgebra (realCliffordForm p q))ˣ}
    {L : CliffordAlgebra (realCliffordForm p q)} (hL : NormedSpace.exp L = V) :
    gaPow (k : ℝ) L =
      ((V ^ k : (CliffordAlgebra (realCliffordForm p q))ˣ) :
        CliffordAlgebra (realCliffordForm p q)) := by
  cases k with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      exact gaPow_nsmul_eq hL
  | negSucc n =>
      simp only [Int.cast_negSucc, zpow_negSucc]
      have hneg : gaPow (-(n + 1 : ℕ) : ℝ) L = (NormedSpace.exp (-L)) ^ (n + 1) := by
        rw [gaPow_def, neg_smul, Nat.cast_smul_eq_nsmul ℝ (n + 1) L, ← smul_neg,
          NormedSpace.exp_nsmul]
      rw [hneg, exp_neg_eq_inv hL, ← Units.val_pow_eq_pow_val, inv_pow]

theorem gaPow_div_nat_pow (r : ℝ) {n : ℕ} (hn : n ≠ 0)
    (L : CliffordAlgebra (realCliffordForm p q)) : gaPow (r / n) L ^ n = gaPow r L := by
  rw [← gaPow_nat_mul, mul_div_cancel₀ r (Nat.cast_ne_zero.mpr hn)]

/-- If `exp L = A` and `n ≠ 0`, then `(gaPow (1 / n) L) ^ n = A` (`logarithm3D.tex:1429`). -/
theorem gaPow_inv_nat_pow {n : ℕ} (hn : n ≠ 0)
    {A L : CliffordAlgebra (realCliffordForm p q)} (hL : NormedSpace.exp L = A) :
    gaPow ((1 : ℝ) / n) L ^ n = A := by
  rw [gaPow_div_nat_pow 1 hn L, gaPow_one, hL]

/-- Rational power law for non-negative rationals `m / n` (`n ≠ 0`). -/
theorem gaPow_rat_pow (m : ℕ) {n : ℕ} (hn : n ≠ 0)
    {A L : CliffordAlgebra (realCliffordForm p q)} (hL : NormedSpace.exp L = A) :
    gaPow ((m : ℝ) / n) L ^ n = A ^ m := by
  rw [gaPow_div_nat_pow (m : ℝ) hn L, gaPow_nsmul_eq hL]

/-- Rational power law for `r : ℚ` with a unit base `V = exp L`. -/
theorem gaPow_rat_zpow (r : ℚ) {V : (CliffordAlgebra (realCliffordForm p q))ˣ}
    {L : CliffordAlgebra (realCliffordForm p q)} (hL : NormedSpace.exp L = V) :
    gaPow (r : ℝ) L ^ r.den =
      ((V ^ r.num : (CliffordAlgebra (realCliffordForm p q))ˣ) :
        CliffordAlgebra (realCliffordForm p q)) := by
  have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  rw [← gaPow_nat_mul, show (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) by
    rw [Rat.cast_def]; field_simp [hden]]
  exact gaPow_zsmul r.num hL

end PowerLaws

/-! ### Worked Examples 12–15 in `Cl(3, 0)` -/

section Examples12To15

private lemma sigWeight30_eq (k : Fin 3) : sigWeight 3 0 rfl k = 1 :=
  sigWeight_of_lt rfl (by omega)

private lemma e3_30_sq :
    e3 (p := 3) (q := 0) rfl * e3 rfl = (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
  rw [e3_sq, sigWeight30_eq, map_one]

private lemma e23_30_sq :
    e23 (p := 3) (q := 0) rfl * e23 rfl = (-1 : CliffordAlgebra (realCliffordForm 3 0)) :=
  e23_sq_neg_one rfl hI_30

private lemma volI_30_sq :
    volI (p := 3) (q := 0) rfl * volI rfl = (-1 : CliffordAlgebra (realCliffordForm 3 0)) :=
  volI_sq_neg_one rfl hI_30

/-- Multivector `A = e₁ - 2 e₂₃` from Example 12 (`logarithm3D.tex:1434`, repairing typo
`e₁ - 2 e₁₂`). -/
noncomputable def ex12A : CliffordAlgebra (realCliffordForm 3 0) := e1 rfl - (2 : ℝ) • e23 rfl

/-- Logarithm `L = (log 5 / 2) - (π / 2) e₂₃ + arctan(1 / 2) I` of `ex12A`. -/
noncomputable def ex12L : CliffordAlgebra (realCliffordForm 3 0) :=
  (Real.log 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
    (Real.pi / 2) • e23 rfl + Real.arctan (1 / 2) • volI rfl

/-- Closed-form square root `R` of `ex12A` (`logarithm3D.tex:1439`). -/
noncomputable def ex12R : CliffordAlgebra (realCliffordForm 3 0) :=
  ((5 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt 2) •
    (Real.cos ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • (1 - e23 rfl) +
      Real.sin ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • (e1 rfl + volI rfl))

theorem ex12A_def : ex12A = e1 rfl - (2 : ℝ) • e23 rfl := (rfl)

theorem ex12L_def :
    ex12L = (Real.log 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
      (Real.pi / 2) • e23 rfl + Real.arctan (1 / 2) • volI rfl := (rfl)

theorem ex12R_def :
    ex12R = ((5 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt 2) •
      (Real.cos ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • (1 - e23 rfl) +
        Real.sin ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • (e1 rfl + volI rfl)) := (rfl)

private lemma exp_ex12L_scale (r : ℝ) :
    NormedSpace.exp (r • ex12L) =
      Real.exp (r * (Real.log 5 / 2)) •
        ((Real.cos (r * (-(Real.pi / 2))) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
            Real.sin (r * (-(Real.pi / 2))) • e23 rfl) *
          (Real.cos (r * Real.arctan (1 / 2)) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
            Real.sin (r * Real.arctan (1 / 2)) • volI rfl)) := by
  have hL : r • ex12L = (r * (Real.log 5 / 2)) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      ((r * (-(Real.pi / 2))) • e23 rfl + (r * Real.arctan (1 / 2)) • volI rfl) := by
    rw [ex12L_def]; module
  have hc1 : Commute ((r * (Real.log 5 / 2)) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
      ((r * (-(Real.pi / 2))) • e23 rfl + (r * Real.arctan (1 / 2)) • volI rfl) :=
    (Commute.one_left _).smul_left _
  have hc2 : Commute ((r * (-(Real.pi / 2))) • e23 rfl)
      ((r * Real.arctan (1 / 2)) • volI rfl) :=
    ((commute_volI (p := 3) (q := 0) rfl (e23 rfl)).symm.smul_left _).smul_right _
  rw [hL, NormedSpace.exp_add_of_commute hc1, NormedSpace.exp_add_of_commute hc2,
    NormedSpace.exp_real_smul_one, exp_smul_of_sq_eq_neg_one e23_30_sq,
    exp_smul_of_sq_eq_neg_one volI_30_sq, smul_mul_assoc, one_mul]

/-- **Example 12** (`logarithm3D.tex:1432-1442`): `exp ex12L = ex12A`, `exp (ex12L / 2) = ex12R`,
and `ex12R ^ 2 = ex12A`. -/
theorem example12_cl30 :
    NormedSpace.exp ex12L = ex12A ∧ gaPow (1 / 2) ex12L = ex12R ∧ ex12R ^ 2 = ex12A := by
  have he23I : e23 (p := 3) (q := 0) rfl * volI rfl = -e1 rfl := by
    rw [e23_mul_volI, sigWeight30_eq, sigWeight30_eq]; simp
  have hexp1 : NormedSpace.exp ex12L = ex12A := by
    rw [← one_smul ℝ ex12L, exp_ex12L_scale 1]
    simp only [one_mul, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two,
      zero_smul, zero_add, neg_smul, one_smul, exp_log_div_two (by norm_num : (0 : ℝ) < 5),
      cos_arctan_half, sin_arctan_half, neg_mul, mul_add, mul_smul_comm, mul_one, he23I,
      smul_add, smul_neg, smul_smul, ex12A_def]
    have h5ne : Real.sqrt 5 ≠ 0 := by positivity
    rw [show Real.sqrt 5 * (2 / Real.sqrt 5) = 2 by field_simp [h5ne],
      show Real.sqrt 5 * (1 / Real.sqrt 5) = 1 by field_simp [h5ne], one_smul]
    abel
  have hpow : gaPow (1 / 2) ex12L = ex12R := by
    rw [gaPow_def, exp_ex12L_scale (1 / 2)]
    have h54 : Real.exp ((1 / 2 : ℝ) * (Real.log 5 / 2)) = (5 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (1 / 2 : ℝ) * (Real.log 5 / 2) = Real.log 5 / 4 by ring]
      exact exp_log_div_four (by norm_num)
    have hcos4 : Real.cos ((1 / 2 : ℝ) * -(Real.pi / 2)) = 1 / Real.sqrt 2 := by
      rw [show (1 / 2 : ℝ) * -(Real.pi / 2) = -(Real.pi / 4) by ring, Real.cos_neg,
        cos_pi_div_four_inv]
    have hsin4 : Real.sin ((1 / 2 : ℝ) * -(Real.pi / 2)) = -(1 / Real.sqrt 2) := by
      rw [show (1 / 2 : ℝ) * -(Real.pi / 2) = -(Real.pi / 4) by ring, Real.sin_neg,
        sin_pi_div_four_inv]
    rw [h54, hcos4, hsin4, ex12R_def]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he23I,
      smul_neg, smul_add, smul_smul]
    module
  exact ⟨hexp1, hpow, hpow ▸ gaPow_inv_nat_pow (n := 2) (by norm_num) hexp1⟩

/-- Source erratum witness for Example 12 (`logarithm3D.tex:1434`): `exp ex12L` equals
`e₁ - 2 e₂₃`, not the printed typo `e₁ - 2 e₁₂`. -/
theorem example12_typo_ne :
    NormedSpace.exp ex12L ≠ e1 (p := 3) (q := 0) rfl - (2 : ℝ) • e12 rfl := by
  rw [example12_cl30.1, ex12A_def]
  intro heq
  have hc := congrArg (coeff23 (p := 3) (q := 0) rfl) heq
  have h1 : e1 (p := 3) (q := 0) rfl - (2 : ℝ) • e23 rfl = ofCoeffs rfl 0 1 0 0 0 0 (-2) 0 := by
    simp [ofCoeffs_def, sub_eq_add_neg]
  have h2 : e1 (p := 3) (q := 0) rfl - (2 : ℝ) • e12 rfl = ofCoeffs rfl 0 1 0 0 (-2) 0 0 0 := by
    simp [ofCoeffs_def, sub_eq_add_neg]
  rw [h1, h2, coeff23_ofCoeffs, coeff23_ofCoeffs] at hc
  norm_num at hc

/-- Multivector `A = -1 + e₃ - e₁₂ + (1 / 2) I` from Example 13 (`logarithm3D.tex:1446`). -/
noncomputable def ex13A : CliffordAlgebra (realCliffordForm 3 0) :=
  -(1 : CliffordAlgebra (realCliffordForm 3 0)) + e3 rfl - e12 rfl + (1 / 2 : ℝ) • volI rfl

/-- Logarithm of `ex13A` (`logarithm3D.tex:1448-1449`). -/
noncomputable def ex13L : CliffordAlgebra (realCliffordForm 3 0) :=
  Real.log (Real.sqrt 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
    (Real.log 5 / 2) • e3 rfl + ((1 / 2 : ℝ) * (Real.pi - Real.arctan (4 / 3))) • e12 rfl +
    (-Real.pi + Real.arctan (1 / 2)) • volI rfl

/-- Square root `R = (1 / 2)(e₃ + e₁₂) - I` of `ex13A` (`logarithm3D.tex:1452`). -/
noncomputable def ex13R : CliffordAlgebra (realCliffordForm 3 0) :=
  (1 / 2 : ℝ) • (e3 rfl + e12 rfl) - volI rfl

theorem ex13A_def :
    ex13A = -(1 : CliffordAlgebra (realCliffordForm 3 0)) + e3 rfl - e12 rfl +
      (1 / 2 : ℝ) • volI rfl := (rfl)

theorem ex13L_def :
    ex13L = Real.log (Real.sqrt 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
      (Real.log 5 / 2) • e3 rfl + ((1 / 2 : ℝ) * (Real.pi - Real.arctan (4 / 3))) • e12 rfl +
      (-Real.pi + Real.arctan (1 / 2)) • volI rfl := (rfl)

theorem ex13R_def : ex13R = (1 / 2 : ℝ) • (e3 rfl + e12 rfl) - volI rfl := (rfl)

/-- **Example 13** (`logarithm3D.tex:1444-1453`): `exp ex13L = ex13A`,
`exp (ex13L / 2) = ex13R`, and `ex13R ^ 2 = ex13A`. -/
theorem example13_cl30 :
    NormedSpace.exp ex13L = ex13A ∧ gaPow (1 / 2) ex13L = ex13R ∧ ex13R ^ 2 = ex13A := by
  let pP : CliffordAlgebra (realCliffordForm 3 0) := (2 : ℝ)⁻¹ • (1 + e3 rfl)
  let pM : CliffordAlgebra (realCliffordForm 3 0) := (2 : ℝ)⁻¹ • (1 - e3 rfl)
  have hpP : pP * pP = pP := by
    dsimp [pP]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [add_mul, mul_add, one_mul, mul_one, e3_30_sq]; module
  have h1mpP : 1 - pP = pM := by
    dsimp [pP, pM]; rw [← one_smul ℝ (1 : CliffordAlgebra (realCliffordForm 3 0))]; module
  have h1P : pP + pM = 1 := by dsimp [pP, pM]; module
  have heP : pP - pM = e3 rfl := by dsimp [pP, pM]; module
  have he12_eq : e12 (p := 3) (q := 0) rfl = e3 rfl * volI rfl := by
    rw [e3_mul_volI, sigWeight30_eq, one_smul]
  have harctan_twice : 2 * Real.arctan (1 / 2) = Real.arctan (4 / 3) := by
    have hadd := Real.arctan_add (by norm_num : (1 / 2 : ℝ) * (1 / 2 : ℝ) < 1)
    rw [show Real.arctan (1 / 2) + Real.arctan (1 / 2) = 2 * Real.arctan (1 / 2) by ring,
      show (1 / 2 + 1 / 2) / (1 - (1 / 2 : ℝ) * (1 / 2)) = 4 / 3 by norm_num] at hadd
    exact hadd
  have hexp_half : gaPow (1 / 2) ex13L = ex13R := by
    have hs5 : Real.log (Real.sqrt 5) = Real.log 5 / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; ring
    have hlogP : (1 / 2 : ℝ) * (Real.log (Real.sqrt 5 / 2) - Real.log 5 / 2) =
        Real.log (1 / 2) / 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_one, zero_sub, hs5]
      ring
    have hlogM : (1 / 2 : ℝ) * (Real.log (Real.sqrt 5 / 2) + Real.log 5 / 2) =
        Real.log (5 / 2) / 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        hs5]
      ring
    let zP : ℂ := ((Real.log (1 / 2) / 2 : ℝ) : ℂ) + ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I
    let zM : ℂ := ((Real.log (5 / 2) / 2 : ℝ) : ℂ) +
      ((-(3 * Real.pi / 4) + Real.arctan (1 / 2) : ℝ) : ℂ) * Complex.I
    have hsplit : (1 / 2 : ℝ) • ex13L =
        pP * ofComplex30 rfl zP + (1 - pP) * ofComplex30 rfl zM := by
      rw [h1mpP, ex13L_def, he12_eq, ofComplex30_def, ofComplex30_def]
      simp only [zP, zM, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      have hp_re : (Real.log (1 / 2) / 2) • pP + (Real.log (5 / 2) / 2) • pM =
          ((1 / 2 : ℝ) * Real.log (Real.sqrt 5 / 2)) •
            (1 : CliffordAlgebra (realCliffordForm 3 0)) -
          ((1 / 2 : ℝ) * (Real.log 5 / 2)) • e3 rfl := by
        rw [← hlogP, ← hlogM, ← h1P, ← heP]; module
      have hp_im : (-(Real.pi / 4)) • (pP * volI rfl) +
          (-(3 * Real.pi / 4) + Real.arctan (1 / 2)) • (pM * volI rfl) =
          ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (Real.pi - Real.arctan (4 / 3)))) •
            (e3 rfl * volI rfl) +
          ((1 / 2 : ℝ) * (-Real.pi + Real.arctan (1 / 2))) • volI rfl := by
        dsimp [pP, pM]; rw [← harctan_twice]
        simp only [smul_mul_assoc, add_mul, sub_mul, one_mul, smul_add, smul_sub, smul_smul]
        module
      calc (1 / 2 : ℝ) • (Real.log (Real.sqrt 5 / 2) • 1 - (Real.log 5 / 2) • e3 rfl +
            ((1 / 2 : ℝ) * (Real.pi - Real.arctan (4 / 3))) • (e3 rfl * volI rfl) +
            (-Real.pi + Real.arctan (1 / 2)) • volI rfl)
          = ((1 / 2 : ℝ) * Real.log (Real.sqrt 5 / 2)) • 1 -
              ((1 / 2 : ℝ) * (Real.log 5 / 2)) • e3 rfl +
            (((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (Real.pi - Real.arctan (4 / 3)))) •
                (e3 rfl * volI rfl) +
              ((1 / 2 : ℝ) * (-Real.pi + Real.arctan (1 / 2))) • volI rfl) := by module
        _ = (Real.log (1 / 2) / 2) • pP + (Real.log (5 / 2) / 2) • pM +
              ((-(Real.pi / 4)) • (pP * volI rfl) +
                (-(3 * Real.pi / 4) + Real.arctan (1 / 2)) • (pM * volI rfl)) := by
              rw [hp_re, hp_im]
        _ = pP * ((Real.log (1 / 2) / 2) • 1 + (-(Real.pi / 4)) • volI rfl) +
              pM * ((Real.log (5 / 2) / 2) • 1 +
                (-(3 * Real.pi / 4) + Real.arctan (1 / 2)) • volI rfl) := by
              simp only [mul_add, mul_smul_comm, mul_one]; abel
    rw [gaPow_def, hsplit, exp_idem_split hpP (commute_ofComplex30 rfl zP pP).symm
      (commute_ofComplex30 rfl zM pP).symm, h1mpP, exp_ofComplex30 rfl hI_30,
      exp_ofComplex30 rfl hI_30]
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    have h5ne : Real.sqrt 5 ≠ 0 := by positivity
    have hexpP : (Real.exp (Real.log (1 / 2) / 2) : ℂ) *
        Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
        ((1 / 2 : ℝ) : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * Complex.I := by
      rw [exp_log_div_two (by norm_num), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, cos_pi_div_four_inv, Real.sin_neg,
        sin_pi_div_four_inv]
      apply Complex.ext <;> simp <;> field_simp [h2ne] <;>
        rw [Real.sq_sqrt (by norm_num)]
    have hexpM : (Real.exp (Real.log (5 / 2) / 2) : ℂ) *
        Complex.exp (((-(3 * Real.pi / 4) + Real.arctan (1 / 2) : ℝ) : ℂ) * Complex.I) =
        ((-(1 / 2) : ℝ) : ℂ) + ((-(3 / 2) : ℝ) : ℂ) * Complex.I := by
      have hc1' : Real.cos (-(3 * Real.pi / 4)) = -(1 / Real.sqrt 2) := by
        rw [Real.cos_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
          Real.cos_pi_sub, cos_pi_div_four_inv]
      have hs1' : Real.sin (-(3 * Real.pi / 4)) = -(1 / Real.sqrt 2) := by
        rw [Real.sin_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
          Real.sin_pi_sub, sin_pi_div_four_inv]
      have hc : Real.cos (-(3 * Real.pi / 4) + Real.arctan (1 / 2)) =
          -(1 / (Real.sqrt 2 * Real.sqrt 5)) := by
        rw [Real.cos_add, hc1', hs1', cos_arctan_half, sin_arctan_half]; ring
      have hs : Real.sin (-(3 * Real.pi / 4) + Real.arctan (1 / 2)) =
          -(3 / (Real.sqrt 2 * Real.sqrt 5)) := by
        rw [Real.sin_add, hc1', hs1', cos_arctan_half, sin_arctan_half]; ring
      have hre : Real.sqrt 5 / Real.sqrt 2 * -(1 / (Real.sqrt 2 * Real.sqrt 5)) = -(1 / 2) := by
        field_simp [h2ne, h5ne]; rw [Real.sq_sqrt (by norm_num)]
      have him : Real.sqrt 5 / Real.sqrt 2 * -(3 / (Real.sqrt 2 * Real.sqrt 5)) = -(3 / 2) := by
        field_simp [h2ne, h5ne]; rw [Real.sq_sqrt (by norm_num)]
      rw [exp_log_div_two (by norm_num), Real.sqrt_div (by norm_num), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, mul_add, ← Complex.ofReal_mul,
        ← mul_assoc, ← Complex.ofReal_mul, hre, him]
    have hevI : e3 (p := 3) (q := 0) rfl * volI rfl = volI rfl * e3 rfl :=
      (commute_volI rfl (e3 rfl)).symm
    rw [show ((-(Real.pi / 4) : ℝ) : ℂ) = -(Real.pi / 4) by push_cast; ring] at *
    rw [hexpP, hexpM, ofComplex30_def, ofComplex30_def, ex13R_def, he12_eq]
    dsimp [pP, pM]
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.mul_im,
      mul_one, zero_add, smul_mul_assoc, add_mul, sub_mul, mul_add, mul_smul_comm, one_mul,
      mul_one, smul_smul, hevI]
    module
  have hsq : ex13R ^ 2 = ex13A := by
    rw [ex13R_def, ex13A_def, pow_two]
    have he12_30 : e12 (p := 3) (q := 0) rfl * e12 rfl = -1 := by
      rw [e12_sq, sigWeight30_eq, sigWeight30_eq]; simp
    have he12_I : e12 (p := 3) (q := 0) rfl * volI rfl = -e3 rfl := by
      rw [e12_mul_volI, sigWeight30_eq, sigWeight30_eq]; simp
    have he3_I : e3 (p := 3) (q := 0) rfl * volI rfl = e12 rfl := he12_eq.symm
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      e3_30_sq, he12_30, volI_30_sq, he3_I, he12_I, e3_mul_e12, e12_mul_e3,
      volI_mul_e3, volI_mul_e12, sigWeight30_eq, one_smul, mul_one]
    module
  have hexp1 : NormedSpace.exp ex13L = ex13A := by
    have h2 : ex13L = (2 : ℕ) • ((1 / 2 : ℝ) • ex13L) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 ((1 / 2 : ℝ) • ex13L), smul_smul]; norm_num
    rw [h2, NormedSpace.exp_nsmul, ← gaPow_def, hexp_half, hsq]
  exact ⟨hexp1, hexp_half, hsq⟩

/-- Multivector `A = -1 + I` from Example 14 (`logarithm3D.tex:1457`). -/
noncomputable def ex14A : CliffordAlgebra (realCliffordForm 3 0) :=
  -(1 : CliffordAlgebra (realCliffordForm 3 0)) + volI rfl

/-- Logarithm `L = (log 2 / 2) + (3 π / 4) I` of `ex14A` (`logarithm3D.tex:1458`). -/
noncomputable def ex14L : CliffordAlgebra (realCliffordForm 3 0) :=
  (Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    ((3 / 4 : ℝ) * Real.pi) • volI rfl

/-- Closed-form square root `R = √(-1/2 + 1/√2) + I √(1/2 + 1/√2)` of `ex14A`
(`logarithm3D.tex:1461-1462`). -/
noncomputable def ex14R : CliffordAlgebra (realCliffordForm 3 0) :=
  Real.sqrt (-(1 / 2 : ℝ) + 1 / Real.sqrt 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    Real.sqrt (1 / 2 + 1 / Real.sqrt 2) • volI rfl

theorem ex14A_def : ex14A = -(1 : CliffordAlgebra (realCliffordForm 3 0)) + volI rfl := (rfl)

theorem ex14L_def :
    ex14L = (Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      ((3 / 4 : ℝ) * Real.pi) • volI rfl := (rfl)

theorem ex14R_def :
    ex14R =
      Real.sqrt (-(1 / 2 : ℝ) + 1 / Real.sqrt 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        Real.sqrt (1 / 2 + 1 / Real.sqrt 2) • volI rfl := (rfl)

/-- **Example 14** (`logarithm3D.tex:1455-1466`): `exp ex14L = ex14A`,
`exp (ex14L / 2) = ex14R`, `ex14R ^ 2 = ex14A`, and `e₁ + e₁₂` admits neither a logarithm nor a
square root in `Cl(3, 0)`. -/
theorem example14_cl30 :
    NormedSpace.exp ex14L = ex14A ∧
      gaPow (1 / 2) ex14L = ex14R ∧
      ex14R ^ 2 = ex14A ∧
      (e1 (p := 3) (q := 0) rfl + e12 rfl) ∉ Set.range NormedSpace.exp ∧
      ¬ ∃ R : CliffordAlgebra (realCliffordForm 3 0), R ^ 2 = e1 rfl + e12 rfl := by
  have hc34 : Real.cos (3 * Real.pi / 4) = -(1 / Real.sqrt 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      cos_pi_div_four_inv]
  have hs34 : Real.sin (3 * Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      sin_pi_div_four_inv]
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hexp1 : NormedSpace.exp ex14L = ex14A := by
    have hc : Commute ((Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
        (((3 / 4 : ℝ) * Real.pi) • volI rfl) := (Commute.one_left _).smul_left _
    rw [ex14L_def, NormedSpace.exp_add_of_commute hc, NormedSpace.exp_real_smul_one,
      exp_smul_of_sq_eq_neg_one volI_30_sq, exp_log_div_two (by norm_num),
      show (3 / 4 : ℝ) * Real.pi = 3 * Real.pi / 4 by ring, hc34, hs34, ex14A_def]
    simp only [smul_mul_assoc, one_mul, smul_add, smul_smul,
      show Real.sqrt 2 * -(1 / Real.sqrt 2) = -1 by field_simp [h2ne],
      show Real.sqrt 2 * (1 / Real.sqrt 2) = 1 by field_simp [h2ne]]
    module
  have hpow : gaPow (1 / 2) ex14L = ex14R := by
    have hL : (1 / 2 : ℝ) • ex14L =
        (Real.log 2 / 4) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          (3 * Real.pi / 8) • volI rfl := by
      rw [ex14L_def]; module
    have hc : Commute ((Real.log 2 / 4) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
        ((3 * Real.pi / 8) • volI rfl) := (Commute.one_left _).smul_left _
    have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    have hdbl : Real.cos (3 * Real.pi / 4) = 2 * Real.cos (3 * Real.pi / 8) ^ 2 - 1 := by
      simpa [show 2 * (3 * Real.pi / 8) = 3 * Real.pi / 4 by ring] using
        Real.cos_two_mul (3 * Real.pi / 8)
    have hcos_val : Real.cos (3 * Real.pi / 8) ^ 2 = (1 - 1 / Real.sqrt 2) / 2 := by
      linarith [hc34, hdbl]
    have hsin_val : Real.sin (3 * Real.pi / 8) ^ 2 = (1 + 1 / Real.sqrt 2) / 2 := by
      linarith [Real.sin_sq_add_cos_sq (3 * Real.pi / 8), hcos_val]
    have hcos_sq : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * Real.cos (3 * Real.pi / 8) ^ 2 =
        -(1 / 2 : ℝ) + 1 / Real.sqrt 2 := by
      rw [h2pow, hcos_val]; field_simp [h2ne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hsin_sq : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * Real.sin (3 * Real.pi / 8) ^ 2 =
        1 / 2 + 1 / Real.sqrt 2 := by
      rw [h2pow, hsin_val]; field_simp [h2ne]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hc_eq : (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.cos (3 * Real.pi / 8) =
        Real.sqrt (-(1 / 2 : ℝ) + 1 / Real.sqrt 2) := by
      have hnn : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.cos (3 * Real.pi / 8) :=
        mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      rw [← hcos_sq, ← mul_pow, Real.sqrt_sq hnn]
    have hs_eq : (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sin (3 * Real.pi / 8) =
        Real.sqrt (1 / 2 + 1 / Real.sqrt 2) := by
      have hnn : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sin (3 * Real.pi / 8) :=
        mul_nonneg (by positivity) (Real.sin_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      rw [← hsin_sq, ← mul_pow, Real.sqrt_sq hnn]
    rw [gaPow_def, hL, NormedSpace.exp_add_of_commute hc, NormedSpace.exp_real_smul_one,
      exp_smul_of_sq_eq_neg_one volI_30_sq, exp_log_div_four (by norm_num),
      smul_mul_assoc, one_mul, smul_add, smul_smul, smul_smul, hc_eq, hs_eq, ex14R_def]
  have hnosqrt : ¬ ∃ R : CliffordAlgebra (realCliffordForm 3 0), R ^ 2 = e1 rfl + e12 rfl := by
    rintro ⟨R, hR⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ := cl30EquivMatComplex R
    have hrhs : cl30EquivMatComplex (e1 (p := 3) (q := 0) rfl + e12 rfl) =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (Complex.I : ℂ) else 1)
          else (if j = 0 then 1 else -Complex.I) := by
      rw [map_add, e12_def, map_mul, cl30EquivMatComplex_e1, cl30EquivMatComplex_e2]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hMsq : M * M = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (Complex.I : ℂ) else 1)
        else (if j = 0 then 1 else -Complex.I) := by
      dsimp [M]; rw [← map_mul, ← pow_two, hR, hrhs]
    have hMdet : M.det = 0 := by
      have h : M.det ^ 2 = 0 := by
        rw [pow_two, ← Matrix.det_mul, hMsq, Matrix.det_fin_two]; simp
      exact sq_eq_zero_iff.mp h
    have hCH : M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;>
        ring
    rw [hMdet, zero_smul, sub_zero] at hCH
    have hMtr : M.trace = 0 := by
      have h : M.trace ^ 2 = 0 := by
        have ht := congrArg Matrix.trace hCH
        rw [hMsq, Matrix.trace_fin_two, Matrix.trace_smul, smul_eq_mul, ← pow_two] at ht
        simpa using ht.symm
      exact sq_eq_zero_iff.mp h
    rw [hMtr, zero_smul] at hCH
    have h01 := congrFun (congrFun (hCH.symm.trans hMsq) 0) 1
    simp at h01
  exact ⟨hexp1, hpow, hpow ▸ gaPow_inv_nat_pow (n := 2) (by norm_num) hexp1,
    e1_add_e12_not_mem_range_exp_cl30.1, hnosqrt⟩

/-- Multivector `A = 1 + e₁₂ - e₁₃ + e₂₃` from Example 15 (`logarithm3D.tex:1469`). -/
noncomputable def ex15A : CliffordAlgebra (realCliffordForm 3 0) :=
  1 + e12 rfl - e13 rfl + e23 rfl

/-- Logarithm `L = log 2 + (π / (3 √3)) (e₁₂ - e₁₃ + e₂₃)` of `ex15A`
(`logarithm3D.tex:1470-1471`). -/
noncomputable def ex15L : CliffordAlgebra (realCliffordForm 3 0) :=
  Real.log 2 • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
    (Real.pi / (3 * Real.sqrt 3)) • (e12 rfl - e13 rfl + e23 rfl)

/-- Square root `R = (1 / √6) (3 + e₁₂ - e₁₃ + e₂₃)` of `ex15A` (`logarithm3D.tex:1474`). -/
noncomputable def ex15R : CliffordAlgebra (realCliffordForm 3 0) :=
  (1 / Real.sqrt 6) •
    ((3 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) + e12 rfl - e13 rfl + e23 rfl)

theorem ex15A_def : ex15A = 1 + e12 rfl - e13 rfl + e23 rfl := (rfl)

theorem ex15L_def :
    ex15L = Real.log 2 • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      (Real.pi / (3 * Real.sqrt 3)) • (e12 rfl - e13 rfl + e23 rfl) := (rfl)

theorem ex15R_def :
    ex15R = (1 / Real.sqrt 6) • ((3 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
      e12 rfl - e13 rfl + e23 rfl) := (rfl)

/-- **Example 15** (`logarithm3D.tex:1467-1475`): `exp ex15L = ex15A`,
`exp (ex15L / 2) = ex15R`, and `ex15R ^ 2 = ex15A`. -/
theorem example15_cl30 :
    NormedSpace.exp ex15L = ex15A ∧ gaPow (1 / 2) ex15L = ex15R ∧ ex15R ^ 2 = ex15A := by
  let B : CliffordAlgebra (realCliffordForm 3 0) := e12 rfl - e13 rfl + e23 rfl
  let u : CliffordAlgebra (realCliffordForm 3 0) := (Real.sqrt 3)⁻¹ • B
  have hBsq : B * B = -(3 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
    dsimp [B]
    simp only [add_mul, sub_mul, mul_add, mul_sub]
    rw [e12_sq, e13_sq, e23_sq, e12_mul_e13, e13_mul_e12, e12_mul_e23, e23_mul_e12,
      e13_mul_e23, e23_mul_e13]
    simp only [sigWeight30_eq, mul_one, one_smul, map_neg, map_one]
    module
  have hu_sq : u * u = -1 := by
    dsimp [u]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hBsq, smul_smul]
    rw [show (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ * -3 = -1 by
      rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num, neg_smul, one_smul]
  have hexp_scale : ∀ r : ℝ,
      NormedSpace.exp (r • ex15L) =
        Real.exp (r * Real.log 2) •
          (Real.cos (r * (Real.pi / 3)) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
            Real.sin (r * (Real.pi / 3)) • u) := by
    intro r
    have hL : r • ex15L = (r * Real.log 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (r * (Real.pi / 3)) • u := by
      rw [ex15L_def]; dsimp [u, B]
      simp only [smul_add, smul_sub, smul_smul,
        show r * (Real.pi / (3 * Real.sqrt 3)) = r * (Real.pi / 3) * (Real.sqrt 3)⁻¹ by ring]
    have hc : Commute ((r * Real.log 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)))
        ((r * (Real.pi / 3)) • u) := (Commute.one_left _).smul_left _
    rw [hL, NormedSpace.exp_add_of_commute hc, NormedSpace.exp_real_smul_one,
      exp_smul_of_sq_eq_neg_one hu_sq, smul_mul_assoc, one_mul]
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have hexp1 : NormedSpace.exp ex15L = ex15A := by
    rw [← one_smul ℝ ex15L, hexp_scale 1]
    simp only [one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.cos_pi_div_three,
      Real.sin_pi_div_three, ex15A_def]
    dsimp [u, B]
    simp only [smul_add, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show (2 : ℝ) * (Real.sqrt 3 / 2 * (Real.sqrt 3)⁻¹) = 1 by field_simp [h3ne], one_smul]
    abel
  have hpow : gaPow (1 / 2) ex15L = ex15R := by
    rw [gaPow_def, hexp_scale (1 / 2), show (1 / 2 : ℝ) * Real.log 2 = Real.log 2 / 2 by ring,
      exp_log_div_two (by norm_num), show (1 / 2 : ℝ) * (Real.pi / 3) = Real.pi / 6 by ring,
      Real.cos_pi_div_six, Real.sin_pi_div_six, ex15R_def]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    dsimp [u, B]
    simp only [smul_add, smul_smul, h6]
    rw [show Real.sqrt 2 * (Real.sqrt 3 / 2) = 1 / (Real.sqrt 2 * Real.sqrt 3) * 3 by
        field_simp [h2ne, h3ne]; rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)],
      show Real.sqrt 2 * ((1 / 2 : ℝ) * (Real.sqrt 3)⁻¹) = 1 / (Real.sqrt 2 * Real.sqrt 3) by
        field_simp [h2ne, h3ne]; rw [Real.sq_sqrt (by norm_num)]]
    module
  exact ⟨hexp1, hpow, hpow ▸ gaPow_inv_nat_pow (n := 2) (by norm_num) hexp1⟩

end Examples12To15

/-! ### Worked Examples 16–17 in `Cl(0, 3)` -/

section Examples16To17

private lemma sigWeight03_eq (k : Fin 3) : sigWeight 0 3 rfl k = -1 :=
  sigWeight_of_le rfl (by omega)

private lemma e23_03_sq :
    e23 (p := 0) (q := 3) rfl * e23 rfl = (-1 : CliffordAlgebra (realCliffordForm 0 3)) := by
  rw [e23_sq, sigWeight03_eq, sigWeight03_eq]; simp

private lemma e12_03_sq :
    e12 (p := 0) (q := 3) rfl * e12 rfl = (-1 : CliffordAlgebra (realCliffordForm 0 3)) := by
  rw [e12_sq, sigWeight03_eq, sigWeight03_eq]; simp

private lemma volI_03_sq :
    volI (p := 0) (q := 3) rfl * volI rfl = (1 : CliffordAlgebra (realCliffordForm 0 3)) := by
  rw [volI_sq, sigWeight03_eq, sigWeight03_eq, sigWeight03_eq]; simp

/-- Multivector `A = e₁ - 2 e₂₃` in `Cl(0, 3)` from Example 16 (`logarithm3D.tex:1478`). -/
noncomputable def ex16A : CliffordAlgebra (realCliffordForm 0 3) := e1 rfl - (2 : ℝ) • e23 rfl

/-- Logarithm `L = (log 3 / 2) - (π / 2) e₂₃ + (log 3 / 2) I` of `ex16A`
(`logarithm3D.tex:1479-1480`). -/
noncomputable def ex16L : CliffordAlgebra (realCliffordForm 0 3) :=
  (Real.log 3 / 2) • (1 : CliffordAlgebra (realCliffordForm 0 3)) -
    (Real.pi / 2) • e23 rfl + (Real.log 3 / 2) • volI rfl

/-- `d₁ = √(2 - √3)` from Example 16 (`logarithm3D.tex:1484`). -/
noncomputable def ex16D1 : ℝ := Real.sqrt (2 - Real.sqrt 3)

/-- `d₂ = √(2 + √3)` from Example 16 (`logarithm3D.tex:1484`). -/
noncomputable def ex16D2 : ℝ := Real.sqrt (2 + Real.sqrt 3)

/-- Closed-form square root `R = (1 / 2)(d₂ + d₁ e₁ - d₂ e₂₃ + I / d₂)` of `ex16A`
(`logarithm3D.tex:1483`). -/
noncomputable def ex16R : CliffordAlgebra (realCliffordForm 0 3) :=
  (1 / 2 : ℝ) • (ex16D2 • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
    ex16D1 • e1 rfl - ex16D2 • e23 rfl + ex16D2⁻¹ • volI rfl)

theorem ex16A_def : ex16A = e1 rfl - (2 : ℝ) • e23 rfl := (rfl)

theorem ex16L_def :
    ex16L = (Real.log 3 / 2) • (1 : CliffordAlgebra (realCliffordForm 0 3)) -
      (Real.pi / 2) • e23 rfl + (Real.log 3 / 2) • volI rfl := (rfl)

theorem ex16D1_def : ex16D1 = Real.sqrt (2 - Real.sqrt 3) := (rfl)

theorem ex16D2_def : ex16D2 = Real.sqrt (2 + Real.sqrt 3) := (rfl)

theorem ex16R_def :
    ex16R = (1 / 2 : ℝ) • (ex16D2 • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
      ex16D1 • e1 rfl - ex16D2 • e23 rfl + ex16D2⁻¹ • volI rfl) := (rfl)

/-- **Example 16** (`logarithm3D.tex:1476-1484`): `exp ex16L = ex16A`,
`exp (ex16L / 2) = ex16R`, and `ex16R ^ 2 = ex16A`. -/
theorem example16_cl03 :
    NormedSpace.exp ex16L = ex16A ∧ gaPow (1 / 2) ex16L = ex16R ∧ ex16R ^ 2 = ex16A := by
  have hexp_scale : ∀ r : ℝ,
      NormedSpace.exp (r • ex16L) =
        Real.exp (r * (Real.log 3 / 2)) •
          ((Real.cosh (r * (Real.log 3 / 2)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
              Real.sinh (r * (Real.log 3 / 2)) • volI rfl) *
            (Real.cos (r * (-(Real.pi / 2))) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
              Real.sin (r * (-(Real.pi / 2))) • e23 rfl)) := by
    intro r
    have hL : r • ex16L = (r * (Real.log 3 / 2)) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        ((r * (Real.log 3 / 2)) • volI rfl + (r * (-(Real.pi / 2))) • e23 rfl) := by
      rw [ex16L_def]; module
    have hc1 : Commute ((r * (Real.log 3 / 2)) • (1 : CliffordAlgebra (realCliffordForm 0 3)))
        ((r * (Real.log 3 / 2)) • volI rfl + (r * (-(Real.pi / 2))) • e23 rfl) :=
      (Commute.one_left _).smul_left _
    have hc2 : Commute ((r * (Real.log 3 / 2)) • volI rfl)
        ((r * (-(Real.pi / 2))) • e23 rfl) :=
      ((commute_volI (p := 0) (q := 3) rfl _).smul_left _).smul_right _
    rw [hL, NormedSpace.exp_add_of_commute hc1, NormedSpace.exp_add_of_commute hc2,
      NormedSpace.exp_real_smul_one, exp_smul_of_sq_eq_one volI_03_sq,
      exp_smul_of_sq_eq_neg_one e23_03_sq, smul_mul_assoc, one_mul]
  have heI23 : volI (p := 0) (q := 3) rfl * e23 rfl = -e1 rfl := by
    rw [volI_mul_e23, sigWeight03_eq, sigWeight03_eq]; simp
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have hexp1 : NormedSpace.exp ex16L = ex16A := by
    rw [← one_smul ℝ ex16L, hexp_scale 1]
    have hr := exp_log_div_two (by norm_num : (0 : ℝ) < 3)
    have hch : Real.cosh (Real.log 3 / 2) = 2 / Real.sqrt 3 := by
      rw [Real.cosh_eq, Real.exp_neg, hr]; field_simp [h3ne]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hsh : Real.sinh (Real.log 3 / 2) = 1 / Real.sqrt 3 := by
      rw [Real.sinh_eq, Real.exp_neg, hr]; field_simp [h3ne]
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    simp only [one_mul, hr, hch, hsh, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two, zero_smul, zero_add, neg_smul, one_smul, add_mul, smul_mul_assoc,
      mul_neg, heI23, smul_neg, smul_add, smul_smul, ex16A_def]
    rw [show Real.sqrt 3 * (2 / Real.sqrt 3) = 2 by field_simp [h3ne],
      show Real.sqrt 3 * (1 / Real.sqrt 3) = 1 by field_simp [h3ne], one_smul]
    module
  have hpow : gaPow (1 / 2) ex16L = ex16R := by
    rw [gaPow_def, hexp_scale (1 / 2)]
    have hr : Real.exp ((1 / 2 : ℝ) * (Real.log 3 / 2)) = (3 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (1 / 2 : ℝ) * (Real.log 3 / 2) = Real.log 3 / 4 by ring]
      exact exp_log_div_four (by norm_num)
    have h3sq : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
    have h3le : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hs13 : 1 ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h2p : 0 ≤ 2 + Real.sqrt 3 := by positivity
    have h2m : 0 ≤ 2 - Real.sqrt 3 := by linarith
    have hd2_val : (Real.sqrt 3 + 1) / (2 * Real.sqrt 2) = ex16D2 / 2 := by
      have hsq : ((Real.sqrt 3 + 1) / (2 * Real.sqrt 2)) ^ 2 = (ex16D2 / 2) ^ 2 := by
        rw [ex16D2_def, div_pow, div_pow, mul_pow, Real.sq_sqrt h2p,
          Real.sq_sqrt (by norm_num)]
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 3 + 1) / (2 * Real.sqrt 2)), hsq,
        Real.sqrt_sq (by rw [ex16D2_def]; positivity)]
    have hd1_val : (Real.sqrt 3 - 1) / (2 * Real.sqrt 2) = ex16D1 / 2 := by
      have hsq : ((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) ^ 2 = (ex16D1 / 2) ^ 2 := by
        rw [ex16D1_def, div_pow, div_pow, mul_pow, Real.sq_sqrt h2m,
          Real.sq_sqrt (by norm_num)]
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      rw [← Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hs13) (by positivity)), hsq,
        Real.sqrt_sq (by rw [ex16D1_def]; positivity)]
    have h12 : ex16D1 = ex16D2⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [ex16D1_def, ex16D2_def, ← Real.sqrt_mul h2m,
        show (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 4 - Real.sqrt 3 ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have hp : (3 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := by positivity
    have hch_val : (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.cosh ((1 / 2 : ℝ) * (Real.log 3 / 2)) *
        (1 / Real.sqrt 2) = ex16D2 / 2 := by
      rw [Real.cosh_eq, Real.exp_neg, hr, ← hd2_val]; field_simp [hp]; rw [h3sq]
    have hsh_val : (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sinh ((1 / 2 : ℝ) * (Real.log 3 / 2)) *
        (1 / Real.sqrt 2) = ex16D1 / 2 := by
      rw [Real.sinh_eq, Real.exp_neg, hr, ← hd1_val]; field_simp [hp]; rw [h3sq]
    have hc : Real.cos ((1 / 2 : ℝ) * -(Real.pi / 2)) = 1 / Real.sqrt 2 := by
      rw [show (1 / 2 : ℝ) * -(Real.pi / 2) = -(Real.pi / 4) by ring, Real.cos_neg,
        cos_pi_div_four_inv]
    have hs : Real.sin ((1 / 2 : ℝ) * -(Real.pi / 2)) = -(1 / Real.sqrt 2) := by
      rw [show (1 / 2 : ℝ) * -(Real.pi / 2) = -(Real.pi / 4) by ring, Real.sin_neg,
        sin_pi_div_four_inv]
    have hch' : (3 : ℝ) ^ ((1 : ℝ) / 4) * (1 / Real.sqrt 2 *
        Real.cosh ((1 / 2 : ℝ) * (Real.log 3 / 2))) = ex16D2 / 2 := by
      rw [← hch_val]; ring
    have hsh' : (3 : ℝ) ^ ((1 : ℝ) / 4) * (1 / Real.sqrt 2 *
        Real.sinh ((1 / 2 : ℝ) * (Real.log 3 / 2))) = ex16D1 / 2 := by
      rw [← hsh_val]; ring
    rw [hr, hc, hs, ex16R_def]
    simp only [smul_mul_assoc, one_mul, mul_add, add_mul, mul_smul_comm, mul_one, heI23,
      neg_smul, mul_neg, smul_neg, smul_add, smul_smul]
    rw [hch', hsh', ← h12]
    module
  exact ⟨hexp1, hpow, hpow ▸ gaPow_inv_nat_pow (n := 2) (by norm_num) hexp1⟩

/-- Multivector `A = -e₃ + e₁₂ + 4 I` in `Cl(0, 3)` from Example 17 (`logarithm3D.tex:1488`). -/
noncomputable def ex17A : CliffordAlgebra (realCliffordForm 0 3) :=
  -e3 rfl + e12 rfl + (4 : ℝ) • volI rfl

/-- `c₁ = √(√5 - 2)` from Example 17 (`logarithm3D.tex:1498`). -/
noncomputable def ex17C1 : ℝ := Real.sqrt (Real.sqrt 5 - 2)

/-- `c₂ = √(2 + √5)` from Example 17 (`logarithm3D.tex:1499`). -/
noncomputable def ex17C2 : ℝ := Real.sqrt (2 + Real.sqrt 5)

/-- Logarithm `L(u)` of `ex17A` for a free unit vector `u` (`logarithm3D.tex:1489-1493`). -/
noncomputable def ex17L (u : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  (Real.log 320 / 4) • (1 : CliffordAlgebra (realCliffordForm 0 3)) -
    ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • e3 rfl +
    ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • e12 rfl +
    (Real.pi / 2) • ((1 - volI rfl) * u) +
    ((1 / 4 : ℝ) * Real.log (5 / 4)) • volI rfl

/-- Closed-form square root `R(u)` of `ex17A` (`logarithm3D.tex:1496-1498`). -/
noncomputable def ex17R (u : CliffordAlgebra (realCliffordForm 0 3)) :
    CliffordAlgebra (realCliffordForm 0 3) :=
  ((1 / 2 : ℝ) * ex17C2) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
    ((1 / 2 : ℝ) * ex17C1) • (e12 rfl - e3 rfl) +
    ((1 / 2 : ℝ) * ex17C2) • volI rfl +
    (1 - volI rfl) * u

/-- Concrete unit-vector witness `u₀ = -1/2 √(5 - √5 - 2 c₁) e₁ + 1/2 (-1 - c₁) e₃`
(`logarithm3D.tex:1503-1504`). -/
noncomputable def ex17U0 : CliffordAlgebra (realCliffordForm 0 3) :=
  -((1 / 2 : ℝ) * Real.sqrt (5 - Real.sqrt 5 - 2 * ex17C1)) • e1 rfl +
    ((1 / 2 : ℝ) * (-1 - ex17C1)) • e3 rfl

theorem ex17A_def : ex17A = -e3 rfl + e12 rfl + (4 : ℝ) • volI rfl := (rfl)

theorem ex17C1_def : ex17C1 = Real.sqrt (Real.sqrt 5 - 2) := (rfl)

theorem ex17C2_def : ex17C2 = Real.sqrt (2 + Real.sqrt 5) := (rfl)

theorem ex17L_def (u : CliffordAlgebra (realCliffordForm 0 3)) :
    ex17L u = (Real.log 320 / 4) • (1 : CliffordAlgebra (realCliffordForm 0 3)) -
      ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • e3 rfl +
      ((1 / 2 : ℝ) * Real.arctan (1 / 2)) • e12 rfl +
      (Real.pi / 2) • ((1 - volI rfl) * u) +
      ((1 / 4 : ℝ) * Real.log (5 / 4)) • volI rfl := (rfl)

theorem ex17R_def (u : CliffordAlgebra (realCliffordForm 0 3)) :
    ex17R u = ((1 / 2 : ℝ) * ex17C2) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
      ((1 / 2 : ℝ) * ex17C1) • (e12 rfl - e3 rfl) +
      ((1 / 2 : ℝ) * ex17C2) • volI rfl +
      (1 - volI rfl) * u := (rfl)

theorem ex17U0_def :
    ex17U0 = -((1 / 2 : ℝ) * Real.sqrt (5 - Real.sqrt 5 - 2 * ex17C1)) • e1 rfl +
      ((1 / 2 : ℝ) * (-1 - ex17C1)) • e3 rfl := (rfl)

private lemma pPlus03_mul_e3 : pPlus03 * e3 rfl = -(pPlus03 * e12 rfl) := by
  apply cl03EquivQuatProd.injective
  have he12 : cl03EquivQuatProd (e12 (p := 0) (q := 3) rfl) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
    rw [e12_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2]; ext <;> simp
  simp only [map_neg, map_mul, cl03EquivQuatProd_pPlus03, cl03EquivQuatProd_e3, he12]
  ext <;> simp

private lemma pMinus03_mul_e3 : pMinus03 * e3 rfl = pMinus03 * e12 rfl := by
  apply cl03EquivQuatProd.injective
  have he12 : cl03EquivQuatProd (e12 (p := 0) (q := 3) rfl) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
    rw [e12_def, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2]; ext <;> simp
  simp only [map_mul, cl03EquivQuatProd_pMinus03, cl03EquivQuatProd_e3, he12]
  ext <;> simp

/-- **Example 17** (`logarithm3D.tex:1486-1505`): for any unit vector `u`
(`vecPart rfl u = u ∧ u * u = -1`), `exp (ex17L u) = ex17A`, `exp (ex17L u / 2) = ex17R u`,
`(ex17R u) ^ 2 = ex17A`, and `coeff0 rfl (ex17R u) = (1 / 2) * ex17C2`. -/
theorem example17_cl03 {u : CliffordAlgebra (realCliffordForm 0 3)}
    (hu : vecPart (p := 0) (q := 3) rfl u = u ∧ u * u = -1) :
    NormedSpace.exp (ex17L u) = ex17A ∧
      gaPow (1 / 2) (ex17L u) = ex17R u ∧
      ex17R u ^ 2 = ex17A ∧
      coeff0 (p := 0) (q := 3) rfl (ex17R u) = (1 / 2 : ℝ) * ex17C2 := by
  let wP : CliffordAlgebra (realCliffordForm 0 3) := pPlus03 * e12 rfl
  let wM : CliffordAlgebra (realCliffordForm 0 3) := pMinus03 * u
  have hwP_mul : pPlus03 * wP = wP := by dsimp [wP]; rw [← mul_assoc, pPlus03_mul_self]
  have hwP_sq : wP * wP = -pPlus03 := pPlus03_mul_sq_of_sq_eq_neg_one e12_03_sq
  have hwM_mul : pMinus03 * wM = wM := by dsimp [wM]; rw [← mul_assoc, pMinus03_mul_self]
  have hwM_sq : wM * wM = -pMinus03 := pMinus03_mul_sq_of_sq_eq_neg_one hu.2
  have h1mI_eq : (1 - volI (p := 0) (q := 3) rfl) * u = (2 : ℝ) • wM := by
    dsimp [wM]; rw [pMinus03_def, smul_mul_assoc, smul_smul]; norm_num
  have he12_e3_split : e12 (p := 0) (q := 3) rfl - e3 rfl = (2 : ℝ) • wP := by
    have hP : pPlus03 * (e12 (p := 0) (q := 3) rfl - e3 rfl) = (2 : ℝ) • wP := by
      rw [mul_sub, pPlus03_mul_e3]; dsimp [wP]; module
    have hM : pMinus03 * (e12 (p := 0) (q := 3) rfl - e3 rfl) = 0 := by
      rw [mul_sub, pMinus03_mul_e3, sub_self]
    calc e12 (p := 0) (q := 3) rfl - e3 rfl
        = (pPlus03 + pMinus03) * (e12 rfl - e3 rfl) := by rw [pPlus03_add_pMinus03, one_mul]
      _ = (2 : ℝ) • wP := by rw [add_mul, hP, hM, add_zero]
  have hI_split : volI (p := 0) (q := 3) rfl = pPlus03 - pMinus03 := by
    have hpI : pPlus03 * volI (p := 0) (q := 3) rfl = pPlus03 := by
      apply cl03EquivQuatProd.injective; simp
    have hmI : pMinus03 * volI (p := 0) (q := 3) rfl = -pMinus03 := by
      apply cl03EquivQuatProd.injective; simp
    have h := congrArg (· * volI (p := 0) (q := 3) rfl) pPlus03_add_pMinus03
    rw [one_mul, add_mul, hpI, hmI] at h
    rw [← h]; abel
  have h320 : Real.log 320 = 4 * Real.log 4 + Real.log (5 / 4) := by
    rw [show (4 : ℝ) * Real.log 4 = Real.log (4 ^ 4) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hL_split : ∀ r : ℝ,
      r • ex17L u =
        (r * Real.log (2 * Real.sqrt 5)) • pPlus03 + (r * Real.arctan (1 / 2)) • wP +
          ((r * Real.log 4) • pMinus03 + (r * Real.pi) • wM) := by
    intro r
    have hrP_eq : Real.log 320 / 4 + (1 / 4 : ℝ) * Real.log (5 / 4) =
        Real.log (2 * Real.sqrt 5) := by
      rw [h320, Real.log_mul (by norm_num) (by positivity),
        Real.log_div (by norm_num) (by norm_num), Real.log_sqrt (by norm_num),
        show Real.log 4 = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
      ring
    have hrM_eq : Real.log 320 / 4 - (1 / 4 : ℝ) * Real.log (5 / 4) = Real.log 4 := by
      rw [h320]; ring
    have hwP_eq : wP = (2 : ℝ)⁻¹ • (e12 (p := 0) (q := 3) rfl - e3 rfl) := by
      rw [he12_e3_split, smul_smul]; norm_num
    have hwM_eq : wM = (2 : ℝ)⁻¹ • ((1 - volI (p := 0) (q := 3) rfl) * u) := by
      rw [h1mI_eq, smul_smul]; norm_num
    rw [ex17L_def, ← hrP_eq, ← hrM_eq, pPlus03_def, pMinus03_def, hwP_eq, hwM_eq]
    simp only [smul_add, smul_sub, smul_smul]
    module
  have h5ne : Real.sqrt 5 ≠ 0 := by positivity
  have hexp1 : NormedSpace.exp (ex17L u) = ex17A := by
    rw [← one_smul ℝ (ex17L u), hL_split 1,
      exp_cl03_idem_split _ _ _ _ hwP_mul hwP_sq hwM_mul hwM_sq]
    simp only [one_mul, Real.exp_log (by positivity : (0 : ℝ) < 2 * Real.sqrt 5),
      Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.cos_pi, Real.sin_pi,
      cos_arctan_half, sin_arctan_half,
      show 2 * Real.sqrt 5 * (2 / Real.sqrt 5) = 4 by field_simp [h5ne]; norm_num,
      show 2 * Real.sqrt 5 * (1 / Real.sqrt 5) = 2 by field_simp [h5ne],
      ex17A_def, mul_zero, zero_smul, add_zero, mul_neg, mul_one, neg_smul]
    rw [show (4 : ℝ) • pPlus03 + (2 : ℝ) • wP + -((4 : ℝ) • pMinus03) =
        (4 : ℝ) • (pPlus03 - pMinus03) + (2 : ℝ) • wP by module, ← hI_split, ← he12_e3_split]
    module
  have hpow : gaPow (1 / 2) (ex17L u) = ex17R u := by
    rw [gaPow_def, hL_split (1 / 2),
      exp_cl03_idem_split _ _ _ _ hwP_mul hwP_sq hwM_mul hwM_sq]
    have h2 : Real.exp ((1 / 2 : ℝ) * Real.log 4) = 2 := by
      rw [show (1 / 2 : ℝ) * Real.log 4 = Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring, Real.exp_log (by norm_num)]
    have h20 : Real.exp ((1 / 2 : ℝ) * Real.log (2 * Real.sqrt 5)) =
        Real.sqrt (2 * Real.sqrt 5) := by
      rw [show (1 / 2 : ℝ) * Real.log (2 * Real.sqrt 5) = Real.log (2 * Real.sqrt 5) / 2 by ring]
      exact exp_log_div_two (by positivity)
    have hcP : (Real.sqrt (2 * Real.sqrt 5) * Real.cos ((1 / 2 : ℝ) * Real.arctan (1 / 2))) ^ 2 =
        ex17C2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), cos_half_arctan_half, ex17C2_def,
        Real.sq_sqrt (by positivity)]
      field_simp [h5ne]; ring
    have hsP : (Real.sqrt (2 * Real.sqrt 5) * Real.sin ((1 / 2 : ℝ) * Real.arctan (1 / 2))) ^ 2 =
        ex17C1 ^ 2 := by
      have h2le : 2 ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by positivity), sin_half_arctan_half, ex17C1_def,
        Real.sq_sqrt (by linarith)]
      field_simp [h5ne]
    have hc_val : Real.sqrt (2 * Real.sqrt 5) * Real.cos ((1 / 2 : ℝ) * Real.arctan (1 / 2)) =
        ex17C2 := by
      have hc_pos : 0 ≤ Real.sqrt (2 * Real.sqrt 5) *
          Real.cos ((1 / 2 : ℝ) * Real.arctan (1 / 2)) :=
        mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.pi_pos],
           by linarith [Real.arctan_lt_pi_div_two (1 / 2), Real.pi_pos]⟩)
      rw [← Real.sqrt_sq hc_pos, hcP, Real.sqrt_sq (by rw [ex17C2_def]; positivity)]
    have hs_val : Real.sqrt (2 * Real.sqrt 5) * Real.sin ((1 / 2 : ℝ) * Real.arctan (1 / 2)) =
        ex17C1 := by
      have hs_pos : 0 ≤ Real.sqrt (2 * Real.sqrt 5) *
          Real.sin ((1 / 2 : ℝ) * Real.arctan (1 / 2)) :=
        mul_nonneg (by positivity) (Real.sin_nonneg_of_mem_Icc
          ⟨by linarith [Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)],
           by linarith [Real.arctan_lt_pi_div_two (1 / 2), Real.pi_pos]⟩)
      rw [← Real.sqrt_sq hs_pos, hsP, Real.sqrt_sq (by rw [ex17C1_def]; positivity)]
    rw [h2, h20, hc_val, hs_val, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [mul_zero, zero_smul, zero_add, mul_one, ex17R_def, ← h1mI_eq, he12_e3_split,
      pPlus03_def, smul_add, smul_smul]
    module
  have hc0 : coeff0 (p := 0) (q := 3) rfl (ex17R u) = (1 / 2 : ℝ) * ex17C2 := by
    have hu_vec : u = coeff1 rfl u • e1 rfl + coeff2 rfl u • e2 rfl + coeff3 rfl u • e3 rfl := by
      conv_lhs => rw [← hu.1, vecPart_apply]
    have h1Iu : (1 - volI (p := 0) (q := 3) rfl) * u =
        ofCoeffs rfl 0 (coeff1 rfl u) (coeff2 rfl u) (coeff3 rfl u)
          (coeff3 rfl u) (-coeff2 rfl u) (coeff1 rfl u) 0 := by
      conv_lhs => rw [hu_vec]
      rw [sub_mul, one_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        volI_mul_e1, volI_mul_e2, volI_mul_e3, sigWeight03_eq, sigWeight03_eq, sigWeight03_eq]
      simp only [ofCoeffs_def, map_zero, zero_add, add_zero, zero_smul, neg_smul, smul_neg]
      module
    rw [ex17R_def, h1Iu]
    have hcoeff : ((1 / 2 : ℝ) * ex17C2) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        ((1 / 2 : ℝ) * ex17C1) • (e12 rfl - e3 rfl) + ((1 / 2 : ℝ) * ex17C2) • volI rfl +
        ofCoeffs rfl 0 (coeff1 rfl u) (coeff2 rfl u) (coeff3 rfl u)
          (coeff3 rfl u) (-coeff2 rfl u) (coeff1 rfl u) 0 =
        ofCoeffs rfl ((1 / 2 : ℝ) * ex17C2) (coeff1 rfl u) (coeff2 rfl u)
          (coeff3 rfl u - (1 / 2 : ℝ) * ex17C1) (coeff3 rfl u + (1 / 2 : ℝ) * ex17C1)
          (-coeff2 rfl u) (coeff1 rfl u) ((1 / 2 : ℝ) * ex17C2) := by
      simp only [ofCoeffs_def, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero, zero_add]
      module
    rw [hcoeff, coeff0_ofCoeffs]
  exact ⟨hexp1, hpow, hpow ▸ gaPow_inv_nat_pow (n := 2) (by norm_num) hexp1, hc0⟩

/-- Concrete witness `ex17U0` satisfies `vecPart rfl ex17U0 = ex17U0` and
`ex17U0 * ex17U0 = -1`. -/
theorem example17_u0_valid :
    vecPart (p := 0) (q := 3) rfl ex17U0 = ex17U0 ∧ ex17U0 * ex17U0 = -1 := by
  have hvec : vecPart (p := 0) (q := 3) rfl ex17U0 = ex17U0 := by
    have hcoeff : ex17U0 = ofCoeffs rfl 0
        (-((1 / 2 : ℝ) * Real.sqrt (5 - Real.sqrt 5 - 2 * ex17C1))) 0
        ((1 / 2 : ℝ) * (-1 - ex17C1)) 0 0 0 0 := by
      simp [ex17U0_def, ofCoeffs_def]
    rw [hcoeff, vecPart_apply, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs]
    simp [ofCoeffs_def]
  have hs2 : 2 ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 < 5 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc1_sq : ex17C1 ^ 2 = Real.sqrt 5 - 2 := by rw [ex17C1_def, Real.sq_sqrt (by linarith)]
  have hc1_le : ex17C1 < 1 := by
    nlinarith [hc1_sq, hs5, show 0 ≤ ex17C1 by rw [ex17C1_def]; positivity]
  have hsum : (-((1 / 2 : ℝ) * Real.sqrt (5 - Real.sqrt 5 - 2 * ex17C1))) ^ 2 +
      ((1 / 2 : ℝ) * (-1 - ex17C1)) ^ 2 = 1 := by
    rw [neg_sq, mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [hc1_sq]
  have he1 : e1 (p := 0) (q := 3) rfl * e1 rfl = -1 := by
    rw [e1_sq, sigWeight03_eq, map_neg, map_one]
  have he3 : e3 (p := 0) (q := 3) rfl * e3 rfl = -1 := by
    rw [e3_sq, sigWeight03_eq, map_neg, map_one]
  have he13 : e1 (p := 0) (q := 3) rfl * e3 rfl + e3 rfl * e1 rfl = 0 := by
    rw [e3_mul_e1, ← e13_def, add_neg_cancel]
  have hsq : ex17U0 * ex17U0 = -1 := by
    rw [ex17U0_def]
    set a := -((1 / 2 : ℝ) * Real.sqrt (5 - Real.sqrt 5 - 2 * ex17C1))
    set b := (1 / 2 : ℝ) * (-1 - ex17C1)
    calc (a • e1 rfl + b • e3 rfl) * (a • e1 rfl + b • e3 rfl)
        = (a ^ 2) • (e1 rfl * e1 rfl) + (b ^ 2) • (e3 rfl * e3 rfl) +
            (a * b) • (e1 rfl * e3 rfl + e3 rfl * e1 rfl) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sq, smul_add,
            mul_comm b a]
          abel
      _ = -(a ^ 2 + b ^ 2) • (1 : CliffordAlgebra (realCliffordForm 0 3)) := by
          rw [he1, he3, he13, smul_zero, add_zero]; module
      _ = -1 := by rw [hsum, neg_smul, one_smul]
  exact ⟨hvec, hsq⟩

/-- Concrete Example 17 evaluation at `ex17U0`. -/
theorem example17_cl03_u0 :
    NormedSpace.exp (ex17L ex17U0) = ex17A ∧
      gaPow (1 / 2) (ex17L ex17U0) = ex17R ex17U0 ∧
      ex17R ex17U0 ^ 2 = ex17A :=
  ⟨(example17_cl03 example17_u0_valid).1, (example17_cl03 example17_u0_valid).2.1,
    (example17_cl03 example17_u0_valid).2.2.1⟩

end Examples16To17

/-! ### Worked Example 18 in `Cl(2, 1)` and Cubic Root of `e₁` -/

section Example18AndCubicRoot

private lemma sigWeight21_0 : sigWeight 2 1 rfl 0 = 1 := sigWeight_of_lt rfl (by decide)

private lemma sigWeight21_1 : sigWeight 2 1 rfl 1 = 1 := sigWeight_of_lt rfl (by decide)

private lemma sigWeight21_2 : sigWeight 2 1 rfl 2 = -1 := sigWeight_of_le rfl (by decide)

/-- First part of Example 18 (`logarithm3D.tex:1508-1510`): in `Cl(2, 1)`, `e₁ - 2 e₂₃` has
neither a logarithm nor a square root. -/
theorem example18_cl21_none :
    let B : CliffordAlgebra (realCliffordForm 2 1) := e1 rfl - (2 : ℝ) • e23 rfl
    B ∉ Set.range (NormedSpace.exp :
        CliffordAlgebra (realCliffordForm 2 1) → CliffordAlgebra (realCliffordForm 2 1)) ∧
      ¬ ∃ R : CliffordAlgebra (realCliffordForm 2 1), R ^ 2 = B := by
  intro B
  have hfP : fPlus21 B = -1 := by
    have hB : B = ofCoeffs rfl 0 1 0 0 0 0 (-2) 0 := by simp [B, ofCoeffs_def, sub_eq_add_neg]
    rw [fPlus21_def, aPlusSq21_eq, hB]
    simp only [coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs]
    norm_num
  have hno_sqrt : ¬ ∃ R : CliffordAlgebra (realCliffordForm 2 1), R ^ 2 = B := by
    rintro ⟨R, hR⟩
    have hB1 : (cl21EquivMatProd B).1 =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (-1 : ℝ) else 0) else (if j = 0 then 0 else 1) := by
      have he23 : cl21EquivMatProd (e23 (p := 2) (q := 1) rfl) =
          (Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then 0 else -1),
           Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then (-1 : ℝ) else 0) else (if j = 0 then 0 else 1)) := by
        rw [e23_def, map_mul, cl21EquivMatProd_e2, cl21EquivMatProd_e3]
        ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp)
      dsimp [B]
      rw [map_sub, map_smul, cl21EquivMatProd_e1, he23]
      ext i j
      simp only [Prod.fst_sub, Prod.smul_fst, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hsq : (cl21EquivMatProd R).1.det ^ 2 = -1 := by
      rw [pow_two, ← Matrix.det_mul, ← Prod.fst_mul, ← map_mul, ← pow_two, hR, hB1,
        Matrix.det_fin_two]
      norm_num
    nlinarith [sq_nonneg (cl21EquivMatProd R).1.det]
  exact ⟨not_mem_range_exp_of_fPlus21_nonpos (by linarith), hno_sqrt⟩

/-- Multivector `A = 2 + e₁ + e₁₃` in `Cl(2, 1)` from Example 18 (`logarithm3D.tex:1511`). -/
noncomputable def ex18A : CliffordAlgebra (realCliffordForm 2 1) :=
  (2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 2 1)) + e1 rfl + e13 rfl

/-- Repaired logarithm `L = (log 2 / 2) + (1 / √2) artanh(1 / √2) (e₁ + e₁₃)` of `ex18A`
(fixing the `-` sign typo on `logarithm3D.tex:1513`). -/
noncomputable def ex18L : CliffordAlgebra (realCliffordForm 2 1) :=
  (Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) +
    (Real.artanh (1 / Real.sqrt 2) / Real.sqrt 2) • (e1 rfl + e13 rfl)

/-- Closed-form square root `R = (1 / 2)(√(2 - √2) (e₁ + e₁₃) + √(2 (2 + √2)))` of `ex18A`
(`logarithm3D.tex:1516-1518`). -/
noncomputable def ex18R : CliffordAlgebra (realCliffordForm 2 1) :=
  (1 / 2 : ℝ) • (Real.sqrt (2 - Real.sqrt 2) • (e1 rfl + e13 rfl) +
    Real.sqrt (2 * (2 + Real.sqrt 2)) • (1 : CliffordAlgebra (realCliffordForm 2 1)))

theorem ex18A_def :
    ex18A = (2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 2 1)) + e1 rfl + e13 rfl := (rfl)

theorem ex18L_def :
    ex18L = (Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) +
      (Real.artanh (1 / Real.sqrt 2) / Real.sqrt 2) • (e1 rfl + e13 rfl) := (rfl)

theorem ex18R_def :
    ex18R = (1 / 2 : ℝ) • (Real.sqrt (2 - Real.sqrt 2) • (e1 rfl + e13 rfl) +
      Real.sqrt (2 * (2 + Real.sqrt 2)) • (1 : CliffordAlgebra (realCliffordForm 2 1))) := (rfl)

/-- **Example 18** (`logarithm3D.tex:1506-1518`, repaired sign): `exp ex18L = ex18A`,
`exp (ex18L / 2) = ex18R`, `ex18R ^ 2 = ex18A`, and `cl21Exists ex18A`. -/
theorem example18_cl21 :
    NormedSpace.exp ex18L = ex18A ∧
      gaPow (1 / 2) ex18L = ex18R ∧
      ex18R ^ 2 = ex18A ∧
      cl21Exists ex18A := by
  let u : CliffordAlgebra (realCliffordForm 2 1) := (Real.sqrt 2)⁻¹ • (e1 rfl + e13 rfl)
  have hu : u * u = 1 := by
    have he1 : e1 (p := 2) (q := 1) rfl * e1 rfl = 1 := by
      rw [e1_sq, sigWeight21_0, map_one]
    have he13 : e13 (p := 2) (q := 1) rfl * e13 rfl = 1 := by
      rw [e13_sq, sigWeight21_0, sigWeight21_2]; simp
    have hanti : e1 (p := 2) (q := 1) rfl * e13 rfl + e13 rfl * e1 rfl = 0 := by
      rw [e1_mul_e13, e13_mul_e1, sigWeight21_0, one_smul, add_neg_cancel]
    have hsq : (e1 (p := 2) (q := 1) rfl + e13 rfl) * (e1 rfl + e13 rfl) =
        (2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 2 1)) := by
      calc (e1 (p := 2) (q := 1) rfl + e13 rfl) * (e1 rfl + e13 rfl)
          = (e1 rfl * e1 rfl + e13 rfl * e13 rfl) + (e1 rfl * e13 rfl + e13 rfl * e1 rfl) := by
            noncomm_ring
        _ = (2 : ℝ) • 1 := by rw [he1, he13, hanti, add_zero, two_smul]
    dsimp [u]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, smul_smul, ← pow_two, inv_pow,
      Real.sq_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num), one_smul]
  have hs2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1s2 : (1 / Real.sqrt 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [show 0 < 1 / Real.sqrt 2 by positivity], (div_lt_one (by positivity)).mpr hs2⟩
  have h1sub : Real.sqrt (1 - (1 / Real.sqrt 2 : ℝ) ^ 2) = 1 / Real.sqrt 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hch : Real.cosh (Real.artanh (1 / Real.sqrt 2)) = Real.sqrt 2 := by
    rw [Real.cosh_artanh h1s2, h1sub, one_div_one_div]
  have hsh : Real.sinh (Real.artanh (1 / Real.sqrt 2)) = 1 := by
    rw [Real.sinh_artanh h1s2, h1sub, div_self (by positivity)]
  have hexp_scale : ∀ r : ℝ,
      NormedSpace.exp (r • ex18L) =
        Real.exp (r * (Real.log 2 / 2)) •
          (Real.cosh (r * Real.artanh (1 / Real.sqrt 2)) •
              (1 : CliffordAlgebra (realCliffordForm 2 1)) +
            Real.sinh (r * Real.artanh (1 / Real.sqrt 2)) • u) := by
    intro r
    have hL : r • ex18L = (r * (Real.log 2 / 2)) • (1 : CliffordAlgebra (realCliffordForm 2 1)) +
        (r * Real.artanh (1 / Real.sqrt 2)) • u := by
      rw [ex18L_def]; dsimp [u]; simp only [smul_add, smul_smul]
      rw [show r * (Real.artanh (1 / Real.sqrt 2) / Real.sqrt 2) =
          r * Real.artanh (1 / Real.sqrt 2) * (Real.sqrt 2)⁻¹ by ring]
    have hc : Commute ((r * (Real.log 2 / 2)) • (1 : CliffordAlgebra (realCliffordForm 2 1)))
        ((r * Real.artanh (1 / Real.sqrt 2)) • u) := (Commute.one_left _).smul_left _
    rw [hL, NormedSpace.exp_add_of_commute hc, NormedSpace.exp_real_smul_one,
      exp_smul_of_sq_eq_one hu, smul_mul_assoc, one_mul]
  have hexp1 : NormedSpace.exp ex18L = ex18A := by
    rw [← one_smul ℝ ex18L, hexp_scale 1, one_mul, one_mul, exp_log_div_two (by norm_num),
      hch, hsh, one_smul, smul_add, smul_smul,
      show Real.sqrt 2 * Real.sqrt 2 = 2 by rw [← pow_two, Real.sq_sqrt (by norm_num)]]
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, ex18A_def]
    module
  have hpow : gaPow (1 / 2) ex18L = ex18R := by
    rw [gaPow_def, hexp_scale (1 / 2),
      show (1 / 2 : ℝ) * (Real.log 2 / 2) = Real.log 2 / 4 by ring,
      exp_log_div_four (by norm_num)]
    set α := (1 / 2 : ℝ) * Real.artanh (1 / Real.sqrt 2)
    have hα_nn : 0 ≤ α := mul_nonneg (by norm_num) (Real.artanh_nonneg (by positivity))
    have hch2 :
        Real.cosh (Real.artanh (1 / Real.sqrt 2)) = Real.cosh α ^ 2 + Real.sinh α ^ 2 := by
      simpa [α, show 2 * α = Real.artanh (1 / Real.sqrt 2) by dsimp [α]; ring] using
        Real.cosh_two_mul α
    have hcs := Real.cosh_sq_sub_sinh_sq α
    have hch_sq : Real.cosh α ^ 2 = (Real.sqrt 2 + 1) / 2 := by linarith [hch, hch2, hcs]
    have hsh_sq : Real.sinh α ^ 2 = (Real.sqrt 2 - 1) / 2 := by linarith [hch, hch2, hcs]
    have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]; norm_num
    have hs2le : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h1_val : (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.cosh α =
        (1 / 2 : ℝ) * Real.sqrt (2 * (2 + Real.sqrt 2)) := by
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.cosh α) ^ 2 =
          ((1 / 2 : ℝ) * Real.sqrt (2 * (2 + Real.sqrt 2))) ^ 2 := by
        rw [mul_pow, h2pow, hch_sq, mul_pow, Real.sq_sqrt (by positivity)]
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Real.cosh_pos α).le), hsq,
        Real.sqrt_sq (by positivity)]
    have h2_val : (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sinh α * (Real.sqrt 2)⁻¹ =
        (1 / 2 : ℝ) * Real.sqrt (2 - Real.sqrt 2) := by
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sinh α * (Real.sqrt 2)⁻¹) ^ 2 =
          ((1 / 2 : ℝ) * Real.sqrt (2 - Real.sqrt 2)) ^ 2 := by
        rw [mul_pow, mul_pow, h2pow, hsh_sq, inv_pow, Real.sq_sqrt (by norm_num),
          mul_pow, Real.sq_sqrt (by linarith)]
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      have hsh_nn : 0 ≤ Real.sinh α := by
        rw [Real.sinh_eq, Real.exp_neg]
        have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα_nn
        have h2 : (Real.exp α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) hsh_nn) (by positivity)), hsq,
        Real.sqrt_sq (by positivity)]
    change (2 : ℝ) ^ ((1 : ℝ) / 4) •
      (Real.cosh α • (1 : CliffordAlgebra (realCliffordForm 2 1)) + Real.sinh α • u) = ex18R
    rw [smul_add, smul_smul, h1_val]
    dsimp [u]
    rw [smul_smul, smul_smul, h2_val, ex18R_def]
    module
  have hex : cl21Exists ex18A := by
    have hA : ex18A = ofCoeffs rfl 2 1 0 0 0 1 0 0 := by
      simp [ex18A_def, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
    have haP : aPlusSq21 ex18A = -2 := by
      rw [aPlusSq21_eq, hA]
      simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
        coeff13_ofCoeffs, coeff23_ofCoeffs]
      norm_num
    have haM : aMinusSq21 ex18A = -2 := by
      rw [aMinusSq21_eq, hA]
      simp only [coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
        coeff13_ofCoeffs, coeff23_ofCoeffs]
      norm_num
    have hs0 : coeff0 (p := 2) (q := 1) rfl ex18A = 2 := by rw [hA, coeff0_ofCoeffs]
    have hs123 : coeff123 (p := 2) (q := 1) rfl ex18A = 0 := by rw [hA, coeff123_ofCoeffs]
    rw [cl21Exists_def, cl21BlockExists_def, cl21BlockExists_def, haP, haM, hs0, hs123]
    exact ⟨Or.inr (Or.inl (by norm_num)), Or.inr (Or.inl (by norm_num))⟩
  exact ⟨hexp1, hpow, hpow ▸ gaPow_inv_nat_pow (n := 2) (by norm_num) hexp1, hex⟩

/-- Source erratum witness for Example 18 (`logarithm3D.tex:1513`): negating the `(e₁ + e₁₃)`
term yields `2 - e₁ - e₁₃ ≠ ex18A`. -/
theorem example18_typo_ne :
    NormedSpace.exp ((Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) -
        (Real.artanh (1 / Real.sqrt 2) / Real.sqrt 2) • (e1 rfl + e13 rfl)) ≠
      ex18A := by
  let c : ℝ := Real.artanh (1 / Real.sqrt 2) / Real.sqrt 2
  let L_neg : CliffordAlgebra (realCliffordForm 2 1) :=
    (Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) - c • (e1 rfl + e13 rfl)
  have hL_of : ex18L = ofCoeffs rfl (Real.log 2 / 2) c 0 0 0 c 0 0 := by
    simp [ex18L_def, c, ofCoeffs_def, Algebra.algebraMap_eq_smul_one, smul_add]; abel
  have hneg_of : L_neg = ofCoeffs rfl (Real.log 2 / 2) (-c) 0 0 0 (-c) 0 0 := by
    simp [L_neg, ofCoeffs_def, Algebra.algebraMap_eq_smul_one, smul_add]; module
  have h1 : L_neg = star ex18L := by
    rw [hL_of, hneg_of, star_ofCoeffs]
    simp
  have hA_of : ex18A = ofCoeffs rfl 2 1 0 0 0 1 0 0 := by
    simp [ex18A_def, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  change NormedSpace.exp L_neg ≠ ex18A
  rw [h1, ← star_exp, example18_cl21.1, hA_of, star_ofCoeffs]
  intro heq
  have hc := congrArg (coeff1 (p := 2) (q := 1) rfl) heq
  rw [coeff1_ofCoeffs, coeff1_ofCoeffs] at hc
  norm_num at hc

/-- Valid `Cl(0, 3)` version of the cubic root of `e₁` (`logarithm3D.tex:1523-1527`):
`exp((π / 2) e₁) = e₁`, `exp((π / 6) e₁) = (1 / 2)(√3 + e₁)`, and `((√3 + e₁) / 2)^3 = e₁`. -/
theorem cubicRootE1_cl03 :
    let L : CliffordAlgebra (realCliffordForm 0 3) := (Real.pi / 2) • e1 rfl
    let R : CliffordAlgebra (realCliffordForm 0 3) :=
      (1 / 2 : ℝ) • (Real.sqrt 3 • (1 : CliffordAlgebra (realCliffordForm 0 3)) + e1 rfl)
    NormedSpace.exp L = e1 rfl ∧ gaPow (1 / 3) L = R ∧ R ^ 3 = e1 rfl := by
  intro L R
  have he1 : e1 (p := 0) (q := 3) rfl * e1 rfl = -1 := by
    rw [e1_sq, sigWeight03_eq, map_neg, map_one]
  have hexp : NormedSpace.exp L = e1 rfl := by
    dsimp [L]
    rw [exp_smul_of_sq_eq_neg_one he1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    module
  have hpow : gaPow (1 / 3) L = R := by
    rw [gaPow_def]
    dsimp [L, R]
    rw [smul_smul, show (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 by ring,
      exp_smul_of_sq_eq_neg_one he1, Real.cos_pi_div_six, Real.sin_pi_div_six]
    module
  exact ⟨hexp, hpow, hpow ▸ gaPow_inv_nat_pow (n := 3) (by norm_num) hexp⟩

/-- Erratum witness for `logarithm3D.tex:1523-1527`: in `Cl(3, 0)` (where `e₁² = +1`),
`exp((π / 2) e₁) ≠ e₁` and `((√3 + e₁) / 2)^3 ≠ e₁`. -/
theorem cubicRootE1_cl30_counterexample :
    NormedSpace.exp ((Real.pi / 2) • e1 (p := 3) (q := 0) rfl) ≠ e1 rfl ∧
      ((1 / 2 : ℝ) • (Real.sqrt 3 • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          e1 rfl)) ^ 3 ≠ e1 rfl := by
  have he1 :
      e1 (p := 3) (q := 0) rfl * e1 rfl = (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
    rw [e1_sq, sigWeight30_eq, map_one]
  have hr : e1 (p := 3) (q := 0) rfl = ofCoeffs rfl 0 1 0 0 0 0 0 0 := by simp [ofCoeffs_def]
  refine ⟨?_, ?_⟩
  · rw [exp_smul_of_sq_eq_one he1]
    intro h
    have hc := congrArg (coeff0 (p := 3) (q := 0) rfl) h
    have hl : Real.cosh (Real.pi / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        Real.sinh (Real.pi / 2) • e1 rfl =
        ofCoeffs rfl (Real.cosh (Real.pi / 2)) (Real.sinh (Real.pi / 2)) 0 0 0 0 0 0 := by
      simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
    rw [hl, hr, coeff0_ofCoeffs, coeff0_ofCoeffs] at hc
    exact (Real.cosh_pos (Real.pi / 2)).ne' hc
  · intro h
    have hpow : ((1 / 2 : ℝ) • (Real.sqrt 3 • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        e1 rfl)) ^ 3 = ofCoeffs rfl ((3 / 4 : ℝ) * Real.sqrt 3) (5 / 4) 0 0 0 0 0 0 := by
      have hcub : ((1 / 2 : ℝ) • (Real.sqrt 3 • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          e1 rfl)) ^ 3 = (1 / 8 : ℝ) •
          ((Real.sqrt 3 • (1 : CliffordAlgebra (realCliffordForm 3 0)) + e1 rfl) ^ 3) := by
        rw [smul_pow, show ((1 / 2 : ℝ) ^ 3) = (1 / 8 : ℝ) by norm_num]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := by
        rw [← pow_two, Real.sq_sqrt (by norm_num)]
      have hcoeff : ofCoeffs (p := 3) (q := 0) rfl ((3 / 4 : ℝ) * Real.sqrt 3) (5 / 4)
          0 0 0 0 0 0 =
          ((3 / 4 : ℝ) * Real.sqrt 3) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
            (5 / 4 : ℝ) • e1 rfl := by
        simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
      rw [hcub, pow_succ, pow_two, hcoeff]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he1,
        smul_add, smul_smul, hsq3]
      module
    have hc := congrArg (coeff1 (p := 3) (q := 0) rfl) (hpow.symm.trans h)
    rw [hr, coeff1_ofCoeffs, coeff1_ofCoeffs] at hc
    norm_num at hc

/-- True `Cl(3, 0)` logarithm `(π / 2)(I - e₂₃)` and cube root of `e₁`
(`exp((1 / 3) • L) ^ 3 = e₁`). -/
theorem cubicRootE1_cl30_repaired :
    let L : CliffordAlgebra (realCliffordForm 3 0) :=
      (Real.pi / 2) • (volI rfl - e23 rfl)
    let R : CliffordAlgebra (realCliffordForm 3 0) :=
      (3 / 4 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 3 0)) + (1 / 4 : ℝ) • e1 rfl +
        (Real.sqrt 3 / 4) • (volI rfl - e23 rfl)
    NormedSpace.exp L = e1 rfl ∧ gaPow (1 / 3) L = R ∧ R ^ 3 = e1 rfl := by
  intro L R
  let p : CliffordAlgebra (realCliffordForm 3 0) := (2 : ℝ)⁻¹ • (1 - e1 rfl)
  have he1 : e1 (p := 3) (q := 0) rfl * e1 rfl = 1 := by
    rw [e1_sq, sigWeight30_eq, map_one]
  have hp : p * p = p := by
    dsimp [p]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [sub_mul, mul_sub, one_mul, mul_one, he1]; module
  have hpI : p * volI rfl = (2 : ℝ)⁻¹ • (volI rfl - e23 rfl) := by
    dsimp [p]; rw [smul_mul_assoc, sub_mul, one_mul, e1_mul_volI, sigWeight30_eq, one_smul]
  have hexp_scale : ∀ r : ℝ,
      NormedSpace.exp (r • L) =
        (1 - p) + Real.cos (r * Real.pi) • p + Real.sin (r * Real.pi) • (p * volI rfl) := by
    intro r
    have hL : r • L = (0 : ℝ) • p + (r * Real.pi) • (p * volI rfl) := by
      dsimp [L]; rw [hpI]; module
    rw [hL, exp_idem_neg_sq hp (commute_volI rfl p).symm volI_30_sq 0 (r * Real.pi),
      Real.exp_zero, one_mul, one_mul]
  have hexp : NormedSpace.exp L = e1 rfl := by
    rw [← one_smul ℝ L, hexp_scale 1, one_mul, Real.cos_pi, Real.sin_pi]
    dsimp [p]; module
  have hpow : gaPow (1 / 3) L = R := by
    rw [gaPow_def, hexp_scale (1 / 3), show (1 / 3 : ℝ) * Real.pi = Real.pi / 3 by ring,
      Real.cos_pi_div_three, Real.sin_pi_div_three, hpI]
    dsimp [p, R]; module
  exact ⟨hexp, hpow, hpow ▸ gaPow_inv_nat_pow (n := 3) (by norm_num) hexp⟩

end Example18AndCubicRoot

end Papers.arxiv_2305_09469

end
