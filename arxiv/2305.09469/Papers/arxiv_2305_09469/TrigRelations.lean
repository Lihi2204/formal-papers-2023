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

public import Papers.arxiv_2305_09469.PowersAndTrig
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Hyperbolic and Trigonometric Multivector Relations and Footnotes 6–7

Formalizes Section 7 (`sec:relations`, `logarithm3D.tex:1529-1600`) of `arXiv:2305.09469`
(worked Examples 19–20 are in `Papers.arxiv_2305_09469.TrigExamples`):
* Forward multivector hyperbolic (`gaSinh`, `gaCosh`, `gaTanh`, `gaCoth`) and trigonometric
  (`gaSin`, `gaCos`, `gaTan`, `gaCot`) functions, parity, Pythagorean, and periodicity laws.
* Footnote 7 (`logarithm3D.tex:1575-1578`): among 3D `Cl(p, q)` (`p + q = 3`), `volI` is central
  with `volI^2 = -1` iff `(p, q) = (3, 0)` or `(1, 2)`.
* All 8 inverse multivector definitions (`mvArctanh`, `mvArccoth`, `mvArccosh`, `mvArcsinh`,
  `mvArcsin`, `mvArccos`, `mvArctan`, `mvArccot`) and exact inversion theorems.
* Footnote 6 (`logarithm3D.tex:1566-1568`): explicit witnesses for `log (√B) ≠ (1 / 2) log B`.

## Main declarations

* `gaSinh`, `gaCosh`, `gaTanh`, `gaCoth`, `gaSin`, `gaCos`, `gaTan`, `gaCot`.
* `volI_sq_neg_one_iff` (Footnote 7).
* `mvArctanh`, `mvArccoth`, `mvArccosh`, `mvArcsinh`, `mvArcsin`, `mvArccos`, `mvArctan`,
  `mvArccot`, plus inversion theorems (`gaTanh_mvArctanh`, `gaCoth_mvArccoth`,
  `gaCosh_mvArccosh`, `gaSinh_mvArcsinh`, `gaSin_mvArcsin`, `gaCos_mvArccos`,
  `gaTan_mvArctan`, `gaCot_mvArccot`).
* `footnote6_cl03_full`, `footnote6_cl30_full`, `footnote6_cl03_generic` (Footnote 6).

## Source correspondence

Corresponds to Section 7 (`sec:relations`, Eqs. 1539–1595, Footnotes 6–7) of A. Acus and
A. Dargys, `arXiv:2305.09469`.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

/-! ### `Ring.inverse` Helpers and Footnote 7 Signature Characterization -/

section RingInverseAndFootnote7

private theorem realClifford_one_ne_zero {p q : ℕ} (hpq : p + q = 3) :
    (1 : CliffordAlgebra (realCliffordForm p q)) ≠ 0 := by
  intro h
  have h1 : (1 : CliffordAlgebra (realCliffordForm p q)) = ofCoeffs hpq 1 0 0 0 0 0 0 0 := by
    simp [ofCoeffs_def]
  have h0 : (0 : CliffordAlgebra (realCliffordForm p q)) = ofCoeffs hpq 0 0 0 0 0 0 0 0 := by
    simp [ofCoeffs_def]
  have hc := congrArg (coeff0 hpq) (h1.symm.trans (h.trans h0))
  rw [coeff0_ofCoeffs, coeff0_ofCoeffs] at hc; norm_num at hc

/-- Unconditional scalar scaling of `Ring.inverse` for nonzero real scalars. -/
theorem ringInverse_smul {R : Type*} [Ring R] [Algebra ℝ R] {r : ℝ} (hr : r ≠ 0) (X : R) :
    Ring.inverse (r • X) = r⁻¹ • Ring.inverse X := by
  have hunit_iff : IsUnit (r • X) ↔ IsUnit X := ⟨by
    rintro ⟨u, hu⟩
    have hru : algebraMap ℝ R r⁻¹ * (r • X) = X := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
    exact hru ▸ (IsUnit.map (algebraMap ℝ R) (isUnit_iff_ne_zero.mpr (inv_ne_zero hr))).mul
      ⟨u, hu⟩, fun hX ↦ by
    rw [Algebra.smul_def]
    exact (IsUnit.map (algebraMap ℝ R) (isUnit_iff_ne_zero.mpr hr)).mul hX⟩
  by_cases hX : IsUnit X
  · obtain ⟨u, rfl⟩ := hX
    let ru : Rˣ := ⟨r • (u : R), r⁻¹ • ((u⁻¹ : Rˣ) : R),
      by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hr, Units.mul_inv,
        one_smul],
      by rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hr, Units.inv_mul,
        one_smul]⟩
    change Ring.inverse (ru : R) = r⁻¹ • Ring.inverse (u : R)
    rw [Ring.inverse_unit, Ring.inverse_unit]; rfl
  · rw [Ring.inverse_non_unit _ hX, Ring.inverse_non_unit _ (fun h ↦ hX (hunit_iff.mp h)),
      smul_zero]

/-- Unconditional cancellation of a common right unit factor `(X * u) * (Y * u)⁻¹ʳ = X * Y⁻¹ʳ`. -/
theorem ringInverse_mul_unit_cancel {R : Type*} [Ring R] (X Y u : R) (hu : IsUnit u) :
    (X * u) * Ring.inverse (Y * u) = X * Ring.inverse Y := by
  obtain ⟨u, rfl⟩ := hu
  by_cases hY : IsUnit Y
  · obtain ⟨v, rfl⟩ := hY
    change (X * (u : R)) * Ring.inverse ((v * u : Rˣ) : R) = X * Ring.inverse (v : R)
    rw [Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
    calc (X * (u : R)) * (((u⁻¹ : Rˣ) : R) * ((v⁻¹ : Rˣ) : R))
        = X * ((u : R) * ((u⁻¹ : Rˣ) : R)) * ((v⁻¹ : Rˣ) : R) := by noncomm_ring
      _ = X * ((v⁻¹ : Rˣ) : R) := by simp
  · have hYu : ¬ IsUnit (Y * (u : R)) := fun ⟨w, hw⟩ ↦
      hY ⟨w * u⁻¹, by rw [Units.val_mul, hw, mul_assoc, Units.mul_inv, mul_one]⟩
    rw [Ring.inverse_non_unit _ hY, Ring.inverse_non_unit _ hYu, mul_zero, mul_zero]

/-- Double `Ring.inverse` on a unit recovers the unit. -/
theorem ringInverse_ringInverse_of_isUnit {R : Type*} [Ring R] {A : R} (hA : IsUnit A) :
    Ring.inverse (Ring.inverse A) = A := by
  obtain ⟨u, rfl⟩ := hA; rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- Every exponential in `Cl(p, q)` is a unit with inverse `exp (-X)`. -/
theorem exp_isUnit {p q : ℕ} (X : CliffordAlgebra (realCliffordForm p q)) :
    IsUnit (NormedSpace.exp X) :=
  ⟨⟨NormedSpace.exp X, NormedSpace.exp (-X), mul_exp_neg_eq_one rfl, exp_neg_mul_eq_one rfl⟩,
    rfl⟩

/-- When `w₀ w₁ w₂ = 1`, `volI` is a unit. -/
theorem volI_isUnit {p q : ℕ} (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1) :
    IsUnit (volI hpq) :=
  ⟨⟨volI hpq, -(volI hpq), by rw [mul_neg, volI_sq_neg_one hpq hI, neg_neg],
      by rw [neg_mul, volI_sq_neg_one hpq hI, neg_neg]⟩, rfl⟩

/-- Under `w₀ w₁ w₂ = 1`, `Ring.inverse (volI hpq) = -(volI hpq)`. -/
theorem volI_ringInverse {p q : ℕ} (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1) :
    Ring.inverse (volI hpq) = -(volI hpq) := by
  let u : (CliffordAlgebra (realCliffordForm p q))ˣ := ⟨volI hpq, -(volI hpq),
    by rw [mul_neg, volI_sq_neg_one hpq hI, neg_neg],
    by rw [neg_mul, volI_sq_neg_one hpq hI, neg_neg]⟩
  change Ring.inverse (u : CliffordAlgebra (realCliffordForm p q)) = _
  rw [Ring.inverse_unit]; rfl

/-- `volI` commutes with every element of `Cl(p, q)` when `p + q = 3`. -/
theorem volI_commute_all {p q : ℕ} (hpq : p + q = 3) :
    ∀ x : CliffordAlgebra (realCliffordForm p q), Commute (volI hpq) x := commute_volI hpq

private lemma absurd_volI_sq_neg_one {p q : ℕ} (hpq : p + q = 3)
    (hw : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = -1)
    (hsq : volI hpq * volI hpq = -1) : False := by
  rw [volI_sq, hw, neg_neg, map_one] at hsq
  have h1 : (1 : CliffordAlgebra (realCliffordForm p q)) = ofCoeffs hpq 1 0 0 0 0 0 0 0 := by
    simp [ofCoeffs_def]
  have hn1 : (-1 : CliffordAlgebra (realCliffordForm p q)) =
      ofCoeffs hpq (-1) 0 0 0 0 0 0 0 := by simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hc := congrArg (coeff0 hpq) (h1.symm.trans (hsq.trans hn1))
  rw [coeff0_ofCoeffs, coeff0_ofCoeffs] at hc; norm_num at hc

/-- **Footnote 7** (`logarithm3D.tex:1575-1578`): among 3D real Clifford algebras (`p + q = 3`),
`volI` is central and satisfies `volI * volI = -1` iff `(p, q) = (3, 0)` or `(1, 2)`. -/
theorem volI_sq_neg_one_iff {p q : ℕ} (hpq : p + q = 3) :
    ((∀ x : CliffordAlgebra (realCliffordForm p q), Commute (volI hpq) x) ∧
        volI hpq * volI hpq = -1) ↔ (p = 3 ∧ q = 0) ∨ (p = 1 ∧ q = 2) := by
  constructor
  · rintro ⟨_, hsq⟩
    have hp_le : p ≤ 3 := by omega
    interval_cases p
    · have hq : q = 3 := by omega
      subst hq
      exact absurd_volI_sq_neg_one hpq (by
        rw [sigWeight_of_le hpq (by decide), sigWeight_of_le hpq (by decide),
          sigWeight_of_le hpq (by decide)]; norm_num) hsq |>.elim
    · exact Or.inr ⟨rfl, by omega⟩
    · have hq : q = 1 := by omega
      subst hq
      exact absurd_volI_sq_neg_one hpq (by
        rw [sigWeight_of_lt hpq (by decide), sigWeight_of_lt hpq (by decide),
          sigWeight_of_le hpq (by decide)]; norm_num) hsq |>.elim
    · exact Or.inl ⟨rfl, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨commute_volI hpq, volI_sq_neg_one hpq hI_30⟩
    · exact ⟨commute_volI hpq, volI_sq_neg_one hpq hI_12⟩

end RingInverseAndFootnote7

/-! ### Forward Hyperbolic and Trigonometric Multivector Functions -/

section ForwardFunctions

variable {p q : ℕ}

private lemma exp_two_mul_exp_neg (X : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp ((2 : ℝ) • X) * NormedSpace.exp (-X) = NormedSpace.exp X := by
  rw [← NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left 2).neg_right)]
  congr 1; module

private lemma exp_sub_add_ratio (X : CliffordAlgebra (realCliffordForm p q)) :
    ((1 / 2 : ℝ) • (NormedSpace.exp X - NormedSpace.exp (-X))) *
        Ring.inverse ((1 / 2 : ℝ) • (NormedSpace.exp X + NormedSpace.exp (-X))) =
      (NormedSpace.exp ((2 : ℝ) • X) - 1) *
        Ring.inverse (NormedSpace.exp ((2 : ℝ) • X) + 1) ∧
    ((1 / 2 : ℝ) • (NormedSpace.exp X + NormedSpace.exp (-X))) *
        Ring.inverse ((1 / 2 : ℝ) • (NormedSpace.exp X - NormedSpace.exp (-X))) =
      (NormedSpace.exp ((2 : ℝ) • X) + 1) *
        Ring.inverse (NormedSpace.exp ((2 : ℝ) • X) - 1) := by
  have hs : (1 / 2 : ℝ) * (1 / 2 : ℝ)⁻¹ = 1 := by norm_num
  have hm : (NormedSpace.exp ((2 : ℝ) • X) - 1) * NormedSpace.exp (-X) =
      NormedSpace.exp X - NormedSpace.exp (-X) := by
    rw [sub_mul, one_mul, exp_two_mul_exp_neg]
  have hp : (NormedSpace.exp ((2 : ℝ) • X) + 1) * NormedSpace.exp (-X) =
      NormedSpace.exp X + NormedSpace.exp (-X) := by
    rw [add_mul, one_mul, exp_two_mul_exp_neg]
  constructor <;>
    rw [ringInverse_smul (by norm_num : (1 / 2 : ℝ) ≠ 0), smul_mul_assoc, mul_smul_comm,
      smul_smul, hs, one_smul, ← hm, ← hp,
      ringInverse_mul_unit_cancel _ _ _ (exp_isUnit (-X))]

/-- Hyperbolic sine `sinh A = (1 / 2)(exp A - exp (-A))` (Eq. 1580). -/
noncomputable def gaSinh (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (NormedSpace.exp A - NormedSpace.exp (-A))

/-- Hyperbolic cosine `cosh A = (1 / 2)(exp A + exp (-A))` (Eq. 1581). -/
noncomputable def gaCosh (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))

/-- Hyperbolic tangent `tanh A = sinh A * (cosh A)⁻¹ʳ` (Eq. 1582). -/
noncomputable def gaTanh (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) := gaSinh A * Ring.inverse (gaCosh A)

/-- Hyperbolic cotangent `coth A = cosh A * (sinh A)⁻¹ʳ` (Eqs. 1583–1585). -/
noncomputable def gaCoth (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) := gaCosh A * Ring.inverse (gaSinh A)

theorem gaSinh_def (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSinh A = (1 / 2 : ℝ) • (NormedSpace.exp A - NormedSpace.exp (-A)) := (rfl)
theorem gaCosh_def (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh A = (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A)) := (rfl)
theorem gaTanh_def (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTanh A = gaSinh A * Ring.inverse (gaCosh A) := (rfl)
theorem gaCoth_def (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCoth A = gaCosh A * Ring.inverse (gaSinh A) := (rfl)

theorem gaSinh_neg (A : CliffordAlgebra (realCliffordForm p q)) : gaSinh (-A) = -(gaSinh A) := by
  rw [gaSinh_def, gaSinh_def, neg_neg, ← neg_sub, smul_neg]

theorem gaCosh_neg (A : CliffordAlgebra (realCliffordForm p q)) : gaCosh (-A) = gaCosh A := by
  rw [gaCosh_def, gaCosh_def, neg_neg]; congr 1; exact add_comm _ _

/-- Fundamental hyperbolic identity `cosh(A)^2 - sinh(A)^2 = 1`. -/
theorem gaCosh_sq_sub_gaSinh_sq (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh A ^ 2 - gaSinh A ^ 2 = 1 := by
  rw [gaCosh_def, gaSinh_def, pow_two, pow_two]
  have h1 : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := mul_exp_neg_eq_one rfl
  have h2 : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := exp_neg_mul_eq_one rfl
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, h1, h2]
  module

theorem gaTanh_eq_exp_two (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTanh A = (NormedSpace.exp ((2 : ℝ) • A) - 1) *
      Ring.inverse (NormedSpace.exp ((2 : ℝ) • A) + 1) := (exp_sub_add_ratio A).1

theorem gaCoth_eq_exp_two (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCoth A = (NormedSpace.exp ((2 : ℝ) • A) + 1) *
      Ring.inverse (NormedSpace.exp ((2 : ℝ) • A) - 1) := (exp_sub_add_ratio A).2

private lemma exp_pi_volI_eq_neg_one (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {s : ℝ} (hs : s = Real.pi ∨ s = -Real.pi) :
    NormedSpace.exp (s • volI hpq) = -1 ∧ NormedSpace.exp (-(s • volI hpq)) = -1 := by
  constructor <;> [skip; rw [← neg_smul]] <;>
    rw [exp_smul_of_sq_eq_neg_one (volI_sq_neg_one hpq hI)] <;>
    rcases hs with rfl | rfl <;> simp [Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]

/-- Periodicity symmetry `sinh (±π I - X) = sinh X` when `volI^2 = -1`. -/
theorem gaSinh_pi_volI_sub (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (s : ℝ) (hs : s = Real.pi ∨ s = -Real.pi)
    (X : CliffordAlgebra (realCliffordForm p q)) : gaSinh (s • volI hpq - X) = gaSinh X := by
  obtain ⟨h1, h2⟩ := exp_pi_volI_eq_neg_one hpq hI hs
  rw [gaSinh_def, gaSinh_def, show s • volI hpq - X = s • volI hpq + -X from sub_eq_add_neg _ _,
    NormedSpace.exp_add_of_commute ((commute_volI hpq (-X)).smul_left s), h1, neg_one_mul,
    show -(s • volI hpq + -X) = -(s • volI hpq) + X by abel,
    NormedSpace.exp_add_of_commute (((commute_volI hpq X).smul_left s).neg_left), h2, neg_one_mul]
  congr 1; abel

/-- Trigonometric sine `sin A = (1 / 2) I⁻¹ʳ (exp(I A) - exp(-I A))` (Eq. 1589). -/
noncomputable def gaSin (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (Ring.inverse (volI hpq) *
    (NormedSpace.exp (volI hpq * A) - NormedSpace.exp (-(volI hpq * A))))

/-- Trigonometric cosine `cos A = (1 / 2)(exp(I A) + exp(-I A))` (Eq. 1590). -/
noncomputable def gaCos (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (NormedSpace.exp (volI hpq * A) + NormedSpace.exp (-(volI hpq * A)))

/-- Trigonometric tangent `tan A = sin A * (cos A)⁻¹ʳ` (Eq. 1591). -/
noncomputable def gaTan (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) := gaSin hpq A * Ring.inverse (gaCos hpq A)

/-- Trigonometric cotangent `cot A = cos A * (sin A)⁻¹ʳ` (Eqs. 1592–1594). -/
noncomputable def gaCot (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) := gaCos hpq A * Ring.inverse (gaSin hpq A)

theorem gaSin_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin hpq A = (1 / 2 : ℝ) • (Ring.inverse (volI hpq) *
      (NormedSpace.exp (volI hpq * A) - NormedSpace.exp (-(volI hpq * A)))) := (rfl)
theorem gaCos_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos hpq A = (1 / 2 : ℝ) •
      (NormedSpace.exp (volI hpq * A) + NormedSpace.exp (-(volI hpq * A))) := (rfl)
theorem gaTan_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTan hpq A = gaSin hpq A * Ring.inverse (gaCos hpq A) := (rfl)
theorem gaCot_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCot hpq A = gaCos hpq A * Ring.inverse (gaSin hpq A) := (rfl)

theorem gaSin_neg (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin hpq (-A) = -(gaSin hpq A) := by
  rw [gaSin_def, gaSin_def, mul_neg, neg_neg, ← neg_sub (NormedSpace.exp (volI hpq * A)),
    mul_neg, smul_neg]

theorem gaCos_neg (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos hpq (-A) = gaCos hpq A := by
  rw [gaCos_def, gaCos_def, mul_neg, neg_neg]; congr 1; exact add_comm _ _

/-- Fundamental trigonometric identity `cos(A)^2 + sin(A)^2 = 1` when `volI^2 = -1`. -/
theorem gaCos_sq_add_gaSin_sq (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) : gaCos hpq A ^ 2 + gaSin hpq A ^ 2 = 1 := by
  rw [gaCos_def, gaSin_def, volI_ringInverse hpq hI, pow_two, pow_two]
  set eP := NormedSpace.exp (volI hpq * A); set eM := NormedSpace.exp (-(volI hpq * A))
  have h1 : eP * eM = 1 := mul_exp_neg_eq_one rfl
  have h2 : eM * eP = 1 := exp_neg_mul_eq_one rfl
  have hc : (eP - eM) * -(volI hpq) = -(volI hpq) * (eP - eM) :=
    (commute_volI hpq (eP - eM)).symm.neg_right.eq
  have hsin : (-(volI hpq) * (eP - eM)) * (-(volI hpq) * (eP - eM)) = -((eP - eM) * (eP - eM)) := by
    calc (-(volI hpq) * (eP - eM)) * (-(volI hpq) * (eP - eM))
        = -(volI hpq) * ((eP - eM) * -(volI hpq)) * (eP - eM) := by noncomm_ring
      _ = (volI hpq * volI hpq) * ((eP - eM) * (eP - eM)) := by rw [hc]; noncomm_ring
      _ = -((eP - eM) * (eP - eM)) := by rw [volI_sq_neg_one hpq hI, neg_one_mul]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hsin]
  simp only [add_mul, mul_add, sub_mul, mul_sub, h1, h2]; module

theorem gaTan_eq_exp_two (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTan hpq A = -(volI hpq) * (NormedSpace.exp ((2 : ℝ) • (volI hpq * A)) - 1) *
      Ring.inverse (NormedSpace.exp ((2 : ℝ) • (volI hpq * A)) + 1) := by
  rw [gaTan_def, gaSin_def, gaCos_def, volI_ringInverse hpq hI, ← mul_smul_comm, mul_assoc,
    (exp_sub_add_ratio (volI hpq * A)).1, ← mul_assoc]

theorem gaCot_eq_exp_two (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCot hpq A = volI hpq * (NormedSpace.exp ((2 : ℝ) • (volI hpq * A)) + 1) *
      Ring.inverse (NormedSpace.exp ((2 : ℝ) • (volI hpq * A)) - 1) := by
  rw [gaCot_def, gaCos_def, gaSin_def, volI_ringInverse hpq hI, ← mul_smul_comm]
  set D := NormedSpace.exp (volI hpq * A) - NormedSpace.exp (-(volI hpq * A))
  set S := NormedSpace.exp (volI hpq * A) + NormedSpace.exp (-(volI hpq * A))
  have hcancel := ringInverse_mul_unit_cancel (volI hpq * ((1 / 2 : ℝ) • S)) ((1 / 2 : ℝ) • D)
    (-(volI hpq)) (volI_isUnit hpq hI).neg
  have hleft : (volI hpq * ((1 / 2 : ℝ) • S)) * -(volI hpq) = (1 / 2 : ℝ) • S := by
    rw [(commute_volI hpq ((1 / 2 : ℝ) • S)).eq, mul_assoc, mul_neg, volI_sq_neg_one hpq hI,
      neg_neg, mul_one]
  rw [hleft, ← (commute_volI hpq ((1 / 2 : ℝ) • D)).neg_left.eq] at hcancel
  rw [hcancel, mul_assoc (volI hpq), (exp_sub_add_ratio (volI hpq * A)).2, ← mul_assoc]

/-- Reflection symmetry `sin (±π - X) = sin X` when `volI^2 = -1`. -/
theorem gaSin_pi_sub (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (s : ℝ) (hs : s = Real.pi ∨ s = -Real.pi)
    (X : CliffordAlgebra (realCliffordForm p q)) :
    gaSin hpq (s • (1 : CliffordAlgebra (realCliffordForm p q)) - X) = gaSin hpq X := by
  obtain ⟨h1, h2⟩ := exp_pi_volI_eq_neg_one hpq hI hs
  rw [gaSin_def, gaSin_def,
    show volI hpq * (s • (1 : CliffordAlgebra (realCliffordForm p q)) - X) =
      s • volI hpq + -(volI hpq * X) by rw [mul_sub, mul_smul_comm, mul_one, sub_eq_add_neg],
    NormedSpace.exp_add_of_commute ((commute_volI hpq _).smul_left s), h1, neg_one_mul,
    show -(s • volI hpq + -(volI hpq * X)) = -(s • volI hpq) + volI hpq * X by abel,
    NormedSpace.exp_add_of_commute (((commute_volI hpq _).smul_left s).neg_left), h2, neg_one_mul]
  congr 2; abel

end ForwardFunctions

/-! ### All 8 Inverse Hyperbolic & Trigonometric Multivector Functions and Inversion Laws -/

section InverseFunctions

variable {p q : ℕ}

/-- Inverse hyperbolic tangent `arctanh A = (1 / 2)(log(1 + A) - log(1 - A))` (Eq. 1539). -/
noncomputable def mvArctanh
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (log (1 + A) - log (1 - A))

/-- Inverse hyperbolic cotangent `arccoth A` (Eqs. 1540–1542). -/
noncomputable def mvArccoth (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  @ite _ (A = 0) (Classical.propDecidable _) ((Real.pi / 2) • volI hpq)
    ((1 / 2 : ℝ) • (log (1 + Ring.inverse A) - log (1 - Ring.inverse A)))

/-- Inverse hyperbolic cosine `arccosh A = log(A + R₋ R₊)` (Eq. 1544). -/
noncomputable def mvArccosh
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R_m R_p A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) := log (A + R_m * R_p)

/-- Inverse hyperbolic sine `arcsinh A = log(A + R)` (Eq. 1545). -/
noncomputable def mvArcsinh
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  log (A + R)

/-- Inverse trigonometric sine `arcsin A = -I log(A I + R)` (Eq. 1549). -/
noncomputable def mvArcsin (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  -(volI hpq) * log (A * volI hpq + R)

/-- Inverse trigonometric cosine `arccos A = π / 2 + I log(A I + R)` (Eq. 1550). -/
noncomputable def mvArccos (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  (Real.pi / 2) • (1 : CliffordAlgebra (realCliffordForm p q)) + volI hpq * log (A * volI hpq + R)

/-- Inverse trigonometric tangent `arctan A = (I / 2)(log(1 - I A) - log(1 + I A))` (Eq. 1551). -/
noncomputable def mvArctan (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  ((1 / 2 : ℝ) • volI hpq) * (log (1 - volI hpq * A) - log (1 + volI hpq * A))

/-- Inverse trigonometric cotangent `arccot A` (Eqs. 1552–1555). -/
noncomputable def mvArccot (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) : CliffordAlgebra (realCliffordForm p q) :=
  @ite _ (A = 0) (Classical.propDecidable _)
    ((Real.pi / 2) • (1 : CliffordAlgebra (realCliffordForm p q)))
    (((1 / 2 : ℝ) • volI hpq) *
      (log (1 - volI hpq * Ring.inverse A) - log (1 + volI hpq * Ring.inverse A)))

theorem mvArctanh_def
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) :
    mvArctanh log A = (1 / 2 : ℝ) • (log (1 + A) - log (1 - A)) := (rfl)
theorem mvArccoth_def (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) :
    mvArccoth hpq log A = @ite _ (A = 0) (Classical.propDecidable _) ((Real.pi / 2) • volI hpq)
      ((1 / 2 : ℝ) • (log (1 + Ring.inverse A) - log (1 - Ring.inverse A))) := (rfl)
theorem mvArccosh_def
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R_m R_p A : CliffordAlgebra (realCliffordForm p q)) :
    mvArccosh log R_m R_p A = log (A + R_m * R_p) := (rfl)
theorem mvArcsinh_def
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R A : CliffordAlgebra (realCliffordForm p q)) : mvArcsinh log R A = log (A + R) := (rfl)
theorem mvArcsin_def (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R A : CliffordAlgebra (realCliffordForm p q)) :
    mvArcsin hpq log R A = -(volI hpq) * log (A * volI hpq + R) := (rfl)
theorem mvArccos_def (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (R A : CliffordAlgebra (realCliffordForm p q)) :
    mvArccos hpq log R A = (Real.pi / 2) • (1 : CliffordAlgebra (realCliffordForm p q)) +
      volI hpq * log (A * volI hpq + R) := (rfl)
theorem mvArctan_def (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) :
    mvArctan hpq log A =
      ((1 / 2 : ℝ) • volI hpq) * (log (1 - volI hpq * A) - log (1 + volI hpq * A)) := (rfl)
theorem mvArccot_def (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (A : CliffordAlgebra (realCliffordForm p q)) :
    mvArccot hpq log A = @ite _ (A = 0) (Classical.propDecidable _)
      ((Real.pi / 2) • (1 : CliffordAlgebra (realCliffordForm p q))) (((1 / 2 : ℝ) • volI hpq) *
        (log (1 - volI hpq * Ring.inverse A) - log (1 + volI hpq * Ring.inverse A))) := (rfl)

private lemma cayley_exp_sub_ratio {L1 L2 X : CliffordAlgebra (realCliffordForm p q)}
    (h1 : NormedSpace.exp L1 = 1 + X) (h2 : NormedSpace.exp L2 = 1 - X)
    (hcomm : Commute L1 L2) :
    ((NormedSpace.exp (L1 - L2) - 1) * Ring.inverse (NormedSpace.exp (L1 - L2) + 1) = X) ∧
      ((NormedSpace.exp (L1 - L2) + 1) * Ring.inverse (NormedSpace.exp (L1 - L2) - 1) =
        Ring.inverse X) := by
  set u := NormedSpace.exp (-L2)
  have hu : (1 - X) * u = 1 := mul_exp_neg_eq_one h2
  have hexp : NormedSpace.exp (L1 - L2) = (1 + X) * u := by
    rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute hcomm.neg_right, h1]
  have hsub : (1 + X) * u - 1 = ((2 : ℝ) • X) * u := by
    calc (1 + X) * u - 1 = (1 + X) * u - (1 - X) * u := by rw [hu]
      _ = ((1 + X) - (1 - X)) * u := (sub_mul _ _ _).symm
      _ = ((2 : ℝ) • X) * u := by congr 1; module
  have hadd : (1 + X) * u + 1 = ((2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm p q))) * u := by
    calc (1 + X) * u + 1 = (1 + X) * u + (1 - X) * u := by rw [hu]
      _ = ((1 + X) + (1 - X)) * u := (add_mul _ _ _).symm
      _ = ((2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm p q))) * u := by congr 1; module
  constructor <;> rw [hexp, hsub, hadd, ringInverse_mul_unit_cancel _ _ _ (exp_isUnit (-L2)),
      ringInverse_smul (by norm_num : (2 : ℝ) ≠ 0)] <;>
    simp [smul_smul]

private lemma exp_neg_of_sq_sub_sq_eq_one {L X Y : CliffordAlgebra (realCliffordForm p q)}
    (hsq : X * X - Y * Y = 1) (hcomm : Commute X Y) (hexp : NormedSpace.exp L = X + Y) :
    NormedSpace.exp (-L) = X - Y := by
  have hinv : (X + Y) * (X - Y) = 1 := by
    calc (X + Y) * (X - Y) = (X * X - Y * Y) + (Y * X - X * Y) := by noncomm_ring
      _ = 1 := by rw [hsq, hcomm.symm.eq, sub_self, add_zero]
  calc NormedSpace.exp (-L) = NormedSpace.exp (-L) * ((X + Y) * (X - Y)) := by rw [hinv, mul_one]
    _ = (NormedSpace.exp (-L) * (X + Y)) * (X - Y) := by noncomm_ring
    _ = X - Y := by rw [exp_neg_mul_eq_one hexp, one_mul]

/-- Exact inversion law `tanh (arctanh A) = A` for commuting `log(1 ± A)`. -/
theorem gaTanh_mvArctanh
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {A : CliffordAlgebra (realCliffordForm p q)}
    (h1 : NormedSpace.exp (log (1 + A)) = 1 + A) (h2 : NormedSpace.exp (log (1 - A)) = 1 - A)
    (hcomm : Commute (log (1 + A)) (log (1 - A))) : gaTanh (mvArctanh log A) = A := by
  rw [gaTanh_eq_exp_two, show (2 : ℝ) • mvArctanh log A = log (1 + A) - log (1 - A) by
    rw [mvArctanh_def, smul_smul]; norm_num]
  exact (cayley_exp_sub_ratio h1 h2 hcomm).1

/-- Exact inversion law `coth (arccoth A) = A` when `IsUnit A`. -/
theorem gaCoth_mvArccoth (hpq : p + q = 3)
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {A : CliffordAlgebra (realCliffordForm p q)} (hA : IsUnit A)
    (h1 : NormedSpace.exp (log (1 + Ring.inverse A)) = 1 + Ring.inverse A)
    (h2 : NormedSpace.exp (log (1 - Ring.inverse A)) = 1 - Ring.inverse A)
    (hcomm : Commute (log (1 + Ring.inverse A)) (log (1 - Ring.inverse A))) :
    gaCoth (mvArccoth hpq log A) = A := by
  have hAne : A ≠ 0 := by
    rintro rfl; exact realClifford_one_ne_zero hpq (isUnit_zero_iff.mp hA).symm
  rw [show mvArccoth hpq log A = mvArctanh log (Ring.inverse A) by
      rw [mvArccoth_def, mvArctanh_def]; simp only [hAne, ↓reduceIte],
    gaCoth_eq_exp_two, show (2 : ℝ) • mvArctanh log (Ring.inverse A) =
      log (1 + Ring.inverse A) - log (1 - Ring.inverse A) by
      rw [mvArctanh_def, smul_smul]; norm_num,
    (cayley_exp_sub_ratio h1 h2 hcomm).2, ringInverse_ringInverse_of_isUnit hA]

/-- Zero branch verification `coth (arccoth 0) = 0` when `volI^2 = -1`. -/
theorem gaCoth_mvArccoth_zero (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)) :
    gaCoth (mvArccoth hpq log 0) = 0 := by
  rw [mvArccoth_def]; simp only [↓reduceIte, gaCoth_def, gaCosh_def, ← neg_smul,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one hpq hI),
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- When `A ≠ 0` is not a unit, `Ring.inverse A = 0` so `mvArccoth` reduces to `0`. -/
theorem mvArccoth_of_not_isUnit (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    {A : CliffordAlgebra (realCliffordForm p q)} (hAne : A ≠ 0) (hnA : ¬ IsUnit A) :
    mvArccoth hpq log A = 0 := by
  rw [mvArccoth_def, Ring.inverse_non_unit _ hnA]; simp [hAne]

/-- Exact inversion law `cosh (arccosh A) = A`. -/
theorem gaCosh_mvArccosh
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {R_m R_p A : CliffordAlgebra (realCliffordForm p q)}
    (hRm : R_m * R_m = A - 1) (hRp : R_p * R_p = A + 1) (hcomm : Commute R_m R_p)
    (hexp : NormedSpace.exp (log (A + R_m * R_p)) = A + R_m * R_p) :
    gaCosh (mvArccosh log R_m R_p A) = A := by
  have hA_Rm : Commute A R_m := by
    rw [show A = R_m ^ 2 + 1 by rw [pow_two, hRm]; abel]
    exact ((Commute.refl R_m).pow_left 2).add_left (Commute.one_left R_m)
  have hA_Rp : Commute A R_p := by
    rw [show A = R_p ^ 2 - 1 by rw [pow_two, hRp]; abel]
    exact ((Commute.refl R_p).pow_left 2).sub_left (Commute.one_left R_p)
  have hsq : A * A - (R_m * R_p) * (R_m * R_p) = 1 := by
    calc A * A - (R_m * R_p) * (R_m * R_p)
        = A * A - (R_m * (R_p * R_m) * R_p) := by noncomm_ring
      _ = A * A - (R_m * R_m) * (R_p * R_p) := by rw [hcomm.symm.eq]; noncomm_ring
      _ = A * A - (A - 1) * (A + 1) := by rw [hRm, hRp]
      _ = 1 := by noncomm_ring
  rw [mvArccosh_def, gaCosh_def, hexp,
    exp_neg_of_sq_sub_sq_eq_one hsq (hA_Rm.mul_right hA_Rp) hexp,
    show (A + R_m * R_p) + (A - R_m * R_p) = (2 : ℝ) • A by module, smul_smul]; norm_num

/-- Exact inversion law `sinh (arcsinh A) = A`. -/
theorem gaSinh_mvArcsinh
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {R A : CliffordAlgebra (realCliffordForm p q)}
    (hR : R * R = A ^ 2 + 1) (hcomm : Commute A R)
    (hexp : NormedSpace.exp (log (A + R)) = A + R) : gaSinh (mvArcsinh log R A) = A := by
  have hsq : R * R - A * A = 1 := by rw [hR, pow_two]; abel
  rw [mvArcsinh_def, gaSinh_def, hexp,
    exp_neg_of_sq_sub_sq_eq_one hsq hcomm.symm (hexp.trans (add_comm _ _)),
    show (A + R) - (R - A) = (2 : ℝ) • A by module, smul_smul]; norm_num

private lemma sin_cos_exp_neg {hpq : p + q = 3}
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {L R A : CliffordAlgebra (realCliffordForm p q)}
    (hR : R * R = 1 - A ^ 2) (hcomm : Commute A R)
    (hexp : NormedSpace.exp L = A * volI hpq + R) : NormedSpace.exp (-L) = R - A * volI hpq := by
  have hsq : R * R - (A * volI hpq) * (A * volI hpq) = 1 := by
    calc R * R - (A * volI hpq) * (A * volI hpq)
        = (1 - A ^ 2) - (A * (volI hpq * A) * volI hpq) := by rw [hR]; noncomm_ring
      _ = (1 - A ^ 2) - ((A * A) * (volI hpq * volI hpq)) := by
          rw [(commute_volI hpq A).eq]; noncomm_ring
      _ = 1 := by rw [volI_sq_neg_one hpq hI, mul_neg_one, pow_two]; abel
  exact exp_neg_of_sq_sub_sq_eq_one hsq (hcomm.symm.mul_right (commute_volI hpq R).symm)
    (hexp.trans (add_comm _ _))

/-- Exact inversion law `sin (arcsin A) = A` when `volI^2 = -1`. -/
theorem gaSin_mvArcsin (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {R A : CliffordAlgebra (realCliffordForm p q)}
    (hR : R * R = 1 - A ^ 2) (hcomm : Commute A R)
    (hexp : NormedSpace.exp (log (A * volI hpq + R)) = A * volI hpq + R) :
    gaSin hpq (mvArcsin hpq log R A) = A := by
  have hIL : volI hpq * (-(volI hpq) * log (A * volI hpq + R)) = log (A * volI hpq + R) := by
    rw [← mul_assoc, mul_neg, volI_sq_neg_one hpq hI, neg_neg, one_mul]
  rw [gaSin_def, mvArcsin_def, hIL, hexp, sin_cos_exp_neg hI hR hcomm hexp,
    volI_ringInverse hpq hI,
    show (A * volI hpq + R) - (R - A * volI hpq) = (2 : ℝ) • (A * volI hpq) by module,
    mul_smul_comm, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, neg_mul,
    ← mul_assoc, (commute_volI hpq A).eq, mul_assoc, volI_sq_neg_one hpq hI, mul_neg_one, neg_neg]

/-- Exact inversion law `cos (arccos A) = A` when `volI^2 = -1`. -/
theorem gaCos_mvArccos (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {R A : CliffordAlgebra (realCliffordForm p q)}
    (hR : R * R = 1 - A ^ 2) (hcomm : Commute A R)
    (hexp : NormedSpace.exp (log (A * volI hpq + R)) = A * volI hpq + R) :
    gaCos hpq (mvArccos hpq log R A) = A := by
  set L := log (A * volI hpq + R)
  have hIL : volI hpq * mvArccos hpq log R A = (Real.pi / 2) • volI hpq - L := by
    rw [mvArccos_def, mul_add, mul_smul_comm, mul_one, ← mul_assoc, volI_sq_neg_one hpq hI,
      neg_one_mul, ← sub_eq_add_neg]
  have hp : NormedSpace.exp ((Real.pi / 2) • volI hpq) = volI hpq := by
    rw [exp_smul_of_sq_eq_neg_one (volI_sq_neg_one hpq hI)]; simp
  have hnp : NormedSpace.exp (-((Real.pi / 2) • volI hpq)) = -(volI hpq) := by
    rw [← neg_smul, exp_smul_of_sq_eq_neg_one (volI_sq_neg_one hpq hI)]; simp [neg_smul]
  have he1 : NormedSpace.exp (volI hpq * mvArccos hpq log R A) = volI hpq * R + A := by
    rw [hIL, sub_eq_add_neg,
      NormedSpace.exp_add_of_commute (((commute_volI hpq L).smul_left _).neg_right),
      hp, sin_cos_exp_neg hI hR hcomm hexp, mul_sub, ← mul_assoc, (commute_volI hpq A).eq,
      mul_assoc, volI_sq_neg_one hpq hI, mul_neg_one]; abel
  have he2 : NormedSpace.exp (-(volI hpq * mvArccos hpq log R A)) = A - volI hpq * R := by
    rw [hIL, show -((Real.pi / 2) • volI hpq - L) = -((Real.pi / 2) • volI hpq) + L by abel,
      NormedSpace.exp_add_of_commute (((commute_volI hpq L).smul_left _).neg_left),
      hnp, hexp, neg_mul, mul_add, ← mul_assoc, (commute_volI hpq A).eq, mul_assoc,
      volI_sq_neg_one hpq hI, mul_neg_one]; abel
  rw [gaCos_def, he1, he2, show (volI hpq * R + A) + (A - volI hpq * R) = (2 : ℝ) • A by module,
    smul_smul]; norm_num

private lemma mul_two_volI_mvArctan (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    (X : CliffordAlgebra (realCliffordForm p q)) :
    (2 : ℝ) • (volI hpq * mvArctan hpq log X) =
      log (1 + volI hpq * X) - log (1 - volI hpq * X) := by
  calc (2 : ℝ) • (volI hpq * mvArctan hpq log X)
      = ((2 * (1 / 2 : ℝ)) • (volI hpq * volI hpq)) *
          (log (1 - volI hpq * X) - log (1 + volI hpq * X)) := by
        rw [mvArctan_def]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    _ = -(log (1 - volI hpq * X) - log (1 + volI hpq * X)) := by
        rw [volI_sq_neg_one hpq hI]; norm_num
    _ = log (1 + volI hpq * X) - log (1 - volI hpq * X) := neg_sub _ _

/-- Exact inversion law `tan (arctan A) = A` when `volI^2 = -1` and logs commute. -/
theorem gaTan_mvArctan (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {A : CliffordAlgebra (realCliffordForm p q)}
    (h1 : NormedSpace.exp (log (1 - volI hpq * A)) = 1 - volI hpq * A)
    (h2 : NormedSpace.exp (log (1 + volI hpq * A)) = 1 + volI hpq * A)
    (hcomm : Commute (log (1 - volI hpq * A)) (log (1 + volI hpq * A))) :
    gaTan hpq (mvArctan hpq log A) = A := by
  rw [gaTan_eq_exp_two hpq hI, mul_two_volI_mvArctan hpq hI, mul_assoc,
    (cayley_exp_sub_ratio h2 h1 hcomm.symm).1, neg_mul, ← mul_assoc, volI_sq_neg_one hpq hI,
    neg_mul, neg_neg, one_mul]

/-- Exact inversion law `cot (arccot A) = A` when `volI^2 = -1` and `IsUnit A`. -/
theorem gaCot_mvArccot (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    {log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)}
    {A : CliffordAlgebra (realCliffordForm p q)} (hA : IsUnit A)
    (h1 : NormedSpace.exp (log (1 - volI hpq * Ring.inverse A)) = 1 - volI hpq * Ring.inverse A)
    (h2 : NormedSpace.exp (log (1 + volI hpq * Ring.inverse A)) = 1 + volI hpq * Ring.inverse A)
    (hcomm : Commute (log (1 - volI hpq * Ring.inverse A))
      (log (1 + volI hpq * Ring.inverse A))) :
    gaCot hpq (mvArccot hpq log A) = A := by
  have hAne : A ≠ 0 := by
    rintro rfl; exact realClifford_one_ne_zero hpq (isUnit_zero_iff.mp hA).symm
  have hm : mvArccot hpq log A = mvArctan hpq log (Ring.inverse A) := by
    rw [mvArccot_def, mvArctan_def]; simp only [hAne, ↓reduceIte]
  have hinv_IA : Ring.inverse (volI hpq * Ring.inverse A) = A * -(volI hpq) := by
    rw [Ring.inverse_mul (Or.inl (volI_isUnit hpq hI)),
      ringInverse_ringInverse_of_isUnit hA, volI_ringInverse hpq hI]
  rw [hm, gaCot_eq_exp_two hpq hI, mul_two_volI_mvArctan hpq hI, mul_assoc,
    (cayley_exp_sub_ratio h2 h1 hcomm.symm).2, hinv_IA, ← mul_assoc, (commute_volI hpq A).eq,
    mul_assoc, mul_neg, volI_sq_neg_one hpq hI, neg_neg, mul_one]

/-- Zero branch verification `cot (arccot 0) = 0` when `volI^2 = -1`. -/
theorem gaCot_mvArccot_zero (hpq : p + q = 3)
    (hI : sigWeight p q hpq 0 * sigWeight p q hpq 1 * sigWeight p q hpq 2 = 1)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q)) :
    gaCot hpq (mvArccot hpq log 0) = 0 := by
  rw [mvArccot_def]
  simp only [↓reduceIte, gaCot_def, gaCos_def, mul_smul_comm, mul_one, ← neg_smul,
    exp_smul_of_sq_eq_neg_one (volI_sq_neg_one hpq hI),
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

/-- When `A ≠ 0` is not a unit, `Ring.inverse A = 0` so `mvArccot` reduces to `0`. -/
theorem mvArccot_of_not_isUnit (hpq : p + q = 3)
    (log : CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
    {A : CliffordAlgebra (realCliffordForm p q)} (hAne : A ≠ 0) (hnA : ¬ IsUnit A) :
    mvArccot hpq log A = 0 := by
  rw [mvArccot_def, Ring.inverse_non_unit _ hnA]; simp [hAne]

end InverseFunctions

/-! ### Footnote 6: Non-Equality `log (√B) ≠ (1 / 2) log B` -/

section Footnote6

/-- **Footnote 6** (`logarithm3D.tex:1566-1568`), `Cl(0, 3)` full-log witness (`B = 1`,
`R = -1`). -/
theorem footnote6_cl03_full :
    let u := e1 (p := 0) (q := 3) rfl
    let B : CliffordAlgebra (realCliffordForm 0 3) := 1
    let R : CliffordAlgebra (realCliffordForm 0 3) := -1
    R ^ 2 = B ∧ NormedSpace.exp (log03Full R 0 0 0 0 u u u u) = R ∧
      NormedSpace.exp (log03Full B 0 0 0 0 u u u u) = B ∧
      log03Full R 0 0 0 0 u u u u ≠ (1 / 2 : ℝ) • log03Full B 0 0 0 0 u u u u := by
  intro u B R
  have hu : u * u = -1 := by
    dsimp [u]; rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  have ha0 : ∀ s : ℝ, aPlus03 (ofCoeffs (p := 0) (q := 3) rfl s 0 0 0 0 0 0 0) = 0 ∧
      aMinus03 (ofCoeffs (p := 0) (q := 3) rfl s 0 0 0 0 0 0 0) = 0 := fun s ↦ by
    rw [aPlus03_def, aMinus03_def, aPlusSq03_eq, aMinusSq03_eq, coeff1_ofCoeffs, coeff2_ofCoeffs,
      coeff3_ofCoeffs, coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs]; simp
  have hB1 : B = ofCoeffs rfl 1 0 0 0 0 0 0 0 := by simp [B, ofCoeffs_def]
  have hR1 : R = ofCoeffs rfl (-1) 0 0 0 0 0 0 0 := by
    simp [R, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hdet : ∀ s : ℝ, s ≠ 0 →
      detCoeff (p := 0) (q := 3) rfl (ofCoeffs (p := 0) (q := 3) rfl s 0 0 0 0 0 0 0) ≠ 0 := by
    intro s hs; rw [cl03_detCoeff_eq_factorized, (ha0 s).1, (ha0 s).2,
      coeff0_ofCoeffs, coeff123_ofCoeffs]; simp [hs]
  have hvbv : ∀ s : ℝ, vbvPart (p := 0) (q := 3) rfl
      (ofCoeffs (p := 0) (q := 3) rfl s 0 0 0 0 0 0 0) = 0 := fun s ↦ by
    rw [vbvPart_ofCoeffs]; simp
  have hlogB : log03Full B 0 0 0 0 u u u u = 0 := by
    rw [log03Full_def, log03Reg_def, log03Reg_A0Plus_def, log03Reg_A0Minus_def,
      log03Full_A12Plus_def, log03Full_A12Minus_def, hB1, (ha0 1).1, (ha0 1).2,
      coeff0_ofCoeffs, coeff123_ofCoeffs, hvbv]; simp
  have hlogR : log03Full R 0 0 0 0 u u u u = Real.pi • u := by
    rw [log03Full_def, log03Reg_def, log03Reg_A0Plus_def, log03Reg_A0Minus_def,
      log03Full_A12Plus_def, log03Full_A12Minus_def, hR1, (ha0 (-1)).1, (ha0 (-1)).2,
      coeff0_ofCoeffs, coeff123_ofCoeffs, hvbv]
    simp [Real.log_one]; norm_num; module
  refine ⟨by simp [R, B], theoremCl03_full R (hR1 ▸ hdet (-1) (by norm_num)) 0 0 0 0 hu hu hu hu,
    theoremCl03_full B (hB1 ▸ hdet 1 one_ne_zero) 0 0 0 0 hu hu hu hu, ?_⟩
  rw [hlogR, hlogB, smul_zero]; intro h
  have hc := congrArg (coeff1 (p := 0) (q := 3) rfl) h
  have hu1 : Real.pi • u = ofCoeffs rfl 0 Real.pi 0 0 0 0 0 0 := by simp [u, ofCoeffs_def]
  have hz : (0 : CliffordAlgebra (realCliffordForm 0 3)) = ofCoeffs rfl 0 0 0 0 0 0 0 0 := by
    simp [ofCoeffs_def]
  rw [hu1, hz, coeff1_ofCoeffs, coeff1_ofCoeffs] at hc; exact Real.pi_ne_zero hc

/-- **Footnote 6** (`logarithm3D.tex:1566-1568`), `Cl(3, 0)` full-log witness (`B = 1`,
`R = -1`). -/
theorem footnote6_cl30_full :
    let u := e23 (p := 3) (q := 0) rfl
    let B : CliffordAlgebra (realCliffordForm 3 0) := 1
    let R : CliffordAlgebra (realCliffordForm 3 0) := -1
    R ^ 2 = B ∧ NormedSpace.exp (log30Full rfl R u 0 0) = R ∧
      NormedSpace.exp (log30Full rfl B u 0 0) = B ∧
      log30Full rfl R u 0 0 ≠ (1 / 2 : ℝ) • log30Full rfl B u 0 0 := by
  intro u B R
  have ha0 : ∀ s : ℝ, aPlus30 rfl (ofCoeffs (p := 3) (q := 0) rfl s 0 0 0 0 0 0 0) = 0 ∧
      aMinus30 rfl (ofCoeffs (p := 3) (q := 0) rfl s 0 0 0 0 0 0 0) = 0 := fun s ↦ by
    have hd : dotPart rfl (ofCoeffs (p := 3) (q := 0) rfl s 0 0 0 0 0 0 0) = 0 := by
      rw [dotPart_eq, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
        coeff13_ofCoeffs, coeff23_ofCoeffs]; norm_num
    have hw : wedgeScalar rfl (ofCoeffs (p := 3) (q := 0) rfl s 0 0 0 0 0 0 0) = 0 := by
      rw [wedgeScalar_def, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs, coeff12_ofCoeffs,
        coeff13_ofCoeffs, coeff23_ofCoeffs]; norm_num
    simp [aPlus30_def, aMinus30_def, hd, hw]
  have hB1 : B = ofCoeffs rfl 1 0 0 0 0 0 0 0 := by simp [B, ofCoeffs_def]
  have hR1 : R = ofCoeffs rfl (-1) 0 0 0 0 0 0 0 := by
    simp [R, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hvbv : ∀ s : ℝ, vbvPart rfl (ofCoeffs (p := 3) (q := 0) rfl s 0 0 0 0 0 0 0) = 0 :=
    fun s ↦ by rw [vbvPart_ofCoeffs]; simp
  have h01 : Real.arctan2 0 1 = 0 := by simp [Real.arctan2_of_pos zero_lt_one]
  have hpi : Real.arctan2 0 (-1) = Real.pi := Real.arctan2_eq_pi_iff.mpr ⟨by norm_num, rfl⟩
  have hlogB : log30Full rfl B u 0 0 = 0 := by
    rw [log30Full_def, log30FullS_def, log30FullLog_def, log30FullArctan_def, log30FullI_def,
      hB1, (ha0 1).1, (ha0 1).2, coeff0_ofCoeffs, coeff123_ofCoeffs, hvbv]
    simp [h01]
  have hlogR : log30Full rfl R u 0 0 = Real.pi • volI (p := 3) (q := 0) rfl := by
    rw [log30Full_def, log30FullS_def, log30FullLog_def, log30FullArctan_def, log30FullI_def,
      hR1, (ha0 (-1)).1, (ha0 (-1)).2, coeff0_ofCoeffs, coeff123_ofCoeffs, hvbv]
    simp [hpi]
  refine ⟨by simp [R, B], ?_, by rw [hlogB, NormedSpace.exp_zero], ?_⟩
  · rw [hlogR, exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30), Real.cos_pi, Real.sin_pi]
    simp [R]
  · rw [hlogR, hlogB, smul_zero]; intro h
    have hc := congrArg (coeff123 (p := 3) (q := 0) rfl) h
    have hI1 : Real.pi • volI (p := 3) (q := 0) rfl = ofCoeffs rfl 0 0 0 0 0 0 0 Real.pi := by
      simp [ofCoeffs_def]
    have hz : (0 : CliffordAlgebra (realCliffordForm 3 0)) = ofCoeffs rfl 0 0 0 0 0 0 0 0 := by
      simp [ofCoeffs_def]
    rw [hI1, hz, coeff123_ofCoeffs, coeff123_ofCoeffs] at hc; exact Real.pi_ne_zero hc

/-- **Footnote 6** (`logarithm3D.tex:1566-1568`), generic `Cl(0, 3)` witness (`a₊ ≠ 0, a₋ ≠ 0`). -/
theorem footnote6_cl03_generic :
    let B : CliffordAlgebra (realCliffordForm 0 3) := e1 rfl
    let R : CliffordAlgebra (realCliffordForm 0 3) := -(1 / Real.sqrt 2) • (1 + e1 rfl)
    R ^ 2 = B ∧ (aPlus03 R ≠ 0 ∧ aMinus03 R ≠ 0) ∧ (aPlus03 B ≠ 0 ∧ aMinus03 B ≠ 0) ∧
      NormedSpace.exp (log03Generic R 0 0) = R ∧ NormedSpace.exp (log03Generic B 0 0) = B ∧
      coeff1 (p := 0) (q := 3) rfl (log03Generic R 0 0) < 0 ∧
      0 < coeff1 (p := 0) (q := 3) rfl ((1 / 2 : ℝ) • log03Generic B 0 0) ∧
      log03Generic R 0 0 ≠ (1 / 2 : ℝ) • log03Generic B 0 0 := by
  intro B R
  have he1sq : e1 (p := 0) (q := 3) rfl * e1 rfl = -1 := by
    rw [e1_sq, sigWeight_of_le rfl (by decide), map_neg, map_one]
  have hsq : R ^ 2 = B := by
    rw [pow_two]; dsimp [R, B]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg,
      show (1 + e1 (p := 0) (q := 3) rfl) * (1 + e1 rfl) = (2 : ℝ) • e1 rfl by
        calc (1 + e1 rfl) * (1 + e1 rfl) = 1 + e1 rfl + e1 rfl + e1 rfl * e1 rfl := by noncomm_ring
          _ = (2 : ℝ) • e1 rfl := by rw [he1sq, two_smul]; abel,
      smul_smul, show (1 / Real.sqrt 2 * (1 / Real.sqrt 2) * 2 : ℝ) = 1 by
        rw [show (1 / Real.sqrt 2 * (1 / Real.sqrt 2) * 2 : ℝ) = 2 / Real.sqrt 2 ^ 2 by ring,
          Real.sq_sqrt (by norm_num), div_self (by norm_num)], one_smul]
  have hBc : B = ofCoeffs rfl 0 1 0 0 0 0 0 0 := by simp [B, ofCoeffs_def]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hRc : R = ofCoeffs rfl (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)) 0 0 0 0 0 0 := by
    simp [R, ofCoeffs_def, Algebra.algebraMap_eq_smul_one, smul_add]
  have haPB : aPlus03 B = 1 := by
    rw [aPlus03_def, aPlusSq03_eq, hBc, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs]; norm_num
  have haMB : aMinus03 B = 1 := by
    rw [aMinus03_def, aMinusSq03_eq, hBc, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs]; norm_num
  have haPR : aPlus03 R = (Real.sqrt 2)⁻¹ := by
    rw [aPlus03_def, aPlusSq03_eq, hRc, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs]; norm_num [one_div]
  have haMR : aMinus03 R = (Real.sqrt 2)⁻¹ := by
    rw [aMinus03_def, aMinusSq03_eq, hRc, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs]; norm_num [one_div]
  have h1I : (1 + volI (p := 0) (q := 3) rfl) * e1 rfl +
      (1 - volI (p := 0) (q := 3) rfl) * e1 rfl = (2 : ℝ) • e1 rfl := by
    rw [add_mul, sub_mul, one_mul, two_smul]; abel
  have hlogB : log03Generic B 0 0 = (Real.pi / 2) • e1 rfl := by
    rw [log03Generic_def, log03_A0Plus_def, log03_A0Minus_def, log03_A12Plus_def,
      log03_A12Minus_def, haPB, haMB, hBc, coeff0_ofCoeffs, coeff123_ofCoeffs, vbvPart_ofCoeffs]
    simp only [zero_add, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, one_pow, Real.log_one, map_zero, mul_zero, zero_mul, one_smul,
      zero_smul, div_one, Int.cast_zero, arctan2_of_zero_of_pos zero_lt_one,
      ← smul_add, h1I, smul_smul]; ring_nf
  have hlogR : log03Generic R 0 0 = (-(3 * Real.pi / 4)) • e1 rfl := by
    have hnorm : (-(1 / Real.sqrt 2) : ℝ) ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
      rw [neg_sq, one_div, ← two_mul, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have harc : Real.arctan2 (Real.sqrt 2)⁻¹ (-(1 / Real.sqrt 2)) = 3 * Real.pi / 4 := by
      rw [arctan2_of_neg_of_nonneg (neg_lt_zero.mpr (by positivity)) (by positivity), one_div,
        div_neg, div_self (by positivity), Real.arctan_neg, Real.arctan_one]; ring
    have hdiv : (3 * Real.pi / 4) / (Real.sqrt 2)⁻¹ * -(1 / Real.sqrt 2) =
        -(3 * Real.pi / 4) := by field_simp [hs2]
    rw [log03Generic_def, log03_A0Plus_def, log03_A0Minus_def, log03_A12Plus_def,
      log03_A12Minus_def, haPR, haMR, hRc, coeff0_ofCoeffs, coeff123_ofCoeffs, vbvPart_ofCoeffs]
    simp only [zero_add, add_zero, sub_zero, hnorm, Real.log_one, map_zero, mul_zero, zero_mul,
      harc, zero_smul, Int.cast_zero, mul_smul_comm, smul_smul, ← smul_add, h1I, hdiv]; ring_nf
  have hcR : coeff1 (p := 0) (q := 3) rfl (log03Generic R 0 0) = -(3 * Real.pi / 4) := by
    rw [hlogR, show (-(3 * Real.pi / 4)) • e1 (p := 0) (q := 3) rfl =
      ofCoeffs rfl 0 (-(3 * Real.pi / 4)) 0 0 0 0 0 0 by simp [ofCoeffs_def], coeff1_ofCoeffs]
  have hcB : coeff1 (p := 0) (q := 3) rfl ((1 / 2 : ℝ) • log03Generic B 0 0) = Real.pi / 4 := by
    rw [hlogB, smul_smul, show (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 by ring,
      show (Real.pi / 4) • e1 (p := 0) (q := 3) rfl =
        ofCoeffs rfl 0 (Real.pi / 4) 0 0 0 0 0 0 by simp [ofCoeffs_def], coeff1_ofCoeffs]
  refine ⟨hsq, ⟨by rw [haPR]; positivity, by rw [haMR]; positivity⟩,
    ⟨by rw [haPB]; norm_num, by rw [haMB]; norm_num⟩,
    theoremCl03_generic R (by rw [haPR]; positivity) (by rw [haMR]; positivity) 0 0,
    theoremCl03_generic B (by rw [haPB]; norm_num) (by rw [haMB]; norm_num) 0 0,
    by rw [hcR]; linarith [Real.pi_pos], by rw [hcB]; linarith [Real.pi_pos], ?_⟩
  intro h; have hc := congrArg (coeff1 (p := 0) (q := 3) rfl) h
  rw [hcR, hcB] at hc; linarith [Real.pi_pos]

end Footnote6

end Papers.arxiv_2305_09469

end
