module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PaperLib.Combinatorics.BooleanFunction.SymmetricCorrelation
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Elementary Symmetric Polynomials, and Derivatives (`arXiv:2311.09370`, §§1, 3)

This module formalizes the core definitions and foundational derivative/symmetry results of
Ivanov, Pavlovic, and Viola, *"On correlation bounds against polynomials"* (`arXiv:2311.09370`):

* Section 1.2: Boolean hypercube setup (`BoolPoly`, `card_bitString`),
  complex modular functions `Mod_φ`, correlations `C_φ(p)` and `E_φ(p)`, Boolean modular functions
  `BMod_m`, and Boolean correlations `B_m(p)`.
* Section 1.3–1.4 & Section 2: Conjecture 2, Conjecture 8, elementary symmetric polynomials
  `e^1, e^2, e^3`, Example 4, Claim 19, and `v_φ`.
* Section 3: directional derivatives `p_y`, directional contributions
  `c_y(p)`, the squaring identity `C_φ(p)^2 = 𝔼_y c_y(p)`, and
  angle symmetries.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Boolean polynomials over `𝔽₂` and sign characters -/

/-- An `n`-variate Boolean function valued in `𝔽₂ = ZMod 2`, serving as the carrier for polynomials
modulo `2` on `{0, 1}^n` (`corr_may17.tex:211, 377`). -/
abbrev BoolPoly (n : ℕ) : Type :=
  Cslib.BitString n → ZMod 2

/-- `IsDegreeLE n d p` states that `p : {0, 1}^n → 𝔽₂` is computed by a polynomial over `𝔽₂` of
total degree at most `d` (`Cslib.BitString.lowDegree (ZMod 2) (Fin n) d`). -/
abbrev IsDegreeLE (n d : ℕ) (p : BoolPoly n) : Prop :=
  p ∈ lowDegree (ZMod 2) (Fin n) d

/-- Membership characterization for `IsDegreeLE`. -/
theorem isDegreeLE_iff {n d : ℕ} {p : BoolPoly n} :
    IsDegreeLE n d p ↔ p ∈ lowDegree (ZMod 2) (Fin n) d := by
  rfl

/-- Linear (affine degree `≤ 1`) polynomials over `𝔽₂` on `n` bits. -/
abbrev IsLinearPoly (n : ℕ) (p : BoolPoly n) : Prop :=
  IsDegreeLE n 1 p

/-- Quadratic (degree `≤ 2`) polynomials over `𝔽₂` on `n` bits. -/
abbrev IsQuadraticPoly (n : ℕ) (p : BoolPoly n) : Prop :=
  IsDegreeLE n 2 p

/-- Cubic (degree `≤ 3`) polynomials over `𝔽₂` on `n` bits. -/
abbrev IsCubicPoly (n : ℕ) (p : BoolPoly n) : Prop :=
  IsDegreeLE n 3 p

/-- Symmetric Boolean functions `p : {0, 1}^n → 𝔽₂` whose value depends only on Hamming weight. -/
abbrev IsSymmetricPoly (n : ℕ) (p : BoolPoly n) : Prop :=
  IsWeightSymmetric p

/-- Constant Boolean polynomial `x ↦ c` (`c ∈ ZMod 2`). -/
@[expose]
def constPoly (n : ℕ) (c : ZMod 2) : BoolPoly n :=
  fun _ ↦ c

@[simp]
theorem constPoly_apply (n : ℕ) (c : ZMod 2) (x : Cslib.BitString n) :
    constPoly n c x = c := by
  rfl

@[simp]
theorem constPoly_zero (n : ℕ) : constPoly n 0 = 0 := by
  rfl

/-- Every constant polynomial has degree `≤ d`. -/
theorem isDegreeLE_constPoly (n d : ℕ) (c : ZMod 2) :
    IsDegreeLE n d (constPoly n c) :=
  const_mem_lowDegree d c

/-- Every constant polynomial is symmetric. -/
theorem isSymmetricPoly_constPoly (n : ℕ) (c : ZMod 2) :
    IsSymmetricPoly n (constPoly n c) :=
  isWeightSymmetric_const c

/-- Real `±1` encoding `e(p)(x) = (-1)^{p(x)}` (`corr_may17.tex:712`). -/
def polySign {n : ℕ} (p : BoolPoly n) (x : Cslib.BitString n) : ℝ :=
  (-1 : ℝ) ^ (p x).val

/-- Evaluation formula `polySign p x = (-1) ^ (p x).val`. -/
theorem polySign_apply {n : ℕ} (p : BoolPoly n) (x : Cslib.BitString n) :
    polySign p x = (-1 : ℝ) ^ (p x).val := by
  rfl

@[simp]
theorem polySign_zero {n : ℕ} (x : Cslib.BitString n) :
    polySign (0 : BoolPoly n) x = 1 := by
  simp [polySign]

/-- Complex `±1` encoding `(-1)^{p(x)}` (`corr_may17.tex:214`). -/
def polySignC {n : ℕ} (p : BoolPoly n) (x : Cslib.BitString n) : ℂ :=
  (-1 : ℂ) ^ (p x).val

/-- Evaluation formula `polySignC p x = (-1) ^ (p x).val`. -/
theorem polySignC_apply {n : ℕ} (p : BoolPoly n) (x : Cslib.BitString n) :
    polySignC p x = (-1 : ℂ) ^ (p x).val := by
  rfl

theorem polySignC_zero {n : ℕ} (x : Cslib.BitString n) :
    polySignC (0 : BoolPoly n) x = 1 := by
  simp [polySignC]

/-- `(1 : ZMod 2).val = 1`. -/
@[simp]
theorem zmod2_val_one : (1 : ZMod 2).val = 1 := by
  decide

/-- Multiplicativity of `(-1) ^ z.val` across addition in `ZMod 2`. -/
@[simp]
theorem zmod2_neg_one_pow_add {R : Type*} [Ring R] (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1 : R) ^ a.val * (-1 : R) ^ b.val := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 by decide]

/-- In `ZMod 2`, `(-1) ^ z.val * (-1) ^ z.val = 1`. -/
@[simp]
theorem zmod2_neg_one_pow_mul_self {R : Type*} [Ring R] (a : ZMod 2) :
    (-1 : R) ^ a.val * (-1 : R) ^ a.val = 1 := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;>
    simp

/-- `bitVal (ZMod 2)` is additive with respect to Boolean ring addition (`xor`) on `Bool`. -/
theorem bitVal_zmod2_add (a b : Bool) :
    bitVal (ZMod 2) (a + b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
  cases a <;> cases b <;> decide

/-- `bitVal (ZMod 2)` is multiplicative with respect to Boolean conjunction (`*`) on `Bool`. -/
theorem bitVal_zmod2_mul (a b : Bool) :
    bitVal (ZMod 2) (a * b) = bitVal (ZMod 2) a * bitVal (ZMod 2) b := by
  cases a <;> cases b <;> decide

/-- The zero element `(0 : Bool)` (inherited pointwise by `Cslib.BitString n`) is `false`. -/
@[simp]
theorem bool_zero_eq_false : (0 : Bool) = false := by
  rfl

/-- Cardinality `Fintype.card (Cslib.BitString n) = 2 ^ n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (Cslib.BitString n) = 2 ^ n := by
  simp [Cslib.BitString]

@[simp]
theorem polySign_add {n : ℕ} (p q : BoolPoly n) (x : Cslib.BitString n) :
    polySign (p + q) x = polySign p x * polySign q x :=
  zmod2_neg_one_pow_add (p x) (q x)

theorem polySignC_add {n : ℕ} (p q : BoolPoly n) (x : Cslib.BitString n) :
    polySignC (p + q) x = polySignC p x * polySignC q x :=
  zmod2_neg_one_pow_add (p x) (q x)

@[simp]
theorem abs_polySign {n : ℕ} (p : BoolPoly n) (x : Cslib.BitString n) :
    |polySign p x| = 1 := by
  unfold polySign
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (p x) with h | h <;> simp [h]

theorem norm_polySignC {n : ℕ} (p : BoolPoly n) (x : Cslib.BitString n) :
    ‖polySignC p x‖ = 1 := by
  unfold polySignC
  rw [norm_pow, norm_neg, norm_one, one_pow]

@[simp]
theorem polySignC_eq_ofReal {n : ℕ} (p : BoolPoly n) (x : Cslib.BitString n) :
    polySignC p x = (polySign p x : ℂ) := by
  unfold polySignC polySign
  push_cast
  rfl

/-! ### Definition 1: `Mod_φ`, `C_φ`, `BMod_m`, `B_m`, and `E_φ` -/

/-- Complex modular function `Mod_φ(x) := exp(φ i ∑_j x_j)` (`corr_may17.tex:206-210`). -/
noncomputable abbrev modFunc (n : ℕ) (φ : ℝ) (x : Cslib.BitString n) : ℂ :=
  modPhase φ x

/-- Signed complex correlation expectation `E_φ(p) := 𝔼_x (-1)^{p(x)} Mod_φ(x)`
(`corr_may17.tex:1671-1674`). -/
noncomputable abbrev modExp (n : ℕ) (φ : ℝ) (p : BoolPoly n) : ℂ :=
  modExpSum φ p

/-- Complex modular correlation `C_φ(p) := |𝔼_x (-1)^{p(x)} Mod_φ(x)|`
(`corr_may17.tex:211-215`). -/
noncomputable abbrev modCorr (n : ℕ) (φ : ℝ) (p : BoolPoly n) : ℝ :=
  modCorrelation φ p

/-- `|E_φ(p)| = C_φ(p)` (`corr_may17.tex:1673`). -/
@[simp]
theorem norm_modExp_eq_modCorr (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    ‖modExp n φ p‖ = modCorr n φ p :=
  (modCorrelation_eq_norm φ p).symm

/-- Expectation formula for `modExp`. -/
theorem modExp_eq_expect (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modExp n φ p = 𝔼 x : Cslib.BitString n, ((-1 : ℂ) ^ (p x).val) * modPhase φ x :=
  modExpSum_eq_expect φ p

/-- Norm characterization `modCorr n φ p = ‖modExp n φ p‖`. -/
theorem modCorr_eq_norm (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modCorr n φ p = ‖modExp n φ p‖ :=
  modCorrelation_eq_norm φ p

/-- Boolean `Mod m` function `BMod_m(x)` equal to `0` if `weight x ≡ 0 (mod m)` and `1` otherwise
(`corr_may17.tex:216-224`). -/
def bmodFunc (n m : ℕ) (x : Cslib.BitString n) : ZMod 2 :=
  if weight x % m = 0 then 0 else 1

/-- Pointwise evaluation formula for `bmodFunc`. -/
theorem bmodFunc_apply (n m : ℕ) (x : Cslib.BitString n) :
    bmodFunc n m x = if weight x % m = 0 then 0 else 1 := by
  rfl

/-- Boolean correlation `B_m(p) := |𝔼_{BMod_m=0} (-1)^{p(x)} - 𝔼_{BMod_m=1} (-1)^{p(x)}|`
(`corr_may17.tex:225-230`). -/
noncomputable def bmodCorr (n m : ℕ) (p : BoolPoly n) : ℝ :=
  |(𝔼 x ∈ (univ : Finset (Cslib.BitString n)).filter (fun x ↦ bmodFunc n m x = 0), polySign p x) -
    (𝔼 x ∈ (univ : Finset (Cslib.BitString n)).filter (fun x ↦ bmodFunc n m x = 1), polySign p x)|

/-- Conditional-expectation formula for `bmodCorr`. -/
theorem bmodCorr_eq_abs (n m : ℕ) (p : BoolPoly n) :
    bmodCorr n m p =
      |(𝔼 x ∈ (univ : Finset (Cslib.BitString n)).filter (fun x ↦ bmodFunc n m x = 0),
          polySign p x) -
        (𝔼 x ∈ (univ : Finset (Cslib.BitString n)).filter (fun x ↦ bmodFunc n m x = 1),
          polySign p x)| := by
  rfl

/-- Shifting `p` by a constant `c ∈ ZMod 2` multiplies `E_φ(p)` by `(-1)^c`. -/
theorem modExp_add_constPoly (n : ℕ) (φ : ℝ) (p : BoolPoly n) (c : ZMod 2) :
    modExp n φ (p + constPoly n c) = ((-1 : ℂ) ^ c.val) * modExp n φ p := by
  rw [modExp_eq_expect, modExp_eq_expect]
  have hterm : ∀ x : Cslib.BitString n,
      ((-1 : ℂ) ^ ((p + constPoly n c) x).val) * modPhase φ x =
        ((-1 : ℂ) ^ c.val) * (((-1 : ℂ) ^ (p x).val) * modPhase φ x) := by
    intro x
    change ((-1 : ℂ) ^ (p x + c).val) * modPhase φ x = _
    rw [zmod2_neg_one_pow_add]
    ring
  simp_rw [hterm, ← mul_expect]

/-- Shifting `p` by a constant `c ∈ ZMod 2` leaves `C_φ(p)` invariant. -/
@[simp]
theorem modCorr_add_constPoly (n : ℕ) (φ : ℝ) (p : BoolPoly n) (c : ZMod 2) :
    modCorr n φ (p + constPoly n c) = modCorr n φ p := by
  rw [← norm_modExp_eq_modCorr, modExp_add_constPoly, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_modExp_eq_modCorr]

/-- Shifting `p` by a constant `c ∈ ZMod 2` leaves `B_m(p)` invariant. -/
@[simp]
theorem bmodCorr_add_constPoly (n m : ℕ) (p : BoolPoly n) (c : ZMod 2) :
    bmodCorr n m (p + constPoly n c) = bmodCorr n m p := by
  unfold bmodCorr
  have hsign : ∀ x : Cslib.BitString n,
      polySign (p + constPoly n c) x = ((-1 : ℝ) ^ c.val) * polySign p x := by
    intro x
    rw [polySign_add]
    simp only [polySign, constPoly_apply, mul_comm]
  simp_rw [hsign, ← mul_expect, ← mul_sub, abs_mul]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl <;> simp

/-! ### Conjectures 2 & 8 -/

/-- **Conjecture 2** (`\label{conj:sym-best}`, `corr_may17.tex:306-310`): for every `d, n, φ`,
degree-`d` symmetric polynomials attain the maximum correlation with `Mod_φ` on `n` bits among all
polynomials of degree at most `d`. -/
@[expose]
def SymmetricMaximizesModCorrelationConjecture : Prop :=
  ∀ (d n : ℕ) (φ : ℝ) (p : BoolPoly n), IsDegreeLE n d p →
    ∃ s : BoolPoly n, IsDegreeLE n d s ∧ IsSymmetricPoly n s ∧ modCorr n φ p ≤ modCorr n φ s

/-- **CHHLZ Conjecture 1.14** (`\label{conj:chhlz-1}`, `corr_may17.tex:714-718`): there exists a
fixed polynomial bound `C * (d + log(1 / ε) + 1) ^ A` such that for every `n, d`, `ε ∈ (0, 1]`,
and degree-`d` polynomial `p` on `n` variables, some subset `S` of at most that many variables
achieves `localCorrelation S (polySign p) ≤ ε`. -/
@[expose]
def CHHLZConjecture : Prop :=
  ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
    ∀ (n d : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ p : BoolPoly n, IsDegreeLE n d p →
      ∃ S : Finset (Fin n),
        (#S : ℝ) ≤ C * ((d : ℝ) + Real.log (1 / ε) + 1) ^ A ∧
          localCorrelation S (polySign p) ≤ ε

/-! ### Elementary symmetric polynomials (`corr_may17.tex:356-362, 2084`) -/

/-- Elementary symmetric Boolean polynomial `e^k` of degree `k` on `n` variables over `𝔽₂`. -/
def esymmPoly (n k : ℕ) : BoolPoly n :=
  fun x ↦ ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, monomial (ZMod 2) S x

/-- `e^1(x) = ∑_{i=1}^n x_i` (`corr_may17.tex:359`). -/
abbrev e1 (n : ℕ) : BoolPoly n :=
  esymmPoly n 1

/-- `e^2(x) = ∑_{i < j} x_i x_j` (`corr_may17.tex:360`). -/
abbrev e2 (n : ℕ) : BoolPoly n :=
  esymmPoly n 2

/-- `e^3(x) = ∑_{i < j < k} x_i x_j x_k` (`corr_may17.tex:2084`). -/
abbrev e3 (n : ℕ) : BoolPoly n :=
  esymmPoly n 3

/-- `esymmPoly n k` agrees 1-to-1 with evaluating Mathlib's `MvPolynomial.esymm (Fin n) (ZMod 2) k`
on `{0, 1}^n`. -/
theorem esymmPoly_eq_aeval_esymm (n k : ℕ) (x : Cslib.BitString n) :
    esymmPoly n k x =
      MvPolynomial.aeval (fun i : Fin n ↦ bitVal (ZMod 2) (x i))
        (MvPolynomial.esymm (Fin n) (ZMod 2) k) := by
  rw [esymmPoly, MvPolynomial.esymm_eq_sum_subtype, map_sum]
  simp_rw [map_prod, MvPolynomial.aeval_X]
  let e : {s : Finset (Fin n) // #s = k} ≃ ((univ : Finset (Fin n)).powersetCard k) :=
    Equiv.subtypeEquivRight fun _ ↦ mem_powersetCard_univ.symm
  symm
  refine (Fintype.sum_equiv e _ (fun t ↦ ∏ i ∈ t.1, bitVal (ZMod 2) (x i)) (fun _ ↦ rfl)).trans ?_
  rw [sum_coe_sort ((univ : Finset (Fin n)).powersetCard k)
    (fun S ↦ ∏ i ∈ S, bitVal (ZMod 2) (x i))]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [monomial_apply]
  by_cases hall : ∀ i ∈ S, x i = true
  · rw [ite_eq_left hall, prod_eq_one fun i hi ↦ by rw [hall i hi, bitVal_true]]
  · push Not at hall
    obtain ⟨i, hiS, hxi⟩ := hall
    rw [ite_eq_right (by push Not; exact ⟨i, hiS, hxi⟩),
      prod_eq_zero hiS (by rw [Bool.eq_false_iff.mpr hxi, bitVal_false])]

/-- `esymmPoly n k x` equals `(weight x).choose k` in `ZMod 2`. -/
theorem esymmPoly_eq_choose (n k : ℕ) (x : Cslib.BitString n) :
    esymmPoly n k x = ((weight x).choose k : ZMod 2) := by
  simpa only [esymmPoly, mem_univ, true_and, weight] using
    sum_powersetCard_monomial (R := ZMod 2) (univ : Finset (Fin n)) k x

/-- `esymmPoly n k` has degree at most `k`. -/
theorem isDegreeLE_esymmPoly (n k : ℕ) :
    IsDegreeLE n k (esymmPoly n k) :=
  sum_powersetCard_monomial_mem_lowDegree (univ : Finset (Fin n)) k

/-- `esymmPoly n k` is symmetric. -/
theorem isSymmetricPoly_esymmPoly (n k : ℕ) :
    IsSymmetricPoly n (esymmPoly n k) :=
  isWeightSymmetric_iff.mpr fun x y hxy ↦ by
    rw [esymmPoly_eq_choose, esymmPoly_eq_choose, hxy]

/-- `e1 n x = (weight x : ZMod 2)`. -/
theorem e1_eq_weight (n : ℕ) (x : Cslib.BitString n) :
    e1 n x = (weight x : ZMod 2) := by
  rw [e1, esymmPoly_eq_choose, Nat.choose_one_right]

/-- `e2 n x = ((weight x).choose 2 : ZMod 2)`. -/
theorem e2_eq_choose (n : ℕ) (x : Cslib.BitString n) :
    e2 n x = ((weight x).choose 2 : ZMod 2) :=
  esymmPoly_eq_choose n 2 x

/-- `e3 n x = ((weight x).choose 3 : ZMod 2)`. -/
theorem e3_eq_choose (n : ℕ) (x : Cslib.BitString n) :
    e3 n x = ((weight x).choose 3 : ZMod 2) :=
  esymmPoly_eq_choose n 3 x

/-- `e1 n x` is the sum of coordinates `∑ i, bitVal (ZMod 2) (x i)`. -/
theorem e1_eq_sum (n : ℕ) (x : Cslib.BitString n) :
    e1 n x = ∑ i : Fin n, bitVal (ZMod 2) (x i) := by
  rw [e1_eq_weight, weight_eq_sum_toNat, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  cases x i <;> rfl

/-- `e1 n` is additive on `BitString n` (`e1 n (x + y) = e1 n x + e1 n y`). -/
theorem e1_add (n : ℕ) (x y : Cslib.BitString n) :
    e1 n (x + y) = e1 n x + e1 n y := by
  simp only [e1_eq_sum, Pi.add_apply, bitVal_zmod2_add, sum_add_distrib]

/-- `(-1) ^ (a : ZMod 2).val = (-1) ^ a` for any `a : ℕ`. -/
theorem zmod2_neg_one_pow_natCast {R : Type*} [CommRing R] (a : ℕ) :
    (-1 : R) ^ (a : ZMod 2).val = (-1 : R) ^ a := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hz : ((k + k : ℕ) : ZMod 2) = 0 := by
      push_cast
      exact CharTwo.add_self_eq_zero (k : ZMod 2)
    rw [hz, ZMod.val_zero, pow_zero, pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · have hz : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
      rw [two_mul]
      push_cast
      rw [CharTwo.add_self_eq_zero, zero_add]
    have hv1 : (1 : ZMod 2).val = 1 := by decide
    rw [hz, hv1, pow_one, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- `(-1) ^ (e1 n x).val = (-1) ^ weight x`. -/
theorem neg_one_pow_e1 {R : Type*} [CommRing R] (n : ℕ) (x : Cslib.BitString n) :
    (-1 : R) ^ (e1 n x).val = (-1 : R) ^ weight x := by
  rw [e1_eq_weight, zmod2_neg_one_pow_natCast]

/-! ### `v_φ` and Claim 19 -/

/-- Even-weight bit strings `E subseteq {0, 1}^n` (`corr_may17.tex:1013`). -/
@[expose]
def evenWeightStrings (n : ℕ) : Finset (Cslib.BitString n) :=
  univ.filter fun y ↦ Even (weight y)

@[simp]
theorem mem_evenWeightStrings {n : ℕ} {y : Cslib.BitString n} :
    y ∈ evenWeightStrings n ↔ Even (weight y) := by
  simp [evenWeightStrings]

/-- Filter characterization of `evenWeightStrings`. -/
theorem evenWeightStrings_eq_filter (n : ℕ) :
    evenWeightStrings n = univ.filter (fun y ↦ Even (weight y)) := by
  rfl

/-- Odd-weight bit strings `O subseteq {0, 1}^n` (`corr_may17.tex:1014`). -/
@[expose]
def oddWeightStrings (n : ℕ) : Finset (Cslib.BitString n) :=
  univ.filter fun y ↦ Odd (weight y)

@[simp]
theorem mem_oddWeightStrings {n : ℕ} {y : Cslib.BitString n} :
    y ∈ oddWeightStrings n ↔ Odd (weight y) := by
  simp [oddWeightStrings]

/-- Filter characterization of `oddWeightStrings`. -/
theorem oddWeightStrings_eq_filter (n : ℕ) :
    oddWeightStrings n = univ.filter (fun y ↦ Odd (weight y)) := by
  rfl

/-- Key symmetric correlation quantity
`v_φ := 2^{-(n+1)} * ((1 + sin φ)^n + (1 - sin φ)^n)` (`corr_may17.tex:392`). -/
noncomputable def vPhi (n : ℕ) (φ : ℝ) : ℝ :=
  ((1 + Real.sin φ) ^ n + (1 - Real.sin φ) ^ n) / 2 ^ (n + 1)

/-- Closed-form ratio expression for `vPhi`. -/
theorem vPhi_eq_div (n : ℕ) (φ : ℝ) :
    vPhi n φ = ((1 + Real.sin φ) ^ n + (1 - Real.sin φ) ^ n) / 2 ^ (n + 1) := by
  rfl

/-- `vPhi n φ` is strictly positive for all `n, φ`? Wait: at `n = 1, sin φ = -1`, `(0 + 2)/4 > 0`;
in fact `1 + sin φ ≥ 0`, `1 - sin φ ≥ 0`, and `(1 + sin φ) + (1 - sin φ) = 2 > 0`, so at least one
is `≥ 1`! Hence `vPhi n φ > 0` for EVERY `n : ℕ` and EVERY `φ : ℝ`! -/
theorem vPhi_pos (n : ℕ) (φ : ℝ) : 0 < vPhi n φ := by
  unfold vPhi
  have h1 : 0 ≤ 1 + Real.sin φ := by linarith [Real.neg_one_le_sin φ]
  have h2 : 0 ≤ 1 - Real.sin φ := by linarith [Real.sin_le_one φ]
  have hsum : 0 < (1 + Real.sin φ) ^ n + (1 - Real.sin φ) ^ n := by
    by_cases hs : 0 ≤ Real.sin φ
    · have ha : 1 ≤ 1 + Real.sin φ := by linarith
      have hap : 0 < (1 + Real.sin φ) ^ n := by positivity
      have hbp : 0 ≤ (1 - Real.sin φ) ^ n := pow_nonneg h2 n
      linarith
    · have hb : 1 ≤ 1 - Real.sin φ := by linarith
      have hbp : 0 < (1 - Real.sin φ) ^ n := by positivity
      have hap : 0 ≤ (1 + Real.sin φ) ^ n := pow_nonneg h1 n
      linarith
  exact div_pos hsum (by positivity)

/-- Binomial sum `∑ x : ι → Bool, d ^ weight x = (1 + d) ^ |ι|` over any finite index type `ι`. -/
theorem sum_pow_weight {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (d : R) :
    (∑ x : ι → Bool, d ^ weight x) = (1 + d) ^ Fintype.card ι := by
  have hprod : ∀ x : ι → Bool, d ^ weight x = ∏ i : ι, d ^ (x i).toNat := fun x ↦ by
    rw [weight_eq_sum_toNat, prod_pow_eq_pow_sum]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun _ : ι ↦ fun b : Bool ↦ d ^ b.toNat)]
  have hcoord : ∀ _i : ι, (∑ b : Bool, d ^ b.toNat) = 1 + d := fun _ ↦ by
    rw [Fintype.sum_bool]
    simp [add_comm]
  rw [prod_congr rfl fun i _ ↦ hcoord i, prod_const, card_univ]

/-- **Claim 19 (Odd-even sum, even part)** (`\label{claim:=00005BOdd-even-sum-claim=00005D}`,
`corr_may17.tex:1027`): `∑_{y : Even(weight y)} d^{weight y} = ((1 + d)^n + (1 - d)^n) / 2`. -/
theorem sum_filter_even_weight_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℝ) :
    (∑ y : ι → Bool with Even (weight y), d ^ weight y) =
      ((1 + d) ^ Fintype.card ι + (1 - d) ^ Fintype.card ι) / 2 := by
  have h1 := sum_pow_weight (ι := ι) d
  have h2 := sum_pow_weight (ι := ι) (-d)
  have hsplit1 : (∑ y : ι → Bool, d ^ weight y) =
      (∑ y : ι → Bool with Even (weight y), d ^ weight y) +
        (∑ y : ι → Bool with ¬Even (weight y), d ^ weight y) :=
    (sum_filter_add_sum_filter_not univ (fun y : ι → Bool ↦ Even (weight y)) _).symm
  have hsplit2 : (∑ y : ι → Bool, (-d) ^ weight y) =
      (∑ y : ι → Bool with Even (weight y), d ^ weight y) -
        (∑ y : ι → Bool with ¬Even (weight y), d ^ weight y) := by
    rw [← sum_filter_add_sum_filter_not univ (fun y : ι → Bool ↦ Even (weight y))
      (fun y ↦ (-d) ^ weight y), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun y hy ↦ ?_
      exact (mem_filter.mp hy).2.neg_pow d
    · refine sum_congr rfl fun y hy ↦ ?_
      have hodd : Odd (weight y) := Nat.not_even_iff_odd.mp (mem_filter.mp hy).2
      exact hodd.neg_pow d
  rw [← sub_eq_add_neg] at h2
  linarith

/-- **Claim 19 (Odd-even sum, odd part)** (`\label{claim:=00005BOdd-even-sum-claim=00005D}`,
`corr_may17.tex:1029`): `∑_{y : Odd(weight y)} d^{weight y} = ((1 + d)^n - (1 - d)^n) / 2`. -/
theorem sum_filter_odd_weight_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℝ) :
    (∑ y : ι → Bool with Odd (weight y), d ^ weight y) =
      ((1 + d) ^ Fintype.card ι - (1 - d) ^ Fintype.card ι) / 2 := by
  have h1 := sum_pow_weight (ι := ι) d
  have heven := sum_filter_even_weight_pow (ι := ι) d
  have hpart : (∑ y : ι → Bool, d ^ weight y) =
      (∑ y : ι → Bool with Even (weight y), d ^ weight y) +
        (∑ y : ι → Bool with Odd (weight y), d ^ weight y) := by
    rw [← sum_filter_add_sum_filter_not univ (fun y : ι → Bool ↦ Even (weight y))]
    congr 2
    exact filter_congr fun y _ ↦ Nat.not_even_iff_odd
  linarith

/-- Specialization of Claim 19 (even part) to `evenWeightStrings n`. -/
theorem sum_evenWeightStrings_pow (n : ℕ) (d : ℝ) :
    (∑ y ∈ evenWeightStrings n, d ^ weight y) = ((1 + d) ^ n + (1 - d) ^ n) / 2 := by
  simpa [evenWeightStrings] using sum_filter_even_weight_pow (ι := Fin n) d

/-- Specialization of Claim 19 (odd part) to `oddWeightStrings n`. -/
theorem sum_oddWeightStrings_pow (n : ℕ) (d : ℝ) :
    (∑ y ∈ oddWeightStrings n, d ^ weight y) = ((1 + d) ^ n - (1 - d) ^ n) / 2 := by
  simpa [oddWeightStrings] using sum_filter_odd_weight_pow (ι := Fin n) d

/-- Equivalence of the two definitions of `v_φ` (`corr_may17.tex:392, 1017`):
`v_φ = 2^{-n} ∑_{y ∈ E} (sin φ)^{w(y)}`. -/
theorem vPhi_eq_sum_evenWeightStrings (n : ℕ) (φ : ℝ) :
    vPhi n φ = (∑ y ∈ evenWeightStrings n, Real.sin φ ^ weight y) / 2 ^ n := by
  rw [sum_evenWeightStrings_pow, vPhi, pow_succ]
  ring

/-! ### Example 4 (`\label{exa:cor}`, `corr_may17.tex:364-375`) -/

private lemma exp_ofReal_mul_I_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma exp_ofReal_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma norm_sq_one_add_exp_div_two (φ : ℝ) :
    ‖(1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2‖ ^ 2 = (1 + Real.cos φ) / 2 := by
  have hre : ((1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2).re = (1 + Real.cos φ) / 2 := by
    rw [add_div, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.one_re,
      exp_ofReal_mul_I_re]
    ring
  have him : ((1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2).im = Real.sin φ / 2 := by
    rw [add_div, Complex.add_im, Complex.div_ofNat_im, Complex.div_ofNat_im, Complex.one_im,
      exp_ofReal_mul_I_im]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hsc := Real.sin_sq_add_cos_sq φ
  nlinarith

private lemma norm_sq_one_sub_exp_div_two (φ : ℝ) :
    ‖(1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2‖ ^ 2 = (1 - Real.cos φ) / 2 := by
  have hre : ((1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2).re = (1 - Real.cos φ) / 2 := by
    rw [sub_div, Complex.sub_re, Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.one_re,
      exp_ofReal_mul_I_re]
    ring
  have him : ((1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2).im = -Real.sin φ / 2 := by
    rw [sub_div, Complex.sub_im, Complex.div_ofNat_im, Complex.div_ofNat_im, Complex.one_im,
      exp_ofReal_mul_I_im]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hsc := Real.sin_sq_add_cos_sq φ
  nlinarith

/-- Closed form for `E_φ(0) = ((1 + exp(i φ)) / 2) ^ n` (`corr_may17.tex:368`). -/
theorem modExp_zero (n : ℕ) (φ : ℝ) :
    modExp n φ 0 = ((1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2) ^ n := by
  rw [modExp_eq_expect]
  have h0 : ∀ x : Cslib.BitString n,
      ((-1 : ℂ) ^ ((0 : BoolPoly n) x).val) * modPhase φ x =
        ∏ i : Fin n, Complex.exp ((φ : ℂ) * Complex.I) ^ (x i).toNat := fun x ↦ by
    simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, one_mul, modPhase_eq_pow,
      weight_eq_sum_toNat, prod_pow_eq_pow_sum]
  simp_rw [h0]
  rw [← Fintype.prod_expect
    (fun _ : Fin n ↦ fun b : Bool ↦ Complex.exp ((φ : ℂ) * Complex.I) ^ b.toNat)]
  have hcoord : ∀ _i : Fin n,
      (𝔼 b : Bool, Complex.exp ((φ : ℂ) * Complex.I) ^ b.toNat) =
        (1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2 := fun _ ↦ by
    rw [Fintype.expect_bool]
    simp
  rw [prod_congr rfl fun i _ ↦ hcoord i, prod_const, card_univ, Fintype.card_fin]

/-- **Example 4 (`C_φ(0)`)** (`\label{exa:cor}`, `corr_may17.tex:368, 411`):
`C_φ(0) = √(((1 + cos φ) / 2) ^ n)` (`C_φ(0)^2 = ((1 + cos φ) / 2) ^ n`). -/
theorem modCorr_zero (n : ℕ) (φ : ℝ) :
    modCorr n φ 0 = Real.sqrt (((1 + Real.cos φ) / 2) ^ n) := by
  rw [← norm_modExp_eq_modCorr, modExp_zero, norm_pow]
  have hsq : (‖(1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2‖ ^ n) ^ 2 =
      ((1 + Real.cos φ) / 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, norm_sq_one_add_exp_div_two]
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- `C_φ(0) ^ 2 = ((1 + cos φ) / 2) ^ n` (`corr_may17.tex:929`). -/
theorem modCorr_zero_sq (n : ℕ) (φ : ℝ) :
    modCorr n φ 0 ^ 2 = ((1 + Real.cos φ) / 2) ^ n := by
  rw [modCorr_zero, Real.sq_sqrt (pow_nonneg (by linarith [Real.neg_one_le_cos φ]) n)]

/-- **Example 4 (`C_{2π/3}(0) = (1/2)^n`)** (`\label{exa:cor}`, `corr_may17.tex:368`). -/
theorem modCorr_zero_two_pi_div_three (n : ℕ) :
    modCorr n (2 * Real.pi / 3) 0 = (1 / 2 : ℝ) ^ n := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  rw [modCorr_zero, hcos]
  have h14 : ((1 + -1 / 2 : ℝ) / 2) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [h14, Real.sqrt_sq (by positivity)]

/-- Closed form for `E_φ(e^1) = ((1 - exp(i φ)) / 2) ^ n` (`corr_may17.tex:369`). -/
theorem modExp_e1 (n : ℕ) (φ : ℝ) :
    modExp n φ (e1 n) = ((1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2) ^ n := by
  rw [modExp_eq_expect]
  have he1 : ∀ x : Cslib.BitString n,
      ((-1 : ℂ) ^ (e1 n x).val) * modPhase φ x =
        ∏ i : Fin n, (-Complex.exp ((φ : ℂ) * Complex.I)) ^ (x i).toNat := fun x ↦ by
    rw [neg_one_pow_e1, modPhase_eq_pow, ← mul_pow, weight_eq_sum_toNat, prod_pow_eq_pow_sum]
    simp
  simp_rw [he1]
  rw [← Fintype.prod_expect
    (fun _ : Fin n ↦ fun b : Bool ↦ (-Complex.exp ((φ : ℂ) * Complex.I)) ^ b.toNat)]
  have hcoord : ∀ _i : Fin n,
      (𝔼 b : Bool, (-Complex.exp ((φ : ℂ) * Complex.I)) ^ b.toNat) =
        (1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2 := fun _ ↦ by
    rw [Fintype.expect_bool]
    simp [sub_eq_add_neg]
  rw [prod_congr rfl fun i _ ↦ hcoord i, prod_const, card_univ, Fintype.card_fin]

/-- **Example 4 (`C_φ(e^1)`)** (`\label{exa:cor}`, `corr_may17.tex:369`):
`C_φ(e^1) = √(((1 - cos φ) / 2) ^ n)`. -/
theorem modCorr_e1 (n : ℕ) (φ : ℝ) :
    modCorr n φ (e1 n) = Real.sqrt (((1 - Real.cos φ) / 2) ^ n) := by
  rw [← norm_modExp_eq_modCorr, modExp_e1, norm_pow]
  have hsq : (‖(1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2‖ ^ n) ^ 2 =
      ((1 - Real.cos φ) / 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, norm_sq_one_sub_exp_div_two]
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- `C_φ(e^1) ^ 2 = ((1 - cos φ) / 2) ^ n`. -/
theorem modCorr_e1_sq (n : ℕ) (φ : ℝ) :
    modCorr n φ (e1 n) ^ 2 = ((1 - Real.cos φ) / 2) ^ n := by
  rw [modCorr_e1, Real.sq_sqrt (pow_nonneg (by linarith [Real.cos_le_one φ]) n)]

/-- **Example 4 (`C_{2π/3}(e^1) = (√3 / 2)^n`)** (`\label{exa:cor}`, `corr_may17.tex:369`). -/
theorem modCorr_e1_two_pi_div_three (n : ℕ) :
    modCorr n (2 * Real.pi / 3) (e1 n) = (Real.sqrt 3 / 2) ^ n := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  rw [modCorr_e1, hcos]
  have h34 : ((1 - -1 / 2 : ℝ) / 2) ^ n = ((Real.sqrt 3 / 2) ^ n) ^ 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 = (1 - -1 / 2 : ℝ) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← pow_mul, mul_comm n 2, pow_mul, hsq]
  rw [h34, Real.sqrt_sq (by positivity)]

/-- **Example 4 (`C_{2π/3}(BMod_3) ≥ 1/2`)** (`\label{exa:cor}`, `corr_may17.tex:370-374`). -/
theorem half_le_modCorr_bmodFunc_three (n : ℕ) :
    (1 / 2 : ℝ) ≤ modCorr n (2 * Real.pi / 3) (bmodFunc n 3) := by
  have hpt : ∀ x : Cslib.BitString n,
      (1 / 2 : ℝ) ≤ (((-1 : ℂ) ^ (bmodFunc n 3 x).val) * modPhase (2 * Real.pi / 3) x).re := by
    intro x
    unfold bmodFunc
    rw [modPhase_eq_exp]
    let q := weight x / 3
    let r := weight x % 3
    have hwx : weight x = 3 * q + r := (Nat.div_add_mod (weight x) 3).symm
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have hexp : ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I * (weight x : ℂ) =
        ((2 * Real.pi * r / 3 : ℝ) : ℂ) * Complex.I +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hwx]
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    change (1 / 2 : ℝ) ≤
      ((-1 : ℂ) ^ (if r = 0 then (0 : ZMod 2) else 1).val *
        Complex.exp (((2 * Real.pi * r / 3 : ℝ) : ℂ) * Complex.I)).re
    interval_cases r
    · simp
      norm_num
    · simp only [Nat.reduceEqDiff, ↓reduceIte, zmod2_val_one, pow_one,
        neg_mul, one_mul, Complex.neg_re, Nat.cast_one, mul_one, exp_ofReal_mul_I_re]
      have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
        ring
      linarith
    · simp only [Nat.reduceEqDiff, ↓reduceIte, zmod2_val_one, pow_one,
        neg_mul, one_mul, Complex.neg_re, Nat.cast_ofNat, exp_ofReal_mul_I_re]
      have hcos : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
        have : 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
        rw [this, Real.cos_two_pi_sub]
        have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
        ring
      linarith
  have hre_expect :
      (1 / 2 : ℝ) ≤ (modExp n (2 * Real.pi / 3) (bmodFunc n 3)).re := by
    rw [modExp_eq_expect, Fintype.expect_eq_sum_div_card]
    have hre_div : ∀ z : ℂ, (z / (Fintype.card (Cslib.BitString n) : ℂ)).re =
        z.re / (Fintype.card (Cslib.BitString n) : ℝ) := fun z ↦ by
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
    rw [hre_div, Complex.re_sum]
    rw [le_div_iff₀ (by positivity)]
    calc
      (1 / 2 : ℝ) * (Fintype.card (Cslib.BitString n) : ℝ)
          = ∑ _x : Cslib.BitString n, (1 / 2 : ℝ) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            ring
      _ ≤ ∑ x : Cslib.BitString n,
            (((-1 : ℂ) ^ (bmodFunc n 3 x).val) * modPhase (2 * Real.pi / 3) x).re :=
          sum_le_sum fun x _ ↦ hpt x
  rw [modCorr_eq_norm]
  exact hre_expect.trans (Complex.re_le_norm _)

/-! ### Section 3: Directional derivatives, `c_y(p)`, Proposition 14, and symmetries -/

/-- Directional derivative `p_y(x) := p(x) + p(x ⊕ y)` (`corr_may17.tex:866-867`). -/
def polyDeriv {n : ℕ} (p : BoolPoly n) (y : Cslib.BitString n) : BoolPoly n :=
  fun x ↦ p x + p (x + y)

@[simp]
theorem polyDeriv_apply {n : ℕ} (p : BoolPoly n) (y x : Cslib.BitString n) :
    polyDeriv p y x = p x + p (x + y) := by
  rfl

@[simp]
theorem polyDeriv_add {n : ℕ} (p q : BoolPoly n) (y : Cslib.BitString n) :
    polyDeriv (p + q) y = polyDeriv p y + polyDeriv q y := by
  funext x
  simp only [polyDeriv_apply, Pi.add_apply]
  ring

@[simp]
theorem polyDeriv_constPoly {n : ℕ} (c : ZMod 2) (y : Cslib.BitString n) :
    polyDeriv (constPoly n c) y = 0 := by
  funext x
  simp only [polyDeriv_apply, constPoly_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero c

@[simp]
theorem polyDeriv_zero {n : ℕ} (y : Cslib.BitString n) :
    polyDeriv (0 : BoolPoly n) y = 0 := by
  funext x
  simp

/-- **Definition 13** (`corr_may17.tex:855-859`):
directional contribution `c_y(p) := 𝔼_x (-1)^{p(x) + p(x ⊕ y)} ω^{w(x) - w(x ⊕ y)}`. -/
noncomputable def contrib (n : ℕ) (φ : ℝ) (p : BoolPoly n) (y : Cslib.BitString n) : ℂ :=
  𝔼 x : Cslib.BitString n,
    polySignC (polyDeriv p y) x *
      Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ)))

/-- Expectation formula for `contrib`. -/
theorem contrib_eq_expect (n : ℕ) (φ : ℝ) (p : BoolPoly n) (y : Cslib.BitString n) :
    contrib n φ p y =
      𝔼 x : Cslib.BitString n,
        polySignC (polyDeriv p y) x *
          Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ))) := by
  rfl

/-- Shifting `p` by a constant leaves `contrib` unchanged. -/
@[simp]
theorem contrib_add_constPoly (n : ℕ) (φ : ℝ) (p : BoolPoly n) (c : ZMod 2)
    (y : Cslib.BitString n) :
    contrib n φ (p + constPoly n c) y = contrib n φ p y := by
  simp [contrib]

/-- Involution `x ↦ x + y` shows `conj (contrib n φ p y) = contrib n φ p y`, so every directional
contribution `c_y(p)` is real-valued. -/
theorem star_contrib (n : ℕ) (φ : ℝ) (p : BoolPoly n) (y : Cslib.BitString n) :
    starRingEnd ℂ (contrib n φ p y) = contrib n φ p y := by
  unfold contrib
  rw [expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  have hbij : (∑ x : Cslib.BitString n,
      (starRingEnd ℂ) (polySignC (polyDeriv p y) x *
        Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ))))) =
      ∑ z : Cslib.BitString n,
        polySignC (polyDeriv p y) z *
          Complex.exp ((φ : ℂ) * Complex.I * ((weight z : ℂ) - (weight (z + y) : ℂ))) := by
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
    have hxyy : x + y + y = x := by
      funext i; simp only [Pi.add_apply]; cases x i <;> cases y i <;> decide
    change (starRingEnd ℂ)
        (polySignC (polyDeriv p y) x *
          Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ)))) =
      polySignC (polyDeriv p y) (x + y) *
        Complex.exp ((φ : ℂ) * Complex.I * ((weight (x + y) : ℂ) - (weight (x + y + y) : ℂ)))
    rw [map_mul]
    have hsign : (starRingEnd ℂ) (polySignC (polyDeriv p y) x) =
        polySignC (polyDeriv p y) (x + y) := by
      unfold polySignC polyDeriv
      rw [hxyy, add_comm (p (x + y)) (p x), map_pow, map_neg, map_one]
    have hexp : (starRingEnd ℂ)
        (Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight (x + y) : ℂ)))) =
        Complex.exp ((φ : ℂ) * Complex.I *
          ((weight (x + y) : ℂ) - (weight (x + y + y) : ℂ))) := by
      rw [hxyy, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_sub, map_natCast]
      ring
    rw [hsign, hexp]
  rw [hbij, ← expect_eq_sum_div_card]

/-- The imaginary part of `contrib n φ p y` is identically zero. -/
@[simp]
theorem contrib_im (n : ℕ) (φ : ℝ) (p : BoolPoly n) (y : Cslib.BitString n) :
    (contrib n φ p y).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_contrib n φ p y)

/-- `contrib n φ p y` equals its real part cast to `ℂ`. -/
theorem contrib_eq_re (n : ℕ) (φ : ℝ) (p : BoolPoly n) (y : Cslib.BitString n) :
    contrib n φ p y = ((contrib n φ p y).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (star_contrib n φ p y)).symm

/-- `‖contrib n φ p y‖ = |(contrib n φ p y).re|`. -/
theorem norm_contrib_eq_abs_re (n : ℕ) (φ : ℝ) (p : BoolPoly n) (y : Cslib.BitString n) :
    ‖contrib n φ p y‖ = |(contrib n φ p y).re| := by
  conv_lhs => rw [contrib_eq_re]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- **Squaring identity (`corr_may17.tex:843-865`)**: `C_φ(p)^2 = 𝔼_y c_y(p)` in `ℂ`. -/
theorem modCorr_sq_eq_expect_contrib (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    ((modCorr n φ p : ℂ) ^ 2) = 𝔼 y : Cslib.BitString n, contrib n φ p y := by
  have hnorm : ((modCorr n φ p : ℂ) ^ 2) =
      modExp n φ p * (starRingEnd ℂ) (modExp n φ p) := by
    rw [← norm_modExp_eq_modCorr, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [hnorm, modExp_eq_expect]
  unfold contrib
  rw [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  -- Expand product of expectations via `z = x + y`.
  calc
    ((∑ x : Cslib.BitString n, ((-1 : ℂ) ^ (p x).val) * modPhase φ x) /
        ↑(Fintype.card (Cslib.BitString n))) *
      ((∑ z : Cslib.BitString n,
          (starRingEnd ℂ) (((-1 : ℂ) ^ (p z).val) * modPhase φ z)) /
        ↑(Fintype.card (Cslib.BitString n)))
        = (∑ x : Cslib.BitString n, ∑ z : Cslib.BitString n,
            (((-1 : ℂ) ^ (p x).val) * modPhase φ x) *
              (starRingEnd ℂ) (((-1 : ℂ) ^ (p z).val) * modPhase φ z)) /
            ((Fintype.card (Cslib.BitString n) : ℂ) *
              (Fintype.card (Cslib.BitString n) : ℂ)) := by
          rw [div_mul_div_comm, sum_mul_sum]
    _ = (∑ x : Cslib.BitString n, ∑ y : Cslib.BitString n,
          polySignC (polyDeriv p y) x *
            Complex.exp ((φ : ℂ) * Complex.I *
              ((weight x : ℂ) - (weight (x + y) : ℂ)))) /
          ((Fintype.card (Cslib.BitString n) : ℂ) *
            (Fintype.card (Cslib.BitString n) : ℂ)) := by
          congr 1
          refine sum_congr rfl fun x _ ↦ ?_
          refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ ?_
          have hz : x + (x + z) = z := by
            funext i; simp only [Pi.add_apply]; cases x i <;> cases z i <;> decide
          change (((-1 : ℂ) ^ (p x).val) * modPhase φ x) *
              (starRingEnd ℂ) (((-1 : ℂ) ^ (p z).val) * modPhase φ z) =
            polySignC (polyDeriv p (x + z)) x *
              Complex.exp ((φ : ℂ) * Complex.I *
                ((weight x : ℂ) - (weight (x + (x + z)) : ℂ)))
          rw [hz]
          unfold polySignC polyDeriv
          rw [modPhase_eq_exp, modPhase_eq_exp, zmod2_neg_one_pow_add, map_mul, map_pow, map_neg,
            map_one, ← Complex.exp_conj]
          have hconj : (starRingEnd ℂ) ((φ : ℂ) * Complex.I * (weight z : ℂ)) =
              -((φ : ℂ) * Complex.I * (weight z : ℂ)) := by
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
            ring
          rw [hconj]
          have hexp_sub : Complex.exp ((φ : ℂ) * Complex.I * (weight x : ℂ)) *
              Complex.exp (-((φ : ℂ) * Complex.I * (weight z : ℂ))) =
              Complex.exp ((φ : ℂ) * Complex.I * ((weight x : ℂ) - (weight z : ℂ))) := by
            rw [← Complex.exp_add]
            congr 1
            ring
          calc
            ((-1 : ℂ) ^ (p x).val * Complex.exp ((φ : ℂ) * Complex.I * (weight x : ℂ))) *
                ((-1 : ℂ) ^ (p z).val *
                  Complex.exp (-((φ : ℂ) * Complex.I * (weight z : ℂ))))
                = ((-1 : ℂ) ^ (p x).val * (-1 : ℂ) ^ (p z).val) *
                    (Complex.exp ((φ : ℂ) * Complex.I * (weight x : ℂ)) *
                      Complex.exp (-((φ : ℂ) * Complex.I * (weight z : ℂ)))) := by ring
            _ = _ := by rw [hexp_sub, hz]
    _ = 𝔼 y : Cslib.BitString n,
          𝔼 x : Cslib.BitString n,
            polySignC (polyDeriv p y) x *
              Complex.exp ((φ : ℂ) * Complex.I *
                ((weight x : ℂ) - (weight (x + y) : ℂ))) := by
          simp_rw [Fintype.expect_eq_sum_div_card]
          rw [sum_comm, ← Finset.sum_div, div_div]

/-- Real squaring identity `C_φ(p)^2 = 𝔼_y (c_y(p)).re`. -/
theorem modCorr_sq_eq_expect_contrib_re (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modCorr n φ p ^ 2 = 𝔼 y : Cslib.BitString n, (contrib n φ p y).re := by
  have h := congrArg Complex.re (modCorr_sq_eq_expect_contrib n φ p)
  have hlhs : (((modCorr n φ p : ℂ) ^ 2)).re = modCorr n φ p ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs : (𝔼 y : Cslib.BitString n, contrib n φ p y).re =
      𝔼 y : Cslib.BitString n, (contrib n φ p y).re := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, div_eq_mul_inv,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
      Complex.re_sum, div_eq_mul_inv, mul_comm]
  exact hlhs ▸ hrhs ▸ h

/-- Triangle-inequality bound `C_φ(p)^2 ≤ 𝔼_y ‖c_y(p)‖` (`corr_may17.tex:934, 1070`). -/
theorem modCorr_sq_le_expect_norm_contrib (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modCorr n φ p ^ 2 ≤ 𝔼 y : Cslib.BitString n, ‖contrib n φ p y‖ := by
  rw [modCorr_sq_eq_expect_contrib_re]
  refine expect_le_expect fun y _ ↦ ?_
  rw [norm_contrib_eq_abs_re]
  exact le_abs_self _

/-! ### Angle symmetries (`corr_may17.tex:903-909`) -/

/-- `C_φ(p + e^1) = C_{π + φ}(p)` (`corr_may17.tex:907`). -/
theorem modCorr_add_e1 (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modCorr n φ (p + e1 n) = modCorr n (Real.pi + φ) p := by
  rw [modCorr_eq_norm, modCorr_eq_norm, modExp_eq_expect, modExp_eq_expect]
  congr 1
  refine expect_congr rfl fun x _ ↦ ?_
  change ((-1 : ℂ) ^ (p x + e1 n x).val) * modPhase φ x =
    ((-1 : ℂ) ^ (p x).val) * modPhase (Real.pi + φ) x
  rw [zmod2_neg_one_pow_add, neg_one_pow_e1, mul_assoc]
  congr 1
  rw [modPhase_eq_pow, modPhase_eq_pow, ← mul_pow]
  congr 1
  have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  calc
    (-1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
        = Complex.exp ((Real.pi : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
          rw [hpi]
    _ = Complex.exp (((Real.pi + φ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring

/-- `C_{-φ}(p) = C_φ(p)` (`corr_may17.tex:909`). -/
theorem modCorr_neg (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modCorr n (-φ) p = modCorr n φ p := by
  rw [modCorr_eq_norm, modCorr_eq_norm, modExp_eq_expect, modExp_eq_expect]
  have hconj : (𝔼 x : Cslib.BitString n, ((-1 : ℂ) ^ (p x).val) * modPhase (-φ) x) =
      (starRingEnd ℂ) (𝔼 x : Cslib.BitString n, ((-1 : ℂ) ^ (p x).val) * modPhase φ x) := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, map_pow, map_neg, map_one]
    congr 1
    rw [modPhase_eq_exp, modPhase_eq_exp, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  rw [hconj, RCLike.norm_conj]

/-- `C_{φ + 2π}(p) = C_φ(p)`. -/
theorem modCorr_add_two_pi (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modCorr n (φ + 2 * Real.pi) p = modCorr n φ p := by
  rw [modCorr_eq_norm, modCorr_eq_norm, modExp_eq_expect, modExp_eq_expect]
  congr 1
  refine expect_congr rfl fun x _ ↦ ?_
  congr 1
  rw [modPhase_eq_exp, modPhase_eq_exp]
  have hexp : (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I * (weight x : ℂ)) =
      ((φ : ℂ) * Complex.I * (weight x : ℂ)) +
        (weight x : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Combining `π + φ` and `-φ` gives `C_{π - φ}(p) = C_φ(p + e^1)`. -/
theorem modCorr_pi_sub (n : ℕ) (φ : ℝ) (p : BoolPoly n) :
    modCorr n (Real.pi - φ) p = modCorr n φ (p + e1 n) := by
  have h : Real.pi - φ = Real.pi + (-φ) := by ring
  rw [h, ← modCorr_add_e1, modCorr_neg]

end Papers.arxiv_2311_09370
