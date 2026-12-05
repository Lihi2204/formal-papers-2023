module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Khwaja Ahmad Hassan, Yahya
   Tauqeer Bhatti, "Dynamic S-BOX using Chaotic Map for VPN Data Security", arXiv:2310.05940,
   https://arxiv.org/abs/2310.05940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General S-Box Cryptographic Metrics and Verified FWHT / DDT Engines for `arXiv:2310.05940`

Formalizes the cryptographic evaluation criteria of Section IV of Ishaq, Hassan, and Bhatti,
*Dynamic S-BOX using Chaotic Map for VPN Data Security* (`arXiv:2310.05940`), built directly on
canonical `Cslib` and `CslibFrontier` Boolean-analysis carriers (`Cslib.BitString`,
`Cslib.BooleanFunction`, `Cslib.parityOn`, `Cslib.BitString.fourierCoeff`,
`Cslib.BitString.influence`, and `Cslib.BitString.equivFin`):

- **Nonlinearity (Equation 6, Section IV.A)**: integer Walsh-Hadamard transform `walshCoeff`,
  peak spectrum `walshMax`, real nonlinearity `nonlinearity` and exact integer `nonlinearityNat`,
  exact bridge to `Cslib.BitString.fourierCoeff`, exact equivalence with minimum Hamming distance
  to affine Boolean functions, Parseval covering-radius upper bound (`≤ 120` on 8 bits; `≤ 118`
  for balanced 8-bit functions), balancedness of bijective S-box component functions, and
  coordinate-permutation invariance.
- **Fixed Points (Section IV.B)**: `HasNoFixedPoints` and `HasNoOppositeFixedPoints`.
- **Strict Avalanche Criterion (Section IV.C)**: `sacEntry` defined via `Cslib.BitString.influence`,
  counting characterization, `sacAverage`, `sacOffset`, and exact row-permutation / average
  invariance under input coordinate permutations.
- **Bit Independence Criterion (Section IV.E)**: `bicNLEntry` and `bicNLAverage`, symmetry, and
  coordinate-permutation invariance.
- **Differential Uniformity and DP (Equation 8, Section IV.D)**: `ddtEntry`, `ddtRowMax`,
  `differentialUniformity`, `differentialProb`, evenness of DDT entries, row-sum identity,
  universal APN lower bound `2 ≤ differentialUniformity`, and coordinate-permutation invariance.
- **Linear Approximation Probability (Table 2)**: `linearBias`, `maxLinearWalsh`,
  `linearApproxProb`, exact Walsh-Fourier formula, and coordinate-permutation invariance.
-/

public section

namespace Papers.arxiv_2310_05940

open Cslib Cslib.BitString Finset

/-! ### Component Functions and Bit-Mask Equivalences -/

/-- The `j`-th component Boolean function `x ↦ S x j` of an `n × n` S-box
`S : BitString n → BitString n`. -/
def componentFunc {n : ℕ} (S : BitString n → BitString n) (j : Fin n) : BooleanFunction n :=
  fun x ↦ S x j

/-- Evaluation of `componentFunc S j` at an input `x`. -/
theorem componentFunc_eval {n : ℕ} (S : BitString n → BitString n) (j : Fin n) (x : BitString n) :
    componentFunc S j x = S x j := by
  rfl

/-- Subset of coordinate indices where a bitstring `a : BitString n` is `true`. -/
def maskOfBitString {n : ℕ} (a : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i = true

/-- Membership characterization of `maskOfBitString`. -/
theorem mem_maskOfBitString {n : ℕ} (a : BitString n) (i : Fin n) :
    i ∈ maskOfBitString a ↔ a i = true := by
  simp [maskOfBitString]

/-- Indicator bitstring of a coordinate subset `A : Finset (Fin n)`. -/
def bitStringOfMask {n : ℕ} (A : Finset (Fin n)) : BitString n :=
  fun i ↦ decide (i ∈ A)

/-- Equivalence between `BitString n` and coordinate masks `Finset (Fin n)`. -/
def bitStringMaskEquiv (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun := maskOfBitString
  invFun := bitStringOfMask
  left_inv a := by
    funext i
    simp [maskOfBitString, bitStringOfMask]
  right_inv A := by
    ext i
    simp [maskOfBitString, bitStringOfMask]

/-- `maskOfBitString (bitStringOfMask A) = A`. -/
theorem maskOfBitString_bitStringOfMask {n : ℕ} (A : Finset (Fin n)) :
    maskOfBitString (bitStringOfMask A) = A := by
  exact (bitStringMaskEquiv n).apply_symm_apply A

/-- `maskOfBitString` is injective. -/
theorem maskOfBitString_injective (n : ℕ) : Function.Injective (maskOfBitString (n := n)) := by
  exact (bitStringMaskEquiv n).injective

/-- `maskOfBitString 0 = ∅`. -/
@[simp] theorem maskOfBitString_zero (n : ℕ) : maskOfBitString (0 : BitString n) = ∅ := by
  ext i
  simp [maskOfBitString, Bool.zero_eq_false]

/-- Extracting bit `j` from `equivFin n x` recovers `x j`. -/
theorem testBit_val_equivFin {n : ℕ} (x : BitString n) (j : Fin n) :
    Nat.testBit (equivFin n x : ℕ) j.val = x j := by
  induction n with
  | zero => exact j.elim0
  | succ m ih =>
    rw [val_equivFin_succ]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.val_last]
      have hlt : (equivFin m (Fin.init x) : ℕ) < 2 ^ m := (equivFin m (Fin.init x)).isLt
      cases hx : x (Fin.last m)
      · simp only [Bool.toNat_false, zero_mul, add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [Bool.toNat_true, one_mul]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : ((equivFin m (Fin.init x) : ℕ) + 2 ^ m) / 2 ^ m = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        simp [hdiv]
    · simp only [Fin.val_castSucc]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ m = 2 ^ (i.val + 1) * 2 ^ (m - (i.val + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      have hdvd : 2 ^ i.val ∣ 2 ^ m := Nat.pow_dvd_pow 2 (Nat.le_of_lt i.isLt)
      have hmul : (x (Fin.last m)).toNat * 2 ^ m =
          ((x (Fin.last m)).toNat * 2 ^ (m - i.val)) * 2 ^ i.val := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt i.isLt)]
      rw [hmul, Nat.add_mul_div_right _ _ (by positivity)]
      have heven : 2 ∣ (x (Fin.last m)).toNat * 2 ^ (m - i.val) := by
        have hpos : 1 ≤ m - i.val := by omega
        exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq, ih (Fin.init x) i]
      rfl

/-- Converting an unsigned index `k : Fin (2 ^ n)` back to `BitString n` reads its binary bits. -/
theorem equivFin_symm_apply {n : ℕ} (k : Fin (2 ^ n)) (j : Fin n) :
    (equivFin n).symm k j = Nat.testBit k.val j.val := by
  have h := testBit_val_equivFin ((equivFin n).symm k) j
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- `equivFin n` turns coordinatewise XOR (`+` in `BitString n`) into `Nat.xor`. -/
theorem val_equivFin_add {n : ℕ} (x y : BitString n) :
    (equivFin n (x + y) : ℕ) = (equivFin n x : ℕ) ^^^ (equivFin n y : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hk : k < n
  · let j : Fin n := ⟨k, hk⟩
    change Nat.testBit (equivFin n (x + y) : ℕ) j.val =
      (Nat.testBit (equivFin n x : ℕ) j.val ^^ Nat.testBit (equivFin n y : ℕ) j.val)
    rw [testBit_val_equivFin, testBit_val_equivFin, testBit_val_equivFin]
    rfl
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (equivFin n (x + y)).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (equivFin n x).isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (equivFin n y).isLt hpow)]
    rfl

/-! ### Equation (6): Walsh-Hadamard Transform and Nonlinearity -/

/-- Exact integer Walsh-Hadamard coefficient `W_f(A) = ∑_x (-1)^(f(x) ⊕ ⟨A, x⟩)` of an `n`-bit
Boolean function `f` at linear mask `A : Finset (Fin n)`. -/
def walshCoeff {n : ℕ} (f : BooleanFunction n) (A : Finset (Fin n)) : ℤ :=
  ∑ x : BitString n, if f x ^^ parityOn A x then (-1 : ℤ) else 1

/-- Summation formula for `walshCoeff`. -/
theorem walshCoeff_eq_sum {n : ℕ} (f : BooleanFunction n) (A : Finset (Fin n)) :
    walshCoeff f A = ∑ x : BitString n, if f x ^^ parityOn A x then (-1 : ℤ) else 1 := by
  rfl

/-- Real cast of `walshCoeff f A` equals `2 ^ n * fourierCoeff (signVal ∘ f) A` from
`CslibFrontier.Foundations.BooleanAnalysis.Fourier`. -/
theorem walshCoeff_cast_eq_fourierCoeff {n : ℕ} (f : BooleanFunction n) (A : Finset (Fin n)) :
    ((walshCoeff f A : ℤ) : ℝ) =
      (2 ^ n : ℝ) * fourierCoeff (fun x ↦ signVal (f x)) A := by
  rw [fourierCoeff_eq_sum, Fintype.card_fin]
  have hne : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hne]
  unfold walshCoeff
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [chi_eq_signVal_parityOn, ← signVal_xor]
  cases f x ^^ parityOn A x <;> simp [signVal]

/-- `walshCoeff f A = 2 ^ n - 2 * hammingDist f (parityOn A)`. -/
theorem walshCoeff_eq_sub_two_mul_hammingDist {n : ℕ} (f : BooleanFunction n)
    (A : Finset (Fin n)) :
    walshCoeff f A = (2 ^ n : ℤ) - 2 * (hammingDist f (parityOn A) : ℤ) := by
  have hR : ((walshCoeff f A : ℤ) : ℝ) =
      ((2 ^ n : ℤ) - 2 * (hammingDist f (parityOn A) : ℤ) : ℤ) := by
    rw [walshCoeff_cast_eq_fourierCoeff, fourierCoeff_signVal, Fintype.card_fin]
    have hne : (2 ^ n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  exact_mod_cast hR

/-- `|walshCoeff f A| ≤ 2 ^ n` for every Boolean function `f` and mask `A`. -/
theorem natAbs_walshCoeff_le {n : ℕ} (f : BooleanFunction n) (A : Finset (Fin n)) :
    (walshCoeff f A).natAbs ≤ 2 ^ n := by
  have hle : (hammingDist f (parityOn A) : ℕ) ≤ 2 ^ n := by
    have hc := hammingDist_le_card_fintype (x := f) (y := parityOn A)
    simpa only [BitString.card] using hc
  have hcast : ((2 ^ n : ℕ) : ℤ) = (2 ^ n : ℤ) := by norm_cast
  rw [walshCoeff_eq_sub_two_mul_hammingDist, ← hcast]
  omega

/-- Complement Hamming distance identity:
`hammingDist f (parityOn A) + hammingDist f (fun x ↦ !parityOn A x) = 2 ^ n`. -/
theorem hammingDist_add_hammingDist_not {n : ℕ} (f g : BooleanFunction n) :
    hammingDist f g + hammingDist f (fun x ↦ !g x) = 2 ^ n := by
  simp only [hammingDist]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
    (fun x ↦ f x ≠ g x)
  have hcompl :
      ({a : BitString n | ¬ f a ≠ g a} : Finset (BitString n)) =
        ({x : BitString n | f x ≠ !g x} : Finset (BitString n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    cases f x <;> cases g x <;> simp
  rw [hcompl] at hpart
  simpa only [Finset.card_univ, BitString.card] using hpart

/-- Exact relation between `2 ^ n - |W_f(A)|` and the closer of the two affine functions
`parityOn A` and `!parityOn A`. -/
theorem two_pow_sub_natAbs_walshCoeff {n : ℕ} (f : BooleanFunction n) (A : Finset (Fin n)) :
    2 ^ n - (walshCoeff f A).natAbs =
      2 * min (hammingDist f (parityOn A)) (hammingDist f (fun x ↦ !parityOn A x)) := by
  have hsum := hammingDist_add_hammingDist_not f (parityOn A)
  have hw := walshCoeff_eq_sub_two_mul_hammingDist f A
  have hcast : ((2 ^ n : ℕ) : ℤ) = (2 ^ n : ℤ) := by norm_cast
  rw [← hcast] at hw
  omega

/-- Peak absolute Walsh-Hadamard spectral value `W_max(f) = max_A |W_f(A)|`. -/
def walshMax {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup fun A : Finset (Fin n) ↦ (walshCoeff f A).natAbs

/-- Supremum characterization of `walshMax`. -/
theorem walshMax_eq_sup {n : ℕ} (f : BooleanFunction n) :
    walshMax f = Finset.univ.sup fun A : Finset (Fin n) ↦ (walshCoeff f A).natAbs := by
  rfl

/-- `|walshCoeff f A| ≤ walshMax f` for every mask `A`. -/
theorem natAbs_walshCoeff_le_walshMax {n : ℕ} (f : BooleanFunction n) (A : Finset (Fin n)) :
    (walshCoeff f A).natAbs ≤ walshMax f :=
  Finset.le_sup (f := fun B : Finset (Fin n) ↦ (walshCoeff f B).natAbs) (Finset.mem_univ A)

/-- `walshMax f ≤ 2 ^ n`. -/
theorem walshMax_le_two_pow {n : ℕ} (f : BooleanFunction n) : walshMax f ≤ 2 ^ n := by
  refine Finset.sup_le fun A _ ↦ natAbs_walshCoeff_le f A

/-- Existence of a mask `A` attaining `walshMax f`. -/
theorem exists_natAbs_walshCoeff_eq_walshMax {n : ℕ} (f : BooleanFunction n) :
    ∃ A : Finset (Fin n), (walshCoeff f A).natAbs = walshMax f := by
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin n)))
    Finset.univ_nonempty (fun B ↦ (walshCoeff f B).natAbs)
  exact ⟨A, hA.symm⟩

/-- `2 ∣ (2 ^ n - walshMax f)` for every `n`-bit Boolean function `f`. -/
theorem two_dvd_two_pow_sub_walshMax {n : ℕ} (f : BooleanFunction n) :
    2 ∣ (2 ^ n - walshMax f) := by
  obtain ⟨A, hA⟩ := exists_natAbs_walshCoeff_eq_walshMax f
  rw [← hA, two_pow_sub_natAbs_walshCoeff]
  exact dvd_mul_right 2 _

/-- Real nonlinearity from Equation (6) (`paper.md:287`):
`N_L(R) = (1 / 2) * (2 ^ n - W_max(R))`. -/
noncomputable def nonlinearity {n : ℕ} (f : BooleanFunction n) : ℝ :=
  (1 / 2 : ℝ) * ((2 ^ n : ℝ) - (walshMax f : ℝ))

/-- Exact natural-number nonlinearity `(2 ^ n - W_max(f)) / 2`. -/
def nonlinearityNat {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (2 ^ n - walshMax f) / 2

/-- Computation formula for `nonlinearityNat` in terms of `walshMax`. -/
theorem nonlinearityNat_eq_div {n : ℕ} (f : BooleanFunction n) :
    nonlinearityNat f = (2 ^ n - walshMax f) / 2 := by
  rfl

/-- Real nonlinearity equals the exact natural-number nonlinearity `nonlinearityNat f`. -/
theorem nonlinearity_eq_natCast {n : ℕ} (f : BooleanFunction n) :
    nonlinearity f = (nonlinearityNat f : ℝ) := by
  unfold nonlinearity nonlinearityNat
  have hle : walshMax f ≤ 2 ^ n := walshMax_le_two_pow f
  obtain ⟨k, hk⟩ := two_dvd_two_pow_sub_walshMax f
  have hdiv : (2 ^ n - walshMax f) / 2 = k := by omega
  rw [hdiv]
  have hsub : (2 ^ n : ℝ) - (walshMax f : ℝ) = ((2 ^ n - walshMax f : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsub, hk]
  push_cast
  ring

/-- Distance lower bound: `nonlinearityNat f` is at most the Hamming distance from `f` to every
affine Boolean function `x ↦ c ^^ parityOn A x`. -/
theorem nonlinearityNat_le_affine_hammingDist {n : ℕ} (f : BooleanFunction n)
    (c : Bool) (A : Finset (Fin n)) :
    nonlinearityNat f ≤ hammingDist f (fun x ↦ c ^^ parityOn A x) := by
  unfold nonlinearityNat
  have hle := natAbs_walshCoeff_le_walshMax f A
  have h2 := two_pow_sub_natAbs_walshCoeff f A
  have hsub : 2 ^ n - walshMax f ≤ 2 ^ n - (walshCoeff f A).natAbs := Nat.sub_le_sub_left hle _
  set d₁ := hammingDist f (parityOn A)
  set d₂ := hammingDist f (fun x ↦ !parityOn A x)
  cases c
  · have heq : (fun x ↦ false ^^ parityOn A x) = parityOn A := by funext x; simp
    rw [heq]
    change (2 ^ n - walshMax f) / 2 ≤ d₁
    have hmin : min d₁ d₂ ≤ d₁ := min_le_left _ _
    omega
  · have heq : (fun x ↦ true ^^ parityOn A x) = (fun x ↦ !parityOn A x) := by funext x; simp
    rw [heq]
    change (2 ^ n - walshMax f) / 2 ≤ d₂
    have hmin : min d₁ d₂ ≤ d₂ := min_le_right _ _
    omega

/-- Attainment: some affine Boolean function `x ↦ c ^^ parityOn A x` achieves Hamming distance
exactly `nonlinearityNat f` from `f`. -/
theorem exists_affine_hammingDist_eq_nonlinearityNat {n : ℕ} (f : BooleanFunction n) :
    ∃ (c : Bool) (A : Finset (Fin n)),
      hammingDist f (fun x ↦ c ^^ parityOn A x) = nonlinearityNat f := by
  obtain ⟨A, hA⟩ := exists_natAbs_walshCoeff_eq_walshMax f
  have h2 := two_pow_sub_natAbs_walshCoeff f A
  rw [hA] at h2
  set d₁ := hammingDist f (parityOn A)
  set d₂ := hammingDist f (fun x ↦ !parityOn A x)
  by_cases hle : d₁ ≤ d₂
  · refine ⟨false, A, ?_⟩
    have heq : (fun x ↦ false ^^ parityOn A x) = parityOn A := by funext x; simp
    rw [heq]
    change d₁ = (2 ^ n - walshMax f) / 2
    rw [min_eq_left hle] at h2
    omega
  · refine ⟨true, A, ?_⟩
    have heq : (fun x ↦ true ^^ parityOn A x) = (fun x ↦ !parityOn A x) := by funext x; simp
    rw [heq]
    change d₂ = (2 ^ n - walshMax f) / 2
    rw [min_eq_right (le_of_not_ge hle)] at h2
    omega

/-- Every affine Boolean function `x ↦ c ^^ parityOn A x` has nonlinearity `0`. -/
theorem nonlinearityNat_affine_eq_zero {n : ℕ} (c : Bool) (A : Finset (Fin n)) :
    nonlinearityNat (fun x : BitString n ↦ c ^^ parityOn A x) = 0 := by
  have hle := nonlinearityNat_le_affine_hammingDist (fun x : BitString n ↦ c ^^ parityOn A x) c A
  rw [hammingDist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Parseval identity for integer Walsh-Hadamard coefficients:
`∑_A |W_f(A)|^2 = (2 ^ n)^2`. -/
theorem sum_walshCoeff_sq {n : ℕ} (f : BooleanFunction n) :
    ∑ A : Finset (Fin n), (walshCoeff f A).natAbs ^ 2 = (2 ^ n) ^ 2 := by
  have hR : ((∑ A : Finset (Fin n), (walshCoeff f A).natAbs ^ 2 : ℕ) : ℝ) =
      (((2 ^ n) ^ 2 : ℕ) : ℝ) := by
    have hparseval := sum_fourierCoeff_sq_signVal f
    have hmul : (2 ^ n : ℝ) ^ 2 * ∑ A : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (f x)) A ^ 2 = (2 ^ n : ℝ) ^ 2 := by
      rw [hparseval, mul_one]
    rw [Finset.mul_sum] at hmul
    push_cast
    rw [← hmul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hcast := walshCoeff_cast_eq_fourierCoeff f A
    have habs : ((walshCoeff f A).natAbs : ℝ) ^ 2 = ((walshCoeff f A : ℤ) : ℝ) ^ 2 := by
      rcases Int.natAbs_eq (walshCoeff f A) with h | h
      · have hR' : ((walshCoeff f A : ℤ) : ℝ) = ((walshCoeff f A).natAbs : ℝ) := by
          simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
        rw [hR']
      · have hR' : ((walshCoeff f A : ℤ) : ℝ) = -((walshCoeff f A).natAbs : ℝ) := by
          simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
        rw [hR', neg_sq]
    rw [habs, hcast]
    ring
  exact_mod_cast hR

/-- Covering radius lower bound on peak Walsh spectrum: `2 ^ n ≤ (walshMax f)^2`. -/
theorem two_pow_le_walshMax_sq {n : ℕ} (f : BooleanFunction n) :
    2 ^ n ≤ walshMax f ^ 2 := by
  have hsum : (2 ^ n) ^ 2 ≤ 2 ^ n * walshMax f ^ 2 := by
    calc (2 ^ n) ^ 2
        = ∑ A : Finset (Fin n), (walshCoeff f A).natAbs ^ 2 := (sum_walshCoeff_sq f).symm
      _ ≤ ∑ _A : Finset (Fin n), walshMax f ^ 2 := by
          refine Finset.sum_le_sum fun A _ ↦
            Nat.pow_le_pow_left (natAbs_walshCoeff_le_walshMax f A) 2
      _ = 2 ^ n * walshMax f ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            smul_eq_mul]
  have hpos : 0 < 2 ^ n := by positivity
  rw [sq] at hsum
  exact Nat.le_of_mul_le_mul_left hsum hpos

/-- Universal covering-radius upper bound for 8-bit Boolean functions: `nonlinearityNat f ≤ 120`. -/
theorem nonlinearityNat_le_120 (f : BooleanFunction 8) :
    nonlinearityNat f ≤ 120 := by
  have hsq : 256 ≤ walshMax f ^ 2 := by simpa using two_pow_le_walshMax_sq f
  have h16 : 16 ≤ walshMax f := by nlinarith
  unfold nonlinearityNat
  omega

/-- Balanced 8-bit Boolean functions (`walshCoeff f ∅ = 0`) have Walsh coefficients divisible by
`4`, yielding the sharper upper bound `nonlinearityNat f ≤ 118`. -/
theorem nonlinearityNat_le_118_of_balanced {f : BooleanFunction 8}
    (hbal : walshCoeff f ∅ = 0) :
    nonlinearityNat f ≤ 118 := by
  have hsum_erase : ∑ A ∈ (Finset.univ : Finset (Finset (Fin 8))).erase ∅,
      (walshCoeff f A).natAbs ^ 2 = 256 ^ 2 := by
    have h := sum_walshCoeff_sq f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 8))), hbal] at h
    simpa using h
  have hcard_erase : ((Finset.univ : Finset (Finset (Fin 8))).erase ∅).card = 255 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    norm_num
  have h255 : 256 ^ 2 ≤ 255 * walshMax f ^ 2 := by
    calc 256 ^ 2
        = ∑ A ∈ (Finset.univ : Finset (Finset (Fin 8))).erase ∅,
            (walshCoeff f A).natAbs ^ 2 :=
          hsum_erase.symm
      _ ≤ ∑ _A ∈ (Finset.univ : Finset (Finset (Fin 8))).erase ∅, walshMax f ^ 2 :=
          Finset.sum_le_sum fun A _ ↦
            Nat.pow_le_pow_left (natAbs_walshCoeff_le_walshMax f A) 2
      _ = 255 * walshMax f ^ 2 := by
          rw [Finset.sum_const, hcard_erase, smul_eq_mul]
  have h17 : 17 ≤ walshMax f := by nlinarith
  have hdvd4 : ∀ A : Finset (Fin 8), 4 ∣ (walshCoeff f A).natAbs := by
    intro A
    by_cases hA : A = ∅
    · subst hA
      simp [hbal]
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have hcard_f : #{x : BitString 8 | f x = true} = 128 := by
        have hw0 := walshCoeff_eq_sub_two_mul_hammingDist f ∅
        rw [hbal] at hw0
        have hhd : hammingDist f (parityOn ∅) = #{x : BitString 8 | f x = true} := by
          simp [hammingDist, parityOn_empty]
        omega
      have hcard_p : #{x : BitString 8 | parityOn A x = true} = 128 := by
        simpa using card_filter_parityOn_eq hne true
      have heven_hd : 2 ∣ hammingDist f (parityOn A) := by
        let X : Finset (BitString 8) := {x | f x = true}
        let Y : Finset (BitString 8) := {x | parityOn A x = true}
        have hhd_eq : hammingDist f (parityOn A) = #(symmDiff X Y) := by
          refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [X, Y, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
            cases hfx : f x <;> cases hpx : parityOn A x <;> simp_all
          · intro x hx
            refine ⟨x, ?_, rfl⟩
            simp only [X, Y, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
              true_and] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases hfx : f x <;> cases hpx : parityOn A x <;> simp_all
        have hsymm : #(symmDiff X Y) + 2 * #(X ∩ Y) = #X + #Y := by
          have h1 := Finset.card_sdiff_add_card_inter X Y
          have h2 := Finset.card_sdiff_add_card_inter Y X
          have hdisj : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff
          have h3 : #(symmDiff X Y) = #(X \ Y) + #(Y \ X) := by
            rw [symmDiff_def]
            exact Finset.card_union_of_disjoint hdisj
          rw [Finset.inter_comm] at h2
          omega
        have hX : #X = 128 := hcard_f
        have hY : #Y = 128 := hcard_p
        omega
      have hw := walshCoeff_eq_sub_two_mul_hammingDist f A
      obtain ⟨m, hm⟩ := heven_hd
      omega
  obtain ⟨A, hA⟩ := exists_natAbs_walshCoeff_eq_walshMax f
  have h4w : 4 ∣ walshMax f := by rw [← hA]; exact hdvd4 A
  have h20 : 20 ≤ walshMax f := by omega
  unfold nonlinearityNat
  omega

/-- Every nonzero linear combination of component functions of a bijective S-box is balanced
(`walshCoeff _ ∅ = 0`). -/
theorem walshCoeff_empty_of_bijective {n : ℕ} (S : Equiv.Perm (BitString n))
    {B : Finset (Fin n)} (hB : B.Nonempty) :
    walshCoeff (fun x ↦ parityOn B (S x)) ∅ = 0 := by
  unfold walshCoeff
  simp only [parityOn_empty, Bool.xor_false]
  rw [Fintype.sum_equiv S _ (fun y ↦ if parityOn B y then (-1 : ℤ) else 1) (fun _ ↦ rfl)]
  have hsplit : ∑ y : BitString n, (if parityOn B y then (-1 : ℤ) else 1) =
      (#{y : BitString n | parityOn B y = false} : ℤ) -
      (#{y : BitString n | parityOn B y = true} : ℤ) := by
    have hite : ∀ y : BitString n, (if parityOn B y then (-1 : ℤ) else 1) =
        (if parityOn B y = false then (1 : ℤ) else 0) -
        (if parityOn B y = true then (1 : ℤ) else 0) := by
      intro y
      cases parityOn B y <;> norm_num
    simp only [hite, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [hsplit, card_filter_parityOn_eq hB false, card_filter_parityOn_eq hB true, sub_self]

/-- Invariance of Walsh spectrum under input coordinate relabeling `e : Equiv.Perm (Fin n)`. -/
theorem walshCoeff_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (f : BooleanFunction n)
    (A : Finset (Fin n)) :
    walshCoeff (fun x : BitString n ↦ f fun j ↦ x (e.symm j)) A =
      walshCoeff f (A.map e.toEmbedding) := by
  have hR : ((walshCoeff (fun x : BitString n ↦ f fun j ↦ x (e.symm j)) A : ℤ) : ℝ) =
      ((walshCoeff f (A.map e.toEmbedding) : ℤ) : ℝ) := by
    rw [walshCoeff_cast_eq_fourierCoeff, walshCoeff_cast_eq_fourierCoeff]
    congr 1
    exact fourierCoeff_comp_arrowCongr e (fun x ↦ signVal (f x)) A
  exact_mod_cast hR

/-- Invariance of `walshMax` under input coordinate permutation `e : Equiv.Perm (Fin n)`. -/
theorem walshMax_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (f : BooleanFunction n) :
    walshMax (fun x : BitString n ↦ f fun j ↦ x (e.symm j)) = walshMax f := by
  unfold walshMax
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun A _ ↦ ?_
    rw [walshCoeff_comp_perm]
    exact Finset.le_sup (f := fun B : Finset (Fin n) ↦ (walshCoeff f B).natAbs) (Finset.mem_univ _)
  · refine Finset.sup_le fun B _ ↦ ?_
    have hpre : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
      ext i
      simp
    have hle := Finset.le_sup (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun A ↦ (walshCoeff (fun x : BitString n ↦ f fun j ↦ x (e.symm j)) A).natAbs)
      (Finset.mem_univ (B.map e.symm.toEmbedding))
    rwa [walshCoeff_comp_perm, hpre] at hle

/-- Invariance of `nonlinearityNat` under input coordinate permutation. -/
theorem nonlinearityNat_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (f : BooleanFunction n) :
    nonlinearityNat (fun x : BitString n ↦ f fun j ↦ x (e.symm j)) = nonlinearityNat f := by
  unfold nonlinearityNat
  rw [walshMax_comp_perm]

/-- Invariance of real `nonlinearity` under input coordinate permutation. -/
theorem nonlinearity_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (f : BooleanFunction n) :
    nonlinearity (fun x : BitString n ↦ f fun j ↦ x (e.symm j)) = nonlinearity f := by
  rw [nonlinearity_eq_natCast, nonlinearity_eq_natCast, nonlinearityNat_comp_perm]

/-! ### Section IV.B: Fixed Points and Opposite Fixed Points -/

/-- An S-box `S` has no fixed points if `S x ≠ x` for all `x`. -/
def HasNoFixedPoints {n : ℕ} (S : BitString n → BitString n) : Prop :=
  ∀ x : BitString n, S x ≠ x

/-- Characterization of `HasNoFixedPoints`. -/
theorem hasNoFixedPoints_iff {n : ℕ} (S : BitString n → BitString n) :
    HasNoFixedPoints S ↔ ∀ x : BitString n, S x ≠ x := by
  rfl

/-- An S-box `S` has no opposite fixed points if `S x ≠ (fun i ↦ !x i)` for all `x`. -/
def HasNoOppositeFixedPoints {n : ℕ} (S : BitString n → BitString n) : Prop :=
  ∀ x : BitString n, S x ≠ fun i ↦ !x i

/-- Characterization of `HasNoOppositeFixedPoints`. -/
theorem hasNoOppositeFixedPoints_iff {n : ℕ} (S : BitString n → BitString n) :
    HasNoOppositeFixedPoints S ↔ ∀ x : BitString n, S x ≠ fun i ↦ !x i := by
  rfl

/-! ### Section IV.C: Strict Avalanche Criterion (SAC) -/

/-- Entry `(i, j)` of the SAC dependency matrix of `S`: the probability over uniform `x` that
flipping input bit `i` flips output bit `j`, defined directly via `Cslib.BitString.influence`. -/
noncomputable def sacEntry {n : ℕ} (S : BitString n → BitString n) (i j : Fin n) : ℝ :=
  influence i (fun x ↦ signVal (S x j))

/-- Exact counting formula for `sacEntry S i j`. -/
theorem sacEntry_eq_card_div {n : ℕ} (S : BitString n → BitString n) (i j : Fin n) :
    sacEntry S i j =
      (#{x : BitString n | S (Function.update x i (!x i)) j ≠ S x j} : ℝ) / (2 ^ n : ℝ) := by
  unfold sacEntry
  rw [influence_signVal, Fintype.expect_eq_sum_div_card, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat]
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : S (Function.update x i (!x i)) j = S x j <;> simp [h]

/-- `0 ≤ sacEntry S i j`. -/
theorem sacEntry_nonneg {n : ℕ} (S : BitString n → BitString n) (i j : Fin n) :
    0 ≤ sacEntry S i j :=
  influence_nonneg i _

/-- `sacEntry S i j ≤ 1`. -/
theorem sacEntry_le_one {n : ℕ} (S : BitString n → BitString n) (i j : Fin n) :
    sacEntry S i j ≤ 1 :=
  influence_signVal_le_one (fun x ↦ S x j) i

/-- Average SAC value across all `n × n` input/output bit pairs. -/
noncomputable def sacAverage {n : ℕ} (S : BitString n → BitString n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, sacEntry S i j) / ((n * n : ℕ) : ℝ)

/-- Summation formula for `sacAverage`. -/
theorem sacAverage_eq_sum_div {n : ℕ} (S : BitString n → BitString n) :
    sacAverage S = (∑ i : Fin n, ∑ j : Fin n, sacEntry S i j) / ((n * n : ℕ) : ℝ) := by
  rfl

/-- SAC offset `|sacAverage S - 1/2|` (Table 1 and Section IV.C). -/
noncomputable def sacOffset {n : ℕ} (S : BitString n → BitString n) : ℝ :=
  |sacAverage S - 1 / 2|

/-- Distance-from-half formula for `sacOffset`. -/
theorem sacOffset_eq_abs {n : ℕ} (S : BitString n → BitString n) :
    sacOffset S = |sacAverage S - 1 / 2| := by
  rfl

/-- Input coordinate relabeling `e : Equiv.Perm (Fin n)` permutes the rows of the SAC dependency
matrix: `sacEntry (S ∘ e⁻¹) i j = sacEntry S (e i) j`. -/
theorem sacEntry_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (S : BitString n → BitString n)
    (i j : Fin n) :
    sacEntry (fun x ↦ S fun k ↦ x (e.symm k)) i j = sacEntry S (e i) j :=
  influence_comp_arrowCongr e i (fun x ↦ signVal (S x j))

/-- `sacAverage` is invariant under input coordinate permutations. -/
theorem sacAverage_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (S : BitString n → BitString n) :
    sacAverage (fun x ↦ S fun k ↦ x (e.symm k)) = sacAverage S := by
  unfold sacAverage
  congr 1
  simp only [sacEntry_comp_perm]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- `sacOffset` is invariant under input coordinate permutations. -/
theorem sacOffset_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (S : BitString n → BitString n) :
    sacOffset (fun x ↦ S fun k ↦ x (e.symm k)) = sacOffset S := by
  unfold sacOffset
  rw [sacAverage_comp_perm]

/-! ### Section IV.E: Bit Independence Criterion — Nonlinearity (BIC-NL) -/

/-- Entry `(j, k)` of the BIC-NL matrix (Table 8, Section IV.E): `0` on the diagonal `j = k`, and
`nonlinearity (x ↦ S x j ^^ S x k)` for `j ≠ k`. -/
noncomputable def bicNLEntry {n : ℕ} (S : BitString n → BitString n) (j k : Fin n) : ℝ :=
  if j = k then 0 else nonlinearity (fun x ↦ S x j ^^ S x k)

/-- Exact natural-number BIC-NL matrix entry. -/
def bicNLEntryNat {n : ℕ} (S : BitString n → BitString n) (j k : Fin n) : ℕ :=
  if j = k then 0 else nonlinearityNat (fun x ↦ S x j ^^ S x k)

/-- `bicNLEntry S j k = (bicNLEntryNat S j k : ℝ)`. -/
theorem bicNLEntry_eq_natCast {n : ℕ} (S : BitString n → BitString n) (j k : Fin n) :
    bicNLEntry S j k = (bicNLEntryNat S j k : ℝ) := by
  unfold bicNLEntry bicNLEntryNat
  split_ifs
  · simp
  · exact nonlinearity_eq_natCast _

/-- Diagonal entries of the BIC-NL matrix vanish. -/
@[simp] theorem bicNLEntryNat_self {n : ℕ} (S : BitString n → BitString n) (j : Fin n) :
    bicNLEntryNat S j j = 0 := by
  simp [bicNLEntryNat]

/-- The BIC-NL matrix is symmetric. -/
theorem bicNLEntryNat_symm {n : ℕ} (S : BitString n → BitString n) (j k : Fin n) :
    bicNLEntryNat S j k = bicNLEntryNat S k j := by
  unfold bicNLEntryNat
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hfun : (fun x : BitString n ↦ S x j ^^ S x k) = (fun x ↦ S x k ^^ S x j) :=
      funext fun x ↦ Bool.xor_comm _ _
    rw [hfun]

/-- Off-diagonal evaluation of `bicNLEntryNat`. -/
theorem bicNLEntryNat_of_ne {n : ℕ} (S : BitString n → BitString n) {j k : Fin n} (h : j ≠ k) :
    bicNLEntryNat S j k = nonlinearityNat (fun x ↦ S x j ^^ S x k) := by
  simp [bicNLEntryNat, h]

/-- Average off-diagonal BIC-NL value across all `n * (n - 1)` distinct output bit pairs. -/
noncomputable def bicNLAverage {n : ℕ} (S : BitString n → BitString n) : ℝ :=
  (∑ j : Fin n, ∑ k : Fin n, bicNLEntry S j k) / ((n * (n - 1) : ℕ) : ℝ)

/-- Summation formula for `bicNLAverage`. -/
theorem bicNLAverage_eq_sum_div {n : ℕ} (S : BitString n → BitString n) :
    bicNLAverage S = (∑ j : Fin n, ∑ k : Fin n, bicNLEntry S j k) / ((n * (n - 1) : ℕ) : ℝ) := by
  rfl

/-- Every entry of the BIC-NL matrix is invariant under input coordinate permutations. -/
theorem bicNLEntryNat_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (S : BitString n → BitString n)
    (j k : Fin n) :
    bicNLEntryNat (fun x ↦ S fun m ↦ x (e.symm m)) j k = bicNLEntryNat S j k := by
  unfold bicNLEntryNat
  split_ifs
  · rfl
  · exact nonlinearityNat_comp_perm e (fun x ↦ S x j ^^ S x k)

/-- `bicNLAverage` is invariant under input coordinate permutations. -/
theorem bicNLAverage_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (S : BitString n → BitString n) :
    bicNLAverage (fun x ↦ S fun m ↦ x (e.symm m)) = bicNLAverage S := by
  unfold bicNLAverage
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bicNLEntry_eq_natCast, bicNLEntry_eq_natCast, bicNLEntryNat_comp_perm]

/-! ### Equation (8): Differential Uniformity (DU) and Differential Probability (DP) -/

/-- Difference Distribution Table (DDT) entry `#{x | S(x) ⊕ S(x ⊕ dx) = dy}`. -/
def ddtEntry {n : ℕ} (S : BitString n → BitString n) (dx dy : BitString n) : ℕ :=
  #{x : BitString n | S x + S (x + dx) = dy}

/-- Counting formula for `ddtEntry`. -/
theorem ddtEntry_eq_card {n : ℕ} (S : BitString n → BitString n) (dx dy : BitString n) :
    ddtEntry S dx dy = #{x : BitString n | S x + S (x + dx) = dy} := by
  rfl

/-- Row maximum of the DDT at input difference `dx`: `max_{dy} DDT(dx, dy)`. -/
def ddtRowMax {n : ℕ} (S : BitString n → BitString n) (dx : BitString n) : ℕ :=
  Finset.univ.sup fun dy : BitString n ↦ ddtEntry S dx dy

/-- Supremum characterization of `ddtRowMax`. -/
theorem ddtRowMax_eq_sup {n : ℕ} (S : BitString n → BitString n) (dx : BitString n) :
    ddtRowMax S dx = Finset.univ.sup fun dy : BitString n ↦ ddtEntry S dx dy := by
  rfl

/-- Differential uniformity from Equation (8) (`paper.md:381`):
`DU(S) = max_{dx ≠ 0, dy} #{x | S(x) ⊕ S(x ⊕ dx) = dy}`. -/
def differentialUniformity {n : ℕ} (S : BitString n → BitString n) : ℕ :=
  (Finset.univ.erase (0 : BitString n)).sup (ddtRowMax S)

/-- Supremum characterization of `differentialUniformity`. -/
theorem differentialUniformity_eq_sup {n : ℕ} (S : BitString n → BitString n) :
    differentialUniformity S = (Finset.univ.erase (0 : BitString n)).sup (ddtRowMax S) := by
  rfl

/-- Differential approximation probability `DP(S) = DU(S) / 2 ^ n` (Table 2, Section IV.D). -/
noncomputable def differentialProb {n : ℕ} (S : BitString n → BitString n) : ℝ :=
  (differentialUniformity S : ℝ) / (2 ^ n : ℝ)

/-- Ratio formula for `differentialProb`. -/
theorem differentialProb_eq_div {n : ℕ} (S : BitString n → BitString n) :
    differentialProb S = (differentialUniformity S : ℝ) / (2 ^ n : ℝ) := by
  rfl

private theorem even_card_of_fpf_involution {α : Type*}
    (f : α → α) (s : Finset α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hfpf : ∀ x ∈ s, f x ≠ x) (hinv : ∀ x ∈ s, f (f x) = x) :
    Even s.card := by
  classical
  suffices h : ∀ k, ∀ t : Finset α, t.card = k →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f x ≠ x) → (∀ x ∈ t, f (f x) = x) → Even t.card from
    h s.card s rfl hmem hfpf hinv
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t hk hmem' hfpf' hinv'
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, rfl⟩
    · have hfx : f x ∈ t := hmem' x hx
      have hne : f x ≠ x := hfpf' x hx
      let t' := (t.erase x).erase (f x)
      have hfx_er : f x ∈ t.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard1 : (t.erase x).card + 1 = t.card := Finset.card_erase_add_one hx
      have hcard2 : t'.card + 1 = (t.erase x).card := Finset.card_erase_add_one hfx_er
      have ht'_lt : t'.card < k := by omega
      have hmem'' : ∀ y ∈ t', f y ∈ t' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hyt : y ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        refine Finset.mem_erase.mpr ⟨fun h ↦ hy2 (by rw [← hinv' y hyt, h, hinv' x hx]), ?_⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hy1 (by rw [← hinv' y hyt, h]), hmem' y hyt⟩
      have hfpf'' : ∀ y ∈ t', f y ≠ y := fun y hy ↦
        hfpf' y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      have hinv'' : ∀ y ∈ t', f (f y) = y := fun y hy ↦
        hinv' y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      obtain ⟨m, hm⟩ := ih t'.card ht'_lt t' rfl hmem'' hfpf'' hinv''
      refine ⟨m + 1, ?_⟩
      omega

/-- Every DDT entry for a nonzero input difference `dx ≠ 0` is even, because `x ↦ x + dx` is a
fixed-point-free involution on the solution set. -/
theorem even_ddtEntry {n : ℕ} (S : BitString n → BitString n) {dx : BitString n}
    (hdx : dx ≠ 0) (dy : BitString n) :
    Even (ddtEntry S dx dy) := by
  unfold ddtEntry
  let s : Finset (BitString n) := {x | S x + S (x + dx) = dy}
  refine even_card_of_fpf_involution (fun x ↦ x + dx) s ?_ ?_ ?_
  · intro x hx
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [BitString.add_cancel_right, add_comm]
    exact hx
  · intro x _ hfix
    have h0 : dx = 0 := by
      have := congrArg (x + ·) hfix
      simp only [BitString.add_cancel_left, BitString.add_self] at this
      exact this
    exact hdx h0
  · intro x _
    exact BitString.add_cancel_right x dx

/-- Each row of the DDT sums to `2 ^ n`. -/
theorem sum_ddtEntry {n : ℕ} (S : BitString n → BitString n) (dx : BitString n) :
    ∑ dy : BitString n, ddtEntry S dx dy = 2 ^ n := by
  unfold ddtEntry
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ x : BitString n,
      (∑ dy : BitString n, if S x + S (x + dx) = dy then 1 else 0) = 1 := fun x ↦ by
    simp
  simp only [hinner, Finset.sum_const, Finset.card_univ, BitString.card, smul_eq_mul, mul_one]

/-- Universal APN lower bound: every `n × n` S-box with `n ≥ 1` has
`differentialUniformity S ≥ 2`. -/
theorem two_le_differentialUniformity {n : ℕ} (hn : 1 ≤ n) (S : BitString n → BitString n) :
    2 ≤ differentialUniformity S := by
  let dx : BitString n := Pi.single ⟨0, hn⟩ true
  have hdx : dx ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hn⟩
    simp [dx, Bool.zero_eq_false] at hval
  have hsum := sum_ddtEntry S dx
  have hex : ∃ dy : BitString n, 0 < ddtEntry S dx dy := by
    by_contra hall
    push Not at hall
    have hzero : ∑ dy : BitString n, ddtEntry S dx dy = 0 :=
      Finset.sum_eq_zero fun dy _ ↦ Nat.eq_zero_of_le_zero (hall dy)
    have hpos : 0 < 2 ^ n := by positivity
    omega
  obtain ⟨dy, hpos⟩ := hex
  obtain ⟨k, hk⟩ := even_ddtEntry S hdx dy
  have h2 : 2 ≤ ddtEntry S dx dy := by omega
  have hrow : ddtEntry S dx dy ≤ ddtRowMax S dx :=
    Finset.le_sup (f := fun y ↦ ddtEntry S dx y) (Finset.mem_univ dy)
  have hdu : ddtRowMax S dx ≤ differentialUniformity S :=
    Finset.le_sup (f := ddtRowMax S) (Finset.mem_erase.mpr ⟨hdx, Finset.mem_univ dx⟩)
  omega

/-- Input coordinate relabeling `e : Equiv.Perm (Fin n)` permutes DDT rows:
`ddtEntry (S ∘ e⁻¹) dx dy = ddtEntry S (dx ∘ e⁻¹) dy`. -/
theorem ddtEntry_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (S : BitString n → BitString n)
    (dx dy : BitString n) :
    ddtEntry (fun x ↦ S fun k ↦ x (e.symm k)) dx dy =
      ddtEntry S (fun k ↦ dx (e.symm k)) dy := by
  unfold ddtEntry
  let φ : BitString n ≃ BitString n := e.arrowCongr (Equiv.refl Bool)
  refine Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact φ.injective h
  · intro y hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hfun : ∀ k, (φ.symm y + dx) (e.symm k) = (y + fun j ↦ dx (e.symm j)) k := fun k ↦ by
      simp [φ, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
    have hfun0 : (fun k ↦ φ.symm y (e.symm k)) = y := funext fun k ↦ by
      simp [φ, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
    simpa only [hfun0, funext hfun] using hy

/-- `ddtRowMax (S ∘ e⁻¹) dx = ddtRowMax S (dx ∘ e⁻¹)`. -/
theorem ddtRowMax_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (S : BitString n → BitString n)
    (dx : BitString n) :
    ddtRowMax (fun x ↦ S fun k ↦ x (e.symm k)) dx = ddtRowMax S (fun k ↦ dx (e.symm k)) := by
  unfold ddtRowMax
  refine Finset.sup_congr rfl fun dy _ ↦ ddtEntry_comp_perm e S dx dy

/-- `differentialUniformity` is invariant under input coordinate permutations. -/
theorem differentialUniformity_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n))
    (S : BitString n → BitString n) :
    differentialUniformity (fun x ↦ S fun k ↦ x (e.symm k)) = differentialUniformity S := by
  unfold differentialUniformity
  let φ : BitString n ≃ BitString n := e.arrowCongr (Equiv.refl Bool)
  have hφ0 : φ 0 = 0 := funext fun _ ↦ rfl
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun dx hdx ↦ ?_
    rw [ddtRowMax_comp_perm]
    have hne : φ dx ≠ 0 := fun h ↦ (Finset.mem_erase.mp hdx).1 (φ.injective (h.trans hφ0.symm))
    exact Finset.le_sup (f := ddtRowMax S) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  · refine Finset.sup_le fun dy hdy ↦ ?_
    have hne : φ.symm dy ≠ 0 := fun h ↦ by
      have h0 : dy = 0 := by simpa [hφ0] using congrArg φ h
      exact (Finset.mem_erase.mp hdy).1 h0
    have hle := Finset.le_sup (s := Finset.univ.erase (0 : BitString n))
      (f := ddtRowMax (fun x ↦ S fun k ↦ x (e.symm k)))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    rw [ddtRowMax_comp_perm] at hle
    have hback : (fun k ↦ φ.symm dy (e.symm k)) = dy := funext fun k ↦ by
      simp [φ, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
    rwa [hback] at hle

/-- `differentialProb` is invariant under input coordinate permutations. -/
theorem differentialProb_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n))
    (S : BitString n → BitString n) :
    differentialProb (fun x ↦ S fun k ↦ x (e.symm k)) = differentialProb S := by
  unfold differentialProb
  rw [differentialUniformity_comp_perm]

/-! ### Table 2: Linear Approximation Probability (LP) -/

/-- Linear approximation bias `|#{x | ⟨A, x⟩ = ⟨B, S(x)⟩} / 2^n - 1/2|` for masks `A, B`. -/
noncomputable def linearBias {n : ℕ} (S : BitString n → BitString n)
    (A B : Finset (Fin n)) : ℝ :=
  |(#{x : BitString n | parityOn A x = parityOn B (S x)} : ℝ) / (2 ^ n : ℝ) - 1 / 2|

/-- Exact Walsh-Fourier characterization of linear approximation bias:
`linearBias S A B = |walshCoeff (parityOn B ∘ S) A| / 2^(n + 1)`. -/
theorem linearBias_eq_natAbs_walshCoeff_div {n : ℕ} (S : BitString n → BitString n)
    (A B : Finset (Fin n)) :
    linearBias S A B =
      ((walshCoeff (fun x ↦ parityOn B (S x)) A).natAbs : ℝ) / (2 ^ (n + 1) : ℝ) := by
  unfold linearBias
  have hagree : #{x : BitString n | parityOn A x = parityOn B (S x)} +
      hammingDist (fun x ↦ parityOn B (S x)) (parityOn A) = 2 ^ n := by
    simp only [hammingDist]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (fun x ↦ parityOn A x = parityOn B (S x))
    have hneq :
        ({a : BitString n | ¬ parityOn A a = parityOn B (S a)} : Finset (BitString n)) =
          ({x : BitString n | parityOn B (S x) ≠ parityOn A x} : Finset (BitString n)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    rw [hneq] at hpart
    simpa only [Finset.card_univ, BitString.card] using hpart
  have hw := walshCoeff_eq_sub_two_mul_hammingDist (fun x ↦ parityOn B (S x)) A
  have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 ^ n : ℤ) := by norm_cast
  have hne : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hrel : (#{x : BitString n | parityOn A x = parityOn B (S x)} : ℝ) / (2 ^ n : ℝ) - 1 / 2 =
      ((walshCoeff (fun x ↦ parityOn B (S x)) A : ℤ) : ℝ) / (2 ^ (n + 1) : ℝ) := by
    have hint : (2 * (#{x : BitString n | parityOn A x = parityOn B (S x)} : ℤ) -
        ((2 ^ n : ℕ) : ℤ)) = walshCoeff (fun x ↦ parityOn B (S x)) A := by
      rw [← hcast2] at hw
      omega
    have hcast : ((2 * (#{x : BitString n | parityOn A x = parityOn B (S x)} : ℤ) -
        ((2 ^ n : ℕ) : ℤ) : ℤ) : ℝ) = ((walshCoeff (fun x ↦ parityOn B (S x)) A : ℤ) : ℝ) := by
      exact_mod_cast hint
    push_cast at hcast
    rw [← hcast, pow_succ]
    field_simp [hne]
  have habs_cast : |((walshCoeff (fun x ↦ parityOn B (S x)) A : ℤ) : ℝ)| =
      ((walshCoeff (fun x ↦ parityOn B (S x)) A).natAbs : ℝ) := by
    rcases Int.natAbs_eq (walshCoeff (fun x ↦ parityOn B (S x)) A) with h | h
    · have hR' : ((walshCoeff (fun x ↦ parityOn B (S x)) A : ℤ) : ℝ) =
          ((walshCoeff (fun x ↦ parityOn B (S x)) A).natAbs : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
      rw [hR', abs_of_nonneg (Nat.cast_nonneg _)]
    · have hR' : ((walshCoeff (fun x ↦ parityOn B (S x)) A : ℤ) : ℝ) =
          -((walshCoeff (fun x ↦ parityOn B (S x)) A).natAbs : ℝ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
      rw [hR', abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hrel, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1)), habs_cast]

/-- Peak nontrivial Walsh correlation `max_{A ≠ ∅, B ≠ ∅} |W_{⟨B, S⟩}(A)|`. -/
def maxLinearWalsh {n : ℕ} (S : BitString n → BitString n) : ℕ :=
  (Finset.univ.erase (∅ : Finset (Fin n))).sup fun B ↦
    (Finset.univ.erase (∅ : Finset (Fin n))).sup fun A ↦
      (walshCoeff (fun x ↦ parityOn B (S x)) A).natAbs

/-- Supremum characterization of `maxLinearWalsh`. -/
theorem maxLinearWalsh_eq_sup {n : ℕ} (S : BitString n → BitString n) :
    maxLinearWalsh S =
      (Finset.univ.erase (∅ : Finset (Fin n))).sup fun B ↦
        (Finset.univ.erase (∅ : Finset (Fin n))).sup fun A ↦
          (walshCoeff (fun x ↦ parityOn B (S x)) A).natAbs := by
  rfl

/-- Linear approximation probability `LP(S) = max_{A ≠ ∅, B ≠ ∅} linearBias S A B` (Table 2),
expressed directly in exact normalized Walsh form `maxLinearWalsh S / 2^(n + 1)`. -/
noncomputable def linearApproxProb {n : ℕ} (S : BitString n → BitString n) : ℝ :=
  (maxLinearWalsh S : ℝ) / (2 ^ (n + 1) : ℝ)

/-- Ratio formula for `linearApproxProb`. -/
theorem linearApproxProb_eq_div {n : ℕ} (S : BitString n → BitString n) :
    linearApproxProb S = (maxLinearWalsh S : ℝ) / (2 ^ (n + 1) : ℝ) := by
  rfl

/-- Every nontrivial linear mask pair `(A, B)` has `linearBias S A B ≤ linearApproxProb S`. -/
theorem linearBias_le_linearApproxProb {n : ℕ} (S : BitString n → BitString n)
    {A B : Finset (Fin n)} (hA : A ≠ ∅) (hB : B ≠ ∅) :
    linearBias S A B ≤ linearApproxProb S := by
  rw [linearBias_eq_natAbs_walshCoeff_div, linearApproxProb]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (walshCoeff (fun x ↦ parityOn B (S x)) A).natAbs ≤
      (Finset.univ.erase (∅ : Finset (Fin n))).sup fun A' ↦
        (walshCoeff (fun x ↦ parityOn B (S x)) A').natAbs :=
    Finset.le_sup (f := fun A' ↦ (walshCoeff (fun x ↦ parityOn B (S x)) A').natAbs)
      (Finset.mem_erase.mpr ⟨hA, Finset.mem_univ A⟩)
  have h2 : ((Finset.univ.erase (∅ : Finset (Fin n))).sup fun A' ↦
      (walshCoeff (fun x ↦ parityOn B (S x)) A').natAbs) ≤ maxLinearWalsh S :=
    Finset.le_sup (f := fun B' ↦ (Finset.univ.erase ∅).sup fun A' ↦
      (walshCoeff (fun x ↦ parityOn B' (S x)) A').natAbs)
      (Finset.mem_erase.mpr ⟨hB, Finset.mem_univ B⟩)
  exact_mod_cast le_trans h1 h2

/-- Attainment of `linearApproxProb S` for `n ≥ 1`. -/
theorem exists_linearBias_eq_linearApproxProb {n : ℕ} (hn : 1 ≤ n)
    (S : BitString n → BitString n) :
    ∃ A B : Finset (Fin n), A ≠ ∅ ∧ B ≠ ∅ ∧ linearBias S A B = linearApproxProb S := by
  have hne : (Finset.univ.erase (∅ : Finset (Fin n))).Nonempty := by
    refine ⟨{⟨0, hn⟩}, Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty _, Finset.mem_univ _⟩⟩
  obtain ⟨B, hBmem, hBsup⟩ := Finset.exists_mem_eq_sup _ hne
    (fun B' ↦ (Finset.univ.erase (∅ : Finset (Fin n))).sup fun A' ↦
      (walshCoeff (fun x ↦ parityOn B' (S x)) A').natAbs)
  obtain ⟨A, hAmem, hAsup⟩ := Finset.exists_mem_eq_sup _ hne
    (fun A' ↦ (walshCoeff (fun x ↦ parityOn B (S x)) A').natAbs)
  refine ⟨A, B, (Finset.mem_erase.mp hAmem).1, (Finset.mem_erase.mp hBmem).1, ?_⟩
  rw [linearBias_eq_natAbs_walshCoeff_div, linearApproxProb, maxLinearWalsh, hBsup, hAsup]

/-- `maxLinearWalsh` is invariant under input coordinate permutations. -/
theorem maxLinearWalsh_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n))
    (S : BitString n → BitString n) :
    maxLinearWalsh (fun x ↦ S fun k ↦ x (e.symm k)) = maxLinearWalsh S := by
  unfold maxLinearWalsh
  refine Finset.sup_congr rfl fun B _ ↦ le_antisymm ?_ ?_
  · refine Finset.sup_le fun A hA ↦ ?_
    have hw : walshCoeff (fun x : BitString n ↦ parityOn B (S fun k ↦ x (e.symm k))) A =
        walshCoeff (fun x ↦ parityOn B (S x)) (A.map e.toEmbedding) :=
      walshCoeff_comp_perm e (fun x ↦ parityOn B (S x)) A
    dsimp only
    rw [hw]
    have hne : A.map e.toEmbedding ≠ ∅ := by
      simpa using (Finset.mem_erase.mp hA).1
    exact Finset.le_sup (f := fun A' ↦ (walshCoeff (fun x ↦ parityOn B (S x)) A').natAbs)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  · refine Finset.sup_le fun A hA ↦ ?_
    have hne : A.map e.symm.toEmbedding ≠ ∅ := by
      simpa using (Finset.mem_erase.mp hA).1
    have hle := Finset.le_sup (s := Finset.univ.erase (∅ : Finset (Fin n)))
      (f := fun A' ↦ (walshCoeff (fun x ↦ parityOn B (S fun k ↦ x (e.symm k))) A').natAbs)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    have hw : walshCoeff (fun x : BitString n ↦ parityOn B (S fun k ↦ x (e.symm k)))
        (A.map e.symm.toEmbedding) =
        walshCoeff (fun x ↦ parityOn B (S x))
          ((A.map e.symm.toEmbedding).map e.toEmbedding) :=
      walshCoeff_comp_perm e (fun x ↦ parityOn B (S x)) (A.map e.symm.toEmbedding)
    have hpre : (A.map e.symm.toEmbedding).map e.toEmbedding = A := by ext i; simp
    rw [hw, hpre] at hle
    exact hle

/-- `linearApproxProb` is invariant under input coordinate permutations. -/
theorem linearApproxProb_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n))
    (S : BitString n → BitString n) :
    linearApproxProb (fun x ↦ S fun k ↦ x (e.symm k)) = linearApproxProb S := by
  unfold linearApproxProb
  rw [maxLinearWalsh_comp_perm]

end Papers.arxiv_2310_05940
