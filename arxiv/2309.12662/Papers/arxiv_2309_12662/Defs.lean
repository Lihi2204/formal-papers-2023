module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Definitions for $\theta$-Expansions and Exceptional Sets

Core definitions and definitional API lemmas for $\theta$-expansions ($\theta = 1 / \sqrt{m}$ for
$m \in \mathbb{N}_+$), the generalized Gauss map $T_\theta$, partial quotients $a_n(x)$,
fundamental intervals $I_n$, bounded-digit sets $E_M$ and $E$, and extreme-value exceptional sets
$E(\eta)$ and $E_M(\eta)$ (`arXiv:2309.12662v1`).

## Main declarations

- `Papers.arxiv_2309_12662.theta`: the expansion parameter $\theta = 1 / \sqrt{m}$.
- `Papers.arxiv_2309_12662.gaussMap`: generalized Gauss map $T_\theta$.
- `Papers.arxiv_2309_12662.digitOne`, `Papers.arxiv_2309_12662.digit`: partial quotients
  $a_1(x)$ and $a_n(x)$ taking values in $\mathbb{N}_\infty$.
- `Papers.arxiv_2309_12662.omegaSet`: irrational set $\Omega = [0, \theta) \setminus \mathbb{Q}$.
- `Papers.arxiv_2309_12662.maxDigit`, `Papers.arxiv_2309_12662.maxDigitNat`: running maximum
  partial quotient $L_n(x) = \max_{1 \le i \le n} a_i(x)$.
- `Papers.arxiv_2309_12662.convNum`, `Papers.arxiv_2309_12662.convDen`,
  `Papers.arxiv_2309_12662.convNumPrev`, `Papers.arxiv_2309_12662.convDenPrev`:
  $\theta$-expansion convergent numerators and denominators $p_n, q_n, p_{n-1}, q_{n-1}$.
- `Papers.arxiv_2309_12662.cylinder`, `Papers.arxiv_2309_12662.cylinderOpen`,
  `Papers.arxiv_2309_12662.cylinderHalfOpen`, `Papers.arxiv_2309_12662.cylinderClosed`:
  fundamental cylinder sets $I_n(a_1, \dots, a_n)$ and their ambient intervals.
- `Papers.arxiv_2309_12662.exceptionalBounded`,
  `Papers.arxiv_2309_12662.exceptionalBoundedPrefix`,
  `Papers.arxiv_2309_12662.exceptionalBoundedSet`: bounded-digit exceptional sets $E_M, E_M^n, E$.
- `Papers.arxiv_2309_12662.exceptionalMaxGrowth`, `Papers.arxiv_2309_12662.betaSeq`,
  `Papers.arxiv_2309_12662.exceptionalMaxGrowthBoundedFrom`,
  `Papers.arxiv_2309_12662.exceptionalMaxGrowthBounded`,
  `Papers.arxiv_2309_12662.admissiblePrefixFrom`, `Papers.arxiv_2309_12662.admissiblePrefix`,
  `Papers.arxiv_2309_12662.fundamentalIvlFrom`, `Papers.arxiv_2309_12662.fundamentalIvl`,
  `Papers.arxiv_2309_12662.squareIndexCount`, `Papers.arxiv_2309_12662.deleteSquareIndices`,
  `Papers.arxiv_2309_12662.khintchineConst`: extreme-value sets and auxiliary blocks.
- `Papers.arxiv_2309_12662.finThetaEval`, `Papers.arxiv_2309_12662.finThetaEvalSeq`,
  `Papers.arxiv_2309_12662.infThetaEval`: finite and infinite $\theta$-expansion evaluation.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`): Sections 1, 3, 4, and 5
  definitions and notations.

## Formalization Notes

None in definitions.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter Set Topology

/-! ### Parameter $\theta$ and Generalized Gauss Map -/

/-- The expansion parameter $\theta = 1 / \sqrt{m}$ for $m \in \mathbb{N}_+$. -/
noncomputable def theta (m : ℕ) : ℝ := (Real.sqrt m)⁻¹

/-- Defining equation for `theta`. -/
theorem theta_def (m : ℕ) : theta m = (Real.sqrt m)⁻¹ := rfl

/-- Positivity of `theta m` when `1 ≤ m`. -/
theorem theta_pos {m : ℕ} (hm : 1 ≤ m) : 0 < theta m :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))

/-- Non-vanishing of `theta m` when `1 ≤ m`. -/
theorem theta_ne_zero {m : ℕ} (hm : 1 ≤ m) : theta m ≠ 0 :=
  (theta_pos hm).ne'

/-- Upper bound `theta m ≤ 1` when `1 ≤ m`. -/
theorem theta_le_one {m : ℕ} (hm : 1 ≤ m) : theta m ≤ 1 := by
  rw [theta_def, inv_le_one_iff₀]
  right
  exact Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hm)

/-- Square identity `(theta m) ^ 2 = (m : ℝ)⁻¹`. -/
theorem theta_sq (m : ℕ) : theta m ^ 2 = (m : ℝ)⁻¹ := by
  rw [theta_def, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Product identity `(m : ℝ) * theta m ^ 2 = 1` when `1 ≤ m`. -/
theorem mul_theta_sq {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) * theta m ^ 2 = 1 := by
  rw [theta_sq m, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Reciprocal identity `(m : ℝ) * theta m = (theta m)⁻¹` when `1 ≤ m`. -/
theorem mul_theta_eq_inv {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) * theta m = (theta m)⁻¹ := by
  have hne := theta_ne_zero hm
  have hsq := mul_theta_sq hm
  rw [← one_mul (theta m)⁻¹, ← hsq, sq, mul_assoc, mul_inv_cancel_right₀ hne]

/-- Reciprocal identity `((m : ℝ) * theta m)⁻¹ = theta m` when `1 ≤ m`. -/
theorem inv_mul_theta_eq_theta {m : ℕ} (hm : 1 ≤ m) : ((m : ℝ) * theta m)⁻¹ = theta m := by
  rw [mul_theta_eq_inv hm, inv_inv]

/-- The generalized Gauss map $T_\theta : \mathbb{R} \to \mathbb{R}$, given by
$T_\theta(x) = \frac{1}{x} - \theta \lfloor \frac{1}{x\theta} \rfloor$ for $x \ne 0$ and
$T_\theta(0) = 0$. -/
noncomputable def gaussMap (m : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else x⁻¹ - theta m * (⌊(x * theta m)⁻¹⌋ : ℝ)

/-- Defining equation for `gaussMap`. -/
theorem gaussMap_def (m : ℕ) (x : ℝ) :
    gaussMap m x = if x = 0 then 0 else x⁻¹ - theta m * (⌊(x * theta m)⁻¹⌋ : ℝ) := rfl

@[simp]
theorem gaussMap_zero (m : ℕ) : gaussMap m 0 = 0 := by
  simp [gaussMap_def]

/-- Pointwise formula for `gaussMap m x` when `x ≠ 0`. -/
theorem gaussMap_of_ne_zero {m : ℕ} {x : ℝ} (hx : x ≠ 0) :
    gaussMap m x = x⁻¹ - theta m * (⌊(x * theta m)⁻¹⌋ : ℝ) := by
  simp [gaussMap_def, hx]

/-- Nonnegativity of `gaussMap m x` for `x > 0` and `1 ≤ m`. -/
theorem gaussMap_nonneg_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) :
    0 ≤ gaussMap m x := by
  rw [gaussMap_of_ne_zero hx0.ne']
  have hθ := theta_pos hm
  have hle : (⌊(x * theta m)⁻¹⌋ : ℝ) ≤ (x * theta m)⁻¹ := Int.floor_le _
  have hmul : theta m * (⌊(x * theta m)⁻¹⌋ : ℝ) ≤ theta m * (x * theta m)⁻¹ :=
    mul_le_mul_of_nonneg_left hle hθ.le
  have hid : theta m * (x * theta m)⁻¹ = x⁻¹ := by
    field_simp [hx0.ne', hθ.ne']
  linarith

/-- Strict upper bound `gaussMap m x < theta m` for `x > 0` and `1 ≤ m`. -/
theorem gaussMap_lt_theta_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) :
    gaussMap m x < theta m := by
  rw [gaussMap_of_ne_zero hx0.ne']
  have hθ := theta_pos hm
  have hlt : (x * theta m)⁻¹ < (⌊(x * theta m)⁻¹⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul : theta m * (x * theta m)⁻¹ < theta m * ((⌊(x * theta m)⁻¹⌋ : ℝ) + 1) :=
    mul_lt_mul_of_pos_left hlt hθ
  have hid : theta m * (x * theta m)⁻¹ = x⁻¹ := by
    field_simp [hx0.ne', hθ.ne']
  linarith

/-! ### Partial Quotients and Irrational Subspace $\Omega$ -/

/-- The first partial quotient $a_1(x) \in \mathbb{N}_\infty$, defined as
$\lfloor \frac{1}{x\theta} \rfloor$ for $x \ne 0$ and $\infty$ for $x = 0$. -/
noncomputable def digitOne (m : ℕ) (x : ℝ) : ℕ∞ :=
  if x = 0 then ⊤ else (Int.toNat ⌊(x * theta m)⁻¹⌋ : ℕ∞)

/-- Defining equation for `digitOne`. -/
theorem digitOne_def (m : ℕ) (x : ℝ) :
    digitOne m x = if x = 0 then ⊤ else (Int.toNat ⌊(x * theta m)⁻¹⌋ : ℕ∞) := rfl

@[simp]
theorem digitOne_zero (m : ℕ) : digitOne m 0 = ⊤ := by
  simp [digitOne_def]

/-- Evaluation of `digitOne m x` when `x ≠ 0`. -/
theorem digitOne_of_ne_zero {m : ℕ} {x : ℝ} (hx : x ≠ 0) :
    digitOne m x = (Int.toNat ⌊(x * theta m)⁻¹⌋ : ℕ∞) := by
  simp [digitOne_def, hx]

/-- For `1 ≤ m` and `0 < x ≤ theta m`, `digitOne m x` is at least `m`. -/
theorem le_digitOne_of_mem_Ioc {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 < x) (hxθ : x ≤ theta m) : (m : ℕ∞) ≤ digitOne m x := by
  have hθ := theta_pos hm
  have hpos : 0 < (x * theta m)⁻¹ := inv_pos.mpr (mul_pos hx0 hθ)
  rw [digitOne_of_ne_zero hx0.ne', Nat.cast_le, Int.le_toNat (Int.floor_nonneg.mpr hpos.le)]
  refine Int.le_floor.mpr ?_
  rw [Int.cast_natCast]
  have h1 : x * theta m ≤ theta m * theta m := mul_le_mul_of_nonneg_right hxθ hθ.le
  have h2 : theta m * theta m = (m : ℝ)⁻¹ := by rw [← sq, theta_sq m]
  rw [le_inv_comm₀ (Nat.cast_pos.mpr hm) (mul_pos hx0 hθ)]
  exact h1.trans_eq h2

/-- The $n$-th partial quotient $a_n(x) \in \mathbb{N}_\infty$ ($1$-indexed for $n \ge 1$). -/
noncomputable def digit (m n : ℕ) (x : ℝ) : ℕ∞ :=
  if n = 0 then ⊤ else digitOne m ((gaussMap m)^[n - 1] x)

/-- Defining equation for `digit`. -/
theorem digit_def (m n : ℕ) (x : ℝ) :
    digit m n x = if n = 0 then ⊤ else digitOne m ((gaussMap m)^[n - 1] x) := rfl

@[simp]
theorem digit_zero (m : ℕ) (x : ℝ) : digit m 0 x = ⊤ := by
  simp [digit_def]

@[simp]
theorem digit_one (m : ℕ) (x : ℝ) : digit m 1 x = digitOne m x := by
  simp [digit_def]

/-- Shift relation `digit m (n + 1) x = digit m n (gaussMap m x)` for `1 ≤ n`. -/
theorem digit_succ {m n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    digit m (n + 1) x = digit m n (gaussMap m x) := by
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n ≠ 0 := by omega
  simp only [digit_def, h1, h2, ↓reduceIte]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply]

/-- Iterate formula `digit m (n + 1) x = digitOne m ((gaussMap m)^[n] x)` for all `n`. -/
theorem digit_add_one (m n : ℕ) (x : ℝ) :
    digit m (n + 1) x = digitOne m ((gaussMap m)^[n] x) := by
  simp [digit_def]

/-- The irrational domain $\Omega = [0, \theta) \setminus \mathbb{Q}$. -/
noncomputable def omegaSet (m : ℕ) : Set ℝ :=
  Set.Ico 0 (theta m) \ Set.range ((↑) : ℚ → ℝ)

/-- Defining equation for `omegaSet`. -/
theorem omegaSet_def (m : ℕ) :
    omegaSet m = Set.Ico 0 (theta m) \ Set.range ((↑) : ℚ → ℝ) := rfl

/-- Membership characterization for `omegaSet m`. -/
theorem mem_omegaSet_iff {m : ℕ} {x : ℝ} :
    x ∈ omegaSet m ↔ 0 ≤ x ∧ x < theta m ∧ Irrational x := by
  simp only [omegaSet_def, Set.mem_sdiff, Set.mem_Ico, Irrational]
  exact and_assoc

/-- Every element of `omegaSet m` is strictly positive. -/
theorem omegaSet_pos {m : ℕ} {x : ℝ} (hx : x ∈ omegaSet m) : 0 < x := by
  rcases mem_omegaSet_iff.mp hx with ⟨h0, _, hirr⟩
  have hne : (0 : ℝ) ≠ x := by simpa using (hirr.ne_rat 0).symm
  exact lt_of_le_of_ne h0 hne

/-- Every element of `omegaSet m` is nonzero. -/
theorem omegaSet_ne_zero {m : ℕ} {x : ℝ} (hx : x ∈ omegaSet m) : x ≠ 0 :=
  (omegaSet_pos hx).ne'

/-- Iterates of `gaussMap m` on `[0, theta m)` stay inside `[0, theta m)`. -/
theorem gaussMap_iterate_mem_Ico {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx0 : 0 ≤ x) (hxθ : x < theta m) (n : ℕ) :
    (gaussMap m)^[n] x ∈ Set.Ico 0 (theta m) := by
  induction n with
  | zero => exact ⟨hx0, hxθ⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases eq_or_lt_of_le ih.1 with h0 | hpos
    · rw [← h0, gaussMap_zero]
      exact ⟨le_rfl, theta_pos hm⟩
    · exact ⟨gaussMap_nonneg_of_pos hm hpos, gaussMap_lt_theta_of_pos hm hpos⟩

/-- For any `x ∈ omegaSet m`, `digit m 1 x` is at least `m`. -/
theorem le_digit_one_of_mem_omegaSet {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ omegaSet m) :
    (m : ℕ∞) ≤ digit m 1 x := by
  rw [digit_one]
  exact le_digitOne_of_mem_Ioc hm (omegaSet_pos hx) (mem_omegaSet_iff.mp hx).2.1.le

/-- Running maximum partial quotient $L_n(x) = \max_{1 \le i \le n} a_i(x)$
in $\mathbb{N}_\infty$. -/
noncomputable def maxDigit (m n : ℕ) (x : ℝ) : ℕ∞ :=
  (Finset.Icc 1 n).sup fun i ↦ digit m i x

/-- Defining equation for `maxDigit`. -/
theorem maxDigit_def (m n : ℕ) (x : ℝ) :
    maxDigit m n x = (Finset.Icc 1 n).sup fun i ↦ digit m i x := rfl

@[simp]
theorem maxDigit_zero (m : ℕ) (x : ℝ) : maxDigit m 0 x = 0 := by
  simp [maxDigit_def]

/-- Monotonicity of `maxDigit m · x` in `n`. -/
theorem maxDigit_mono {m a b : ℕ} (hab : a ≤ b) (x : ℝ) :
    maxDigit m a x ≤ maxDigit m b x :=
  Finset.sup_mono (Finset.Icc_subset_Icc_right hab)

/-- Every partial quotient `digit m i x` for `1 ≤ i ≤ n` is bounded above by `maxDigit m n x`. -/
theorem digit_le_maxDigit {m i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (x : ℝ) :
    digit m i x ≤ maxDigit m n x :=
  Finset.le_sup (f := fun j ↦ digit m j x) (Finset.mem_Icc.mpr ⟨hi1, hin⟩)

/-- Natural-valued running maximum
$L_n^{\mathbb{N}}(x) = \max_{1 \le i \le n} \mathrm{toNat}(a_i(x))$. -/
noncomputable def maxDigitNat (m n : ℕ) (x : ℝ) : ℕ :=
  (Finset.Icc 1 n).sup fun i ↦ (digit m i x).toNat

/-- Defining equation for `maxDigitNat`. -/
theorem maxDigitNat_def (m n : ℕ) (x : ℝ) :
    maxDigitNat m n x = (Finset.Icc 1 n).sup fun i ↦ (digit m i x).toNat := rfl

/-- When all digits `digit m i x` (`1 ≤ i ≤ n`) are finite,
`maxDigit m n x = maxDigitNat m n x`. -/
theorem maxDigit_eq_natCast {m n : ℕ} {x : ℝ}
    (hfin : ∀ i, 1 ≤ i → i ≤ n → digit m i x ≠ ⊤) :
    maxDigit m n x = (maxDigitNat m n x : ℕ∞) := by
  rw [maxDigit_def, maxDigitNat_def]
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hk, Finset.sup_insert, Finset.sup_insert]
    set a := (digit m (k + 1) x).toNat
    set b := (Finset.Icc 1 k).sup fun i ↦ (digit m i x).toNat
    have h1 : digit m (k + 1) x = (a : ℕ∞) :=
      (ENat.natCast_toNat (hfin (k + 1) (by omega) le_rfl)).symm
    have h2 : ((Finset.Icc 1 k).sup fun i ↦ digit m i x) = (b : ℕ∞) :=
      ih fun i hi1 hik ↦ hfin i hi1 (by omega)
    rw [h1, h2]
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle, max_eq_right (Nat.cast_le.mpr hle)]
    · rw [max_eq_left hle, max_eq_left (Nat.cast_le.mpr hle)]

/-- If some digit `digit m k x` (`1 ≤ k ≤ n`) equals `⊤`, then `maxDigit m n x = ⊤`. -/
theorem maxDigit_eq_top_of_exists {m n : ℕ} {x : ℝ}
    (htop : ∃ k, 1 ≤ k ∧ k ≤ n ∧ digit m k x = ⊤) :
    maxDigit m n x = ⊤ := by
  rcases htop with ⟨k, hk1, hkn, hdk⟩
  exact top_unique (hdk ▸ digit_le_maxDigit hk1 hkn x)

/-! ### Continuants, Convergents, and Fundamental Intervals -/

/-- The $\theta$-expansion continuant denominator $q_n(a_1, \dots, a_n)$ for a list of digits. -/
noncomputable def convDen (m : ℕ) (l : List ℕ) : ℝ :=
  GenContFract.continuant (l.map fun a : ℕ ↦ (a : ℝ) * theta m)

/-- Defining equation for `convDen`. -/
theorem convDen_def (m : ℕ) (l : List ℕ) :
    convDen m l = GenContFract.continuant (l.map fun a : ℕ ↦ (a : ℝ) * theta m) := rfl

@[simp]
theorem convDen_nil (m : ℕ) : convDen m [] = 1 := by
  simp [convDen_def]

@[simp]
theorem convDen_singleton (m a : ℕ) : convDen m [a] = (a : ℝ) * theta m := by
  simp [convDen_def]

@[simp]
theorem convDen_cons_cons (m a b : ℕ) (rest : List ℕ) :
    convDen m (a :: b :: rest) =
      (a : ℝ) * theta m * convDen m (b :: rest) + convDen m rest := by
  simp [convDen_def]

/-- The $\theta$-expansion continuant numerator $p_n(a_1, \dots, a_n)$ for a list of digits. -/
noncomputable def convNum (m : ℕ) (l : List ℕ) : ℝ :=
  match l with
  | [] => 0
  | _ :: rest => GenContFract.continuant (rest.map fun a : ℕ ↦ (a : ℝ) * theta m)

/-- Defining equation for `convNum`. -/
theorem convNum_def (m : ℕ) (l : List ℕ) :
    convNum m l =
      match l with
      | [] => 0
      | _ :: rest => GenContFract.continuant (rest.map fun a : ℕ ↦ (a : ℝ) * theta m) :=
  rfl

@[simp]
theorem convNum_nil (m : ℕ) : convNum m [] = 0 := rfl

/-- Evaluation of `convNum` on a singleton digit list. -/
theorem convNum_singleton (m a : ℕ) : convNum m [a] = 1 := by
  simp [convNum_def]

@[simp]
theorem convNum_cons (m a : ℕ) (rest : List ℕ) :
    convNum m (a :: rest) = convDen m rest := rfl

/-- Previous continuant denominator $q_{n-1}$, equal to `convDen m l.dropLast` for `l ≠ []`
and `0` for `l = []`. -/
noncomputable def convDenPrev (m : ℕ) (l : List ℕ) : ℝ :=
  if l = [] then 0 else convDen m l.dropLast

/-- Defining equation for `convDenPrev`. -/
theorem convDenPrev_def (m : ℕ) (l : List ℕ) :
    convDenPrev m l = if l = [] then 0 else convDen m l.dropLast := rfl

@[simp]
theorem convDenPrev_nil (m : ℕ) : convDenPrev m [] = 0 := by
  simp [convDenPrev_def]

/-- Evaluation of `convDenPrev` on a nonempty list `l`. -/
theorem convDenPrev_of_ne_nil {m : ℕ} {l : List ℕ} (hl : l ≠ []) :
    convDenPrev m l = convDen m l.dropLast := by
  simp [convDenPrev_def, hl]

@[simp]
theorem convDenPrev_append_singleton (m : ℕ) (l : List ℕ) (a : ℕ) :
    convDenPrev m (l ++ [a]) = convDen m l := by
  rw [convDenPrev_of_ne_nil (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil a [])),
    List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
    List.append_nil]

/-- Previous continuant numerator $p_{n-1}$, equal to `convNum m l.dropLast` for `l ≠ []`
and `1` for `l = []`. -/
noncomputable def convNumPrev (m : ℕ) (l : List ℕ) : ℝ :=
  if l = [] then 1 else convNum m l.dropLast

/-- Defining equation for `convNumPrev`. -/
theorem convNumPrev_def (m : ℕ) (l : List ℕ) :
    convNumPrev m l = if l = [] then 1 else convNum m l.dropLast := rfl

@[simp]
theorem convNumPrev_nil (m : ℕ) : convNumPrev m [] = 1 := by
  simp [convNumPrev_def]

/-- Evaluation of `convNumPrev` on a nonempty list `l`. -/
theorem convNumPrev_of_ne_nil {m : ℕ} {l : List ℕ} (hl : l ≠ []) :
    convNumPrev m l = convNum m l.dropLast := by
  simp [convNumPrev_def, hl]

@[simp]
theorem convNumPrev_append_singleton (m : ℕ) (l : List ℕ) (a : ℕ) :
    convNumPrev m (l ++ [a]) = convNum m l := by
  rw [convNumPrev_of_ne_nil (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil a [])),
    List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
    List.append_nil]

/-- The fundamental cylinder $I_n(a_1, \dots, a_n) = \{x \in \Omega : a_1(x) = a_1, \dots,
a_n(x) = a_n\}$. -/
noncomputable def cylinder (m : ℕ) (l : List ℕ) : Set ℝ :=
  {x ∈ omegaSet m | ∀ (i : ℕ) (hi : i < l.length), digit m (i + 1) x = (l[i] : ℕ∞)}

/-- Defining equation for `cylinder`. -/
theorem cylinder_def (m : ℕ) (l : List ℕ) :
    cylinder m l =
      {x ∈ omegaSet m | ∀ (i : ℕ) (hi : i < l.length), digit m (i + 1) x = (l[i] : ℕ∞)} :=
  rfl

/-- Membership characterization for `cylinder m l`. -/
theorem mem_cylinder_iff {m : ℕ} {l : List ℕ} {x : ℝ} :
    x ∈ cylinder m l ↔
      x ∈ omegaSet m ∧ ∀ (i : ℕ) (hi : i < l.length), digit m (i + 1) x = (l[i] : ℕ∞) :=
  Iff.rfl

@[simp]
theorem cylinder_nil (m : ℕ) : cylinder m [] = omegaSet m := by
  ext x
  simp [cylinder_def]

/-- Open interval between $\frac{p_n}{q_n}$ and
$\frac{p_n + \theta p_{n-1}}{q_n + \theta q_{n-1}}$. -/
noncomputable def cylinderOpen (m : ℕ) (l : List ℕ) : Set ℝ :=
  if Even l.length then
    Set.Ioo (convNum m l / convDen m l)
      ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
  else
    Set.Ioo
      ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
      (convNum m l / convDen m l)

/-- Defining equation for `cylinderOpen`. -/
theorem cylinderOpen_def (m : ℕ) (l : List ℕ) :
    cylinderOpen m l =
      if Even l.length then
        Set.Ioo (convNum m l / convDen m l)
          ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
      else
        Set.Ioo
          ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
          (convNum m l / convDen m l) :=
  rfl

/-- Half-open interval in the paper's fundamental interval display:
$[\frac{p_n}{q_n}, \frac{p_n + \theta p_{n-1}}{q_n + \theta q_{n-1}})$ if $n$ is even, and
$(\frac{p_n + \theta p_{n-1}}{q_n + \theta q_{n-1}}, \frac{p_n}{q_n}]$ if $n$ is odd. -/
noncomputable def cylinderHalfOpen (m : ℕ) (l : List ℕ) : Set ℝ :=
  if Even l.length then
    Set.Ico (convNum m l / convDen m l)
      ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
  else
    Set.Ioc
      ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
      (convNum m l / convDen m l)

/-- Defining equation for `cylinderHalfOpen`. -/
theorem cylinderHalfOpen_def (m : ℕ) (l : List ℕ) :
    cylinderHalfOpen m l =
      if Even l.length then
        Set.Ico (convNum m l / convDen m l)
          ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
      else
        Set.Ioc
          ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
          (convNum m l / convDen m l) :=
  rfl

/-- Closed interval spanning $\frac{p_n}{q_n}$ and
$\frac{p_n + \theta p_{n-1}}{q_n + \theta q_{n-1}}$. -/
noncomputable def cylinderClosed (m : ℕ) (l : List ℕ) : Set ℝ :=
  if Even l.length then
    Set.Icc (convNum m l / convDen m l)
      ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
  else
    Set.Icc
      ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
      (convNum m l / convDen m l)

/-- Defining equation for `cylinderClosed`. -/
theorem cylinderClosed_def (m : ℕ) (l : List ℕ) :
    cylinderClosed m l =
      if Even l.length then
        Set.Icc (convNum m l / convDen m l)
          ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
      else
        Set.Icc
          ((convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l))
          (convNum m l / convDen m l) :=
  rfl

/-! ### Bounded-Digit Exceptional Sets $E_M, E_M^n, E$ -/

/-- The set $E_M = \{x \in \Omega : m \le a_n(x) \le M \text{ for all } n \ge 1\}$. -/
noncomputable def exceptionalBounded (m M : ℕ) : Set ℝ :=
  {x ∈ omegaSet m | ∀ n, 1 ≤ n → (m : ℕ∞) ≤ digit m n x ∧ digit m n x ≤ (M : ℕ∞)}

/-- Defining equation for `exceptionalBounded`. -/
theorem exceptionalBounded_def (m M : ℕ) :
    exceptionalBounded m M =
      {x ∈ omegaSet m | ∀ n, 1 ≤ n → (m : ℕ∞) ≤ digit m n x ∧ digit m n x ≤ (M : ℕ∞)} :=
  rfl

/-- Membership characterization for `exceptionalBounded m M`. -/
theorem mem_exceptionalBounded_iff {m M : ℕ} {x : ℝ} :
    x ∈ exceptionalBounded m M ↔
      x ∈ omegaSet m ∧ ∀ n, 1 ≤ n → (m : ℕ∞) ≤ digit m n x ∧ digit m n x ≤ (M : ℕ∞) :=
  Iff.rfl

/-- The level-$n$ approximation $E_M^n = \{x \in \Omega : m \le a_i(x) \le M \text{ for }
1 \le i \le n\}$. -/
noncomputable def exceptionalBoundedPrefix (m M n : ℕ) : Set ℝ :=
  {x ∈ omegaSet m | ∀ i, 1 ≤ i → i ≤ n → (m : ℕ∞) ≤ digit m i x ∧ digit m i x ≤ (M : ℕ∞)}

/-- Defining equation for `exceptionalBoundedPrefix`. -/
theorem exceptionalBoundedPrefix_def (m M n : ℕ) :
    exceptionalBoundedPrefix m M n =
      {x ∈ omegaSet m | ∀ i, 1 ≤ i → i ≤ n → (m : ℕ∞) ≤ digit m i x ∧ digit m i x ≤ (M : ℕ∞)} :=
  rfl

/-- Membership characterization for `exceptionalBoundedPrefix m M n`. -/
theorem mem_exceptionalBoundedPrefix_iff {m M n : ℕ} {x : ℝ} :
    x ∈ exceptionalBoundedPrefix m M n ↔
      x ∈ omegaSet m ∧
        ∀ i, 1 ≤ i → i ≤ n → (m : ℕ∞) ≤ digit m i x ∧ digit m i x ≤ (M : ℕ∞) :=
  Iff.rfl

/-- The set $E = \{x \in \Omega : \sup_{n \ge 1} a_n(x) < +\infty\}$ of badly approximable
irrationals in $\theta$-expansion. -/
noncomputable def exceptionalBoundedSet (m : ℕ) : Set ℝ :=
  {x ∈ omegaSet m | (⨆ n : {n : ℕ // 1 ≤ n}, digit m n.1 x) < ⊤}

/-- Defining equation for `exceptionalBoundedSet`. -/
theorem exceptionalBoundedSet_def (m : ℕ) :
    exceptionalBoundedSet m =
      {x ∈ omegaSet m | (⨆ n : {n : ℕ // 1 ≤ n}, digit m n.1 x) < ⊤} :=
  rfl

/-- Equivalence between `x ∈ exceptionalBoundedSet m` and
`∃ M ≥ m, x ∈ exceptionalBounded m M`. -/
theorem mem_exceptionalBoundedSet_iff {m : ℕ} (hm : 1 ≤ m) {x : ℝ} :
    x ∈ exceptionalBoundedSet m ↔ ∃ M ≥ m, x ∈ exceptionalBounded m M := by
  rw [exceptionalBoundedSet_def]
  simp only [Set.mem_sep_iff]
  constructor
  · rintro ⟨hx, hlt⟩
    set S := ⨆ n : {n : ℕ // 1 ≤ n}, digit m n.1 x
    set B := S.toNat
    have hB : S = (B : ℕ∞) := (ENat.natCast_toNat hlt.ne).symm
    refine ⟨max B m, le_max_right B m, hx, fun n hn ↦ ⟨?_, ?_⟩⟩
    · induction n with
      | zero => omega
      | succ k _ =>
        rw [digit_add_one]
        have hk : (gaussMap m)^[k] x ∈ Set.Ico 0 (theta m) :=
          gaussMap_iterate_mem_Ico hm (mem_omegaSet_iff.mp hx).1 (mem_omegaSet_iff.mp hx).2.1 k
        have hne0 : (gaussMap m)^[k] x ≠ 0 := by
          intro hzero
          have htop : digit m (k + 1) x = ⊤ := by rw [digit_add_one, hzero, digitOne_zero]
          have hle : digit m (k + 1) x ≤ (B : ℕ∞) := by
            rw [← hB]
            exact le_iSup (fun r : {r : ℕ // 1 ≤ r} ↦ digit m r.1 x) ⟨k + 1, hn⟩
          rw [htop] at hle
          exact ENat.natCast_ne_top B (top_le_iff.mp hle)
        exact le_digitOne_of_mem_Ioc hm (lt_of_le_of_ne hk.1 (Ne.symm hne0)) hk.2.le
    · have hle : digit m n x ≤ (B : ℕ∞) := by
        rw [← hB]
        exact le_iSup (fun r : {r : ℕ // 1 ≤ r} ↦ digit m r.1 x) ⟨n, hn⟩
      exact hle.trans (Nat.cast_le.mpr (le_max_left B m))
  · rintro ⟨M, _, hx, hbd⟩
    refine ⟨hx, ?_⟩
    have hsup : (⨆ r : {r : ℕ // 1 ≤ r}, digit m r.1 x) ≤ (M : ℕ∞) :=
      ciSup_le fun r ↦ (hbd r.1 r.2).2
    exact lt_of_le_of_lt hsup (ENat.natCast_lt_top M)

/-! ### Extreme-Value Exceptional Sets $E(\eta), E_M(\eta)$ and Auxiliary Blocks -/

/-- Canonical embedding of `ℕ∞` into `EReal`. -/
noncomputable def enatToEReal (a : ℕ∞) : EReal :=
  Option.elim a (⊤ : EReal) fun n : ℕ ↦ ((n : ℝ) : EReal)

/-- Defining equation for `enatToEReal`. -/
theorem enatToEReal_def (a : ℕ∞) :
    enatToEReal a = Option.elim a (⊤ : EReal) fun n : ℕ ↦ ((n : ℝ) : EReal) := rfl

@[simp]
theorem enatToEReal_top : enatToEReal ⊤ = ⊤ := rfl

@[simp]
theorem enatToEReal_coe (n : ℕ) : enatToEReal (n : ℕ∞) = ((n : ℝ) : EReal) := rfl

/-- The exceptional set $E(\eta) = \{x \in \Omega : \lim_{n \to \infty}
\frac{L_n(x) \log\log n}{n} = \eta\}$. -/
noncomputable def exceptionalMaxGrowth (m : ℕ) (η : ℝ) : Set ℝ :=
  {x ∈ omegaSet m |
    Tendsto
      (fun n : ℕ ↦ enatToEReal (maxDigit m n x) * ((Real.log (Real.log n) / n : ℝ) : EReal))
      atTop (𝓝 (η : EReal))}

/-- Defining equation for `exceptionalMaxGrowth`. -/
theorem exceptionalMaxGrowth_def (m : ℕ) (η : ℝ) :
    exceptionalMaxGrowth m η =
      {x ∈ omegaSet m |
        Tendsto
          (fun n : ℕ ↦ enatToEReal (maxDigit m n x) * ((Real.log (Real.log n) / n : ℝ) : EReal))
          atTop (𝓝 (η : EReal))} :=
  rfl

/-- Real-valued limit characterization of `exceptionalMaxGrowth m η`:
`x ∈ exceptionalMaxGrowth m η` if and only if `x ∈ omegaSet m`, all partial quotients of `x` are
finite, and `(maxDigitNat m n x : ℝ) * (Real.log (Real.log n) / n) → η` as `n → ∞`. -/
theorem mem_exceptionalMaxGrowth_iff {m : ℕ} {η : ℝ} {x : ℝ} :
    x ∈ exceptionalMaxGrowth m η ↔
      x ∈ omegaSet m ∧ (∀ n, 1 ≤ n → digit m n x ≠ ⊤) ∧
        Tendsto (fun n : ℕ ↦ (maxDigitNat m n x : ℝ) * (Real.log (Real.log n) / n))
          atTop (𝓝 η) := by
  rw [exceptionalMaxGrowth_def, Set.mem_sep_iff]
  constructor
  · rintro ⟨hx, htend⟩
    have hfin : ∀ n, 1 ≤ n → digit m n x ≠ ⊤ := by
      intro n hn htop
      have hconst : ∀ᶠ k : ℕ in atTop,
          enatToEReal (maxDigit m k x) * ((Real.log (Real.log k) / k : ℝ) : EReal) = ⊤ := by
        filter_upwards [eventually_ge_atTop (max n 3)] with k hk
        have hkn : n ≤ k := (le_max_left n 3).trans hk
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (le_max_right n 3).trans hk
        have hmax : maxDigit m k x = ⊤ := maxDigit_eq_top_of_exists ⟨n, hn, hkn, htop⟩
        have hlog1 : 1 < Real.log k := by
          have hexp : Real.exp 1 < k := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hk3
          exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp
        have hpos : 0 < Real.log (Real.log k) / k :=
          div_pos (Real.log_pos hlog1) (by positivity)
        rw [hmax, enatToEReal_top, EReal.top_mul_coe_of_pos hpos]
      have htop_lim :
          Tendsto
            (fun k : ℕ ↦ enatToEReal (maxDigit m k x) * ((Real.log (Real.log k) / k : ℝ) : EReal))
            atTop (𝓝 (⊤ : EReal)) :=
        tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)
      exact EReal.coe_ne_top η (tendsto_nhds_unique htend htop_lim)
    refine ⟨hx, hfin, ?_⟩
    rw [← EReal.tendsto_coe]
    refine htend.congr fun n ↦ ?_
    rw [maxDigit_eq_natCast fun i hi1 _ ↦ hfin i hi1, enatToEReal_coe]
    push_cast
    rfl
  · rintro ⟨hx, hfin, htend⟩
    refine ⟨hx, ?_⟩
    rw [← EReal.tendsto_coe] at htend
    refine htend.congr fun n ↦ ?_
    rw [maxDigit_eq_natCast fun i hi1 _ ↦ hfin i hi1, enatToEReal_coe]
    push_cast
    rfl

/-- The prescribed square-index digit
$\beta_k(\eta) = \lfloor \frac{\eta k^2}{\log\log k^2} \rfloor$. -/
noncomputable def betaSeq (η : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)))

/-- Defining equation for `betaSeq`. -/
theorem betaSeq_def (η : ℝ) (k : ℕ) :
    betaSeq η k = Nat.floor (η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2))) := rfl

/-- Cutoff version of the bounded-complement exceptional set $E_M(\eta, k_0)$, requiring
$a_{k^2}(x) = \beta_k(\eta)$ for $k \ge k_0$ ($k \ge 2$), $a_{k^2}(x) = m$ for $2 \le k < k_0$,
and $m \le a_i(x) \le M$ at all non-square indices $i \ge 1$. -/
noncomputable def exceptionalMaxGrowthBoundedFrom (m M : ℕ) (η : ℝ) (k₀ : ℕ) : Set ℝ :=
  {x ∈ omegaSet m |
    (∀ k, 2 ≤ k → digit m (k ^ 2) x = ((if k₀ ≤ k then betaSeq η k else m : ℕ) : ℕ∞)) ∧
      (∀ i, 1 ≤ i → (∀ k, 2 ≤ k → i ≠ k ^ 2) →
        (m : ℕ∞) ≤ digit m i x ∧ digit m i x ≤ (M : ℕ∞))}

/-- Defining equation for `exceptionalMaxGrowthBoundedFrom`. -/
theorem exceptionalMaxGrowthBoundedFrom_def (m M : ℕ) (η : ℝ) (k₀ : ℕ) :
    exceptionalMaxGrowthBoundedFrom m M η k₀ =
      {x ∈ omegaSet m |
        (∀ k, 2 ≤ k → digit m (k ^ 2) x = ((if k₀ ≤ k then betaSeq η k else m : ℕ) : ℕ∞)) ∧
          (∀ i, 1 ≤ i → (∀ k, 2 ≤ k → i ≠ k ^ 2) →
            (m : ℕ∞) ≤ digit m i x ∧ digit m i x ≤ (M : ℕ∞))} :=
  rfl

/-- The paper's bounded-complement exceptional set $E_M(\eta)$ (corresponding to $k_0 = 2$). -/
noncomputable def exceptionalMaxGrowthBounded (m M : ℕ) (η : ℝ) : Set ℝ :=
  exceptionalMaxGrowthBoundedFrom m M η 2

/-- Defining equation for `exceptionalMaxGrowthBounded`. -/
theorem exceptionalMaxGrowthBounded_def (m M : ℕ) (η : ℝ) :
    exceptionalMaxGrowthBounded m M η = exceptionalMaxGrowthBoundedFrom m M η 2 := rfl

/-- Admissible finite prefixes $A_n(\eta, k_0)$ of length $n$ for $E_M(\eta, k_0)$. -/
noncomputable def admissiblePrefixFrom (m M : ℕ) (η : ℝ) (k₀ n : ℕ) : Set (List ℕ) :=
  {l : List ℕ |
    l.length = n ∧
      (∀ a ∈ l, m ≤ a) ∧
      (∀ (i : ℕ) (hi : i < l.length),
        (∀ k, 2 ≤ k → k ^ 2 = i + 1 → l[i] = if k₀ ≤ k then betaSeq η k else m) ∧
          ((∀ k, 2 ≤ k → i + 1 ≠ k ^ 2) → l[i] ≤ M))}

/-- Defining equation for `admissiblePrefixFrom`. -/
theorem admissiblePrefixFrom_def (m M : ℕ) (η : ℝ) (k₀ n : ℕ) :
    admissiblePrefixFrom m M η k₀ n =
      {l : List ℕ |
        l.length = n ∧
          (∀ a ∈ l, m ≤ a) ∧
          (∀ (i : ℕ) (hi : i < l.length),
            (∀ k, 2 ≤ k → k ^ 2 = i + 1 → l[i] = if k₀ ≤ k then betaSeq η k else m) ∧
              ((∀ k, 2 ≤ k → i + 1 ≠ k ^ 2) → l[i] ≤ M))} :=
  rfl

/-- The paper's admissible prefix set $A_n = A_n(\eta, 2)$. -/
noncomputable def admissiblePrefix (m M : ℕ) (η : ℝ) (n : ℕ) : Set (List ℕ) :=
  admissiblePrefixFrom m M η 2 n

/-- Defining equation for `admissiblePrefix`. -/
theorem admissiblePrefix_def (m M : ℕ) (η : ℝ) (n : ℕ) :
    admissiblePrefix m M η n = admissiblePrefixFrom m M η 2 n := rfl

/-- Fundamental interval $J_n(\alpha_1, \dots, \alpha_n) = \bigcup_{(\alpha, a) \in A_{n+1}}
I_{n+1}(\alpha_1, \dots, \alpha_n, a)$ for $E_M(\eta, k_0)$. -/
noncomputable def fundamentalIvlFrom (m M : ℕ) (η : ℝ) (k₀ : ℕ) (l : List ℕ) : Set ℝ :=
  ⋃ (a : ℕ) (_ : l ++ [a] ∈ admissiblePrefixFrom m M η k₀ (l.length + 1)), cylinder m (l ++ [a])

/-- Defining equation for `fundamentalIvlFrom`. -/
theorem fundamentalIvlFrom_def (m M : ℕ) (η : ℝ) (k₀ : ℕ) (l : List ℕ) :
    fundamentalIvlFrom m M η k₀ l =
      ⋃ (a : ℕ) (_ : l ++ [a] ∈ admissiblePrefixFrom m M η k₀ (l.length + 1)),
        cylinder m (l ++ [a]) :=
  rfl

/-- The paper's fundamental interval $J_n(\alpha_1, \dots, \alpha_n)$ for $E_M(\eta)$. -/
noncomputable def fundamentalIvl (m M : ℕ) (η : ℝ) (l : List ℕ) : Set ℝ :=
  fundamentalIvlFrom m M η 2 l

/-- Defining equation for `fundamentalIvl`. -/
theorem fundamentalIvl_def (m M : ℕ) (η : ℝ) (l : List ℕ) :
    fundamentalIvl m M η l = fundamentalIvlFrom m M η 2 l := rfl

/-- Membership characterization for `exceptionalMaxGrowthBoundedFrom`. -/
theorem mem_exceptionalMaxGrowthBoundedFrom_iff {m M : ℕ} {η : ℝ} {k₀ : ℕ} {x : ℝ} :
    x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀ ↔
      x ∈ omegaSet m ∧
        (∀ k, 2 ≤ k → digit m (k ^ 2) x = ((if k₀ ≤ k then betaSeq η k else m : ℕ) : ℕ∞)) ∧
        (∀ i, 1 ≤ i → (∀ k, 2 ≤ k → i ≠ k ^ 2) →
          (m : ℕ∞) ≤ digit m i x ∧ digit m i x ≤ (M : ℕ∞)) :=
  Iff.rfl

/-- Membership characterization for `admissiblePrefixFrom`. -/
theorem mem_admissiblePrefixFrom_iff {m M : ℕ} {η : ℝ} {k₀ n : ℕ} {l : List ℕ} :
    l ∈ admissiblePrefixFrom m M η k₀ n ↔
      l.length = n ∧
        (∀ a ∈ l, m ≤ a) ∧
        (∀ (i : ℕ) (hi : i < l.length),
          (∀ k, 2 ≤ k → k ^ 2 = i + 1 → l[i] = if k₀ ≤ k then betaSeq η k else m) ∧
            ((∀ k, 2 ≤ k → i + 1 ≠ k ^ 2) → l[i] ≤ M)) :=
  Iff.rfl

/-- Membership characterization for `fundamentalIvlFrom`. -/
theorem mem_fundamentalIvlFrom_iff {m M : ℕ} {η : ℝ} {k₀ : ℕ} {l : List ℕ} {x : ℝ} :
    x ∈ fundamentalIvlFrom m M η k₀ l ↔
      ∃ a : ℕ, l ++ [a] ∈ admissiblePrefixFrom m M η k₀ (l.length + 1) ∧
        x ∈ cylinder m (l ++ [a]) := by
  simp [fundamentalIvlFrom_def]

/-- Count $c(n) = \#\{k \ge 2 : k^2 \le n\}$ of deleted square positions in $\{1, \dots, n\}$. -/
def squareIndexCount (n : ℕ) : ℕ :=
  (Finset.filter (fun k ↦ k ^ 2 ≤ n) (Finset.Icc 2 n)).card

/-- Defining equation for `squareIndexCount`. -/
theorem squareIndexCount_def (n : ℕ) :
    squareIndexCount n = (Finset.filter (fun k ↦ k ^ 2 ≤ n) (Finset.Icc 2 n)).card := rfl

/-- Elimination of square-index terms $\overline{(\alpha_1, \dots, \alpha_n)}$: retains digits at
$1$-indexed positions $p \in \{1, \dots, n\}$ that are not squares $k^2$ with $k \ge 2$. -/
def deleteSquareIndices (l : List ℕ) : List ℕ :=
  ((List.range l.length).filter fun i ↦ ¬ ∃ k ∈ Finset.Icc 2 (i + 1), k ^ 2 = i + 1).map
    fun i ↦ l[i]!

/-- Defining equation for `deleteSquareIndices`. -/
theorem deleteSquareIndices_def (l : List ℕ) :
    deleteSquareIndices l =
      ((List.range l.length).filter fun i ↦ ¬ ∃ k ∈ Finset.Icc 2 (i + 1), k ^ 2 = i + 1).map
        fun i ↦ l[i]! :=
  rfl

/-- Gap constant $\mathcal{K}(\theta, M) =
\frac{m}{\theta (M(M+1) + (M+1)\theta + m)(M + \theta + 1)}$. -/
noncomputable def khintchineConst (m M : ℕ) : ℝ :=
  (m : ℝ) /
    (theta m * ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
      ((M : ℝ) + theta m + 1))

/-- Defining equation for `khintchineConst`. -/
theorem khintchineConst_def (m M : ℕ) :
    khintchineConst m M =
      (m : ℝ) /
        (theta m * ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
          ((M : ℝ) + theta m + 1)) :=
  rfl

/-- Positivity of `khintchineConst m M` when `1 ≤ m`. -/
theorem khintchineConst_pos {m : ℕ} (hm : 1 ≤ m) (M : ℕ) : 0 < khintchineConst m M := by
  rw [khintchineConst_def]
  have hθ := theta_pos hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  positivity

/-! ### Finite and Infinite $\theta$-Expansion Evaluation -/

/-- Finite $\theta$-expansion $[a_1 \theta, a_2 \theta, \dots, a_n \theta] \in \mathbb{R}$
for a list of natural digits. -/
noncomputable def finThetaEval (m : ℕ) (l : List ℕ) : ℝ :=
  GenContFract.finEvalTail (l.map fun a : ℕ ↦ (a : ℝ) * theta m)

/-- Defining equation for `finThetaEval`. -/
theorem finThetaEval_def (m : ℕ) (l : List ℕ) :
    finThetaEval m l = GenContFract.finEvalTail (l.map fun a : ℕ ↦ (a : ℝ) * theta m) := rfl

@[simp]
theorem finThetaEval_nil (m : ℕ) : finThetaEval m [] = 0 := by
  simp [finThetaEval_def]

@[simp]
theorem finThetaEval_cons (m a : ℕ) (rest : List ℕ) :
    finThetaEval m (a :: rest) = ((a : ℝ) * theta m + finThetaEval m rest)⁻¹ := by
  simp [finThetaEval_def, GenContFract.gaussBranch_eq_inv]

/-- The $n$-th convergent $[a_0 \theta, a_1 \theta, \dots, a_{n-1} \theta]$ of an infinite
$0$-indexed digit sequence `a : ℕ → ℕ`. -/
noncomputable def finThetaEvalSeq (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  finThetaEval m ((List.range n).map a)

/-- Defining equation for `finThetaEvalSeq`. -/
theorem finThetaEvalSeq_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    finThetaEvalSeq m a n = finThetaEval m ((List.range n).map a) := rfl

@[simp]
theorem finThetaEvalSeq_zero (m : ℕ) (a : ℕ → ℕ) : finThetaEvalSeq m a 0 = 0 := by
  simp [finThetaEvalSeq_def]

/-- Shift recurrence for `finThetaEvalSeq`. -/
theorem finThetaEvalSeq_succ (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    finThetaEvalSeq m a (n + 1) =
      ((a 0 : ℝ) * theta m + finThetaEvalSeq m (fun i ↦ a (i + 1)) n)⁻¹ := by
  rw [finThetaEvalSeq_def, List.range_succ_eq_map, List.map_cons, List.map_map,
    finThetaEval_cons]
  rfl

/-- Infinite $\theta$-expansion $[a_0 \theta, a_1 \theta, a_2 \theta, \dots] \in \mathbb{R}$
defined as the limit of `finThetaEvalSeq m a n` as `n → ∞`. -/
noncomputable def infThetaEval (m : ℕ) (a : ℕ → ℕ) : ℝ :=
  limUnder atTop (finThetaEvalSeq m a)

/-- Defining equation for `infThetaEval`. -/
theorem infThetaEval_def (m : ℕ) (a : ℕ → ℕ) :
    infThetaEval m a = limUnder atTop (finThetaEvalSeq m a) := rfl

end Papers.arxiv_2309_12662
