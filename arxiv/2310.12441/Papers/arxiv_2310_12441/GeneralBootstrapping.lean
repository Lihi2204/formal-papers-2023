module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_12441.Primitives

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Negacyclic MSB Reduction, Dimension Bounds, and Key/Time Complexity

Section 4 general (non-negacyclic) functional bootstrapping reduction via homomorphic MSB
extraction and Section 5 parameter selection, key-coordinate equivalences, key bit-sizes, and
phase-accumulation multiplication counts for `arXiv:2310.12441v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.counterexample_cyclic_condition_line1664`,
  `Papers.arxiv_2310_12441.IsCyclicTwoMul`, `Papers.arxiv_2310_12441.cyclicExtend`,
  `Papers.arxiv_2310_12441.isCyclicTwoMul_cyclicExtend`: `t`-periodic extensions on `ℤ_{2t}`.
- `Papers.arxiv_2310_12441.centeredRepTwoMul`, `Papers.arxiv_2310_12441.mpLiteral`,
  `Papers.arxiv_2310_12441.isNegacyclic_mpLiteral`,
  `Papers.arxiv_2310_12441.counterexample_mpLiteral_fails_on_upper_half`,
  `Papers.arxiv_2310_12441.mpMSB`, `Papers.arxiv_2310_12441.msbIndicator`,
  `Papers.arxiv_2310_12441.isNegacyclic_mpMSB`,
  `Papers.arxiv_2310_12441.mpMSB_add_half_eq_msbIndicator_mul`,
  `Papers.arxiv_2310_12441.sub_mpMSB_add_half_eq_mod`: literal vs. repaired MSB extraction.
- `Papers.arxiv_2310_12441.trivialNegacyclicExtend`,
  `Papers.arxiv_2310_12441.isNegacyclic_trivialNegacyclicExtend`,
  `Papers.arxiv_2310_12441.not_isNegacyclic_id`, `Papers.arxiv_2310_12441.lweAdd`,
  `Papers.arxiv_2310_12441.lweSub`,
  `Papers.arxiv_2310_12441.isLWEEncryption_double_plaintext_modulus`,
  `Papers.arxiv_2310_12441.twoRoundGeneralBootstrap`,
  `Papers.arxiv_2310_12441.twoRoundGeneralBootstrapping_correct`: two-round general functional
  bootstrapping for arbitrary `f : ZMod t → ZMod t'`.
- `Papers.arxiv_2310_12441.minTestVecDim`,
  `Papers.arxiv_2310_12441.le_two_mul_mul_iff_minTestVecDim_le`,
  `Papers.arxiv_2310_12441.modSwitchInputVarProxy`,
  `Papers.arxiv_2310_12441.heuristic_decryptable_iff_dim_sq_gt`,
  `Papers.arxiv_2310_12441.max_exponent_le_dr`,
  `Papers.arxiv_2310_12441.sharp_exponent_le_dr_of_bound_r`,
  `Papers.arxiv_2310_12441.counterexample_set_par_dr_lt_dt`: dimension and exponent bounds.
- `Papers.arxiv_2310_12441.negacyclicCoeffEquiv`,
  `Papers.arxiv_2310_12441.bootMMPMBootKeyCoordEquiv`,
  `Papers.arxiv_2310_12441.lweKeySwitchCoordEquiv`,
  `Papers.arxiv_2310_12441.bootMMPMBootKeyBits`, `Papers.arxiv_2310_12441.tfheBootKeyBits`,
  `Papers.arxiv_2310_12441.bootMMPMKeySwitchBits`,
  `Papers.arxiv_2310_12441.tfheKeySwitchBits`,
  `Papers.arxiv_2310_12441.bootMMPMPhaseAccumMults`,
  `Papers.arxiv_2310_12441.tfhePhaseAccumMults`: key coordinates, bit-sizes, and FFT counts.

## Source correspondence

- `Large-Plaintext.tex:258-261`, `321-344` (comparison table), `1659-1690`, `1692-1808`.

## Formalization Notes

- `Large-Plaintext.tex:1664`: writes `f(x + t) = f(t)` instead of `f(x + t) = f(x)`, failing for
  `t = 2`, `f = id` (`counterexample_cyclic_condition_line1664`); repaired in `IsCyclicTwoMul`.
- `Large-Plaintext.tex:1674-1687`: defines `mp(x) = -t/2`
  on `[-t/2, t/2)` instead of `[0, t)`, failing on `[t/2, t)` and `[-t/2, 0)`
  (`counterexample_mpLiteral_fails_on_upper_half`); repaired in `mpMSB`.
- `Large-Plaintext.tex:1718-1736`: with `N = Θ(n)`, `‖s‖_2^2 = Θ(n)`, and
  `d_e = 1/2`, `\label{bound:r}` forces `d_r ≥ d_t - 1/2` (`counterexample_set_par_dr_lt_dt`,
  `sharp_exponent_le_dr_of_bound_r`); `d_r ≥ max(d_t, d_q - 1)` holds when `r` dominates `t`
  (`max_exponent_le_dr`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_12441

/-! ### 1. Cyclic Extension, Centered Representatives, and Homomorphic MSB Extraction -/

/-- Counterexample showing that no `F : ZMod 4 → ZMod 2` agreeing with `id` on `{0, 1}` satisfies
`∀ x : ZMod 4, F (x + 2) = F 2`. -/
theorem counterexample_cyclic_condition_line1664 :
    ¬ ∃ F : ZMod 4 → ZMod 2,
      (∀ k : Fin 2, F (k : ℕ) = (id : ZMod 2 → ZMod 2) (k : ℕ)) ∧
        ∀ x : ZMod 4, F (x + 2) = F 2 := by
  rintro ⟨F, hagree, hconst⟩
  have h0 : F 0 = 0 := by simpa using hagree 0
  have h1 : F 1 = 1 := by simpa using hagree 1
  have h20 : F 0 = F 2 := by rw [show (0 : ZMod 4) = 2 + 2 by decide]; exact hconst 2
  have h31 : F 1 = F 2 := by rw [show (1 : ZMod 4) = 3 + 2 by decide]; exact hconst 3
  exact absurd (by rw [← h0, h20, ← h31, h1] : (0 : ZMod 2) = 1) (by decide)

/-- Predicate stating that `F : ZMod (2 * t) → ZMod t'` is `t`-periodic (`F (x + t) = F x`). -/
def IsCyclicTwoMul {t t' : ℕ} (F : ZMod (2 * t) → ZMod t') : Prop :=
  ∀ x : ZMod (2 * t), F (x + (t : ZMod (2 * t))) = F x
theorem isCyclicTwoMul_def {t t' : ℕ} (F : ZMod (2 * t) → ZMod t') :
    IsCyclicTwoMul F = ∀ x : ZMod (2 * t), F (x + (t : ZMod (2 * t))) = F x := by rfl
@[simp] theorem isCyclicTwoMul_iff {t t' : ℕ} {F : ZMod (2 * t) → ZMod t'} :
    IsCyclicTwoMul F ↔ ∀ x : ZMod (2 * t), F (x + (t : ZMod (2 * t))) = F x := by rfl

/-- Canonical `t`-periodic extension of `f : ZMod t → ZMod t'` to `ZMod (2 * t)` via `x.val`. -/
def cyclicExtend {t t' : ℕ} (f : ZMod t → ZMod t') (x : ZMod (2 * t)) : ZMod t' :=
  f (x.val : ZMod t)
theorem cyclicExtend_def {t t' : ℕ} (f : ZMod t → ZMod t') (x : ZMod (2 * t)) :
    cyclicExtend f x = f (x.val : ZMod t) := by rfl
@[simp] theorem cyclicExtend_apply {t t' : ℕ} (f : ZMod t → ZMod t') (x : ZMod (2 * t)) :
    cyclicExtend f x = f (x.val : ZMod t) := by rfl

/-- The canonical extension `cyclicExtend f` is `t`-periodic on `ZMod (2 * t)`. -/
theorem isCyclicTwoMul_cyclicExtend {t t' : ℕ} (f : ZMod t → ZMod t') :
    IsCyclicTwoMul (cyclicExtend f) := by
  by_cases ht : t = 0
  · subst ht; simp [IsCyclicTwoMul]
  · have : NeZero (2 * t) := ⟨by omega⟩
    intro x; simp only [cyclicExtend_apply]; congr 1
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : t < 2 * t),
      ← ZMod.natCast_mod ((x.val + t) % (2 * t)) t, ← ZMod.natCast_mod x.val t,
      Nat.mod_mod_of_dvd _ (dvd_mul_left t 2), Nat.add_mod_right]

/-- On representatives `k < t`, `cyclicExtend f` agrees with `f`. -/
theorem cyclicExtend_natCast_lt {t t' : ℕ} (f : ZMod t → ZMod t') {k : ℕ} (hk : k < t) :
    cyclicExtend f (k : ZMod (2 * t)) = f (k : ZMod t) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  rw [cyclicExtend_apply, ZMod.val_natCast_of_lt (by omega : k < 2 * t)]

/-- Centered representative in `[-t, t)` of `x : ZMod (2 * t)`. -/
def centeredRepTwoMul {t : ℕ} (x : ZMod (2 * t)) : ℤ :=
  if x.val < t then (x.val : ℤ) else (x.val : ℤ) - 2 * (t : ℤ)
theorem centeredRepTwoMul_def {t : ℕ} (x : ZMod (2 * t)) :
    centeredRepTwoMul x = if x.val < t then (x.val : ℤ) else (x.val : ℤ) - 2 * (t : ℤ) := by rfl

/-- Every `centeredRepTwoMul x` is at least `-t`. -/
theorem neg_le_centeredRepTwoMul {t : ℕ} (x : ZMod (2 * t)) : -(t : ℤ) ≤ centeredRepTwoMul x := by
  rw [centeredRepTwoMul_def]; split_ifs <;> omega

/-- When `0 < t`, `centeredRepTwoMul x` is strictly less than `t`. -/
theorem centeredRepTwoMul_lt {t : ℕ} (ht : 0 < t) (x : ZMod (2 * t)) :
    centeredRepTwoMul x < (t : ℤ) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have := ZMod.val_lt x; rw [centeredRepTwoMul_def]; split_ifs <;> omega

/-- When `0 < t`, casting `centeredRepTwoMul x` back to `ZMod (2 * t)` recovers `x`. -/
theorem intCast_centeredRepTwoMul {t : ℕ} (ht : 0 < t) (x : ZMod (2 * t)) :
    (centeredRepTwoMul x : ZMod (2 * t)) = x := by
  have : NeZero (2 * t) := ⟨by omega⟩
  rw [centeredRepTwoMul_def]; split_ifs
  · exact mod_cast ZMod.natCast_zmod_val x
  · push_cast
    rw [show ((2 : ZMod (2 * t)) * (t : ZMod (2 * t))) = 0 from
      mod_cast ZMod.natCast_self (2 * t), sub_zero, ZMod.natCast_zmod_val]

/-- For `0 < t`, `centeredRepTwoMul x` is nonnegative if and only if `x.val < t`. -/
theorem centeredRepTwoMul_nonneg_iff {t : ℕ} (ht : 0 < t) (x : ZMod (2 * t)) :
    0 ≤ centeredRepTwoMul x ↔ x.val < t := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have := ZMod.val_lt x; rw [centeredRepTwoMul_def]; split_ifs <;> omega

/-- For `0 < t`, `centeredRepTwoMul x` is negative if and only if `t ≤ x.val`. -/
theorem centeredRepTwoMul_lt_zero_iff {t : ℕ} (ht : 0 < t) (x : ZMod (2 * t)) :
    centeredRepTwoMul x < 0 ↔ t ≤ x.val := by
  rw [← not_le, centeredRepTwoMul_nonneg_iff ht, not_lt]

private lemma isNegacyclic_twoMul_of_val {t t' : ℕ} {g : ZMod (2 * t) → ZMod t'}
    (h : ∀ k : ℕ, k < t → ((k : ZMod (2 * t))).val = k →
      (((k + t : ℕ) : ZMod (2 * t))).val = k + t →
      g ((k + t : ℕ) : ZMod (2 * t)) = -g (k : ZMod (2 * t))) :
    IsNegacyclic g := by
  rw [isNegacyclic_iff]; intro k
  have hk_lt : (k : ℕ) < t := by have := k.isLt; omega
  have : NeZero (2 * t) := ⟨by omega⟩
  rw [congrArg (Nat.cast (R := ZMod (2 * t))) (by omega : 2 * t / 2 = t), ← Nat.cast_add]
  exact h (k : ℕ) hk_lt (ZMod.val_natCast_of_lt (by omega)) (ZMod.val_natCast_of_lt (by omega))

/-- Literal `mp` function on `ZMod (2 * t)` taking `-t / 2` on `[-t / 2, t / 2)` and `t / 2`
otherwise. -/
def mpLiteral {t : ℕ} (x : ZMod (2 * t)) : ZMod (2 * t) :=
  if -(t / 2 : ℤ) ≤ centeredRepTwoMul x ∧ centeredRepTwoMul x < (t / 2 : ℤ) then
    -((t / 2 : ℕ) : ZMod (2 * t)) else ((t / 2 : ℕ) : ZMod (2 * t))
theorem mpLiteral_def {t : ℕ} (x : ZMod (2 * t)) :
    mpLiteral x = if -(t / 2 : ℤ) ≤ centeredRepTwoMul x ∧ centeredRepTwoMul x < (t / 2 : ℤ) then
      -((t / 2 : ℕ) : ZMod (2 * t)) else ((t / 2 : ℕ) : ZMod (2 * t)) := by rfl

/-- When `t` is even, `mpLiteral` is a nega-cyclic function on `ZMod (2 * t)`. -/
theorem isNegacyclic_mpLiteral {t : ℕ} (heven : Even t) : IsNegacyclic (mpLiteral (t := t)) := by
  rcases heven with ⟨h, rfl⟩
  refine isNegacyclic_twoMul_of_val fun k hk_lt hx0 hx1 ↦ ?_
  simp only [mpLiteral_def, centeredRepTwoMul_def, hx0, hx1]
  split_ifs <;> first | (simp; done) | omega

/-- Counterexample showing that for `t = 4`, `mpLiteral` fails on both `[0, 4)` (`x = 2`) and
`[-4, 0)` (`y = 7`). -/
theorem counterexample_mpLiteral_fails_on_upper_half :
    let x : ZMod 8 := 2; let y : ZMod 8 := 7
    0 ≤ centeredRepTwoMul (t := 4) x ∧ centeredRepTwoMul (t := 4) x < 4 ∧
      mpLiteral (t := 4) x + ((4 / 2 : ℕ) : ZMod 8) = 4 ∧ (4 : ZMod 8) ≠ 0 ∧
      ¬ ((x - (mpLiteral (t := 4) x + ((4 / 2 : ℕ) : ZMod 8))).val < 4) ∧
      centeredRepTwoMul (t := 4) y < 0 ∧ mpLiteral (t := 4) y + ((4 / 2 : ℕ) : ZMod 8) = 0 ∧
      ¬ ((y - (mpLiteral (t := 4) y + ((4 / 2 : ℕ) : ZMod 8))).val < 4) := by decide

/-- Repaired nega-cyclic MSB extractor on `ZMod (2 * t)`, taking `-t / 2` on `[0, t)` and `t / 2`
on `[-t, 0)`. -/
def mpMSB {t : ℕ} (x : ZMod (2 * t)) : ZMod (2 * t) :=
  if 0 ≤ centeredRepTwoMul x then -((t / 2 : ℕ) : ZMod (2 * t)) else ((t / 2 : ℕ) : ZMod (2 * t))
theorem mpMSB_def {t : ℕ} (x : ZMod (2 * t)) :
    mpMSB x = if 0 ≤ centeredRepTwoMul x then -((t / 2 : ℕ) : ZMod (2 * t))
      else ((t / 2 : ℕ) : ZMod (2 * t)) := by rfl

/-- Binary MSB / negativity indicator (`1` if `centeredRepTwoMul x < 0`, and `0` otherwise). -/
def msbIndicator {t : ℕ} (x : ZMod (2 * t)) : ℕ := if centeredRepTwoMul x < 0 then 1 else 0
theorem msbIndicator_def {t : ℕ} (x : ZMod (2 * t)) :
    msbIndicator x = if centeredRepTwoMul x < 0 then 1 else 0 := by rfl

/-- `mpMSB` is nega-cyclic on `ZMod (2 * t)`. -/
theorem isNegacyclic_mpMSB {t : ℕ} : IsNegacyclic (mpMSB (t := t)) := by
  refine isNegacyclic_twoMul_of_val fun k hk_lt hx0 hx1 ↦ ?_
  simp only [mpMSB_def, centeredRepTwoMul_def, hx0, hx1]
  split_ifs <;> first | (simp; done) | omega

/-- For even `t`, `mpMSB x + t / 2` equals `msbIndicator x * t` in `ZMod (2 * t)`. -/
theorem mpMSB_add_half_eq_msbIndicator_mul {t : ℕ} (heven : Even t) (x : ZMod (2 * t)) :
    mpMSB x + ((t / 2 : ℕ) : ZMod (2 * t)) = ((msbIndicator x * t : ℕ) : ZMod (2 * t)) := by
  rcases heven with ⟨h, rfl⟩
  rw [mpMSB_def, msbIndicator_def, show (h + h) / 2 = h by omega]
  by_cases hc : 0 ≤ centeredRepTwoMul x
  · simp [hc, not_lt.mpr hc]
  · simp [hc, lt_of_not_ge hc, Nat.cast_add]

/-- Subtracting `mpMSB x + t / 2` from any `x : ZMod (2 * t)` (for positive even `t`) yields the
canonical residue `x.val % t` in `[0, t)`. -/
theorem sub_mpMSB_add_half_eq_mod {t : ℕ} (ht : 0 < t) (heven : Even t) (x : ZMod (2 * t)) :
    x - (mpMSB x + ((t / 2 : ℕ) : ZMod (2 * t))) = ((x.val % t : ℕ) : ZMod (2 * t)) ∧
      (x - (mpMSB x + ((t / 2 : ℕ) : ZMod (2 * t)))).val < t := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have hx_lt : x.val < 2 * t := ZMod.val_lt x
  rw [mpMSB_add_half_eq_msbIndicator_mul heven, msbIndicator_def]
  have hmain : (x - ((if centeredRepTwoMul x < 0 then 1 else 0) * t : ℕ) : ZMod (2 * t)) =
      ((x.val % t : ℕ) : ZMod (2 * t)) := by
    by_cases hlt : x.val < t
    · have hc : ¬ (centeredRepTwoMul x < 0) :=
        not_lt.mpr ((centeredRepTwoMul_nonneg_iff ht x).mpr hlt)
      simp only [hc, ↓reduceIte, zero_mul, Nat.cast_zero, sub_zero, Nat.mod_eq_of_lt hlt]
      exact (ZMod.natCast_zmod_val x).symm
    · have hc : centeredRepTwoMul x < 0 :=
        (centeredRepTwoMul_lt_zero_iff ht x).mpr (not_lt.mp hlt)
      have hmod : x.val % t = x.val - t := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
      simp only [hc, ↓reduceIte, one_mul, hmod]
      exact sub_eq_iff_eq_add.mpr (by
        rw [← Nat.cast_add, show x.val - t + t = x.val by omega, ZMod.natCast_zmod_val])
  refine ⟨hmain, ?_⟩
  rw [hmain, ZMod.val_natCast_of_lt (by have := Nat.mod_lt x.val ht; omega)]
  exact Nat.mod_lt x.val ht

/-- Exact MSB removal for `m : ZMod t` corrupted by an arbitrary unknown MSB `b : Bool`. -/
theorem sub_mpMSB_add_half_bit_shift {t : ℕ} (ht : 0 < t) (heven : Even t)
    (m : ZMod t) (b : Bool) :
    let x : ZMod (2 * t) := (m.val : ZMod (2 * t)) + if b then (t : ZMod (2 * t)) else 0
    x - (mpMSB x + ((t / 2 : ℕ) : ZMod (2 * t))) = (m.val : ZMod (2 * t)) := by
  have : NeZero t := ⟨ht.ne'⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  have hm_lt : m.val < t := ZMod.val_lt m
  dsimp only; rw [(sub_mpMSB_add_half_eq_mod ht heven _).1]; congr 1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [ZMod.val_natCast_of_lt (by omega : m.val < 2 * t), Nat.mod_eq_of_lt hm_lt]
  · simp only [↓reduceIte, ← Nat.cast_add]
    rw [ZMod.val_natCast_of_lt (by omega : m.val + t < 2 * t), Nat.add_mod_right,
      Nat.mod_eq_of_lt hm_lt]

/-! ### 2. Trivial Nega-Cyclic Extension and Two-Round General Functional Bootstrapping -/

/-- Trivial nega-cyclic extension of `f : ZMod t → ZMod t'` from `[0, t)` to `ZMod (2 * t)`. -/
def trivialNegacyclicExtend {t t' : ℕ} (f : ZMod t → ZMod t') (x : ZMod (2 * t)) : ZMod t' :=
  if x.val < t then f (x.val : ZMod t) else -f ((x.val - t : ℕ) : ZMod t)
theorem trivialNegacyclicExtend_def {t t' : ℕ} (f : ZMod t → ZMod t') (x : ZMod (2 * t)) :
    trivialNegacyclicExtend f x =
      if x.val < t then f (x.val : ZMod t) else -f ((x.val - t : ℕ) : ZMod t) := by rfl

/-- `trivialNegacyclicExtend f` is nega-cyclic for every function `f : ZMod t → ZMod t'`. -/
theorem isNegacyclic_trivialNegacyclicExtend {t t' : ℕ} (f : ZMod t → ZMod t') :
    IsNegacyclic (trivialNegacyclicExtend f) := by
  refine isNegacyclic_twoMul_of_val fun k hk_lt hx0 hx1 ↦ ?_
  simp only [trivialNegacyclicExtend_def, hx0, hx1]
  split_ifs <;> first | (simp; done) | omega

/-- On `m.val` (`m : ZMod t`, `0 < t`), `trivialNegacyclicExtend f` evaluates to `f m`. -/
theorem trivialNegacyclicExtend_natCast {t t' : ℕ} (ht : 0 < t) (f : ZMod t → ZMod t')
    (m : ZMod t) : trivialNegacyclicExtend f (m.val : ZMod (2 * t)) = f m := by
  have : NeZero t := ⟨ht.ne'⟩; have : NeZero (2 * t) := ⟨by omega⟩
  have hm_lt : m.val < t := ZMod.val_lt m
  rw [trivialNegacyclicExtend_def, ZMod.val_natCast_of_lt (by omega : m.val < 2 * t)]
  simp only [hm_lt, ↓reduceIte]; exact congrArg f (ZMod.natCast_zmod_val m)

/-- The identity function `id : ZMod t → ZMod t` is not nega-cyclic for any positive even `t`. -/
theorem not_isNegacyclic_id {t : ℕ} (ht : 0 < t) (heven : Even t) :
    ¬ IsNegacyclic (id : ZMod t → ZMod t) := by
  have : NeZero t := ⟨ht.ne'⟩
  rcases heven with ⟨h, rfl⟩
  rw [isNegacyclic_iff]; intro hneg
  have h0 := hneg ⟨0, by omega⟩
  simp only [id_eq, Nat.cast_zero, zero_add, neg_zero, show (h + h) / 2 = h by omega] at h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (by omega : h < h + h), ZMod.val_zero] at hval; omega

/-- Componentwise homomorphic addition of `LWE_{n, q}` ciphertexts. -/
def lweAdd {n q : ℕ} (ct₁ ct₂ : LWECiphertext n q) : LWECiphertext n q :=
  (ct₁.1 + ct₂.1, ct₁.2 + ct₂.2)
theorem lweAdd_def {n q : ℕ} (ct₁ ct₂ : LWECiphertext n q) :
    lweAdd ct₁ ct₂ = (ct₁.1 + ct₂.1, ct₁.2 + ct₂.2) := by rfl
@[simp] theorem lwePhase_lweAdd {n q : ℕ} (s : Fin n → ZMod q) (ct₁ ct₂ : LWECiphertext n q) :
    lwePhase s (lweAdd ct₁ ct₂) = lwePhase s ct₁ + lwePhase s ct₂ := by
  simp only [lweAdd_def, lwePhase_def, add_dotProduct]; ring

/-- Componentwise homomorphic subtraction of `LWE_{n, q}` ciphertexts. -/
def lweSub {n q : ℕ} (ct₁ ct₂ : LWECiphertext n q) : LWECiphertext n q :=
  (ct₁.1 - ct₂.1, ct₁.2 - ct₂.2)
theorem lweSub_def {n q : ℕ} (ct₁ ct₂ : LWECiphertext n q) :
    lweSub ct₁ ct₂ = (ct₁.1 - ct₂.1, ct₁.2 - ct₂.2) := by rfl
@[simp] theorem lwePhase_lweSub {n q : ℕ} (s : Fin n → ZMod q) (ct₁ ct₂ : LWECiphertext n q) :
    lwePhase s (lweSub ct₁ ct₂) = lwePhase s ct₁ - lwePhase s ct₂ := by
  simp only [lweSub_def, lwePhase_def, sub_dotProduct]; ring

/-- Every `x : ZMod (2 * t)` (`0 < t`) with `(x.val : ZMod t) = m` decomposes into `m.val + b * t`
for some MSB bit `b : Bool`. -/
theorem exists_msb_bit_of_mod_eq {t : ℕ} (ht : 0 < t) (x : ZMod (2 * t)) (m : ZMod t)
    (hm : (x.val : ZMod t) = m) :
    ∃ b : Bool, x = (m.val : ZMod (2 * t)) + if b then (t : ZMod (2 * t)) else 0 := by
  have : NeZero t := ⟨ht.ne'⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  have hx_lt : x.val < 2 * t := ZMod.val_lt x
  have hm_val : m.val = x.val % t := by rw [← hm, ZMod.val_natCast]
  by_cases hlt : x.val < t
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hm_val, Nat.mod_eq_of_lt hlt]
    exact (ZMod.natCast_zmod_val x).symm
  · refine ⟨true, ?_⟩
    have hmod : x.val % t = x.val - t := by
      rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
    simp only [↓reduceIte, hm_val, hmod, ← Nat.cast_add]
    rw [show x.val - t + t = x.val by omega, ZMod.natCast_zmod_val]

/-- Halving a modulus-`t` LWE phase relation (`2 * (lwePhase s ct - e) = m.val * (q / t)` with
`2 * t ∣ q` and `0 < t`) produces a modulus-`(2 * t)` LWE encryption of `m.val + b * t` with an
unknown MSB bit `b : Bool`. -/
theorem isLWEEncryption_double_plaintext_modulus {n q t : ℕ} (ht : 0 < t) (hdvd : 2 * t ∣ q)
    (s : Fin n → ZMod q) (ct : LWECiphertext n q) (m : ZMod t) (e : ℤ)
    (hphase : 2 * (lwePhase s ct - (e : ZMod q)) = ((m.val * (q / t) : ℕ) : ZMod q)) :
    ∃ b : Bool,
      IsLWEEncryption (2 * t) s ct
        ((m.val : ZMod (2 * t)) + if b then (t : ZMod (2 * t)) else 0) e := by
  have : NeZero t := ⟨ht.ne'⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  have hm_lt : m.val < t := ZMod.val_lt m
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨false, ?_⟩
    rw [isLWEEncryption_iff, Nat.zero_div, mul_zero, Nat.cast_zero, zero_add]
    let diff : ZMod 0 := lwePhase s ct - Int.cast e
    rcases ZMod.intCast_surjective diff with ⟨z, hz⟩
    have h2z : (Int.cast (2 * z) : ZMod 0) = 0 := by
      push_cast; rw [hz]; simpa [diff] using hphase
    have hz0 : z = 0 := by
      have hdvd0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * z) 0).mp h2z; omega
    exact sub_eq_zero.mp (by
      rw [show lwePhase s ct - Int.cast e = diff from rfl, ← hz, hz0]; simp)
  · have : NeZero q := ⟨hq0⟩
    let d := q / (2 * t)
    have hq_eq : q = 2 * t * d := (Nat.mul_div_cancel' hdvd).symm
    have hqt_eq : q / t = 2 * d := by
      rw [show q = t * (2 * d) by rw [hq_eq]; ring, Nat.mul_div_cancel_left _ ht]
    let u : ZMod q := lwePhase s ct - (e : ZMod q)
    have hu_lt : u.val < q := ZMod.val_lt u
    have h2u : (2 * u.val) % q = 2 * m.val * d := by
      have hcast : (((2 * u.val : ℕ) : ZMod q)).val = (((m.val * (q / t) : ℕ) : ZMod q)).val := by
        rw [show ((2 * u.val : ℕ) : ZMod q) = 2 * u by push_cast; rw [ZMod.natCast_zmod_val]]
        exact congrArg ZMod.val hphase
      have hlt_rhs : m.val * (q / t) < q := by
        rw [hqt_eq, hq_eq]
        have : 0 < d := by have : 0 < q := Nat.pos_of_ne_zero hq0; nlinarith
        nlinarith
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hlt_rhs, hqt_eq] at hcast; linarith
    by_cases hlt_q : 2 * u.val < q
    · rw [Nat.mod_eq_of_lt hlt_q] at h2u
      have hu_val : u.val = m.val * d := by linarith
      refine ⟨false, ?_⟩
      rw [isLWEEncryption_iff]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero,
        ZMod.val_natCast_of_lt (by omega : m.val < 2 * t)]
      exact eq_add_of_sub_eq (by rw [← hu_val, ZMod.natCast_zmod_val])
    · rw [Nat.mod_eq_sub_mod (not_lt.mp hlt_q), Nat.mod_eq_of_lt (by omega)] at h2u
      have hu_val : u.val = (m.val + t) * d := by
        have hsum : 2 * u.val = q + 2 * m.val * d := by omega
        linarith [hq_eq, show 2 * ((m.val + t) * d) = 2 * t * d + 2 * m.val * d by ring]
      refine ⟨true, ?_⟩
      rw [isLWEEncryption_iff]
      simp only [↓reduceIte, ← Nat.cast_add,
        ZMod.val_natCast_of_lt (by omega : m.val + t < 2 * t)]
      exact eq_add_of_sub_eq (by rw [← hu_val, ZMod.natCast_zmod_val])

/-- Two-round general functional bootstrapping operator: extracts the unknown MSB via `boot₁`,
adds `trivialLWE n q (t / 2)` and subtracts from `ct`, then evaluates `boot₂`. -/
def twoRoundGeneralBootstrap {n q : ℕ} (t : ℕ)
    (boot₁ boot₂ : LWECiphertext n q → LWECiphertext n q) (ct : LWECiphertext n q) :
    LWECiphertext n q :=
  boot₂ (lweSub ct (lweAdd (boot₁ ct) (trivialLWE n q ((t / 2 : ℕ) : ZMod (2 * t)))))

theorem twoRoundGeneralBootstrap_def {n q : ℕ} (t : ℕ)
    (boot₁ boot₂ : LWECiphertext n q → LWECiphertext n q) (ct : LWECiphertext n q) :
    twoRoundGeneralBootstrap t boot₁ boot₂ ct =
      boot₂ (lweSub ct (lweAdd (boot₁ ct) (trivialLWE n q ((t / 2 : ℕ) : ZMod (2 * t))))) := by
  rfl

private lemma natCast_mul_div_eq_of_zmod_eq {t q : ℕ} (ht : 0 < t) (hdvd : 2 * t ∣ q)
    {a b : ℕ} (hab : (a : ZMod (2 * t)) = (b : ZMod (2 * t))) :
    ((a * (q / (2 * t)) : ℕ) : ZMod q) = ((b * (q / (2 * t)) : ℕ) : ZMod q) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  have hmod : a % (2 * t) = b % (2 * t) := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hab
  have hq_eq : 2 * t * (q / (2 * t)) = q := Nat.mul_div_cancel' hdvd
  have hsplit (c : ℕ) : c * (q / (2 * t)) =
      (c / (2 * t)) * q + (c % (2 * t)) * (q / (2 * t)) := by
    conv_lhs => rw [← Nat.div_add_mod c (2 * t)]
    calc (2 * t * (c / (2 * t)) + c % (2 * t)) * (q / (2 * t))
        = (c / (2 * t)) * (2 * t * (q / (2 * t))) + (c % (2 * t)) * (q / (2 * t)) := by ring
      _ = (c / (2 * t)) * q + (c % (2 * t)) * (q / (2 * t)) := by rw [hq_eq]
  rw [hsplit a, hsplit b, hmod]; simp

/-- After Round 1 (`mpMSB` extraction), subtracting `boot₁ ct + trivialLWE n q (t / 2)` from `ct`
produces an `LWE_{n, q}` encryption of `(x.val % t : ZMod (2 * t))` with error `e₀ - e₁`. -/
theorem isLWEEncryption_msb_removed {n q t : ℕ} (ht : 0 < t) (heven : Even t) (hdvd : 2 * t ∣ q)
    (s : Fin n → ZMod q) (ct ct₁ : LWECiphertext n q) (x : ZMod (2 * t)) (e₀ e₁ : ℤ)
    (hct : IsLWEEncryption (2 * t) s ct x e₀)
    (hct₁ : IsLWEEncryption (2 * t) s ct₁ (mpMSB x) e₁) :
    IsLWEEncryption (2 * t) s
      (lweSub ct (lweAdd ct₁ (trivialLWE n q ((t / 2 : ℕ) : ZMod (2 * t)))))
      ((x.val % t : ℕ) : ZMod (2 * t)) (e₀ - e₁) := by
  have : NeZero (2 * t) := ⟨by omega⟩
  let y : ZMod (2 * t) := ((x.val % t : ℕ) : ZMod (2 * t))
  let u : ZMod (2 * t) := mpMSB x
  let h : ZMod (2 * t) := ((t / 2 : ℕ) : ZMod (2 * t))
  have hsum_zmod : ((y.val + u.val + h.val : ℕ) : ZMod (2 * t)) = (x.val : ZMod (2 * t)) := by
    push_cast; simp only [ZMod.natCast_zmod_val]
    exact add_assoc y u h ▸ (sub_eq_iff_eq_add.mp (sub_mpMSB_add_half_eq_mod ht heven x).1).symm
  have hscaled := natCast_mul_div_eq_of_zmod_eq ht hdvd hsum_zmod
  rw [isLWEEncryption_iff] at hct hct₁ ⊢
  rw [lwePhase_lweSub, lwePhase_lweAdd, lwePhase_trivialLWE, hct, hct₁, ← hscaled,
    show (y.val + u.val + h.val) * (q / (2 * t)) =
      y.val * (q / (2 * t)) + u.val * (q / (2 * t)) + h.val * (q / (2 * t)) by ring]
  push_cast; ring

/-- Correctness of two-round general functional bootstrapping for an arbitrary (possibly
non-negacyclic) function `f : ZMod t → ZMod t'`. -/
theorem twoRoundGeneralBootstrapping_correct {n q t t' : ℕ} (ht : 0 < t) (heven : Even t)
    (hdvd : 2 * t ∣ q) (s : Fin n → ZMod q) (f : ZMod t → ZMod t')
    (boot₁ boot₂ : LWECiphertext n q → LWECiphertext n q)
    (ct : LWECiphertext n q) (m : ZMod t) (b : Bool) (e₀ e₁ : ℤ)
    (hct : IsLWEEncryption (2 * t) s ct
      ((m.val : ZMod (2 * t)) + if b then (t : ZMod (2 * t)) else 0) e₀)
    (hboot₁ : IsLWEEncryption (2 * t) s (boot₁ ct)
      (mpMSB ((m.val : ZMod (2 * t)) + if b then (t : ZMod (2 * t)) else 0)) e₁)
    (herr : 2 * |e₀ - e₁| < (q / (2 * t) : ℤ))
    (hboot₂ : IsFunctionalBootstrapping s (trivialNegacyclicExtend f) boot₂) :
    IsDecryptableLWE t' s (twoRoundGeneralBootstrap t boot₁ boot₂ ct) (f m) := by
  let x : ZMod (2 * t) := (m.val : ZMod (2 * t)) + if b then (t : ZMod (2 * t)) else 0
  have hx_mod : ((x.val % t : ℕ) : ZMod (2 * t)) = (m.val : ZMod (2 * t)) := by
    rw [← (sub_mpMSB_add_half_eq_mod ht heven x).1]
    exact sub_mpMSB_add_half_bit_shift ht heven m b
  have hclean : IsLWEEncryption (2 * t) s
      (lweSub ct (lweAdd (boot₁ ct) (trivialLWE n q ((t / 2 : ℕ) : ZMod (2 * t)))))
      (m.val : ZMod (2 * t)) (e₀ - e₁) := by
    rw [← hx_mod]
    exact isLWEEncryption_msb_removed ht heven hdvd s ct (boot₁ ct) x e₀ e₁ hct hboot₁
  rw [isFunctionalBootstrapping_def] at hboot₂
  rw [twoRoundGeneralBootstrap_def, ← trivialNegacyclicExtend_natCast ht f m]
  exact hboot₂ (isNegacyclic_trivialNegacyclicExtend f) _ _
    (isDecryptableLWE_iff.mpr ⟨e₀ - e₁, hclean, herr⟩)

/-- Corollary of `twoRoundGeneralBootstrapping_correct` in terms of `cyclicExtend f` on any
`x : ZMod (2 * t)`. -/
theorem twoRoundGeneralBootstrapping_cyclicExtend_correct {n q t t' : ℕ} (ht : 0 < t)
    (heven : Even t) (hdvd : 2 * t ∣ q) (s : Fin n → ZMod q) (f : ZMod t → ZMod t')
    (boot₁ boot₂ : LWECiphertext n q → LWECiphertext n q)
    (ct : LWECiphertext n q) (x : ZMod (2 * t)) (e₀ e₁ : ℤ)
    (hct : IsLWEEncryption (2 * t) s ct x e₀)
    (hboot₁ : IsLWEEncryption (2 * t) s (boot₁ ct) (mpMSB x) e₁)
    (herr : 2 * |e₀ - e₁| < (q / (2 * t) : ℤ))
    (hboot₂ : IsFunctionalBootstrapping s (trivialNegacyclicExtend f) boot₂) :
    IsDecryptableLWE t' s (twoRoundGeneralBootstrap t boot₁ boot₂ ct) (cyclicExtend f x) := by
  rcases exists_msb_bit_of_mod_eq ht x (x.val : ZMod t) rfl with ⟨b, hb⟩
  rw [cyclicExtend_apply]
  exact twoRoundGeneralBootstrapping_correct ht heven hdvd s f boot₁ boot₂ ct
    (x.val : ZMod t) b e₀ e₁ (hb ▸ hct) (hb ▸ hboot₁) herr hboot₂

/-! ### 3. Section 5 Dimension Thresholds, Variance Proxy, and Scaling Exponents -/

/-- Minimal test-vector dimension `⌈q / (2N)⌉ = (q + 2N - 1) / (2N)`. -/
def minTestVecDim (q N : ℕ) : ℕ := (q + 2 * N - 1) / (2 * N)
theorem minTestVecDim_def (q N : ℕ) : minTestVecDim q N = (q + 2 * N - 1) / (2 * N) := by rfl

/-- Exact ceiling equivalence `q ≤ 2 * N * r ↔ minTestVecDim q N ≤ r` for `0 < N`. -/
theorem le_two_mul_mul_iff_minTestVecDim_le {q N r : ℕ} (hN : 0 < N) :
    q ≤ 2 * N * r ↔ minTestVecDim q N ≤ r := by
  rw [minTestVecDim_def]; constructor
  · intro hle
    have h1 : q + 2 * N - 1 < (r + 1) * (2 * N) := by
      have : (r + 1) * (2 * N) = 2 * N * r + 2 * N := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr h1)
  · intro hdiv
    have := Nat.div_add_mod (q + 2 * N - 1) (2 * N)
    have : (q + 2 * N - 1) % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
    have := Nat.mul_le_mul_left (2 * N) hdiv; omega

/-- At `r = minTestVecDim q N` (`0 < N`), `q ≤ 2 * N * minTestVecDim q N`. -/
theorem le_two_mul_mul_minTestVecDim {q N : ℕ} (hN : 0 < N) : q ≤ 2 * N * minTestVecDim q N :=
  (le_two_mul_mul_iff_minTestVecDim_le hN).mpr le_rfl

/-- Variance proxy `σ² = (2 N r / q)² β² + (‖s‖₂² + 1) / 12` after `q → 2 N r` switching. -/
noncomputable def modSwitchInputVarProxy (N r q : ℕ) (β sNormSq : ℝ) : ℝ :=
  (2 * (N : ℝ) * (r : ℝ) / (q : ℝ)) ^ 2 * β ^ 2 + (sNormSq + 1) / 12
theorem modSwitchInputVarProxy_def (N r q : ℕ) (β sNormSq : ℝ) :
    modSwitchInputVarProxy N r q β sNormSq =
      (2 * (N : ℝ) * (r : ℝ) / (q : ℝ)) ^ 2 * β ^ 2 + (sNormSq + 1) / 12 := by rfl

/-- When `0 ≤ sNormSq`, `modSwitchInputVarProxy` is strictly positive. -/
theorem modSwitchInputVarProxy_pos (N r q : ℕ) (β : ℝ) {sNormSq : ℝ} (hs : 0 ≤ sNormSq) :
    0 < modSwitchInputVarProxy N r q β sNormSq := by rw [modSwitchInputVarProxy_def]; positivity

/-- Algebraic equivalence between the heuristic post-modulus-switch decryptability condition
`H * √σ² < (2 N r) / (2 t)` and `N² r² > ((‖s‖₂² + 1) / 12) / (1 / (H² t²) - 4 β² / q²)`. -/
theorem heuristic_decryptable_iff_dim_sq_gt {N r q t : ℕ} {H β sNormSq : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hq : 0 < q) (ht : 0 < t) (hH : 0 < H) (hs : 0 ≤ sNormSq)
    (hdenom : 0 < 1 / (H ^ 2 * (t : ℝ) ^ 2) - 4 * β ^ 2 / (q : ℝ) ^ 2) :
    H * Real.sqrt (modSwitchInputVarProxy N r q β sNormSq) <
        (2 * (N : ℝ) * (r : ℝ)) / (2 * (t : ℝ)) ↔
      (N : ℝ) ^ 2 * (r : ℝ) ^ 2 >
        ((sNormSq + 1) / 12) / (1 / (H ^ 2 * (t : ℝ) ^ 2) - 4 * β ^ 2 / (q : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hrhs_pos : 0 < (2 * (N : ℝ) * (r : ℝ)) / (2 * (t : ℝ)) / H := by positivity
  rw [mul_comm H, ← lt_div_iff₀ hH,
    Real.sqrt_lt (modSwitchInputVarProxy_pos N r q β hs).le hrhs_pos.le,
    gt_iff_lt, div_lt_iff₀ hdenom, modSwitchInputVarProxy_def,
    show ((2 * (N : ℝ) * (r : ℝ)) / (2 * (t : ℝ)) / H) ^ 2 =
      (N : ℝ) ^ 2 * (r : ℝ) ^ 2 * (1 / (H ^ 2 * (t : ℝ) ^ 2)) by field_simp,
    show (2 * (N : ℝ) * (r : ℝ) / (q : ℝ)) ^ 2 * β ^ 2 =
      (N : ℝ) ^ 2 * (r : ℝ) ^ 2 * (4 * β ^ 2 / (q : ℝ) ^ 2) by field_simp; ring]
  constructor <;> intro h <;> linarith

/-- If `(n : ℝ) ^ a ≤ C * (n : ℝ) ^ b` holds for all natural numbers `n ≥ 2`, then `a ≤ b`. -/
theorem rpow_le_const_mul_rpow_imp_le {a b C : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ a ≤ C * (n : ℝ) ^ b) : a ≤ b := by
  by_contra hlt; push Not at hlt
  let δ : ℝ := (2 : ℝ) ^ (a - b) - 1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hlt))
  rcases exists_nat_gt (max C 1 / δ) with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have hk_eq : k = 0 := by omega
    subst hk_eq; linarith [div_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hδ]
  have h2k : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hk_pos
  have hdiv : ((2 ^ k : ℕ) : ℝ) ^ (a - b) ≤ C := by
    rw [Real.rpow_sub (by positivity)]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) b)).mpr (h (2 ^ k) h2k)
  have hpow_eq : ((2 ^ k : ℕ) : ℝ) ^ (a - b) = (1 + δ) ^ k := by
    rw [show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) by norm_cast,
      ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast,
      show 1 + δ = (2 : ℝ) ^ (a - b) by simp [δ]]
  linarith [one_add_mul_le_pow (by linarith : -2 ≤ δ) k, (div_lt_iff₀ hδ).mp hk, le_max_left C 1]

/-- Polynomial-scaling exponent bound: if `(n : ℝ) ^ d_q ≤ C₁ * n * (n : ℝ) ^ d_r` and
`(n : ℝ) ^ d_t ≤ C₂ * (n : ℝ) ^ d_r` for all `n ≥ 2`, then `max d_t (d_q - 1) ≤ d_r`. -/
theorem max_exponent_le_dr {d_r d_t d_q C₁ C₂ : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ d_q ≤ C₁ * (n : ℝ) * (n : ℝ) ^ d_r ∧ (n : ℝ) ^ d_t ≤ C₂ * (n : ℝ) ^ d_r) :
    max d_t (d_q - 1) ≤ d_r := by
  refine max_le (rpow_le_const_mul_rpow_imp_le fun n hn ↦ (h n hn).2) ?_
  have hq : d_q ≤ 1 + d_r :=
    rpow_le_const_mul_rpow_imp_le (C := C₁) fun n hn ↦ by
      rw [Real.rpow_add (by positivity), Real.rpow_one, ← mul_assoc]; exact (h n hn).1
  linarith

/-- Sharp polynomial-scaling exponent bound under `N = Θ(n)` and `‖s‖₂² = Θ(n)`: if
`(n : ℝ) ^ d_q ≤ C₁ * n * (n : ℝ) ^ d_r` and
`n * ((n : ℝ) ^ d_t) ^ 2 ≤ C₂ * n ^ 2 * ((n : ℝ) ^ d_r) ^ 2` for all `n ≥ 2`, then
`max (d_t - 1 / 2) (d_q - 1) ≤ d_r`. -/
theorem sharp_exponent_le_dr_of_bound_r {d_r d_t d_q C₁ C₂ : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ d_q ≤ C₁ * (n : ℝ) * (n : ℝ) ^ d_r ∧
        (n : ℝ) * ((n : ℝ) ^ d_t) ^ 2 ≤ C₂ * (n : ℝ) ^ 2 * ((n : ℝ) ^ d_r) ^ 2) :
    max (d_t - 1 / 2) (d_q - 1) ≤ d_r := by
  refine max_le ?_ ?_
  · have hdt : 1 + 2 * d_t ≤ 2 + 2 * d_r :=
      rpow_le_const_mul_rpow_imp_le (C := C₂) fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm (2 : ℝ) d_t, Real.rpow_mul hn_pos.le,
          Real.rpow_two, Real.rpow_add hn_pos, Real.rpow_two, mul_comm (2 : ℝ) d_r,
          Real.rpow_mul hn_pos.le, Real.rpow_two, ← mul_assoc]
        exact (h n hn).2
    linarith
  · have hq : d_q ≤ 1 + d_r :=
      rpow_le_const_mul_rpow_imp_le (C := C₁) fun n hn ↦ by
        rw [Real.rpow_add (by positivity), Real.rpow_one, ← mul_assoc]; exact (h n hn).1
    linarith

/-- Counterexample showing that for `d_t = 1`, `d_e = 1 / 2`, `d_q = 3 / 2`, and `d_r = 3 / 4`,
along `n = m ^ 4` (`m ≥ 1`) with `N = t = m ^ 4`, `r = 2 m ^ 3`, `q = 4 m ^ 6`, `β = m ^ 2`, and
`sNormSq = m ^ 4`, both `q ≤ 2 * N * r` and `1 * √σ² < (2 N r) / (2 t)` hold for all `m ≥ 1`. -/
theorem counterexample_set_par_dr_lt_dt :
    let d_t : ℝ := 1; let d_e : ℝ := 1 / 2; let d_q : ℝ := 3 / 2; let d_r : ℝ := 3 / 4
    0 < d_r ∧ 0 < d_t ∧ 0 < d_q ∧ 0 < d_e ∧ d_t + d_e ≤ d_q ∧ 1 / 2 ≤ d_e ∧ d_r < d_t ∧
      ∀ m : ℕ, 1 ≤ m →
        let N : ℕ := m ^ 4; let r : ℕ := 2 * m ^ 3; let q : ℕ := 4 * m ^ 6; let t : ℕ := m ^ 4
        let β : ℝ := (m : ℝ) ^ 2; let sNormSq : ℝ := (m : ℝ) ^ 4
        q ≤ 2 * N * r ∧ 0 < 1 / (1 ^ 2 * (t : ℝ) ^ 2) - 4 * β ^ 2 / (q : ℝ) ^ 2 ∧
          1 * Real.sqrt (modSwitchInputVarProxy N r q β sNormSq) <
            (2 * (N : ℝ) * (r : ℝ)) / (2 * (t : ℝ)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun m hm ↦ ?_⟩
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hinit : 4 * m ^ 6 ≤ 2 * m ^ 4 * (2 * m ^ 3) := by
    linarith [Nat.pow_le_pow_right hm (by norm_num : 6 ≤ 7),
      show 2 * m ^ 4 * (2 * m ^ 3) = 4 * m ^ 7 by ring]
  have hdenom_eq : 1 / (1 ^ 2 * ((m ^ 4 : ℕ) : ℝ) ^ 2) -
      4 * ((m : ℝ) ^ 2) ^ 2 / ((4 * m ^ 6 : ℕ) : ℝ) ^ 2 = 3 / (4 * (m : ℝ) ^ 8) := by
    push_cast; field_simp; ring
  have hdenom : 0 < 1 / (1 ^ 2 * ((m ^ 4 : ℕ) : ℝ) ^ 2) -
      4 * ((m : ℝ) ^ 2) ^ 2 / ((4 * m ^ 6 : ℕ) : ℝ) ^ 2 := by rw [hdenom_eq]; positivity
  refine ⟨hinit, hdenom, ?_⟩
  rw [heuristic_decryptable_iff_dim_sq_gt (by positivity) (by positivity) (by positivity)
    (by positivity) zero_lt_one (by positivity) hdenom, hdenom_eq, gt_iff_lt,
    show (((m : ℝ) ^ 4 + 1) / 12) / (3 / (4 * (m : ℝ) ^ 8)) =
      ((m : ℝ) ^ 4 + 1) * (m : ℝ) ^ 8 / 9 by field_simp; ring]
  push_cast
  have hm4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm_real
  have hm12_le : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hm_real (by norm_num)
  have hm8_pos : (0 : ℝ) < (m : ℝ) ^ 8 := by positivity
  nlinarith [show ((m ^ 4 : ℝ)) ^ 2 * (2 * (m : ℝ) ^ 3) ^ 2 = 4 * (m : ℝ) ^ 14 by ring,
    show ((m : ℝ) ^ 4 + 1) * (m : ℝ) ^ 8 ≤ 2 * (m : ℝ) ^ 12 by nlinarith]

/-! ### 4. Key Coordinate Equivalences, Bit-Sizes, and Multiplication Complexity -/

/-- Canonical `R`-linear equivalence `NegacyclicRing R M ≃ₗ[R] (Fin M → R)` for `0 < M`. -/
noncomputable def negacyclicCoeffEquiv {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M) :
    NegacyclicRing R M ≃ₗ[R] (Fin M → R) where
  toFun := negacyclicCoeff hM
  invFun c := ∑ j : Fin M, c j • (negacyclicGen R M) ^ (j : ℕ)
  left_inv a := sum_negacyclicCoeff_smul_gen_pow hM a
  right_inv c := by funext k; rw [negacyclicCoeff_sum]; simp [negacyclicCoeff_smul]
  map_add' a b := by funext j; exact negacyclicCoeff_add hM a b j
  map_smul' r a := by funext j; exact negacyclicCoeff_smul hM r a j
@[simp] theorem negacyclicCoeffEquiv_apply {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (a : NegacyclicRing R M) (j : Fin M) :
    negacyclicCoeffEquiv hM a j = negacyclicCoeff hM a j := by rfl
@[simp] theorem negacyclicCoeffEquiv_symm_apply {R : Type*} [CommRing R] {M : ℕ} (hM : 0 < M)
    (c : Fin M → R) :
    (negacyclicCoeffEquiv hM).symm c = ∑ j : Fin M, c j • (negacyclicGen R M) ^ (j : ℕ) := by rfl

private def piFlattenFin {α : Type*} {a b k : ℕ} (hk : a * b = k) :
    (Fin a → Fin b → α) ≃ (Fin k → α) :=
  (Equiv.curry (Fin a) (Fin b) α).symm.trans
    (Equiv.piCongrLeft (fun _ ↦ α) (finProdFinEquiv.trans (finCongr hk)))

private noncomputable def rgswCoordEquiv {N Q l_B : ℕ} (hN : 0 < N) :
    RGSWCiphertext N Q l_B ≃ (Fin (4 * l_B * N) → ZMod Q) :=
  ((piFlattenFin (by ring : 2 * l_B * 2 = 4 * l_B)).trans
    (Equiv.piCongrRight fun _ ↦ (negacyclicCoeffEquiv (R := ZMod Q) hN).toEquiv)).trans
    (piFlattenFin rfl)

/-- Exact `ZMod Q`-coordinate bijection for the `2n` `BootMMPM` bootstrapping keys
`(Fin n × Bool) → RGSWCiphertext N Q l_B` (`8 * n * l_B * N` coordinates, independent of `r`). -/
noncomputable def bootMMPMBootKeyCoordEquiv {n N Q l_B : ℕ} (hN : 0 < N) :
    ((Fin n × Bool) → RGSWCiphertext N Q l_B) ≃ (Fin (8 * n * l_B * N) → ZMod Q) :=
  let eDom : Fin (2 * n) ≃ Fin n × Bool :=
    (finCongr (Nat.mul_comm n 2)).symm.trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv))
  ((Equiv.piCongrLeft' (fun _ ↦ RGSWCiphertext N Q l_B) eDom).symm.trans
    (Equiv.piCongrRight fun _ ↦ rgswCoordEquiv hN)).trans (piFlattenFin (by ring))

/-- Exact `ZMod Q`-coordinate bijection for the `2n` `TFHE` bootstrapping keys over `ℛ_{N * r, Q}`
(`8 * n * l_B * N * r` coordinates). -/
noncomputable def tfheBootKeyCoordEquiv {n N r Q l_B : ℕ} (hN : 0 < N) (hr : 0 < r) :
    ((Fin n × Bool) → RGSWCiphertext (N * r) Q l_B) ≃ (Fin (8 * n * l_B * N * r) → ZMod Q) :=
  (bootMMPMBootKeyCoordEquiv (mul_pos hN hr)).trans
    (Equiv.piCongrLeft (fun _ ↦ ZMod Q) (finCongr (by ring)))

/-- Exact `ZMod Q`-coordinate bijection for the `BootMMPM` `LWE` key-switching keys
`Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q` (`N * B_KS * l_KS * (n + 1)` coordinates). -/
def lweKeySwitchCoordEquiv {N n Q B_KS l_KS : ℕ} :
    (Fin N → Fin l_KS → Fin B_KS → LWECiphertext n Q) ≃
      (Fin (N * B_KS * l_KS * (n + 1)) → ZMod Q) :=
  let eLWE : LWECiphertext n Q ≃ (Fin (n + 1) → ZMod Q) :=
    (Equiv.prodComm (Fin n → ZMod Q) (ZMod Q)).trans (Fin.consEquiv (fun _ ↦ ZMod Q))
  (((piFlattenFin rfl).trans (piFlattenFin (by ring : N * l_KS * B_KS = N * B_KS * l_KS))).trans
    (Equiv.piCongrRight fun _ ↦ eLWE)).trans (piFlattenFin rfl)

/-- Exact `ZMod Q`-coordinate bijection for the `TFHE` `LWE` key-switching keys from dimension
`N * r` to `n` (`N * B_KS * l_KS * (n + 1) * r` coordinates). -/
def tfheKeySwitchCoordEquiv {N r n Q B_KS l_KS : ℕ} :
    (Fin (N * r) → Fin l_KS → Fin B_KS → LWECiphertext n Q) ≃
      (Fin (N * B_KS * l_KS * (n + 1) * r) → ZMod Q) :=
  lweKeySwitchCoordEquiv.trans (Equiv.piCongrLeft (fun _ ↦ ZMod Q) (finCongr (by ring)))

/-- Bit-size `8 n l_B N log Q` of the `BootMMPM` bootstrapping keys. -/
def bootMMPMBootKeyBits (n l_B N logQ : ℕ) : ℕ := 8 * n * l_B * N * logQ
theorem bootMMPMBootKeyBits_def (n l_B N logQ : ℕ) :
    bootMMPMBootKeyBits n l_B N logQ = 8 * n * l_B * N * logQ := by rfl

/-- Bit-size `8 n l_B N log Q · r` of the `TFHE` bootstrapping keys over `ℛ_{N * r, Q}`. -/
def tfheBootKeyBits (n l_B N logQ r : ℕ) : ℕ := 8 * n * l_B * N * logQ * r
theorem tfheBootKeyBits_def (n l_B N logQ r : ℕ) :
    tfheBootKeyBits n l_B N logQ r = 8 * n * l_B * N * logQ * r := by rfl

/-- Bit-size `(n + 1) N B_KS l_KS log Q` of the `BootMMPM` key-switching keys. -/
def bootMMPMKeySwitchBits (n N B_KS l_KS logQ : ℕ) : ℕ := (n + 1) * N * B_KS * l_KS * logQ
theorem bootMMPMKeySwitchBits_def (n N B_KS l_KS logQ : ℕ) :
    bootMMPMKeySwitchBits n N B_KS l_KS logQ = (n + 1) * N * B_KS * l_KS * logQ := by rfl

/-- Bit-size `(n + 1) N B_KS l_KS log Q · r` of the `TFHE` key-switching keys. -/
def tfheKeySwitchBits (n N B_KS l_KS logQ r : ℕ) : ℕ := (n + 1) * N * B_KS * l_KS * logQ * r
theorem tfheKeySwitchBits_def (n N B_KS l_KS logQ r : ℕ) :
    tfheKeySwitchBits n N B_KS l_KS logQ r = (n + 1) * N * B_KS * l_KS * logQ * r := by rfl

/-- Number `4 l_B` of `ℛ_{N, Q}` polynomial multiplications in one `RLWE × RGSW` product. -/
def rlweMulRGSWPolyMults (l_B : ℕ) : ℕ := 4 * l_B
theorem rlweMulRGSWPolyMults_def (l_B : ℕ) : rlweMulRGSWPolyMults l_B = 4 * l_B := by rfl

/-- Number `8 n l_B r` of `ℛ_{N, Q}` polynomial multiplications in `n` `BootMMPM` steps. -/
def phaseAccumPolyMults (n l_B r : ℕ) : ℕ := 2 * n * r * rlweMulRGSWPolyMults l_B
theorem phaseAccumPolyMults_def (n l_B r : ℕ) :
    phaseAccumPolyMults n l_B r = 2 * n * r * rlweMulRGSWPolyMults l_B := by rfl

/-- `ℤ_Q`-multiplication bound `12 n l_B N r log N` for the `BootMMPM` phase-accumulation loop. -/
def bootMMPMPhaseAccumMults (n l_B N r logN : ℕ) : ℕ := 12 * n * l_B * N * r * logN
theorem bootMMPMPhaseAccumMults_def (n l_B N r logN : ℕ) :
    bootMMPMPhaseAccumMults n l_B N r logN = 12 * n * l_B * N * r * logN := by rfl

/-- `ℤ_Q`-multiplication bound `12 n l_B N r log (N r)` for the `TFHE` phase-accumulation loop. -/
def tfhePhaseAccumMults (n l_B N r logNr : ℕ) : ℕ := 12 * n * l_B * N * r * logNr
theorem tfhePhaseAccumMults_def (n l_B N r logNr : ℕ) :
    tfhePhaseAccumMults n l_B N r logNr = 12 * n * l_B * N * r * logNr := by rfl

/-- Derivation of `12 n l_B N r log N` from `phaseAccumPolyMults` and `(3 / 2) N log N`. -/
theorem two_mul_bootMMPMPhaseAccumMults_eq_fft (n l_B N r logN : ℕ) :
    2 * bootMMPMPhaseAccumMults n l_B N r logN =
      phaseAccumPolyMults n l_B r * (3 * N * logN) := by
  simp only [bootMMPMPhaseAccumMults_def, phaseAccumPolyMults_def, rlweMulRGSWPolyMults_def]; ring

/-- `TFHE` bootstrapping key size equals `bootMMPMBootKeyBits` at dimension `N * r` (`× r`). -/
theorem tfheBootKeyBits_eq_mul_r (n l_B N logQ r : ℕ) :
    tfheBootKeyBits n l_B N logQ r = bootMMPMBootKeyBits n l_B (N * r) logQ ∧
      tfheBootKeyBits n l_B N logQ r = bootMMPMBootKeyBits n l_B N logQ * r := by
  rw [tfheBootKeyBits_def, bootMMPMBootKeyBits_def, bootMMPMBootKeyBits_def]; exact ⟨by ring, rfl⟩

/-- `TFHE` key-switching key size equals `bootMMPMKeySwitchBits` at dimension `N * r` (`× r`). -/
theorem tfheKeySwitchBits_eq_mul_r (n N B_KS l_KS logQ r : ℕ) :
    tfheKeySwitchBits n N B_KS l_KS logQ r = bootMMPMKeySwitchBits n (N * r) B_KS l_KS logQ ∧
      tfheKeySwitchBits n N B_KS l_KS logQ r = bootMMPMKeySwitchBits n N B_KS l_KS logQ * r := by
  rw [tfheKeySwitchBits_def, bootMMPMKeySwitchBits_def, bootMMPMKeySwitchBits_def]
  exact ⟨by ring, rfl⟩

/-- Exact additive overhead of `TFHE` phase accumulation over `BootMMPM` when
`log (N r) = logN + logr`. -/
theorem tfhePhaseAccumMults_sub_bootMMPM (n l_B N r logN logr : ℕ) :
    tfhePhaseAccumMults n l_B N r (logN + logr) - bootMMPMPhaseAccumMults n l_B N r logN =
      12 * n * l_B * N * r * logr := by
  rw [tfhePhaseAccumMults_def, bootMMPMPhaseAccumMults_def,
    show 12 * n * l_B * N * r * (logN + logr) =
      12 * n * l_B * N * r * logN + 12 * n * l_B * N * r * logr by ring]
  exact Nat.add_sub_cancel_left _ _

/-- Multiplicative factor `(1 + d_r)` and additive difference `d_r * bootMMPMPhaseAccumMults`
relating `TFHE` and `BootMMPM` phase-accumulation counts when `logNr = logN + d_r * logN`. -/
theorem tfhePhaseAccumMults_eq_one_add_dr_mul (n l_B N r logN logNr : ℕ) (d_r : ℝ)
    (hlog : (logNr : ℝ) = (logN : ℝ) + d_r * (logN : ℝ)) :
    (tfhePhaseAccumMults n l_B N r logNr : ℝ) =
      (1 + d_r) * (bootMMPMPhaseAccumMults n l_B N r logN : ℝ) ∧
    (tfhePhaseAccumMults n l_B N r logNr : ℝ) -
        (bootMMPMPhaseAccumMults n l_B N r logN : ℝ) =
      d_r * (bootMMPMPhaseAccumMults n l_B N r logN : ℝ) := by
  simp only [tfhePhaseAccumMults_def, bootMMPMPhaseAccumMults_def, Nat.cast_mul, hlog]
  exact ⟨by ring, by ring⟩

end Papers.arxiv_2310_12441
