module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Ludovic Perret, Siamak F. Shahandashti, "SPDH-Sign: towards Efficient, Post-quantum
   Group-based Signatures", arXiv:2304.12900, https://arxiv.org/abs/2304.12900. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2304_12900.Identification
public import Papers.arxiv_2304_12900.SemidirectAction
public import Papers.arxiv_2304_12900.Signature
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Candidate Group `G_p`, Automorphism Group, and `thm:compute-n` (Section 5)

This module formalizes Section 5 of arXiv:2304.12900 (`main.tex:955-998`):

* The candidate non-abelian group `CandidateGroup p` of order `p^3` for odd primes `p`, defined as
  the upper-triangular `2 × 2` matrix subgroup `{ [[a, b], [0, 1]] : a, b ∈ ℤ_{p²}, a ≡ 1 mod p }`
  (`main.tex:958-967`), together with its exact matrix embedding `toMatrix`, presentation relations
  `⟨x, y : y^p = 1, [x, y] = x^p =: z ∈ Z(G_p), z^p = 1⟩` (`main.tex:969-971`), and non-abelianness.
* A complete self-contained classification of `MulAut (CandidateGroup p)` via an explicit bijection
  `mulAutCandidateGroupEquiv : (ZMod (p ^ 2))ˣ × ZMod p × ZMod p ≃ MulAut (CandidateGroup p)`,
  proving `|Aut(G_p)| = p^3 (p - 1)` unconditionally under standard Lean axioms (`main.tex:971`).
* Analysis of Theorem `thm:compute-n` (`main.tex:978-984`):
  - **Refutation for every prime `p ≥ 5`** (`thm_compute_n_false_of_prime_ge_five`): the paper's
    12-element set `claimedPeriodSet p` omits every proper non-trivial divisor `d ∣ (p - 1)`; in
    fact every `d ∣ (p - 1)` with `2 ≤ d` is realized as `period g φ` for a non-trivial pair
    `g ≠ 1, φ ≠ 1` (`exists_pair_period_eq_of_dvd_sub_one`), including `period = 2`.
  - **Refutation for `g = 1, φ ≠ 1`** at every odd prime including `p = 3`
    (`thm_compute_n_false_of_odd_prime_identity`): `period 1 φ = 1 ∉ claimedPeriodSet p`.
  - **Sharp repair** (`candidateGroup_period_dvd_and_le`): for every odd prime `p` and
    `(g, φ) ∈ G_p × Aut(G_p)`, `period g φ ∣ p^6 (p - 1) ∧ 1 ≤ period g φ ≤ p^3 < p^6 (p - 1)`.
  - **Validity for `p = 3` with `g ≠ 1`** (`candidateGroup_three_period_mem_claimedSet`).
* Concrete intended-domain non-vacuity witnesses on `CandidateGroup 3` and `CandidateGroup 5`
  instantiating `SPDH-ID`, `SPDH-Sign`, and the `thm:compute-n` refutation.

## Main definitions

* `Papers.arxiv_2304_12900.CandidateGroup`: the group `G_p` of order `p^3`.
* `Papers.arxiv_2304_12900.CandidateGroup.toMatrix`: faithful matrix representation in
  `Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))`.
* `Papers.arxiv_2304_12900.CandidateGroup.genX`,
  `Papers.arxiv_2304_12900.CandidateGroup.genY`: generators `x` (order `p^2`) and `y` (order `p`).
* `Papers.arxiv_2304_12900.CandidateGroup.mulAutCandidateGroupEquiv`: explicit classification of
  `Aut(G_p)`.
* `Papers.arxiv_2304_12900.CandidateGroup.claimedPeriodSet`: the 12-element set claimed in
  Theorem `thm:compute-n`.

## Main results

* `Papers.arxiv_2304_12900.CandidateGroup.card_candidateGroup`: `|G_p| = p^3`.
* `Papers.arxiv_2304_12900.CandidateGroup.candidateGroup_not_abelian`: `G_p` is non-abelian.
* `Papers.arxiv_2304_12900.CandidateGroup.natCard_mulAut_candidateGroup`,
  `Papers.arxiv_2304_12900.CandidateGroup.card_mulAut_candidateGroup`: `|Aut(G_p)| = p^3 (p - 1)`.
* `Papers.arxiv_2304_12900.CandidateGroup.thm_compute_n_false_of_prime_ge_five`,
  `Papers.arxiv_2304_12900.CandidateGroup.exists_pair_period_eq_of_dvd_sub_one`,
  `Papers.arxiv_2304_12900.CandidateGroup.thm_compute_n_false_of_odd_prime_identity`:
  public refutations of Theorem `thm:compute-n`.
* `Papers.arxiv_2304_12900.CandidateGroup.candidateGroup_period_dvd_and_le`: sharp repair.
* `Papers.arxiv_2304_12900.CandidateGroup.candidateGroup_three_period_mem_claimedSet`:
  exact validity at `p = 3` for `g ≠ 1`.
-/

public section

namespace Papers.arxiv_2304_12900

open Finset
open scoped commutatorElement

/-! ### Section 5 Definition: Candidate Group `G_p` -/

/-- The canonical projection `ℤ_{p²} →+* ℤ_p`. -/
def modPCast (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)

/-- Candidate group `G_p = { [[a, b], [0, 1]] : a, b ∈ ℤ_{p²}, a ≡ 1 (mod p) }`
(Section 5, Definition, `main.tex:958-967`). -/
@[ext]
structure CandidateGroup (p : ℕ) where
  /-- Top-left entry `a ∈ ℤ_{p²}`. -/
  a : ZMod (p ^ 2)
  /-- Top-right entry `b ∈ ℤ_{p²}`. -/
  b : ZMod (p ^ 2)
  /-- Congruence condition `a ≡ 1 (mod p)`. -/
  ha : modPCast p a = 1

namespace CandidateGroup

theorem modPCast_one_sub_mul_p (p : ℕ) (x : ZMod (p ^ 2)) :
    modPCast p (1 - x * (p : ZMod (p ^ 2))) = 1 := by
  rw [map_sub, map_one, map_mul, map_natCast, ZMod.natCast_self, mul_zero, sub_zero]

private theorem sub_one_sq_eq_zero {p : ℕ} {a : ZMod (p ^ 2)} (ha : modPCast p a = 1) :
    (a - 1) ^ 2 = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have ha1 : a = 1 := by
      have : modPCast 0 a = a := by simp [modPCast]
      exact this.symm.trans ha
    simp [ha1]
  · have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0⟩
    have hdvd : (p : ℤ) ∣ (a.val : ℤ) - 1 := by
      rw [← Int.modEq_iff_dvd]
      refine Int.ModEq.symm ?_
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      have hc : ((a.val : ℕ) : ZMod p) = 1 := by
        have h := congrArg (modPCast p) (ZMod.natCast_zmod_val a)
        rw [map_natCast] at h
        exact h.trans ha
      exact hc
    rcases hdvd with ⟨k, hk⟩
    have ha_eq : a = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      have hZ : (a.val : ℤ) = 1 + (p : ℤ) * k := by linarith
      have hC := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hZ
      push_cast at hC
      rw [ZMod.natCast_zmod_val] at hC
      exact hC
    rw [ha_eq]
    have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    calc (1 + (p : ZMod (p ^ 2)) * k - 1) ^ 2
        = (p : ZMod (p ^ 2)) ^ 2 * (k : ZMod (p ^ 2)) ^ 2 := by ring
      _ = 0 := by rw [hp2, zero_mul]

private theorem mul_two_sub_eq_one {p : ℕ} {a : ZMod (p ^ 2)} (ha : modPCast p a = 1) :
    a * (2 - a) = 1 := by
  have hsq := sub_one_sq_eq_zero ha
  calc a * (2 - a) = 1 - (a - 1) ^ 2 := by ring
    _ = 1 := by rw [hsq, sub_zero]

instance instGroup (p : ℕ) : Group (CandidateGroup p) where
  one := ⟨1, 0, map_one (modPCast p)⟩
  mul g h := ⟨g.a * h.a, g.a * h.b + g.b, by rw [map_mul, g.ha, h.ha, mul_one]⟩
  inv g := ⟨2 - g.a, -(2 - g.a) * g.b, by rw [map_sub, map_ofNat, g.ha]; ring⟩
  mul_assoc g h k := CandidateGroup.ext (mul_assoc g.a h.a k.a) (by
    change (g.a * h.a) * k.b + (g.a * h.b + g.b) = g.a * (h.a * k.b + h.b) + g.b; ring)
  one_mul g := CandidateGroup.ext (one_mul g.a) (by change 1 * g.b + 0 = g.b; ring)
  mul_one g := CandidateGroup.ext (mul_one g.a) (by change g.a * 0 + g.b = g.b; ring)
  inv_mul_cancel g := by
    ext
    · change (2 - g.a) * g.a = 1
      rw [mul_comm]; exact mul_two_sub_eq_one g.ha
    · change (2 - g.a) * g.b + -(2 - g.a) * g.b = 0
      ring

@[simp]
theorem one_a (p : ℕ) : (1 : CandidateGroup p).a = 1 := rfl

@[simp]
theorem one_b (p : ℕ) : (1 : CandidateGroup p).b = 0 := rfl

@[simp]
theorem mul_a {p : ℕ} (g h : CandidateGroup p) : (g * h).a = g.a * h.a := rfl

@[simp]
theorem mul_b {p : ℕ} (g h : CandidateGroup p) : (g * h).b = g.a * h.b + g.b := rfl

@[simp]
theorem inv_a {p : ℕ} (g : CandidateGroup p) : g⁻¹.a = 2 - g.a := rfl

@[simp]
theorem inv_b {p : ℕ} (g : CandidateGroup p) : g⁻¹.b = -(2 - g.a) * g.b := rfl

/-- Faithful `2 × 2` matrix representation `⟨a, b⟩ ↦ [[a, b], [0, 1]]` of `CandidateGroup p`
inside `Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))`. -/
def toMatrix (p : ℕ) : CandidateGroup p →* Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) where
  toFun g := !![g.a, g.b; 0, 1]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' g h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem toMatrix_injective (p : ℕ) : Function.Injective (toMatrix p) := by
  intro g h heq
  ext
  · exact congrFun (congrFun heq 0) 0
  · exact congrFun (congrFun heq 0) 1

/-- Characterization of the matrix image of `CandidateGroup p`: exact match with `main.tex:960-966`.
-/
theorem mem_range_toMatrix_iff {p : ℕ} (M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) :
    M ∈ Set.range (toMatrix p) ↔
      M 1 0 = 0 ∧ M 1 1 = 1 ∧ modPCast p (M 0 0) = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨rfl, rfl, g.ha⟩
  · rintro ⟨h10, h11, h00⟩
    refine ⟨⟨M 0 0, M 0 1, h00⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, h10, h11]

/-- For `2 ≤ p`, `modPCast p a = 1` is equivalent to `a.val % p = 1`. -/
theorem modPCast_eq_one_iff {p : ℕ} (hp : 2 ≤ p) (a : ZMod (p ^ 2)) :
    modPCast p a = 1 ↔ a.val % p = 1 := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hcast : modPCast p a = (a.val : ZMod p) := by
    have h := congrArg (modPCast p) (ZMod.natCast_zmod_val a)
    rw [map_natCast] at h
    exact h.symm
  rw [hcast]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    exact hv
  · intro h
    rw [← ZMod.natCast_mod, h, Nat.cast_one]

/-- Normal-form parametrization `ZMod (p ^ 2) × ZMod p ≃ CandidateGroup p` sending
`(b, k) ↦ ⟨1 - k.val * p, b⟩`. -/
def equivProd (p : ℕ) [NeZero p] : ZMod (p ^ 2) × ZMod p ≃ CandidateGroup p where
  toFun := fun (b, k) =>
    ⟨1 - (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), b, modPCast_one_sub_mul_p p _⟩
  invFun := fun g =>
    (g.b, -(((g.a.val - 1) / p : ℕ) : ZMod p))
  left_inv := fun (b, k) => by
    ext
    · rfl
    · rcases eq_or_ne p 1 with rfl | hp1
      · exact Subsingleton.elim _ _
      have hp : 0 < p := NeZero.pos p
      have : NeZero (p ^ 2) := ⟨by positivity⟩
      have ha_eq : (1 - (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
          ((1 + ((p - k.val) % p) * p : ℕ) : ZMod (p ^ 2)) := by
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · have hklt : k.val < p := ZMod.val_lt k
          have hmod : (p - k.val) % p = p - k.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          push_cast [Nat.cast_sub (le_of_lt hklt)]
          have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
            rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
          calc 1 - (k.val : ZMod (p ^ 2)) * p
              = 1 + (p * p - (k.val : ZMod (p ^ 2)) * p) := by rw [hp2, zero_sub]; ring
            _ = 1 + ((p : ZMod (p ^ 2)) - k.val) * p := by ring
      have hlt : 1 + ((p - k.val) % p) * p < p ^ 2 := by
        have hle : (p - k.val) % p ≤ p - 1 := by
          have := Nat.mod_lt (p - k.val) hp; omega
        have hmul : ((p - k.val) % p) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hle
        have hsq : p ^ 2 = (p - 1) * p + p := by
          rw [sq]; cases p with | zero => omega | succ m => simp; ring
        omega
      have hval : (1 - (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))).val =
          1 + ((p - k.val) % p) * p := by
        rw [ha_eq, ZMod.val_natCast_of_lt hlt]
      dsimp only
      rw [hval, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hp, ZMod.natCast_mod]
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := by rw [← ZMod.natCast_zmod_val k, hk0, Nat.cast_zero]
        simp [hk]
      · have hklt : k.val < p := ZMod.val_lt k
        rw [Nat.cast_sub (le_of_lt hklt), ZMod.natCast_self, zero_sub, neg_neg,
          ZMod.natCast_zmod_val]
  right_inv := fun g => by
    have hp : 0 < p := NeZero.pos p
    have : NeZero (p ^ 2) := ⟨by positivity⟩
    ext
    · dsimp only
      have hcongr : (g.a.val : ZMod p) = 1 := by
        have h := congrArg (modPCast p) (ZMod.natCast_zmod_val g.a)
        rw [map_natCast] at h
        exact h.trans g.ha
      have hdiv_case : g.a.val = 0 ∨ 1 ≤ g.a.val := Nat.eq_zero_or_pos g.a.val
      rcases hdiv_case with h0 | h1
      · have hp1 : p = 1 := by
          have h10 : (0 : ZMod p) = 1 := by simpa [h0] using hcongr
          exact ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h10)
        subst hp1
        change (1 - _ : ZMod 1) = g.a
        exact Subsingleton.elim _ _
      · have hdvd : p ∣ g.a.val - 1 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, hcongr, Nat.cast_one, sub_self]
        set q := (g.a.val - 1) / p
        have hq_mul : q * p = g.a.val - 1 := Nat.div_mul_cancel hdvd
        have hq_lt : q < p := by
          have hlt : g.a.val < p * p := by simpa only [sq] using ZMod.val_lt g.a
          have hqp : q * p < p * p := by omega
          exact (Nat.mul_lt_mul_right hp).mp hqp
        have hneg_val : ((-((q : ZMod p))).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
            -((q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · have hqZ : (-((q : ZMod p))).val = p - q := by
              rw [ZMod.neg_val']
              have hvalq : (q : ZMod p).val = q := ZMod.val_natCast_of_lt hq_lt
              rw [hvalq, Nat.mod_eq_of_lt (by omega)]
            rw [hqZ, Nat.cast_sub (le_of_lt hq_lt), sub_mul]
            have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
              rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
            rw [hp2, zero_sub]
        rw [hneg_val, sub_neg_eq_add]
        have hcast : (1 : ZMod (p ^ 2)) + (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
            ((1 + q * p : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
        rw [hcast, hq_mul, Nat.add_sub_of_le h1, ZMod.natCast_zmod_val]
    · rfl

instance instFintype (p : ℕ) [NeZero p] : Fintype (CandidateGroup p) :=
  Fintype.ofEquiv _ (equivProd p)

instance instDecidableEq (p : ℕ) [NeZero p] : DecidableEq (CandidateGroup p) :=
  Equiv.decidableEq (equivProd p).symm

/-- `|G_p| = p ^ 3` (`main.tex:956, 983`). -/
theorem card_candidateGroup (p : ℕ) [NeZero p] :
    Fintype.card (CandidateGroup p) = p ^ 3 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  rw [Fintype.card_congr (equivProd p).symm, Fintype.card_prod, ZMod.card, ZMod.card]
  ring

/-! ### Generators, Presentation Relations, and Non-Abelianness -/

/-- Generator `x = [[1, 1], [0, 1]]` of order `p ^ 2`. -/
def genX (p : ℕ) : CandidateGroup p :=
  ⟨1, 1, map_one (modPCast p)⟩

/-- Generator `y = [[1 - p, 0], [0, 1]]` of order `p`. -/
def genY (p : ℕ) : CandidateGroup p :=
  ⟨1 - (p : ZMod (p ^ 2)), 0, by
    rw [map_sub, map_one, map_natCast, ZMod.natCast_self, sub_zero]⟩

theorem genX_pow (p k : ℕ) :
    (genX p) ^ k = ⟨1, (k : ZMod (p ^ 2)), map_one (modPCast p)⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext
    · simp [genX]
    · simp [genX, add_comm]

theorem genY_pow (p k : ℕ) :
    (genY p) ^ k =
      ⟨1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), 0, modPCast_one_sub_mul_p p _⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext
    · simp only [mul_a, genY]
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
      push_cast
      calc (1 - (m : ZMod (p ^ 2)) * p) * (1 - p)
          = 1 - ((m : ZMod (p ^ 2)) + 1) * p + (m : ZMod (p ^ 2)) * (p * p) := by ring
        _ = 1 - ((m : ZMod (p ^ 2)) + 1) * p := by rw [hp2, mul_zero, add_zero]
    · simp [genY]

theorem genX_mul_genY_pow (p b k : ℕ) :
    (genX p) ^ b * (genY p) ^ k =
      ⟨1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), (b : ZMod (p ^ 2)),
        modPCast_one_sub_mul_p p _⟩ := by
  rw [genX_pow, genY_pow]
  ext <;> simp

theorem eq_genX_mul_genY_pow {p : ℕ} [NeZero p] (g : CandidateGroup p) :
    g = (genX p) ^ (equivProd p |>.symm g).1.val * (genY p) ^ (equivProd p |>.symm g).2.val := by
  have h := (equivProd p).apply_symm_apply g
  rw [genX_mul_genY_pow]
  conv_lhs => rw [← h]
  ext
  · rfl
  · simp [equivProd]

theorem genY_pow_p (p : ℕ) : (genY p) ^ p = 1 := by
  rw [genY_pow]
  ext
  · have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    simp [hp2]
  · simp

theorem orderOf_genX {p : ℕ} (hp : p.Prime) : orderOf (genX p) = p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [genX_pow]; ext <;> simp
  · intro q hq hqdvd
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
    rw [hqp]
    have hdiv : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel _ hp.pos]
    rw [hdiv, genX_pow]
    intro heq
    have hb : (p : ZMod (p ^ 2)) = 0 := congrArg CandidateGroup.b heq
    rw [ZMod.natCast_eq_zero_iff] at hb
    exact Nat.not_lt.mpr (Nat.le_of_dvd hp.pos hb) (by nlinarith [hp.two_le])

theorem orderOf_genY {p : ℕ} (hp : p.Prime) : orderOf (genY p) = p := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (genY_pow_p p) ?_
  intro q hq hqdvd
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd
  rw [hqp, Nat.div_self hp.pos, pow_one]
  intro heq
  have ha : 1 - (p : ZMod (p ^ 2)) = 1 := congrArg CandidateGroup.a heq
  have hp0 : (p : ZMod (p ^ 2)) = 0 := by linear_combination -ha
  rw [ZMod.natCast_eq_zero_iff] at hp0
  exact Nat.not_lt.mpr (Nat.le_of_dvd hp.pos hp0) (by nlinarith [hp.two_le])

/-- Commutator relation `[x, y] = x ^ p` (`main.tex:970`). -/
theorem commutator_genX_genY (p : ℕ) :
    ⁅genX p, genY p⁆ = (genX p) ^ p := by
  rw [commutatorElement_def, genX_pow]
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  ext
  · simp only [mul_a, inv_a, genX, genY]
    calc (1 : ZMod (p ^ 2)) * (1 - p) * (2 - 1) * (2 - (1 - p))
        = 1 - (p : ZMod (p ^ 2)) * p := by ring
      _ = 1 := by rw [hp2, sub_zero]
  · simp only [mul_a, mul_b, inv_a, inv_b, genX, genY]
    ring

/-- Centrality of `z = x ^ p` (`main.tex:970`). -/
theorem genX_pow_p_mem_center (p : ℕ) :
    (genX p) ^ p ∈ Subgroup.center (CandidateGroup p) := by
  rw [Subgroup.mem_center_iff]
  intro g
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0⟩
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    have ha_mul_p : g.a * (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      have hcongr : (g.a.val : ZMod p) = 1 := by
        have h := congrArg (modPCast p) (ZMod.natCast_zmod_val g.a)
        rw [map_natCast] at h
        exact h.trans g.ha
      have hdvd : (p : ℤ) ∣ (g.a.val : ℤ) - 1 := by
        rw [← Int.modEq_iff_dvd]
        refine Int.ModEq.symm ?_
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; exact hcongr
      rcases hdvd with ⟨k, hk⟩
      have hga : g.a = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
        have hZ : (g.a.val : ℤ) = 1 + (p : ℤ) * k := by linarith
        have hC := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hZ
        push_cast at hC
        rw [ZMod.natCast_zmod_val] at hC
        exact hC
      rw [hga]
      calc (1 + (p : ZMod (p ^ 2)) * k) * p = p + (p * p) * k := by ring
        _ = p := by rw [hp2, zero_mul, add_zero]
    rw [genX_pow]
    ext
    · simp
    · simp [ha_mul_p, add_comm]

theorem genX_pow_p_pow_p (p : ℕ) : ((genX p) ^ p) ^ p = 1 := by
  rw [← pow_mul, ← sq, genX_pow]
  ext <;> simp

/-- `G_p` is non-abelian for every prime `p` (`main.tex:969`). -/
theorem candidateGroup_not_abelian {p : ℕ} (hp : p.Prime) :
    ¬ ∀ g h : CandidateGroup p, g * h = h * g := by
  intro hab
  have hcomm : ⁅genX p, genY p⁆ = 1 := by
    rw [commutatorElement_def, hab (genX p) (genY p), mul_assoc (genY p), mul_inv_cancel,
      mul_one, mul_inv_cancel]
  rw [commutator_genX_genY, genX_pow] at hcomm
  have hb : (p : ZMod (p ^ 2)) = 0 := congrArg CandidateGroup.b hcomm
  rw [ZMod.natCast_eq_zero_iff] at hb
  exact Nat.not_lt.mpr (Nat.le_of_dvd hp.pos hb) (by nlinarith [hp.two_le])

theorem candidateGroup_generated_by_genX_genY (p : ℕ) [NeZero p] :
    Subgroup.closure ({genX p, genY p} : Set (CandidateGroup p)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [eq_genX_mul_genY_pow g]
  exact Subgroup.mul_mem _
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

/-! ### Self-Contained Classification of `Aut(G_p)` and `|Aut(G_p)| = p^3 (p - 1)` -/

/-- Closed-form power formula in `CandidateGroup p` for any `b : ZMod (p^2)` and `k : ZMod p`. -/
private theorem pow_normal_form {p : ℕ} (b : ZMod (p ^ 2)) (k : ZMod p) (m : ℕ) :
    (⟨1 - (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), b, modPCast_one_sub_mul_p p _⟩ :
      CandidateGroup p) ^ m =
    ⟨1 - (m : ZMod (p ^ 2)) * (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)),
      (m : ZMod (p ^ 2)) * b -
        ((m * (m - 1) / 2 : ℕ) : ZMod (p ^ 2)) * (k.val : ZMod (p ^ 2)) * b * (p : ZMod (p ^ 2)),
      by
        have h : 1 - (m : ZMod (p ^ 2)) * (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
            1 - ((m : ZMod (p ^ 2)) * k.val) * (p : ZMod (p ^ 2)) := rfl
        rw [h]; exact modPCast_one_sub_mul_p p _⟩ := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  induction m with
  | zero => ext <;> simp
  | succ r ih =>
    rw [pow_succ, ih]
    have htri : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
      cases r with
      | zero => simp
      | succ s =>
        have h1 : 2 * ((s + 1) * s / 2) = (s + 1) * s :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (s + 1)).two_dvd
        have h2 : 2 * ((s + 2) * (s + 1) / 2) = (s + 2) * (s + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (s + 2)).two_dvd
        have hmul : (s + 2) * (s + 1) = (s + 1) * s + 2 * (s + 1) := by ring
        rw [Nat.add_sub_cancel]
        change (s + 2) * (s + 1) / 2 = (s + 1) * s / 2 + (s + 1)
        omega
    ext
    · simp only [mul_a]
      push_cast
      calc (1 - (r : ZMod (p ^ 2)) * k.val * p) * (1 - k.val * p)
          = 1 - ((r : ZMod (p ^ 2)) + 1) * k.val * p +
              (r : ZMod (p ^ 2)) * k.val ^ 2 * (p * p) := by ring
        _ = 1 - ((r : ZMod (p ^ 2)) + 1) * k.val * p := by rw [hp2, mul_zero, add_zero]
    · simp only [mul_b, Nat.add_sub_cancel, htri]
      push_cast
      ring

/-- For an odd prime `p`, every element `g ∈ G_p` satisfies `g ^ p = ⟨1, p * g.b⟩`. -/
theorem pow_p_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (g : CandidateGroup p) :
    g ^ p = ⟨1, (p : ZMod (p ^ 2)) * g.b, map_one (modPCast p)⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set k := (equivProd p |>.symm g).2
  have hg : g = ⟨1 - (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), g.b,
      modPCast_one_sub_mul_p p _⟩ := by
    have h := (equivProd p).apply_symm_apply g
    conv_lhs => rw [← h]
    ext
    · rfl
    · simp [equivProd]
  rw [hg, pow_normal_form]
  have hp2_0 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  have hodd : 2 ∣ p - 1 := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    omega
  have htri_dvd : p ∣ p * (p - 1) / 2 := by
    obtain ⟨m, hm⟩ := hodd
    refine ⟨m, ?_⟩
    have : p * (2 * m) / 2 = p * m := by
      rw [← mul_assoc, mul_comm p 2, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [hm, this]
  obtain ⟨m, hm⟩ := htri_dvd
  ext
  · calc 1 - (p : ZMod (p ^ 2)) * k.val * p = 1 - k.val * (p * p) := by ring
      _ = 1 := by rw [hp2_0, mul_zero, sub_zero]
  · simp only [hm, Nat.cast_mul]
    calc (p : ZMod (p ^ 2)) * g.b - (p : ZMod (p ^ 2)) * m * k.val * g.b * p
        = (p : ZMod (p ^ 2)) * g.b - (m * k.val * g.b) * (p * p) := by ring
      _ = (p : ZMod (p ^ 2)) * g.b := by rw [hp2_0, mul_zero, sub_zero]

/-- Explicit commutator formula for any two elements of `CandidateGroup p`. -/
private theorem commutator_normal_form {p : ℕ} (b₁ b₂ : ZMod (p ^ 2)) (k₁ k₂ : ZMod p) :
    ⁅(⟨1 - (k₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), b₁, modPCast_one_sub_mul_p p _⟩ :
      CandidateGroup p),
     (⟨1 - (k₂.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), b₂, modPCast_one_sub_mul_p p _⟩ :
      CandidateGroup p)⁆ =
    ⟨1, ((k₂.val : ZMod (p ^ 2)) * b₁ - (k₁.val : ZMod (p ^ 2)) * b₂) * (p : ZMod (p ^ 2)),
      map_one (modPCast p)⟩ := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  rw [commutatorElement_def]
  ext
  · simp only [mul_a, inv_a]
    calc (1 - (k₁.val : ZMod (p ^ 2)) * p) * (1 - k₂.val * p) *
          (2 - (1 - k₁.val * p)) * (2 - (1 - k₂.val * p))
        = 1 - ((k₁.val : ZMod (p ^ 2)) ^ 2 + k₂.val ^ 2) * (p * p) +
            k₁.val ^ 2 * k₂.val ^ 2 * (p * p) * (p * p) := by ring
      _ = 1 := by rw [hp2]; ring
  · simp only [mul_a, mul_b, inv_a, inv_b]
    have hp2' : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hp3' : (p : ZMod (p ^ 2)) ^ 3 = 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, hp2', zero_mul]
    have hp4' : (p : ZMod (p ^ 2)) ^ 4 = 0 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hp2', zero_mul]
    ring_nf
    simp [hp2', hp3', hp4']

/-- Explicit automorphism of `G_p` determined by `(b₁, k₁, c) ∈ (ℤ_{p²})ˣ × ℤ_p × ℤ_p`:
sends `x ↦ x^{b₁} y^{k₁}` and `y ↦ x^{c p} y`. -/
noncomputable def autOfTriple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (b₁ : (ZMod (p ^ 2))ˣ) (k₁ c : ZMod p) : MulAut (CandidateGroup p) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let toEnd : CandidateGroup p →* CandidateGroup p :=
    { toFun := fun g =>
        let (b, k) := (equivProd p).symm g
        let tri : ZMod (p ^ 2) := ((b.val * (b.val - 1) / 2 : ℕ) : ZMod (p ^ 2))
        ⟨1 - ((b.val : ZMod (p ^ 2)) * k₁.val + k.val) * (p : ZMod (p ^ 2)),
          (b₁ : ZMod (p ^ 2)) * b - (b₁ : ZMod (p ^ 2)) * k₁.val * tri * p +
            (k.val : ZMod (p ^ 2)) * c.val * p,
          modPCast_one_sub_mul_p p _⟩
      map_one' := by
        have h1 : (equivProd p).symm 1 = (0, 0) := by
          apply (equivProd p).injective
          rw [Equiv.apply_symm_apply]
          ext <;> simp [equivProd]
        ext <;> simp [h1]
      map_mul' := fun g h => by
        have hp2_0 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
        set bk1 := (equivProd p).symm g
        set bk2 := (equivProd p).symm h
        have hg_eq : (equivProd p) bk1 = g := (equivProd p).apply_symm_apply g
        have hh_eq : (equivProd p) bk2 = h := (equivProd p).apply_symm_apply h
        have hadd_k : ((bk1.2 + bk2.2).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
            ((bk1.2.val : ZMod (p ^ 2)) + bk2.2.val) * (p : ZMod (p ^ 2)) := by
          have hcongr : (bk1.2 + bk2.2).val + p * ((bk1.2.val + bk2.2.val) / p) =
              bk1.2.val + bk2.2.val := by rw [ZMod.val_add]; exact Nat.mod_add_div _ p
          have hC := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hcongr
          push_cast at hC
          rw [← hC, add_mul, mul_assoc, mul_left_comm (p : ZMod (p ^ 2)), hp2_0, mul_zero,
            add_zero]
        have hgh_prod : (equivProd p).symm (g * h) =
            (bk1.1 + bk2.1 - (bk1.2.val : ZMod (p ^ 2)) * bk2.1 * (p : ZMod (p ^ 2)),
              bk1.2 + bk2.2) := by
          apply (equivProd p).injective
          rw [Equiv.apply_symm_apply]
          have hmul_eq : g * h = (equivProd p) bk1 * (equivProd p) bk2 := by rw [hg_eq, hh_eq]
          rw [hmul_eq]
          ext
          · simp only [mul_a, equivProd, Equiv.coe_fn_mk, hadd_k]
            calc (1 - (bk1.2.val : ZMod (p ^ 2)) * p) * (1 - bk2.2.val * p)
                = 1 - ((bk1.2.val : ZMod (p ^ 2)) + bk2.2.val) * p +
                    bk1.2.val * bk2.2.val * (p * p) := by ring
              _ = 1 - ((bk1.2.val : ZMod (p ^ 2)) + bk2.2.val) * p := by
                    rw [hp2_0, mul_zero, add_zero]
          · simp only [mul_b, equivProd, Equiv.coe_fn_mk]
            ring
        have h2 : (2 : ZMod p) ≠ 0 := by
          intro h0
          rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff] at h0
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h0)
        have hcast_tri : ∀ n : ℕ, (2 : ZMod p) * ((n * (n - 1) / 2 : ℕ) : ZMod p) =
            (n : ZMod p) * ((n : ZMod p) - 1) := fun n => by
          cases n with
          | zero => simp
          | succ m =>
            have h2m : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
            have hC := congrArg (Nat.cast : ℕ → ZMod p) h2m
            push_cast at hC
            simpa [Nat.add_sub_cancel] using hC
        have hmul_p_of_mod : ∀ (x y : ℕ), (x : ZMod p) = (y : ZMod p) →
            (x : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = (y : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          intro x y hxy
          have hdvd : (p : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
            rw [← Int.modEq_iff_dvd]
            refine Int.ModEq.symm ?_
            rw [← ZMod.intCast_eq_intCast_iff]
            push_cast; exact hxy
          rcases hdvd with ⟨q, hq⟩
          have hZ : ((x : ℤ) - (y : ℤ)) * p = (p : ℤ) * p * q := by rw [hq]; ring
          have hC := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hZ
          push_cast at hC
          rw [hp2_0, zero_mul] at hC
          linear_combination hC
        have htri_mul_p : ∀ u v : ZMod (p ^ 2), modPCast p u = modPCast p v →
            ((u.val * (u.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
              ((v.val * (v.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          intro u v huv
          refine hmul_p_of_mod _ _ (mul_left_cancel₀ h2 ?_)
          rw [hcast_tri, hcast_tri]
          have hu_p : (u.val : ZMod p) = modPCast p u := by
            have h := congrArg (modPCast p) (ZMod.natCast_zmod_val u)
            rw [map_natCast] at h; exact h
          have hv_p : (v.val : ZMod p) = modPCast p v := by
            have h := congrArg (modPCast p) (ZMod.natCast_zmod_val v)
            rw [map_natCast] at h; exact h
          rw [hu_p, hv_p, huv]
        have hval_mul_p : ∀ u v : ZMod (p ^ 2), modPCast p u = modPCast p v →
            (u.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
              (v.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          intro u v huv
          refine hmul_p_of_mod _ _ ?_
          have hu := congrArg (modPCast p) (ZMod.natCast_zmod_val u)
          have hv := congrArg (modPCast p) (ZMod.natCast_zmod_val v)
          rw [map_natCast] at hu hv
          exact hu.trans (huv.trans hv.symm)
        have hmod_prod :
            modPCast p (bk1.1 + bk2.1 - (bk1.2.val : ZMod (p ^ 2)) * bk2.1 * (p : ZMod (p ^ 2))) =
            modPCast p (bk1.1 + bk2.1) := by
          rw [map_sub, map_mul, map_mul, map_natCast, map_natCast, ZMod.natCast_self, mul_zero,
            sub_zero]
        have htri_add :
            (((bk1.1 + bk2.1).val * ((bk1.1 + bk2.1).val - 1) / 2 : ℕ) : ZMod (p ^ 2)) *
              (p : ZMod (p ^ 2)) =
            (((bk1.1.val * (bk1.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) +
              ((bk2.1.val * (bk2.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) +
              (bk1.1.val : ZMod (p ^ 2)) * (bk2.1.val : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) := by
          have hmod_eq :
              (((bk1.1 + bk2.1).val * ((bk1.1 + bk2.1).val - 1) / 2 : ℕ) : ZMod p) =
              ((bk1.1.val * (bk1.1.val - 1) / 2 + bk2.1.val * (bk2.1.val - 1) / 2 +
                bk1.1.val * bk2.1.val : ℕ) : ZMod p) := by
            apply mul_left_cancel₀ h2
            push_cast
            rw [mul_add, mul_add, hcast_tri, hcast_tri, hcast_tri]
            have hsum_p : ((bk1.1 + bk2.1).val : ZMod p) =
                (bk1.1.val : ZMod p) + (bk2.1.val : ZMod p) := by
              have h0 := congrArg (modPCast p) (ZMod.natCast_zmod_val (bk1.1 + bk2.1))
              have h1 := congrArg (modPCast p) (ZMod.natCast_zmod_val bk1.1)
              have h2' := congrArg (modPCast p) (ZMod.natCast_zmod_val bk2.1)
              rw [map_natCast] at h0 h1 h2'
              rw [h0, map_add, ← h1, ← h2']
            rw [hsum_p]; ring
          have h := hmul_p_of_mod _ _ hmod_eq
          push_cast at h
          exact h
        have hadd_b : ((bk1.1 + bk2.1).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
            ((bk1.1.val : ZMod (p ^ 2)) + bk2.1.val) * (p : ZMod (p ^ 2)) := by
          have hcongr : (bk1.1 + bk2.1).val + p ^ 2 * ((bk1.1.val + bk2.1.val) / p ^ 2) =
              bk1.1.val + bk2.1.val := by rw [ZMod.val_add]; exact Nat.mod_add_div _ (p ^ 2)
          have hC := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hcongr
          push_cast at hC
          have hp2_self : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
          rw [hp2_self, zero_mul, add_zero] at hC
          rw [hC]
        simp only [hgh_prod]
        ext
        · simp only [mul_a]
          have hv1 := hval_mul_p _ _ hmod_prod
          calc (1 : ZMod (p ^ 2)) -
                (((bk1.1 + bk2.1 - (bk1.2.val : ZMod (p ^ 2)) * bk2.1 * p).val : ZMod (p ^ 2)) *
                  k₁.val + (bk1.2 + bk2.2).val) * p
              = (1 : ZMod (p ^ 2)) -
                  (((bk1.1 + bk2.1 - (bk1.2.val : ZMod (p ^ 2)) * bk2.1 * p).val : ZMod (p ^ 2)) *
                    p) * k₁.val - ((bk1.2 + bk2.2).val : ZMod (p ^ 2)) * p := by ring
            _ = (1 : ZMod (p ^ 2)) - (((bk1.1.val : ZMod (p ^ 2)) + bk2.1.val) * p) * k₁.val -
                  ((bk1.2.val : ZMod (p ^ 2)) + bk2.2.val) * p := by
                    rw [hv1, hadd_b, hadd_k]
            _ = (1 - (bk1.1.val * k₁.val + bk1.2.val) * p) *
                  (1 - (bk2.1.val * k₁.val + bk2.2.val) * p) := by
                    calc (1 : ZMod (p ^ 2)) -
                            ((bk1.1.val + bk2.1.val) * p) * k₁.val -
                            (bk1.2.val + bk2.2.val) * p
                        = (1 - (bk1.1.val * k₁.val + bk1.2.val) * p) *
                            (1 - (bk2.1.val * k₁.val + bk2.2.val) * p) -
                          (bk1.1.val * k₁.val + bk1.2.val) * (bk2.1.val * k₁.val + bk2.2.val) *
                            (p * p) := by ring
                      _ = _ := by rw [hp2_0, mul_zero, sub_zero]
        · simp only [mul_b]
          have ht1 := htri_mul_p _ _ hmod_prod
          have hbk2_val : (bk2.1.val : ZMod (p ^ 2)) = bk2.1 := ZMod.natCast_zmod_val bk2.1
          calc (b₁ : ZMod (p ^ 2)) * (bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p) -
                (b₁ : ZMod (p ^ 2)) * k₁.val *
                  ((bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p).val *
                    ((bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p).val - 1) / 2 : ℕ) * p +
                ((bk1.2 + bk2.2).val : ZMod (p ^ 2)) * c.val * p
              = (b₁ : ZMod (p ^ 2)) * (bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p) -
                (b₁ : ZMod (p ^ 2)) * k₁.val *
                  ((((bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p).val *
                    ((bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p).val - 1) / 2 : ℕ) : ZMod (p ^ 2)) *
                    p) +
                (((bk1.2 + bk2.2).val : ZMod (p ^ 2)) * p) * c.val := by ring
            _ = (b₁ : ZMod (p ^ 2)) * (bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p) -
                (b₁ : ZMod (p ^ 2)) * k₁.val *
                  ((((bk1.1.val * (bk1.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) +
                    ((bk2.1.val * (bk2.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) +
                    (bk1.1.val : ZMod (p ^ 2)) * bk2.1) * p) +
                (((bk1.2.val : ZMod (p ^ 2)) + bk2.2.val) * p) * c.val := by
                  rw [ht1, htri_add, hbk2_val, hadd_k]
            _ = (1 - (bk1.1.val * k₁.val + bk1.2.val) * p) *
                  ((b₁ : ZMod (p ^ 2)) * bk2.1 -
                    (b₁ : ZMod (p ^ 2)) * k₁.val *
                      ((bk2.1.val * (bk2.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * p +
                    bk2.2.val * c.val * p) +
                ((b₁ : ZMod (p ^ 2)) * bk1.1 -
                  (b₁ : ZMod (p ^ 2)) * k₁.val *
                    ((bk1.1.val * (bk1.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * p +
                  bk1.2.val * c.val * p) := by
                  have hrem :
                      (1 - (bk1.1.val * k₁.val + bk1.2.val) * p) *
                        ((b₁ : ZMod (p ^ 2)) * bk2.1 -
                          (b₁ : ZMod (p ^ 2)) * k₁.val *
                            ((bk2.1.val * (bk2.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * p +
                          bk2.2.val * c.val * p) +
                      ((b₁ : ZMod (p ^ 2)) * bk1.1 -
                        (b₁ : ZMod (p ^ 2)) * k₁.val *
                          ((bk1.1.val * (bk1.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * p +
                        bk1.2.val * c.val * p) =
                      (b₁ : ZMod (p ^ 2)) * (bk1.1 + bk2.1 - bk1.2.val * bk2.1 * p) -
                      (b₁ : ZMod (p ^ 2)) * k₁.val *
                        ((((bk1.1.val * (bk1.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) +
                          ((bk2.1.val * (bk2.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) +
                          (bk1.1.val : ZMod (p ^ 2)) * bk2.1) * p) +
                      (((bk1.2.val : ZMod (p ^ 2)) + bk2.2.val) * p) * c.val +
                      (bk1.1.val * k₁.val + bk1.2.val) *
                        ((b₁ : ZMod (p ^ 2)) * k₁.val *
                          ((bk2.1.val * (bk2.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) -
                          bk2.2.val * c.val) * (p * p) := by ring
                  rw [hrem, hp2_0, mul_zero, add_zero] }
  have hinj : Function.Injective toEnd := by
    rw [injective_iff_map_eq_one]
    intro g hg
    set bk := (equivProd p).symm g
    have hp2_0 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
    have ha1 : 1 - ((bk.1.val : ZMod (p ^ 2)) * k₁.val + bk.2.val) * (p : ZMod (p ^ 2)) = 1 :=
      congrArg CandidateGroup.a hg
    have hb0 : (b₁ : ZMod (p ^ 2)) * bk.1 -
        (b₁ : ZMod (p ^ 2)) * k₁.val *
          ((bk.1.val * (bk.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * p +
        (bk.2.val : ZMod (p ^ 2)) * c.val * p = 0 :=
      congrArg CandidateGroup.b hg
    have hbp : (b₁ : ZMod (p ^ 2)) * bk.1 * (p : ZMod (p ^ 2)) = 0 := by
      have hmul := congrArg (· * (p : ZMod (p ^ 2))) hb0
      simp only [zero_mul] at hmul
      calc (b₁ : ZMod (p ^ 2)) * bk.1 * p
          = ((b₁ : ZMod (p ^ 2)) * bk.1 -
              (b₁ : ZMod (p ^ 2)) * k₁.val *
                ((bk.1.val * (bk.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * p +
              (bk.2.val : ZMod (p ^ 2)) * c.val * p) * p +
            ((b₁ : ZMod (p ^ 2)) * k₁.val *
              ((bk.1.val * (bk.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) -
              bk.2.val * c.val) * (p * p) := by ring
        _ = 0 := by rw [hmul, hp2_0, mul_zero, add_zero]
    have hbp' : bk.1 * (p : ZMod (p ^ 2)) = 0 := by
      have h := congrArg (((b₁⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * ·) hbp
      simpa [← mul_assoc] using h
    have hdvd_b : p ∣ bk.1.val := by
      have hmul : ((bk.1.val * p : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast; rwa [ZMod.natCast_zmod_val]
      rw [ZMod.natCast_eq_zero_iff] at hmul
      have hmul' : p * p ∣ bk.1.val * p := by simpa only [sq] using hmul
      exact (Nat.mul_dvd_mul_iff_right hp.pos).mp hmul'
    have hk2_p : (bk.2.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      obtain ⟨r, hr⟩ := hdvd_b
      have h0 : ((bk.1.val : ZMod (p ^ 2)) * k₁.val + bk.2.val) * (p : ZMod (p ^ 2)) = 0 := by
        linear_combination -ha1
      rw [hr, Nat.cast_mul] at h0
      calc (bk.2.val : ZMod (p ^ 2)) * p
          = (((p : ZMod (p ^ 2)) * r * k₁.val + bk.2.val) * p) -
              (r * k₁.val) * (p * p) := by ring
        _ = 0 := by rw [h0, hp2_0, mul_zero, sub_zero]
    have hk2_0 : bk.2 = 0 := by
      have hmul : ((bk.2.val * p : ℕ) : ZMod (p ^ 2)) = 0 := by exact_mod_cast hk2_p
      rw [ZMod.natCast_eq_zero_iff] at hmul
      have hmul' : p * p ∣ bk.2.val * p := by simpa only [sq] using hmul
      have hdvd_k : p ∣ bk.2.val := (Nat.mul_dvd_mul_iff_right hp.pos).mp hmul'
      have hlt_k : bk.2.val < p := ZMod.val_lt bk.2
      have h0 : bk.2.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_k hlt_k
      rw [← ZMod.natCast_zmod_val bk.2, h0, Nat.cast_zero]
    have htri_0 :
        ((bk.1.val * (bk.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      obtain ⟨r, hr⟩ := hdvd_b
      have hdvd_tri : p ∣ bk.1.val * (bk.1.val - 1) / 2 := by
        have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        have h2dvd : 2 ∣ bk.1.val * (bk.1.val - 1) := (Nat.even_mul_pred_self bk.1.val).two_dvd
        have hpdvd : p ∣ bk.1.val * (bk.1.val - 1) := dvd_mul_of_dvd_left ⟨r, hr⟩ _
        exact hcop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' h2dvd]; exact hpdvd)
      obtain ⟨s, hs⟩ := hdvd_tri
      rw [hs, Nat.cast_mul, mul_assoc, mul_left_comm (p : ZMod (p ^ 2)), hp2_0, mul_zero]
    have hb1_0 : bk.1 = 0 := by
      rw [hk2_0, ZMod.val_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero] at hb0
      have hb0' : (b₁ : ZMod (p ^ 2)) * bk.1 = 0 := by
        calc (b₁ : ZMod (p ^ 2)) * bk.1
            = (b₁ : ZMod (p ^ 2)) * bk.1 -
                (b₁ : ZMod (p ^ 2)) * k₁.val *
                  (((bk.1.val * (bk.1.val - 1) / 2 : ℕ) : ZMod (p ^ 2)) * p) := by
                rw [htri_0, mul_zero, sub_zero]
          _ = 0 := by simpa [mul_assoc] using hb0
      have h := congrArg (((b₁⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * ·) hb0'
      simpa [← mul_assoc] using h
    have hbk0 : bk = (0, 0) := Prod.ext hb1_0 hk2_0
    have hg1 := (equivProd p).apply_symm_apply g
    rw [← hg1, show (equivProd p).symm g = (0, 0) from hbk0]
    ext <;> simp [equivProd]
  MulEquiv.ofBijective toEnd ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem autOfTriple_genX {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (b₁ : (ZMod (p ^ 2))ˣ) (k₁ c : ZMod p) :
    autOfTriple hp hp2 b₁ k₁ c (genX p) =
      ⟨1 - (k₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), (b₁ : ZMod (p ^ 2)),
        modPCast_one_sub_mul_p p _⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p ^ 2) := ⟨by nlinarith [hp.two_le]⟩
  have hx : (equivProd p).symm (genX p) = (1, 0) := by
    apply (equivProd p).injective
    rw [Equiv.apply_symm_apply]
    ext <;> simp [equivProd, genX]
  have h1val : (1 : ZMod (p ^ 2)).val = 1 := ZMod.val_one (p ^ 2)
  ext
  · change 1 - (((equivProd p).symm (genX p)).1.val * k₁.val +
      ((equivProd p).symm (genX p)).2.val) * (p : ZMod (p ^ 2)) = _
    simp [hx, h1val]
  · change (b₁ : ZMod (p ^ 2)) * ((equivProd p).symm (genX p)).1 -
      (b₁ : ZMod (p ^ 2)) * k₁.val *
        ((((equivProd p).symm (genX p)).1.val * (((equivProd p).symm (genX p)).1.val - 1) / 2 : ℕ) :
          ZMod (p ^ 2)) * p +
      (((equivProd p).symm (genX p)).2.val : ZMod (p ^ 2)) * c.val * p = _
    simp [hx, h1val]

theorem autOfTriple_genY {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (b₁ : (ZMod (p ^ 2))ˣ) (k₁ c : ZMod p) :
    autOfTriple hp hp2 b₁ k₁ c (genY p) =
      ⟨1 - (p : ZMod (p ^ 2)), (c.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), by
        rw [map_sub, map_one, map_natCast, ZMod.natCast_self, sub_zero]⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hy : (equivProd p).symm (genY p) = (0, 1) := by
    apply (equivProd p).injective
    rw [Equiv.apply_symm_apply]
    ext
    · simp only [equivProd, Equiv.coe_fn_mk, genY, h1val, Nat.cast_one, one_mul]
    · rfl
  ext
  · change 1 - (((equivProd p).symm (genY p)).1.val * k₁.val +
      ((equivProd p).symm (genY p)).2.val) * (p : ZMod (p ^ 2)) = _
    simp [hy, h1val]
  · change (b₁ : ZMod (p ^ 2)) * ((equivProd p).symm (genY p)).1 -
      (b₁ : ZMod (p ^ 2)) * k₁.val *
        ((((equivProd p).symm (genY p)).1.val * (((equivProd p).symm (genY p)).1.val - 1) / 2 : ℕ) :
          ZMod (p ^ 2)) * p +
      (((equivProd p).symm (genY p)).2.val : ZMod (p ^ 2)) * c.val * p = _
    simp [hy, h1val]

/-- Exact bijection `(ℤ_{p²})ˣ × ℤ_p × ℤ_p ≃ Aut(G_p)` for every odd prime `p`. -/
noncomputable def mulAutCandidateGroupEquiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (ZMod (p ^ 2))ˣ × ZMod p × ZMod p ≃ MulAut (CandidateGroup p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  refine Equiv.ofBijective (fun t => autOfTriple hp hp2 t.1 t.2.1 t.2.2) ⟨?_, ?_⟩
  · intro ⟨b₁, k₁, c₁⟩ ⟨b₂, k₂, c₂⟩ heq
    have hx := congrArg (fun φ : MulAut (CandidateGroup p) => φ (genX p)) heq
    have hy := congrArg (fun φ : MulAut (CandidateGroup p) => φ (genY p)) heq
    rw [autOfTriple_genX, autOfTriple_genX] at hx
    rw [autOfTriple_genY, autOfTriple_genY] at hy
    have hb : b₁ = b₂ := Units.ext (congrArg CandidateGroup.b hx)
    have hka : (k₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
        (k₂.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      have ha := congrArg CandidateGroup.a hx
      linear_combination -ha
    have hk : k₁ = k₂ := by
      have hdiff : ((k₁.val : ℤ) - (k₂.val : ℤ)) * p ≡ 0 [ZMOD (p ^ 2 : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; linear_combination hka
      rw [Int.modEq_zero_iff_dvd, Nat.cast_pow, sq] at hdiff
      have hdvd : (p : ℤ) ∣ (k₁.val : ℤ) - (k₂.val : ℤ) :=
        (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdiff
      rw [← Int.modEq_iff_dvd] at hdvd
      have hdvd' := hdvd.symm
      rw [← ZMod.intCast_eq_intCast_iff] at hdvd'
      push_cast at hdvd'
      simpa [ZMod.natCast_zmod_val] using hdvd'
    have hcb : (c₁.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
        (c₂.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := congrArg CandidateGroup.b hy
    have hc : c₁ = c₂ := by
      have hdiff : ((c₁.val : ℤ) - (c₂.val : ℤ)) * p ≡ 0 [ZMOD (p ^ 2 : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; linear_combination hcb
      rw [Int.modEq_zero_iff_dvd, Nat.cast_pow, sq] at hdiff
      have hdvd : (p : ℤ) ∣ (c₁.val : ℤ) - (c₂.val : ℤ) :=
        (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdiff
      rw [← Int.modEq_iff_dvd] at hdvd
      have hdvd' := hdvd.symm
      rw [← ZMod.intCast_eq_intCast_iff] at hdvd'
      push_cast at hdvd'
      simpa [ZMod.natCast_zmod_val] using hdvd'
    subst hb; subst hk; subst hc; rfl
  · intro φ
    set bx := ((equivProd p).symm (φ (genX p))).1
    set kx := ((equivProd p).symm (φ (genX p))).2
    set by_ := ((equivProd p).symm (φ (genY p))).1
    set ky := ((equivProd p).symm (φ (genY p))).2
    have hφx : φ (genX p) = ⟨1 - (kx.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), bx,
        modPCast_one_sub_mul_p p _⟩ := by
      have h := (equivProd p).apply_symm_apply (φ (genX p))
      conv_lhs => rw [← h]
      rfl
    have hφy : φ (genY p) = ⟨1 - (ky.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)), by_,
        modPCast_one_sub_mul_p p _⟩ := by
      have h := (equivProd p).apply_symm_apply (φ (genY p))
      conv_lhs => rw [← h]
      rfl
    have hpy : (p : ZMod (p ^ 2)) * by_ = 0 := by
      have hpow : (φ (genY p)) ^ p = 1 := by rw [← map_pow, genY_pow_p, map_one]
      rw [pow_p_eq hp hp2] at hpow
      have hb := congrArg CandidateGroup.b hpow
      simpa [hφy] using hb
    have hdvd_by : p ∣ by_.val := by
      have hmul : ((p * by_.val : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast; rwa [ZMod.natCast_zmod_val]
      rw [ZMod.natCast_eq_zero_iff] at hmul
      have hmul' : p * p ∣ p * by_.val := by simpa only [sq] using hmul
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul'
    set c : ZMod p := ((by_.val / p : ℕ) : ZMod p)
    have hby_eq : by_ = (c.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      have hlt : by_.val / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
        rw [← sq]; exact ZMod.val_lt by_)
      have hcval : c.val = by_.val / p := ZMod.val_natCast_of_lt hlt
      rw [hcval, ← Nat.cast_mul, Nat.div_mul_cancel hdvd_by, ZMod.natCast_zmod_val]
    have hbx_unit : IsUnit bx := by
      rw [← ZMod.natCast_zmod_val bx, ZMod.isUnit_iff_coprime]
      refine (Nat.coprime_pow_right_iff two_pos _ _).mpr (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hpow_p : (φ (genX p)) ^ p = 1 := by
        rw [pow_p_eq hp hp2]
        ext
        · simp
        · obtain ⟨r, hr⟩ := hdvd
          have hbx_cast : (φ (genX p)).b = ((p * r : ℕ) : ZMod (p ^ 2)) := by
            rw [hφx]; dsimp only; rw [← ZMod.natCast_zmod_val bx, hr]
          simp only [hbx_cast, one_b, Nat.cast_mul]
          have hp2_0 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
            rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
          rw [← mul_assoc, hp2_0, zero_mul]
      have hord : orderOf (φ (genX p)) = p ^ 2 := by
        rw [MulEquiv.orderOf_eq, orderOf_genX hp]
      have hdvd_ord : p ^ 2 ∣ p := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow_p
      exact Nat.not_lt.mpr (Nat.le_of_dvd hp.pos hdvd_ord) (by nlinarith [hp.two_le])
    obtain ⟨u₁, hu₁⟩ := hbx_unit
    have hky : ky = 1 := by
      have hcomm : ⁅φ (genX p), φ (genY p)⁆ = (φ (genX p)) ^ p := by
        rw [← map_commutatorElement, commutator_genX_genY, map_pow]
      rw [hφx, hφy, commutator_normal_form, pow_p_eq hp hp2] at hcomm
      have hb := congrArg CandidateGroup.b hcomm
      dsimp only at hb
      have hp2_0 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
      have hkx_by : (kx.val : ZMod (p ^ 2)) * by_ * (p : ZMod (p ^ 2)) = 0 := by
        rw [hby_eq]; calc (kx.val : ZMod (p ^ 2)) * (c.val * p) * p =
            kx.val * c.val * (p * p) := by ring
          _ = 0 := by rw [hp2_0, mul_zero]
      have hky_eq : ((ky.val : ZMod (p ^ 2)) - 1) * bx * (p : ZMod (p ^ 2)) = 0 := by
        linear_combination hb + hkx_by
      have hky_p : ((ky.val : ZMod (p ^ 2)) - 1) * (p : ZMod (p ^ 2)) = 0 := by
        have h := congrArg (((u₁⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * ·) hky_eq
        rw [← hu₁] at h
        have h' : ((u₁⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
            ((ky.val - 1) * (u₁ : ZMod (p ^ 2)) * p) = (ky.val - 1) * p := by
          calc ((u₁⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
                ((ky.val - 1) * (u₁ : ZMod (p ^ 2)) * p)
              = (((u₁⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (u₁ : ZMod (p ^ 2))) *
                  ((ky.val - 1) * p) := by ring
            _ = (ky.val - 1) * p := by rw [Units.inv_mul, one_mul]
        rw [h', mul_zero] at h
        exact h
      have hdiff : ((ky.val : ℤ) - 1) * p ≡ 0 [ZMOD (p ^ 2 : ℕ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact hky_p
      rw [Int.modEq_zero_iff_dvd, Nat.cast_pow, sq] at hdiff
      have hdvd : (p : ℤ) ∣ (ky.val : ℤ) - 1 :=
        (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdiff
      rw [← Int.modEq_iff_dvd] at hdvd
      have hdvd' := hdvd.symm
      rw [← ZMod.intCast_eq_intCast_iff] at hdvd'
      push_cast at hdvd'
      simpa [ZMod.natCast_zmod_val] using hdvd'
    refine ⟨(u₁, kx, c), ?_⟩
    have hX : autOfTriple hp hp2 u₁ kx c (genX p) = φ (genX p) := by
      rw [autOfTriple_genX, hφx]; ext <;> simp [hu₁]
    have hY : autOfTriple hp hp2 u₁ kx c (genY p) = φ (genY p) := by
      have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
      rw [autOfTriple_genY, hφy]; ext <;> simp [hky, h1val, hby_eq]
    apply MulEquiv.ext
    intro g
    change autOfTriple hp hp2 u₁ kx c g = φ g
    rw [eq_genX_mul_genY_pow g, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hX, hY]

/-- `Nat.card (Aut(G_p)) = p ^ 3 * (p - 1)` for every odd prime `p` (`main.tex:971, 983`). -/
theorem natCard_mulAut_candidateGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (MulAut (CandidateGroup p)) = p ^ 3 * (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← Nat.card_congr (mulAutCandidateGroupEquiv hp hp2), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp two_pos, ZMod.card]
  have hp1 : 2 - 1 = 1 := rfl
  rw [hp1, pow_one]
  ring

/-- `|Aut(G_p)| = p ^ 3 * (p - 1)` in terms of `Fintype.card` (`main.tex:971, 983`). -/
theorem card_mulAut_candidateGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    [Fintype (MulAut (CandidateGroup p))] :
    Fintype.card (MulAut (CandidateGroup p)) = p ^ 3 * (p - 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_mulAut_candidateGroup hp hp2

/-! ### Theorem `thm:compute-n` (`main.tex:978-984`): Refutations and Sharp Repair -/

/-- The 12-element set of possible periods claimed in Theorem `thm:compute-n` (`main.tex:980`):
`{p, p^2, p^3, p^4, p^5, p^6, p - 1, p(p-1), p^2(p-1), p^3(p-1), p^4(p-1), p^5(p-1)}`. -/
def claimedPeriodSet (p : ℕ) : Finset ℕ :=
  {p, p ^ 2, p ^ 3, p ^ 4, p ^ 5, p ^ 6,
   p - 1, p * (p - 1), p ^ 2 * (p - 1), p ^ 3 * (p - 1), p ^ 4 * (p - 1), p ^ 5 * (p - 1)}

/-- Action of the pure-scaling automorphism `autOfTriple hp hp2 u 0 0` on `genX p`. -/
private theorem sMap_genX_scaling {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (u : (ZMod (p ^ 2))ˣ) (m : ℕ) :
    sMap (genX p) (autOfTriple hp hp2 u 0 0) (m : ℤ) =
      ⟨1, ∑ i ∈ range m, (u : ZMod (p ^ 2)) ^ i, map_one (modPCast p)⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hiter : ∀ j : ℕ, ((autOfTriple hp hp2 u 0 0) ^ j) (genX p) =
      ⟨1, (u : ZMod (p ^ 2)) ^ j, map_one (modPCast p)⟩ := by
    intro j
    induction j with
    | zero => simp [genX]
    | succ r ih =>
      rw [pow_succ', MulAut.mul_apply, ih]
      have hpow : (⟨1, (u : ZMod (p ^ 2)) ^ r, map_one (modPCast p)⟩ : CandidateGroup p) =
          (genX p) ^ ((u : ZMod (p ^ 2)) ^ r).val := by
        rw [genX_pow]; ext <;> simp
      rw [hpow, map_pow, autOfTriple_genX]
      have h0 : (0 : ZMod p).val = 0 := ZMod.val_zero
      simp only [h0, Nat.cast_zero, zero_mul, sub_zero]
      have hgen : (⟨1, (u : ZMod (p ^ 2)), map_one (modPCast p)⟩ : CandidateGroup p) ^
          ((u : ZMod (p ^ 2)) ^ r).val =
          ⟨1, (((u : ZMod (p ^ 2)) ^ r).val : ZMod (p ^ 2)) * (u : ZMod (p ^ 2)),
            map_one (modPCast p)⟩ := by
        clear hpow ih
        induction ((u : ZMod (p ^ 2)) ^ r).val with
        | zero => ext <;> simp
        | succ k ihk =>
          rw [pow_succ, ihk]
          ext <;> simp; ring
      rw [hgen]
      ext
      · rfl
      · simp [pow_succ]
  induction m with
  | zero =>
    simp only [Nat.cast_zero, sMap_zero, range_zero, sum_empty]
    ext <;> rfl
  | succ k ih =>
    rw [Nat.cast_succ, ← sMap_add_comm, sMap_one, ih, zpow_natCast, hiter k]
    ext
    · simp
    · simp [sum_range_succ]

/-- **Divisor realization theorem**: for every odd prime `p` and every divisor `d ∣ (p - 1)` with
`2 ≤ d`, there exists a non-trivial pair `(g, φ) ∈ G_p × Aut(G_p)` (`g ≠ 1`, `φ ≠ 1`) whose exact
SDLP period `period g φ` equals `d`. -/
theorem exists_pair_period_eq_of_dvd_sub_one {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : d ∣ p - 1) (hd : 2 ≤ d) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ (g : CandidateGroup p) (φ : MulAut (CandidateGroup p)),
      g ≠ 1 ∧ φ ≠ 1 ∧ period g φ = d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ 2) := ⟨by nlinarith [hp.two_le]⟩
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have htot_pos : 0 < (univ.filter fun a : (ZMod p)ˣ => orderOf a = d).card := by
    rw [IsCyclic.card_orderOf_eq_totient (by rwa [hcard_u])]
    exact Nat.totient_pos.mpr (by omega)
  obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp htot_pos
  have hu₀_ord : orderOf u₀ = d := (mem_filter.mp hu₀_mem).2
  have hu₀_cop : Nat.Coprime (u₀ : ZMod p).val (p ^ 2) := by
    have hcop_p : Nat.Coprime (u₀ : ZMod p).val p := by
      have hne0 : (u₀ : ZMod p) ≠ 0 := Units.ne_zero u₀
      refine (hp.coprime_iff_not_dvd.mpr fun h => hne0 ?_).symm
      rw [← ZMod.natCast_zmod_val (u₀ : ZMod p), ZMod.natCast_eq_zero_iff]
      exact h
    exact (Nat.coprime_pow_right_iff two_pos _ _).mpr hcop_p
  have hu_unit : IsUnit ((((u₀ : ZMod p).val : ZMod (p ^ 2))) ^ p) :=
    ((ZMod.isUnit_iff_coprime _ _).mpr hu₀_cop).pow p
  obtain ⟨u, hu_eq⟩ := hu_unit
  have hu_modp : modPCast p (u : ZMod (p ^ 2)) = (u₀ : ZMod p) := by
    rw [hu_eq, map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]
  have hu_sub_unit : IsUnit ((u : ZMod (p ^ 2)) - 1) := by
    have hu₀_ne1 : (u₀ : ZMod p) ≠ 1 := by
      intro h1
      have hu1 : u₀ = 1 := Units.ext h1
      have : orderOf u₀ = 1 := by rw [hu1, orderOf_one]
      omega
    have hmod_ne0 : modPCast p ((u : ZMod (p ^ 2)) - 1) ≠ 0 := by
      rw [map_sub, map_one, hu_modp]
      exact sub_ne_zero.mpr hu₀_ne1
    rw [← ZMod.natCast_zmod_val ((u : ZMod (p ^ 2)) - 1), ZMod.isUnit_iff_coprime]
    refine (Nat.coprime_pow_right_iff two_pos _ _).mpr (hp.coprime_iff_not_dvd.mpr fun h =>
      hmod_ne0 ?_).symm
    have hc := congrArg (modPCast p) (ZMod.natCast_zmod_val ((u : ZMod (p ^ 2)) - 1))
    rw [map_natCast] at hc
    rw [← hc, ZMod.natCast_eq_zero_iff]
    exact h
  have hu_pow_d : (u : ZMod (p ^ 2)) ^ d = 1 := by
    rw [hu_eq, ← pow_mul, mul_comm p d, pow_mul]
    have hmod1 : modPCast p ((((u₀ : ZMod p).val : ZMod (p ^ 2))) ^ d) = 1 := by
      rw [map_pow, map_natCast, ZMod.natCast_zmod_val]
      have : u₀ ^ d = 1 := by rw [← hu₀_ord, pow_orderOf_eq_one]
      exact congrArg Units.val this
    set a : ZMod (p ^ 2) := (((u₀ : ZMod p).val : ZMod (p ^ 2))) ^ d
    have hsq : (a - 1) ^ 2 = 0 := sub_one_sq_eq_zero hmod1
    have hpow_a : ∀ m : ℕ, a ^ m = 1 + (m : ZMod (p ^ 2)) * (a - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ a k, ihk]
        push_cast
        calc (1 + (k : ZMod (p ^ 2)) * (a - 1)) * a
            = 1 + ((k : ZMod (p ^ 2)) + 1) * (a - 1) + (k : ZMod (p ^ 2)) * (a - 1) ^ 2 := by ring
          _ = 1 + ((k : ZMod (p ^ 2)) + 1) * (a - 1) := by rw [hsq, mul_zero, add_zero]
    rw [hpow_a p]
    have hp_mul : (p : ZMod (p ^ 2)) * (a - 1) = 0 := by
      have hdvd_a : (p : ℤ) ∣ (a.val : ℤ) - 1 := by
        rw [← Int.modEq_iff_dvd]
        refine Int.ModEq.symm ?_
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        have hc := congrArg (modPCast p) (ZMod.natCast_zmod_val a)
        rw [map_natCast] at hc
        exact hc.trans hmod1
      rcases hdvd_a with ⟨q, hq⟩
      have hZ : (p : ℤ) * ((a.val : ℤ) - 1) = (p ^ 2 : ℕ) * q := by
        rw [hq]; push_cast; ring
      have hC := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hZ
      push_cast at hC
      rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul] at hC
      exact hC
    rw [hp_mul, add_zero]
  set φ := autOfTriple hp hp2 u 0 0
  refine ⟨genX p, φ, ?_, ?_, ?_⟩
  · intro h1
    have hb : (1 : ZMod (p ^ 2)) = 0 := congrArg CandidateGroup.b h1
    exact one_ne_zero (by rwa [← ZMod.val_eq_zero, ZMod.val_one] at hb)
  · intro h1
    have hx := congrArg (fun ψ : MulAut (CandidateGroup p) => ψ (genX p)) h1
    rw [autOfTriple_genX, MulAut.one_apply] at hx
    have hub : (u : ZMod (p ^ 2)) = 1 := congrArg CandidateGroup.b hx
    have hmod := congrArg (modPCast p) hub
    rw [hu_modp, map_one] at hmod
    have hu1 : u₀ = 1 := Units.ext hmod
    have : orderOf u₀ = 1 := by rw [hu1, orderOf_one]
    omega
  · have hgeom : ∀ m : ℕ, sMap (genX p) φ (m : ℤ) = 1 ↔ (u : ZMod (p ^ 2)) ^ m = 1 := by
      intro m
      rw [sMap_genX_scaling]
      constructor
      · intro h1
        have hsum : ∑ i ∈ range m, (u : ZMod (p ^ 2)) ^ i = 0 := congrArg CandidateGroup.b h1
        have hmul := geom_sum_mul (u : ZMod (p ^ 2)) m
        rw [hsum, zero_mul] at hmul
        exact sub_eq_zero.mp hmul.symm
      · intro hpow
        ext
        · rfl
        · dsimp only
          have hmul := geom_sum_mul (u : ZMod (p ^ 2)) m
          rw [hpow, sub_self] at hmul
          obtain ⟨v, hv⟩ := hu_sub_unit
          have h := congrArg (· * ((v⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))) hmul
          rw [← hv, mul_assoc, Units.mul_inv, mul_one, zero_mul] at h
          exact h
    have hs_d : sMap (genX p) φ (d : ℤ) = 1 := (hgeom d).mpr hu_pow_d
    have hle : period (genX p) φ ≤ d := period_le_of_sMap_eq_one (by omega) hs_d
    have hge : d ≤ period (genX p) φ := by
      have hpow : (u : ZMod (p ^ 2)) ^ period (genX p) φ = 1 :=
        (hgeom _).mp (sMap_period (genX p) φ)
      have hmod := congrArg (modPCast p) hpow
      rw [map_pow, hu_modp, map_one] at hmod
      have hu0_pow : u₀ ^ period (genX p) φ = 1 := Units.ext hmod
      have hdvd_per : d ∣ period (genX p) φ := by
        rw [← hu₀_ord]; exact orderOf_dvd_of_pow_eq_one hu0_pow
      exact Nat.le_of_dvd (period_pos (genX p) φ) hdvd_per
    omega

/-- **Public Refutation of Theorem `thm:compute-n` (`main.tex:978-984`) for every prime `p ≥ 5`**:
there exists a non-trivial pair `(g, φ) ∈ G_p × Aut(G_p)` (`g ≠ 1`, `φ ≠ 1`) with `period g φ = 2`,
which does not lie in the 12-element set `claimedPeriodSet p`. -/
theorem thm_compute_n_false_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ (g : CandidateGroup p) (φ : MulAut (CandidateGroup p)),
      g ≠ 1 ∧ φ ≠ 1 ∧ period g φ = 2 ∧ period g φ ∉ claimedPeriodSet p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have h2dvd : 2 ∣ p - 1 := by
    have h := hp.eq_two_or_odd.resolve_left hp2
    omega
  obtain ⟨g, φ, hg, hφ, hper⟩ := exists_pair_period_eq_of_dvd_sub_one hp hp2 h2dvd le_rfl
  refine ⟨g, φ, hg, hφ, hper, ?_⟩
  rw [hper, claimedPeriodSet]
  simp only [mem_insert, mem_singleton]
  intro hmem
  have hp_sub : 4 ≤ p - 1 := by omega
  have hp2_ge : 25 ≤ p ^ 2 := by nlinarith
  have hp3_ge : 125 ≤ p ^ 3 := by nlinarith
  have hp4_ge : 625 ≤ p ^ 4 := by nlinarith
  have hp5_ge : 3125 ≤ p ^ 5 := by nlinarith
  have hp6_ge : 15625 ≤ p ^ 6 := by nlinarith
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;> nlinarith

/-- **Public Refutation of Theorem `thm:compute-n` (`main.tex:978-984`) for `g = 1, φ ≠ 1` at every
odd prime `p` (including `p = 3`)**: the pair `(1, φ)` is non-identity in `G_p ⋊ Aut(G_p)`, yet
has `period 1 φ = 1 ∉ claimedPeriodSet p`. -/
theorem thm_compute_n_false_of_odd_prime_identity {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ φ : MulAut (CandidateGroup p),
      φ ≠ 1 ∧ period (1 : CandidateGroup p) φ = 1 ∧
      period (1 : CandidateGroup p) φ ∉ claimedPeriodSet p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  refine ⟨autOfTriple hp hp2 (-1) 0 0, ?_, ?_, ?_⟩
  · intro h1
    have hx := congrArg (fun ψ : MulAut (CandidateGroup p) => ψ (genX p)) h1
    rw [autOfTriple_genX, MulAut.one_apply] at hx
    have hb : (-1 : ZMod (p ^ 2)) = 1 := congrArg CandidateGroup.b hx
    have h20 : (2 : ZMod (p ^ 2)) = 0 := by linear_combination -hb
    rw [show (2 : ZMod (p ^ 2)) = ((2 : ℕ) : ZMod (p ^ 2)) by rfl, ZMod.natCast_eq_zero_iff] at h20
    have hle : p ^ 2 ≤ 2 := Nat.le_of_dvd two_pos h20
    nlinarith
  · have hs1 : sMap (1 : CandidateGroup p) (autOfTriple hp hp2 (-1) 0 0) (1 : ℕ) = 1 := by
      simp
    exact le_antisymm (period_le_of_sMap_eq_one one_pos hs1) (period_pos _ _)
  · have hper : period (1 : CandidateGroup p) (autOfTriple hp hp2 (-1) 0 0) = 1 :=
      le_antisymm (period_le_of_sMap_eq_one one_pos (by simp)) (period_pos _ _)
    rw [hper, claimedPeriodSet]
    simp only [mem_insert, mem_singleton]
    intro hmem
    have hp_sub : 2 ≤ p - 1 := by omega
    have hp2_ge : 9 ≤ p ^ 2 := by nlinarith
    have hp3_ge : 27 ≤ p ^ 3 := by nlinarith
    have hp4_ge : 81 ≤ p ^ 4 := by nlinarith
    have hp5_ge : 243 ≤ p ^ 5 := by nlinarith
    have hp6_ge : 729 ≤ p ^ 6 := by nlinarith
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;> nlinarith

/-- **Sharp Repair of Theorem `thm:compute-n`**: for every odd prime `p` and every
`(g, φ) ∈ G_p × Aut(G_p)`, the period `n = period g φ` satisfies `n ∣ p^6 (p - 1)` and
`1 ≤ n ≤ p^3 < p^6 (p - 1)`. -/
theorem candidateGroup_period_dvd_and_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (g : CandidateGroup p) (φ : MulAut (CandidateGroup p)) :
    have : NeZero p := ⟨hp.ne_zero⟩
    period g φ ∣ p ^ 6 * (p - 1) ∧
    1 ≤ period g φ ∧
    period g φ ≤ p ^ 3 ∧
    period g φ < p ^ 6 * (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcard : Nat.card (FullSemidirect (CandidateGroup p)) = p ^ 6 * (p - 1) := by
    rw [natCard_fullSemidirect (CandidateGroup p), Nat.card_eq_fintype_card,
      card_candidateGroup p, natCard_mulAut_candidateGroup hp hp2]
    ring
  have hdvd : period g φ ∣ p ^ 6 * (p - 1) := by
    rw [← hcard]
    exact (period_dvd_orderOf g φ).trans (orderOf_dvd_natCard (mkFull g φ))
  have hle : period g φ ≤ p ^ 3 := by
    rw [← card_candidateGroup p]
    exact period_le_card g φ
  have hpos : 1 ≤ period g φ := period_pos g φ
  have hlt : period g φ < p ^ 6 * (p - 1) := by
    have hpow : p ^ 3 < p ^ 6 * (p - 1) := by
      have hp3_pos : 0 < p ^ 3 := by positivity
      have hsub : 2 ≤ p - 1 := by omega
      have hp3_ge : 27 ≤ p ^ 3 :=
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
      have h3 : 1 < p ^ 3 * (p - 1) := by nlinarith
      calc p ^ 3 = p ^ 3 * 1 := (mul_one _).symm
        _ < p ^ 3 * (p ^ 3 * (p - 1)) := Nat.mul_lt_mul_of_pos_left h3 hp3_pos
        _ = p ^ 6 * (p - 1) := by ring
    omega
  exact ⟨hdvd, hpos, hle, hlt⟩

/-- For `p = 3` and `g ≠ 1`, every period lies in `claimedPeriodSet 3` (in fact `≤ 27`). -/
theorem candidateGroup_three_period_mem_claimedSet
    (g : CandidateGroup 3) (φ : MulAut (CandidateGroup 3)) (hg : g ≠ 1) :
    period g φ ∈ claimedPeriodSet 3 := by
  have ⟨hdvd, hpos, hle, _⟩ := candidateGroup_period_dvd_and_le Nat.prime_three (by decide) g φ
  have hne1 : period g φ ≠ 1 := by
    intro h1
    have hs := sMap_period g φ
    rw [h1, Nat.cast_one, sMap_one] at hs
    exact hg hs
  have h27 : period g φ ≤ 27 := by simpa using hle
  have h1458 : period g φ ∣ 1458 := by simpa using hdvd
  set n := period g φ
  have h2 : 2 ≤ n := by omega
  interval_cases n <;> first | (simp [claimedPeriodSet]; done) | exact absurd h1458 (by decide)

/-! ### Concrete Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness on the order-27 non-abelian group `G_3`: concrete pair `(g, φ)` with
`g ≠ 1`, `φ ≠ 1`, `period g φ = 2`, satisfying `SPDH-ID` completeness, single-coordinate special
soundness, honest-verifier zero knowledge, and `SPDH-Sign` correctness. -/
theorem nonVacuity_candidateGroup_three :
    ∃ (g : CandidateGroup 3) (φ : MulAut (CandidateGroup 3)),
      g ≠ 1 ∧ φ ≠ 1 ∧ period g φ = 2 ∧
      IdComplete (spdhSigma g φ 2) (spdhRelAll g φ 2) ∧
      IdSpecialHVZK (spdhSigma g φ 2) (spdhRelAll g φ 2) (spdhSimulate g φ 2) ∧
      (spdhSign g φ 2 Bool).Correct := by
  obtain ⟨g, φ, hg, hφ, hper⟩ :=
    exists_pair_period_eq_of_dvd_sub_one Nat.prime_three (by decide) (by decide : 2 ∣ 3 - 1) le_rfl
  exact ⟨g, φ, hg, hφ, hper,
    spdhSigma_complete g φ 2,
    spdhSigma_specialHVZK g φ 2,
    spdhSign_correct g φ 2 Bool⟩

/-- Concrete non-vacuity witness for the `thm:compute-n` refutation on the order-125 non-abelian
group `G_5`. -/
theorem nonVacuity_refutation_candidateGroup_five :
    ∃ (g : CandidateGroup 5) (φ : MulAut (CandidateGroup 5)),
      g ≠ 1 ∧ φ ≠ 1 ∧ period g φ = 2 ∧ period g φ ∉ claimedPeriodSet 5 :=
  thm_compute_n_false_of_prime_ge_five Nat.prime_five le_rfl

end CandidateGroup

end Papers.arxiv_2304_12900
