module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2305_07115.SubdivisionEven
public import Papers.arxiv_2305_07115.SubdivisionOdd

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Polynomial Precision and Polynomial Generation Theory

Formalizes the general Section 5 theory of Rabia Hameed and Sidra Nosheen, arXiv:2305.07115 (v1):
moment characterizations of Degree of Precision (DoP) and Degree of Polynomial Generation (DoG)
for dual `2n`-point binary approximating subdivision schemes, and preservation of both invariants
under the two-step reduction to the corresponding `(3n - 1)`-point relaxed quaternary schemes.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- DoP: `dualGrid`, `ReproducesPolyUpTo`, `HasDegreeOfPrecision`, `dualMoment`,
  `sum_even_dualMoment`, `binaryStep_reproducesPolyUpTo_iff`, `reproducesPolyUpTo_comp_two`,
  `binaryStep_dualGrid_pow_succ`, `binaryStep_comp_dualGrid_pow_succ`,
  `binaryStep_comp_not_reproducesPolyUpTo_succ`, `hasDegreeOfPrecision_quaternaryEven_of_moments`,
  `hasDegreeOfPrecision_quaternaryOdd_of_moments`.
- DoG: `GeneratesPolyUpTo`, `HasDegreeOfGeneration`, `genMomentDiff`,
  `binaryStep_generatesPolyUpTo_of_moments`, `generatesPolyUpTo_comp`,
  `binaryStep_not_generatesPolyUpTo_succ`, `hasDegreeOfGeneration_quaternaryEven_of_moments`,
  `hasDegreeOfGeneration_quaternaryOdd_of_moments`.

## Source correspondence & errata

Formalizes Section 5 of arXiv:2305.07115 (v1). No source discrepancies apply.
-/

public section

namespace Papers.arxiv_2305_07115

/-! ### Private Combinatorial and Polynomial Helpers -/

section PrivateHelpers

private lemma sum_Icc_invol_poly {M : Type*} [AddCommMonoid M] (a b c : ℤ) (h : a + b = c)
    (f : ℤ → M) : ∑ x ∈ Finset.Icc a b, f x = ∑ x ∈ Finset.Icc a b, f (c - x) :=
  Finset.sum_nbij' (fun x ↦ c - x) (fun x ↦ c - x)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x _ ↦ by omega) (fun x _ ↦ by omega) (fun x _ ↦ by congr 1; omega)

private lemma sum_mul_add_pow (s : Finset ℤ) (w a : ℤ → ℚ) (t : ℚ) (k : ℕ) :
    ∑ lam ∈ s, w lam * (a lam + t) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℚ) * t ^ (k - m) * (∑ lam ∈ s, w lam * a lam ^ m) := by
  calc
    ∑ lam ∈ s, w lam * (a lam + t) ^ k
        = ∑ lam ∈ s, ∑ m ∈ Finset.range (k + 1),
            w lam * (a lam ^ m * t ^ (k - m) * (k.choose m : ℚ)) :=
          Finset.sum_congr rfl fun lam _ ↦ by rw [add_pow, Finset.mul_sum]
    _ = ∑ m ∈ Finset.range (k + 1), ∑ lam ∈ s,
          w lam * (a lam ^ m * t ^ (k - m) * (k.choose m : ℚ)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun m _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_range_eq_zero_term (k : ℕ) (f : ℕ → ℚ)
    (hf : ∀ m, 1 ≤ m → m ≤ k → f m = 0) : ∑ m ∈ Finset.range (k + 1), f m = f 0 :=
  Finset.sum_eq_single 0
    (fun m hm h0 ↦ hf m (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    (fun h ↦ (h (Finset.mem_range.mpr (Nat.succ_pos k))).elim)

private lemma binaryStep_sum {ι : Type*} (s : Finset ι) (n : ℕ) (β : ℤ → ℚ)
    (f : ι → ℤ → ℚ) (i : ℤ) :
    binaryStep n β (fun j ↦ ∑ k ∈ s, f k j) i = ∑ k ∈ s, binaryStep n β (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change binaryStep n β (0 : ℤ → ℚ) i = 0; rw [binaryStep_zero]; rfl
  | insert a s ha ih =>
    have hfun : (fun j ↦ ∑ k ∈ insert a s, f k j) = f a + (fun j ↦ ∑ k ∈ s, f k j) :=
      funext fun j ↦ Finset.sum_insert ha
    rw [hfun, binaryStep_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma binaryStep_const_mul (n : ℕ) (β : ℤ → ℚ) (c : ℚ) (g : ℤ → ℚ) (i : ℤ) :
    binaryStep n β (fun j ↦ c * g j) i = c * binaryStep n β g i := by
  change binaryStep n β (c • g) i = (c • binaryStep n β g) i; rw [binaryStep_smul]

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (m : ℕ) :
    (∑ k ∈ s, f k).coeff m = ∑ k ∈ s, (f k).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma poly_eq_zero_of_eval_mul_int (p : Polynomial ℚ) {a : ℤ} (ha : a ≠ 0)
    (h : ∀ k : ℤ, p.eval ((a * k : ℤ) : ℚ) = 0) : p = 0 := by
  classical
  by_contra hp
  let f : ℕ → ℚ := fun m ↦ ((a * (m : ℤ) : ℤ) : ℚ)
  have hsub : (Finset.range (p.natDegree + 1)).image f ⊆ p.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h (m : ℤ)))
  have hinj : Function.Injective f := fun m₁ m₂ hm ↦ by
    have h1 : (a : ℚ) * (m₁ : ℚ) = (a : ℚ) * (m₂ : ℚ) := by
      dsimp only [f] at hm; push_cast at hm; exact hm
    exact Nat.cast_injective (mul_left_cancel₀ (Int.cast_ne_zero.mpr ha) h1)
  have hcard : p.natDegree + 1 ≤ p.natDegree := by
    calc p.natDegree + 1 = ((Finset.range (p.natDegree + 1)).image f).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.natDegree := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  omega

private lemma linear_natDegree_one (b : ℚ) :
    (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C b).natDegree = 1 :=
  le_antisymm
    ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)))
    (Polynomial.le_natDegree_of_ne_zero (by simp [Polynomial.coeff_C]))

private lemma linear_leadingCoeff (b : ℚ) :
    (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C b).leadingCoeff = 1 / 2 := by
  rw [Polynomial.leadingCoeff, linear_natDegree_one b]
  simp [Polynomial.coeff_C]

private noncomputable def evenGenPoly (n : ℕ) (β : ℤ → ℚ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, Polynomial.C (β (2 - 2 * lam)) *
    p.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C (lam : ℚ))

private lemma evenGenPoly_eval (n : ℕ) (β : ℤ → ℚ) (p : Polynomial ℚ) (x : ℚ) :
    (evenGenPoly n β p).eval x = ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
      β (2 - 2 * lam) * p.eval ((1 / 2 : ℚ) * x + (lam : ℚ)) := by
  unfold evenGenPoly; rw [← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Polynomial.eval_comp]

private lemma evenGenPoly_eval_two_mul (n : ℕ) (β : ℤ → ℚ) (p : Polynomial ℚ) (φ : ℤ) :
    binaryStep n β (fun j ↦ p.eval (j : ℚ)) (2 * φ) =
      (evenGenPoly n β p).eval ((2 * φ : ℤ) : ℚ) := by
  rw [binaryStep_two_mul, evenGenPoly_eval]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  simp only [smul_eq_mul]; congr 2; push_cast; ring

private lemma evenGenPoly_natDegree_and_coeff (n : ℕ) (β : ℤ → ℚ)
    (hβ : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) = 1) (p : Polynomial ℚ) :
    (evenGenPoly n β p).natDegree = p.natDegree ∧
      (evenGenPoly n β p).coeff p.natDegree = p.leadingCoeff * (1 / 2 : ℚ) ^ p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp [evenGenPoly]
  · have hcoeff : (evenGenPoly n β p).coeff p.natDegree =
        p.leadingCoeff * (1 / 2 : ℚ) ^ p.natDegree := by
      unfold evenGenPoly; rw [poly_finset_sum_coeff]
      have hterm : ∀ lam : ℤ, (Polynomial.C (β (2 - 2 * lam)) *
          p.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C (lam : ℚ))).coeff
            p.natDegree = β (2 - 2 * lam) * (p.leadingCoeff * (1 / 2 : ℚ) ^ p.natDegree) :=
        fun lam ↦ by
          rw [Polynomial.coeff_C_mul]; congr 1
          have hLdeg := linear_natDegree_one (lam : ℚ)
          have hcomp : (p.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X +
              Polynomial.C (lam : ℚ))).natDegree = p.natDegree := by
            rw [Polynomial.natDegree_comp, hLdeg, mul_one]
          calc (p.comp _).coeff p.natDegree = (p.comp _).leadingCoeff := by
                  rw [← hcomp, Polynomial.leadingCoeff]
            _ = p.leadingCoeff * (1 / 2 : ℚ) ^ p.natDegree := by
                  rw [Polynomial.leadingCoeff_comp (by rw [hLdeg]; omega), linear_leadingCoeff]
      rw [Finset.sum_congr rfl fun lam _ ↦ hterm lam, ← Finset.sum_mul, sum_beta_symm, hβ, one_mul]
    have hle : (evenGenPoly n β p).natDegree ≤ p.natDegree := by
      unfold evenGenPoly
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun lam _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_comp, linear_natDegree_one, mul_one]
    have hge : p.natDegree ≤ (evenGenPoly n β p).natDegree :=
      Polynomial.le_natDegree_of_ne_zero
        (hcoeff.symm ▸ mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (by positivity))
    exact ⟨le_antisymm hle hge, hcoeff⟩

private def oddInd (j : ℤ) : ℚ := if j % 2 ≠ 0 then 1 else 0

private lemma oddInd_even {j : ℤ} (h : j % 2 = 0) : oddInd j = 0 :=
  ite_eq_right_iff.mpr fun hne ↦ (hne h).elim

private lemma oddInd_odd {j : ℤ} (h : j % 2 ≠ 0) : oddInd j = 1 :=
  ite_eq_left_iff.mpr fun heq ↦ (heq h).elim

private lemma binaryStep_oddInd_four_mul (n : ℕ) (β : ℤ → ℚ) (k : ℤ) :
    binaryStep n β oddInd (4 * k) = binaryStep n β oddInd 0 := by
  rw [show (4 * k : ℤ) = 2 * (2 * k) by ring, binaryStep_two_mul,
    show (0 : ℤ) = 2 * 0 by ring, binaryStep_two_mul]
  exact Finset.sum_congr rfl fun lam _ ↦ by
    have hmod : (2 * k + lam) % 2 ≠ 0 ↔ (0 + lam) % 2 ≠ 0 := by omega
    simp only [oddInd, hmod]

private lemma binaryStep_oddInd_three (n : ℕ) (β : ℤ → ℚ) :
    binaryStep n β oddInd 3 = binaryStep n β oddInd 0 := by
  rw [show (3 : ℤ) = 2 * 1 + 1 by ring, binaryStep_two_mul_add_one,
    show (0 : ℤ) = 2 * 0 by ring, binaryStep_two_mul,
    sum_Icc_invol_poly (-(n : ℤ) + 1) n 1 (by ring)]
  exact Finset.sum_congr rfl fun lam _ ↦ by
    have hβeq : 2 * (1 - lam) = 2 - 2 * lam := by ring
    have hmod : (1 + (1 - lam)) % 2 ≠ 0 ↔ (0 + lam) % 2 ≠ 0 := by omega
    simp only [oddInd, hβeq, hmod]

end PrivateHelpers

/-! ### 1. Dual Parametrization and Degree of Precision (DoP) -/

section DegreeOfPrecision

/-- Dual `r`-ary parametrization grid point `x_j^k = (j - 1/2) / r^k` at refinement level `k`. -/
def dualGrid (r k : ℕ) (j : ℤ) : ℚ := ((j : ℚ) - 1 / 2) / (r : ℚ) ^ k

/-- Applied defining equation for `dualGrid`. -/
theorem dualGrid_def (r k : ℕ) (j : ℤ) :
    dualGrid r k j = ((j : ℚ) - 1 / 2) / (r : ℚ) ^ k := by rfl

/-- At refinement level `0`, the dual grid is `j - 1/2`. -/
@[simp] theorem dualGrid_zero (r : ℕ) (j : ℤ) : dualGrid r 0 j = (j : ℚ) - 1 / 2 := by
  simp [dualGrid]

/-- At refinement level `1`, the dual grid is `(j - 1/2) / r`. -/
@[simp] theorem dualGrid_one (r : ℕ) (j : ℤ) : dualGrid r 1 j = ((j : ℚ) - 1 / 2) / (r : ℚ) := by
  simp [dualGrid]

/-- The quaternary dual grid at level `k` coincides with the binary dual grid at level `2k`. -/
theorem dualGrid_four_eq_two_mul (k : ℕ) (j : ℤ) : dualGrid 4 k j = dualGrid 2 (2 * k) j := by
  unfold dualGrid; congr 1; rw [pow_mul]; norm_num

/-- A subdivision operator `S` reproduces polynomials up to degree `d` with arity `r` on the dual
parametrization grid. -/
def ReproducesPolyUpTo (r : ℕ) (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℚ, p.natDegree ≤ d → ∀ i : ℤ,
    S (fun j ↦ p.eval (dualGrid r 0 j)) i = p.eval (dualGrid r 1 i)

/-- Unfolding characterization of `ReproducesPolyUpTo`. -/
theorem reproducesPolyUpTo_iff (r : ℕ) (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) :
    ReproducesPolyUpTo r S d ↔
      ∀ p : Polynomial ℚ, p.natDegree ≤ d → ∀ i : ℤ,
        S (fun j ↦ p.eval (dualGrid r 0 j)) i = p.eval (dualGrid r 1 i) := by rfl

/-- A subdivision operator `S` has Degree of Precision (DoP) `d` with arity `r` if it reproduces
polynomials up to degree `d` and not up to degree `d + 1`. -/
def HasDegreeOfPrecision (r : ℕ) (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) : Prop :=
  ReproducesPolyUpTo r S d ∧ ¬ ReproducesPolyUpTo r S (d + 1)

/-- Unfolding characterization of `HasDegreeOfPrecision`. -/
theorem hasDegreeOfPrecision_iff (r : ℕ) (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) :
    HasDegreeOfPrecision r S d ↔ ReproducesPolyUpTo r S d ∧ ¬ ReproducesPolyUpTo r S (d + 1) := by
  rfl

/-- The `m`-th dual moment of a `2n`-point binary subdivision mask `β`, centered at `3/4`. -/
def dualMoment (n : ℕ) (β : ℤ → ℚ) (m : ℕ) : ℚ :=
  ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) * ((lam : ℚ) - 3 / 4) ^ m

/-- Applied defining equation for `dualMoment`. -/
theorem dualMoment_def (n : ℕ) (β : ℤ → ℚ) (m : ℕ) :
    dualMoment n β m =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) * ((lam : ℚ) - 3 / 4) ^ m := by rfl

/-- The `0`-th dual moment equals the mask sum `∑ lam, β (2 * lam)`. -/
@[simp] theorem dualMoment_zero (n : ℕ) (β : ℤ → ℚ) :
    dualMoment n β 0 = ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) := by simp [dualMoment]

/-- Palindrome reflection identity relating the even-rule dual moment (centered at `1/4`) to
`dualMoment n β m` via the involution `lam ↦ 1 - lam`. -/
theorem sum_even_dualMoment (n : ℕ) (β : ℤ → ℚ) (m : ℕ) :
    ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) * ((lam : ℚ) - 1 / 4) ^ m =
      (-1 : ℚ) ^ m * dualMoment n β m := by
  rw [sum_Icc_invol_poly (-(n : ℤ) + 1) n 1 (by ring), dualMoment_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hβ : 2 - 2 * (1 - lam) = 2 * lam := by ring
  have hpow : (((1 - lam : ℤ) : ℚ) - 1 / 4) ^ m = (-1 : ℚ) ^ m * ((lam : ℚ) - 3 / 4) ^ m := by
    rw [← mul_pow]; congr 1; push_cast; ring
  rw [hβ, hpow]; ring

private lemma binaryStep_pow_two_mul_sub_one (n : ℕ) (β : ℤ → ℚ) (k : ℕ) (φ : ℤ) :
    binaryStep n β (fun j ↦ (dualGrid 2 0 j) ^ k) (2 * φ - 1) =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℚ) * (dualGrid 2 1 (2 * φ - 1)) ^ (k - m) * dualMoment n β m := by
  simp_rw [dualMoment_def, ← sum_mul_add_pow, binaryStep_two_mul_sub_one]
  exact Finset.sum_congr rfl fun lam _ ↦ by
    rw [smul_eq_mul]; congr 2; simp only [dualGrid_zero, dualGrid_one]; push_cast; ring

private lemma binaryStep_pow_two_mul (n : ℕ) (β : ℤ → ℚ) (k : ℕ) (φ : ℤ) :
    binaryStep n β (fun j ↦ (dualGrid 2 0 j) ^ k) (2 * φ) =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℚ) * (dualGrid 2 1 (2 * φ)) ^ (k - m) *
          ((-1 : ℚ) ^ m * dualMoment n β m) := by
  simp_rw [← sum_even_dualMoment, ← sum_mul_add_pow, binaryStep_two_mul]
  exact Finset.sum_congr rfl fun lam _ ↦ by
    rw [smul_eq_mul]; congr 2; simp only [dualGrid_zero, dualGrid_one]; push_cast; ring

/-- Exact dual-moment characterization of polynomial reproduction for `binaryStep n β`. -/
theorem binaryStep_reproducesPolyUpTo_iff (n : ℕ) (β : ℤ → ℚ) (d : ℕ) :
    ReproducesPolyUpTo 2 (binaryStep n β) d ↔
      dualMoment n β 0 = 1 ∧ ∀ m, 1 ≤ m → m ≤ d → dualMoment n β m = 0 := by
  constructor
  · intro hrep
    have hmom : ∀ m ≤ d, dualMoment n β m = (0 : ℚ) ^ m := fun m hmd ↦ by
      let p : Polynomial ℚ := (Polynomial.X - Polynomial.C (1 / 4 : ℚ)) ^ m
      have hdeg : p.natDegree ≤ d :=
        Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one]; exact hmd)
      have hev := hrep p hdeg 1
      rw [show (1 : ℤ) = 2 * 1 - 1 by ring, binaryStep_two_mul_sub_one] at hev
      have hlhs : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
          β (2 * lam) • p.eval (dualGrid 2 0 (1 + lam - 1)) = dualMoment n β m := by
        rw [dualMoment_def]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [smul_eq_mul]; congr 1
        simp only [p, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, dualGrid_zero]; congr 1; push_cast; ring
      have hrhs : p.eval (dualGrid 2 1 (2 * 1 - 1)) = (0 : ℚ) ^ m := by
        simp only [p, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, dualGrid_one]; norm_num
      rw [hlhs, hrhs] at hev; exact hev
    exact ⟨by simpa using hmom 0 (Nat.zero_le d),
      fun m hm1 hmd ↦ by rw [hmom m hmd, zero_pow (by omega)]⟩
  · rintro ⟨h0, hm⟩ p hp i
    have hpow : ∀ k ≤ d, ∀ i : ℤ,
        binaryStep n β (fun j ↦ (dualGrid 2 0 j) ^ k) i = (dualGrid 2 1 i) ^ k := fun k hk i ↦ by
      by_cases hi : i % 2 = 0
      · rw [show i = 2 * (i / 2) by omega, binaryStep_pow_two_mul,
          sum_range_eq_zero_term k _ fun m hm1 hmk ↦ by simp [hm m hm1 (hmk.trans hk)]]; simp [h0]
      · rw [show i = 2 * ((i + 1) / 2) - 1 by omega, binaryStep_pow_two_mul_sub_one,
          sum_range_eq_zero_term k _ fun m hm1 hmk ↦ by simp [hm m hm1 (hmk.trans hk)]]; simp [h0]
    have hpoly : ∀ x : ℚ, p.eval x = ∑ k ∈ Finset.range (d + 1), p.coeff k * x ^ k :=
      fun x ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x
    calc
      binaryStep n β (fun j ↦ p.eval (dualGrid 2 0 j)) i
          = ∑ k ∈ Finset.range (d + 1),
              p.coeff k * binaryStep n β (fun j ↦ (dualGrid 2 0 j) ^ k) i := by
            simp_rw [hpoly]; rw [binaryStep_sum]
            exact Finset.sum_congr rfl fun k _ ↦ binaryStep_const_mul n β (p.coeff k) _ i
      _ = ∑ k ∈ Finset.range (d + 1), p.coeff k * (dualGrid 2 1 i) ^ k :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [hpow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i]
      _ = p.eval (dualGrid 2 1 i) := (hpoly _).symm

/-- Two steps of any binary scheme reproducing polynomials up to degree `d` form a quaternary
scheme reproducing polynomials up to degree `d`. -/
theorem reproducesPolyUpTo_comp_two {S : (ℤ → ℚ) → (ℤ → ℚ)} {d : ℕ}
    (hS : ReproducesPolyUpTo 2 S d) : ReproducesPolyUpTo 4 (S ∘ S) d := by
  intro p hp i
  let q : Polynomial ℚ := p.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)
  have hqdeg : q.natDegree ≤ d :=
    Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans
        (by simpa using hp))
  have h1 : S (fun j ↦ p.eval (dualGrid 4 0 j)) = fun j ↦ q.eval (dualGrid 2 0 j) := by
    funext j
    have hgrid : (fun k ↦ p.eval (dualGrid 4 0 k)) = (fun k ↦ p.eval (dualGrid 2 0 k)) :=
      funext fun k ↦ by simp
    rw [hgrid, hS p hp j]
    simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      dualGrid_zero, dualGrid_one]; congr 1; ring
  change S (S (fun j ↦ p.eval (dualGrid 4 0 j))) i = p.eval (dualGrid 4 1 i)
  rw [h1, hS q hqdeg i]
  simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    dualGrid_one]; congr 1; ring

/-- Action of `binaryStep n β` on the `(d + 1)`-th dual power when `binaryStep n β` reproduces
polynomials up to degree `d` and `d + 1` is even. -/
theorem binaryStep_dualGrid_pow_succ (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hrep : ReproducesPolyUpTo 2 (binaryStep n β) d) (heven : Even (d + 1)) (i : ℤ) :
    binaryStep n β (fun j ↦ (dualGrid 2 0 j) ^ (d + 1)) i =
      (dualGrid 2 1 i) ^ (d + 1) + dualMoment n β (d + 1) := by
  obtain ⟨h0, hm⟩ := (binaryStep_reproducesPolyUpTo_iff n β d).mp hrep
  by_cases hi : i % 2 = 0
  · rw [show i = 2 * (i / 2) by omega, binaryStep_pow_two_mul, Finset.sum_range_succ,
      sum_range_eq_zero_term d _ fun m hm1 hmd ↦ by simp [hm m hm1 hmd]]
    simp [h0, Even.neg_one_pow heven]
  · rw [show i = 2 * ((i + 1) / 2) - 1 by omega, binaryStep_pow_two_mul_sub_one,
      Finset.sum_range_succ, sum_range_eq_zero_term d _ fun m hm1 hmd ↦ by simp [hm m hm1 hmd]]
    simp [h0]

/-- Action of `binaryStep n β ∘ binaryStep n β` on the `(d + 1)`-th quaternary dual power when
`binaryStep n β` reproduces polynomials up to degree `d` and `d + 1` is even. -/
theorem binaryStep_comp_dualGrid_pow_succ (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hrep : ReproducesPolyUpTo 2 (binaryStep n β) d) (heven : Even (d + 1)) (i : ℤ) :
    (binaryStep n β ∘ binaryStep n β) (fun j ↦ (dualGrid 4 0 j) ^ (d + 1)) i =
      (dualGrid 4 1 i) ^ (d + 1) + (1 + (1 / 2 : ℚ) ^ (d + 1)) * dualMoment n β (d + 1) := by
  obtain ⟨h0, _⟩ := (binaryStep_reproducesPolyUpTo_iff n β d).mp hrep
  have hβ : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) = 1 := by
    simpa [dualMoment_zero] using h0
  have h1 : binaryStep n β (fun j ↦ (dualGrid 4 0 j) ^ (d + 1)) =
      (fun j ↦ (1 / 2 : ℚ) ^ (d + 1) * (dualGrid 2 0 j) ^ (d + 1)) +
        (fun _ ↦ dualMoment n β (d + 1)) := by
    funext j
    have hstep : binaryStep n β (fun k ↦ (dualGrid 4 0 k) ^ (d + 1)) j =
        (dualGrid 2 1 j) ^ (d + 1) + dualMoment n β (d + 1) := by
      simpa only [dualGrid_zero] using binaryStep_dualGrid_pow_succ n β d hrep heven j
    rw [hstep, Pi.add_apply]; congr 1
    rw [← mul_pow]; congr 1; simp only [dualGrid_one, dualGrid_zero]; ring
  change binaryStep n β (binaryStep n β (fun j ↦ (dualGrid 4 0 j) ^ (d + 1))) i = _
  rw [h1, binaryStep_add, Pi.add_apply, binaryStep_const_mul,
    binaryStep_dualGrid_pow_succ n β d hrep heven i, binaryStep_const n β hβ]
  have hgrid : (1 / 2 : ℚ) ^ (d + 1) * (dualGrid 2 1 i) ^ (d + 1) = (dualGrid 4 1 i) ^ (d + 1) := by
    rw [← mul_pow]; congr 1; simp only [dualGrid_one]; ring
  rw [mul_add, hgrid]; ring

/-- Non-reproduction at degree `d + 1` for the two-step quaternary composition when `d + 1` is
even and the `(d + 1)`-th dual moment is nonzero. -/
theorem binaryStep_comp_not_reproducesPolyUpTo_succ (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hrep : ReproducesPolyUpTo 2 (binaryStep n β) d) (heven : Even (d + 1))
    (hne : dualMoment n β (d + 1) ≠ 0) :
    ¬ ReproducesPolyUpTo 4 (binaryStep n β ∘ binaryStep n β) (d + 1) := by
  intro h4
  have hev := h4 (Polynomial.X ^ (d + 1)) (by simp) 0
  have hcomp := binaryStep_comp_dualGrid_pow_succ n β d hrep heven 0
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hev
  rw [hcomp] at hev
  have hfactor : (1 : ℚ) + (1 / 2 : ℚ) ^ (d + 1) ≠ 0 := by positivity
  exact (mul_ne_zero hfactor hne) (by linarith)

private lemma hasDegreeOfPrecision_binary_and_comp (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (h0 : dualMoment n β 0 = 1) (hm : ∀ k, 1 ≤ k → k ≤ d → dualMoment n β k = 0)
    (heven : Even (d + 1)) (hne : dualMoment n β (d + 1) ≠ 0) :
    HasDegreeOfPrecision 2 (binaryStep n β) d ∧
      HasDegreeOfPrecision 4 (binaryStep n β ∘ binaryStep n β) d := by
  have hrep2 := (binaryStep_reproducesPolyUpTo_iff n β d).mpr ⟨h0, hm⟩
  have hnot2 : ¬ ReproducesPolyUpTo 2 (binaryStep n β) (d + 1) := fun h ↦
    hne (((binaryStep_reproducesPolyUpTo_iff n β (d + 1)).mp h).2 (d + 1) (by omega) le_rfl)
  exact ⟨⟨hrep2, hnot2⟩,
    ⟨reproducesPolyUpTo_comp_two hrep2,
      binaryStep_comp_not_reproducesPolyUpTo_succ n β d hrep2 heven hne⟩⟩

/-- Even-`n` (`n = 2m`) Degree of Precision transfer between `binaryStep (2 * m) β` and
`quaternaryEvenStep m β`. -/
theorem hasDegreeOfPrecision_quaternaryEven_of_moments (m : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (h0 : dualMoment (2 * m) β 0 = 1)
    (hm : ∀ k, 1 ≤ k → k ≤ d → dualMoment (2 * m) β k = 0)
    (heven : Even (d + 1)) (hne : dualMoment (2 * m) β (d + 1) ≠ 0) :
    HasDegreeOfPrecision 2 (binaryStep (2 * m) β) d ∧
      HasDegreeOfPrecision 4 (quaternaryEvenStep m β) d := by
  rw [show (quaternaryEvenStep m β : (ℤ → ℚ) → (ℤ → ℚ)) =
      binaryStep (2 * m) β ∘ binaryStep (2 * m) β from
    funext fun g ↦ quaternaryEvenStep_eq_binaryStep_comp m β g]
  exact hasDegreeOfPrecision_binary_and_comp (2 * m) β d h0 hm heven hne

/-- Odd-`n` (`n = 2m + 1`) Degree of Precision transfer between `binaryStep (2 * m + 1) β` and
`quaternaryOddStep m β`. -/
theorem hasDegreeOfPrecision_quaternaryOdd_of_moments (m : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (h0 : dualMoment (2 * m + 1) β 0 = 1)
    (hm : ∀ k, 1 ≤ k → k ≤ d → dualMoment (2 * m + 1) β k = 0)
    (heven : Even (d + 1)) (hne : dualMoment (2 * m + 1) β (d + 1) ≠ 0) :
    HasDegreeOfPrecision 2 (binaryStep (2 * m + 1) β) d ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep m β) d := by
  rw [show (quaternaryOddStep m β : (ℤ → ℚ) → (ℤ → ℚ)) =
      binaryStep (2 * m + 1) β ∘ binaryStep (2 * m + 1) β from
    funext fun g ↦ quaternaryOddStep_eq_binaryStep_comp m β g]
  exact hasDegreeOfPrecision_binary_and_comp (2 * m + 1) β d h0 hm heven hne

end DegreeOfPrecision

/-! ### 2. Degree of Polynomial Generation (DoG) -/

section DegreeOfGeneration

/-- A subdivision operator `S` generates polynomials up to degree `d` if every polynomial `p` of
degree at most `d` sampled on `ℤ` is mapped to a polynomial `q` of the same degree on `ℤ`. -/
def GeneratesPolyUpTo (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) : Prop :=
  ∀ p : Polynomial ℚ, p.natDegree ≤ d →
    ∃ q : Polynomial ℚ, q.natDegree = p.natDegree ∧
      ∀ i : ℤ, S (fun j ↦ p.eval (j : ℚ)) i = q.eval (i : ℚ)

/-- Unfolding characterization of `GeneratesPolyUpTo`. -/
theorem generatesPolyUpTo_iff (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) :
    GeneratesPolyUpTo S d ↔
      ∀ p : Polynomial ℚ, p.natDegree ≤ d →
        ∃ q : Polynomial ℚ, q.natDegree = p.natDegree ∧
          ∀ i : ℤ, S (fun j ↦ p.eval (j : ℚ)) i = q.eval (i : ℚ) := by rfl

/-- A subdivision operator `S` has Degree of Polynomial Generation (DoG) `d` if it generates
polynomials up to degree `d` and not up to degree `d + 1`. -/
def HasDegreeOfGeneration (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) : Prop :=
  GeneratesPolyUpTo S d ∧ ¬ GeneratesPolyUpTo S (d + 1)

/-- Unfolding characterization of `HasDegreeOfGeneration`. -/
theorem hasDegreeOfGeneration_iff (S : (ℤ → ℚ) → (ℤ → ℚ)) (d : ℕ) :
    HasDegreeOfGeneration S d ↔ GeneratesPolyUpTo S d ∧ ¬ GeneratesPolyUpTo S (d + 1) := by rfl

/-- The `m`-th polynomial-generation moment discrepancy between the odd and even subdivision rules
of a `2n`-point binary scheme. -/
def genMomentDiff (n : ℕ) (β : ℤ → ℚ) (m : ℕ) : ℚ :=
  (∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) * ((lam : ℚ) - 1 / 2) ^ m) -
    (∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) * (lam : ℚ) ^ m)

/-- Applied defining equation for `genMomentDiff`. -/
theorem genMomentDiff_def (n : ℕ) (β : ℤ → ℚ) (m : ℕ) :
    genMomentDiff n β m =
      (∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) * ((lam : ℚ) - 1 / 2) ^ m) -
        (∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) * (lam : ℚ) ^ m) := by rfl

/-- The `0`-th generation moment discrepancy always vanishes by palindrome symmetry of the mask. -/
@[simp] theorem genMomentDiff_zero (n : ℕ) (β : ℤ → ℚ) : genMomentDiff n β 0 = 0 := by
  simp [genMomentDiff, sum_beta_symm]

private lemma binaryStep_pow_sub_evenGenPoly_odd (n : ℕ) (β : ℤ → ℚ) (k : ℕ) (φ : ℤ) :
    binaryStep n β (fun j ↦ (j : ℚ) ^ k) (2 * φ + 1) -
        (evenGenPoly n β (Polynomial.X ^ k)).eval ((2 * φ + 1 : ℤ) : ℚ) =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℚ) * ((φ : ℚ) + 1 / 2) ^ (k - m) * genMomentDiff n β m := by
  simp_rw [genMomentDiff_def, mul_sub, Finset.sum_sub_distrib, ← sum_mul_add_pow,
    binaryStep_two_mul_add_one, evenGenPoly_eval]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]; congr 2; push_cast; ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Polynomial.eval_pow, Polynomial.eval_X]; congr 2; push_cast; ring

private lemma binaryStep_eq_evenGenPoly_of_moments (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hm : ∀ m ≤ d, genMomentDiff n β m = 0) (p : Polynomial ℚ) (hp : p.natDegree ≤ d) (i : ℤ) :
    binaryStep n β (fun j ↦ p.eval (j : ℚ)) i = (evenGenPoly n β p).eval (i : ℚ) := by
  have hpow : ∀ k ≤ d, ∀ i : ℤ, binaryStep n β (fun j ↦ (j : ℚ) ^ k) i =
      (evenGenPoly n β (Polynomial.X ^ k)).eval (i : ℚ) := fun k hk i ↦ by
    by_cases hi : i % 2 = 0
    · have hev := evenGenPoly_eval_two_mul n β (Polynomial.X ^ k) (i / 2)
      rw [show 2 * (i / 2) = i by omega] at hev
      simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hev
    · rw [show i = 2 * ((i - 1) / 2) + 1 by omega]
      apply sub_eq_zero.mp
      rw [binaryStep_pow_sub_evenGenPoly_odd]
      exact Finset.sum_eq_zero fun m hmem ↦ by
        simp [hm m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)).trans hk)]
  have hpoly : ∀ x : ℚ, p.eval x = ∑ k ∈ Finset.range (d + 1), p.coeff k * x ^ k :=
    fun x ↦ Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x
  calc
    binaryStep n β (fun j ↦ p.eval (j : ℚ)) i
        = ∑ k ∈ Finset.range (d + 1), p.coeff k * binaryStep n β (fun j ↦ (j : ℚ) ^ k) i := by
          simp_rw [hpoly]; rw [binaryStep_sum]
          exact Finset.sum_congr rfl fun k _ ↦ binaryStep_const_mul n β (p.coeff k) _ i
    _ = ∑ k ∈ Finset.range (d + 1), ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
          β (2 - 2 * lam) * (p.coeff k * ((1 / 2 : ℚ) * (i : ℚ) + (lam : ℚ)) ^ k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hpow k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) i, evenGenPoly_eval,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Polynomial.eval_pow, Polynomial.eval_X]; ring
    _ = ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, ∑ k ∈ Finset.range (d + 1),
          β (2 - 2 * lam) * (p.coeff k * ((1 / 2 : ℚ) * (i : ℚ) + (lam : ℚ)) ^ k) := Finset.sum_comm
    _ = (evenGenPoly n β p).eval (i : ℚ) := by
          rw [evenGenPoly_eval]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← hpoly]

/-- Sufficient moment condition for polynomial generation up to degree `d`. -/
theorem binaryStep_generatesPolyUpTo_of_moments (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hβ : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) = 1)
    (hm : ∀ m ≤ d, genMomentDiff n β m = 0) : GeneratesPolyUpTo (binaryStep n β) d := fun p hp ↦
  ⟨evenGenPoly n β p, (evenGenPoly_natDegree_and_coeff n β hβ p).1,
    binaryStep_eq_evenGenPoly_of_moments n β d hm p hp⟩

/-- Composition preserves polynomial generation up to degree `d`. -/
theorem generatesPolyUpTo_comp {S : (ℤ → ℚ) → (ℤ → ℚ)} {d : ℕ}
    (hS : GeneratesPolyUpTo S d) : GeneratesPolyUpTo (S ∘ S) d := by
  intro p hp
  obtain ⟨q₁, hdeg₁, hq₁⟩ := hS p hp
  obtain ⟨q₂, hdeg₂, hq₂⟩ := hS q₁ (hdeg₁.symm ▸ hp)
  refine ⟨q₂, hdeg₂.trans hdeg₁, fun i ↦ ?_⟩
  have hfun : S (fun j ↦ p.eval (j : ℚ)) = fun j : ℤ ↦ q₁.eval (j : ℚ) := funext hq₁
  change S (S (fun j ↦ p.eval (j : ℚ))) i = q₂.eval (i : ℚ)
  rw [hfun]; exact hq₂ i

/-- Unconditional sharp obstruction to degree-`(d + 1)` polynomial generation for both a binary
scheme and its two-step quaternary composition. -/
theorem binaryStep_not_generatesPolyUpTo_succ (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hβ : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) = 1)
    (hm : ∀ m ≤ d, genMomentDiff n β m = 0)
    (hne : genMomentDiff n β (d + 1) ≠ 0) :
    ¬ GeneratesPolyUpTo (binaryStep n β) (d + 1) ∧
      ¬ GeneratesPolyUpTo (binaryStep n β ∘ binaryStep n β) (d + 1) := by
  let g : ℤ → ℚ := fun j ↦ (j : ℚ) ^ (d + 1)
  let c : ℚ := genMomentDiff n β (d + 1)
  let q0 : Polynomial ℚ := evenGenPoly n β (Polynomial.X ^ (d + 1))
  have hstep1 : ∀ j : ℤ, binaryStep n β g j = q0.eval (j : ℚ) + c * oddInd j := fun j ↦ by
    by_cases hj : j % 2 = 0
    · have hev := evenGenPoly_eval_two_mul n β (Polynomial.X ^ (d + 1)) (j / 2)
      rw [show 2 * (j / 2) = j by omega] at hev
      simpa only [g, q0, oddInd_even hj, mul_zero, add_zero, Polynomial.eval_pow, Polynomial.eval_X]
        using hev
    · rw [show j = 2 * ((j - 1) / 2) + 1 by omega]
      have hdiff := binaryStep_pow_sub_evenGenPoly_odd n β (d + 1) ((j - 1) / 2)
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hmem ↦ by
        simp [hm m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem))]] at hdiff
      simp only [zero_add, Nat.choose_self, Nat.sub_self, Nat.cast_one, pow_zero, mul_one,
        one_mul] at hdiff
      rw [oddInd_odd (by omega), mul_one]; exact eq_add_of_sub_eq' hdiff
  constructor
  · intro hgen
    obtain ⟨q, _, hq⟩ := hgen (Polynomial.X ^ (d + 1)) (by simp)
    have hq_eq : q = q0 := sub_eq_zero.mp <|
      poly_eq_zero_of_eval_mul_int (q - q0) (a := 2) (by omega) fun k ↦ by
        have hk := hq (2 * k); have h1 := hstep1 (2 * k)
        rw [oddInd_even (by omega), mul_zero, add_zero] at h1
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at hk ⊢
        change binaryStep n β g (2 * k) = _ at hk; linarith
    have h1 := hq 1; have h1' := hstep1 1
    rw [oddInd_odd (by omega), mul_one] at h1'
    simp only [hq_eq, Polynomial.eval_pow, Polynomial.eval_X] at h1
    change binaryStep n β g 1 = _ at h1; exact hne (by linarith)
  · intro hgen2
    let a : ℚ := (1 / 2 : ℚ) ^ (d + 1)
    obtain ⟨hq0_deg, hq0_coeff⟩ := evenGenPoly_natDegree_and_coeff n β hβ (Polynomial.X ^ (d + 1))
    rw [Polynomial.natDegree_X_pow] at hq0_deg
    rw [Polynomial.natDegree_X_pow, Polynomial.leadingCoeff_X_pow, one_mul] at hq0_coeff
    change q0.natDegree = d + 1 at hq0_deg
    change q0.coeff (d + 1) = a at hq0_coeff
    let r : Polynomial ℚ := q0 - Polynomial.C a * Polynomial.X ^ (d + 1)
    have hr_deg : r.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hmgt ↦ by
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hmd : m = d + 1
      · subst hmd; rw [hq0_coeff]; simp
      · have hq0m : q0.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hmd, hq0m]
    let P : Polynomial ℚ := Polynomial.C a * q0 + evenGenPoly n β r
    have hstep2 : ∀ i : ℤ, binaryStep n β (binaryStep n β g) i =
        P.eval (i : ℚ) + c * (a * oddInd i + binaryStep n β oddInd i) := fun i ↦ by
      have hdecomp : binaryStep n β g =
          (fun j : ℤ ↦ a * g j) + (fun j : ℤ ↦ r.eval (j : ℚ)) + (fun j : ℤ ↦ c * oddInd j) := by
        funext j; rw [hstep1 j, Pi.add_apply, Pi.add_apply]
        simp only [r, g, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]; ring
      rw [hdecomp, binaryStep_add, binaryStep_add, Pi.add_apply, Pi.add_apply,
        binaryStep_const_mul, binaryStep_const_mul, hstep1 i,
        binaryStep_eq_evenGenPoly_of_moments n β d hm r hr_deg i]
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    obtain ⟨q, _, hq⟩ := hgen2 (Polynomial.X ^ (d + 1)) (by simp)
    have hq_diff : q - P - Polynomial.C (c * binaryStep n β oddInd 0) = 0 :=
      poly_eq_zero_of_eval_mul_int _ (a := 4) (by omega) fun k ↦ by
        have hk := hq (4 * k); have h2 := hstep2 (4 * k)
        rw [oddInd_even (by omega), mul_zero, zero_add, binaryStep_oddInd_four_mul] at h2
        simp only [Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_X] at hk
        change binaryStep n β (binaryStep n β g) (4 * k) = _ at hk
        simp only [Polynomial.eval_sub, Polynomial.eval_C]; linarith
    have hq_eq : q = P + Polynomial.C (c * binaryStep n β oddInd 0) := by
      rw [← sub_eq_zero.mp hq_diff]; ring
    have h3 := hq 3; have h3' := hstep2 3
    rw [oddInd_odd (by omega), mul_one, binaryStep_oddInd_three] at h3'
    simp only [Function.comp_apply, hq_eq, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at h3
    change binaryStep n β (binaryStep n β g) 3 = _ at h3
    exact (mul_ne_zero hne (by positivity : a ≠ 0)) (by linarith)

private lemma hasDegreeOfGeneration_binary_and_comp (n : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hβ : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) = 1)
    (hm : ∀ k ≤ d, genMomentDiff n β k = 0) (hne : genMomentDiff n β (d + 1) ≠ 0) :
    HasDegreeOfGeneration (binaryStep n β) d ∧
      HasDegreeOfGeneration (binaryStep n β ∘ binaryStep n β) d := by
  have hgen2 := binaryStep_generatesPolyUpTo_of_moments n β d hβ hm
  obtain ⟨hnot2, hnot4⟩ := binaryStep_not_generatesPolyUpTo_succ n β d hβ hm hne
  exact ⟨⟨hgen2, hnot2⟩, ⟨generatesPolyUpTo_comp hgen2, hnot4⟩⟩

/-- Even-`n` (`n = 2m`) Degree of Polynomial Generation transfer between `binaryStep (2 * m) β`
and `quaternaryEvenStep m β`. -/
theorem hasDegreeOfGeneration_quaternaryEven_of_moments (m : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hβ : ∑ lam ∈ Finset.Icc (-((2 * m : ℕ) : ℤ) + 1) (2 * m : ℕ), β (2 * lam) = 1)
    (hm : ∀ k ≤ d, genMomentDiff (2 * m) β k = 0)
    (hne : genMomentDiff (2 * m) β (d + 1) ≠ 0) :
    HasDegreeOfGeneration (binaryStep (2 * m) β) d ∧
      HasDegreeOfGeneration (quaternaryEvenStep m β) d := by
  rw [show (quaternaryEvenStep m β : (ℤ → ℚ) → (ℤ → ℚ)) =
      binaryStep (2 * m) β ∘ binaryStep (2 * m) β from
    funext fun g ↦ quaternaryEvenStep_eq_binaryStep_comp m β g]
  exact hasDegreeOfGeneration_binary_and_comp (2 * m) β d hβ hm hne

/-- Odd-`n` (`n = 2m + 1`) Degree of Polynomial Generation transfer between
`binaryStep (2 * m + 1) β` and `quaternaryOddStep m β`. -/
theorem hasDegreeOfGeneration_quaternaryOdd_of_moments (m : ℕ) (β : ℤ → ℚ) (d : ℕ)
    (hβ : ∑ lam ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ) + 1) (2 * m + 1 : ℕ), β (2 * lam) = 1)
    (hm : ∀ k ≤ d, genMomentDiff (2 * m + 1) β k = 0)
    (hne : genMomentDiff (2 * m + 1) β (d + 1) ≠ 0) :
    HasDegreeOfGeneration (binaryStep (2 * m + 1) β) d ∧
      HasDegreeOfGeneration (quaternaryOddStep m β) d := by
  rw [show (quaternaryOddStep m β : (ℤ → ℚ) → (ℤ → ℚ)) =
      binaryStep (2 * m + 1) β ∘ binaryStep (2 * m + 1) β from
    funext fun g ↦ quaternaryOddStep_eq_binaryStep_comp m β g]
  exact hasDegreeOfGeneration_binary_and_comp (2 * m + 1) β d hβ hm hne

end DegreeOfGeneration

end Papers.arxiv_2305_07115
